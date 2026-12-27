import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s12571 : Store4 := (node (node (node (node (node (lf 57349) (lf 9445602264933595545760) (lf 17248886969) (lf 123155772080156)) (node (lf 114358941237384) (lf 120410953392339) (lf 3408159) (lf 9298113889528636407886)) (node (lf 1269911) (lf 51133398294557) (lf 981891930814890000) (lf 91269397528596)) (node (lf 532497) (lf 1908965) (lf 1008919579315667022) (lf 950364))) (node (node (lf 7158066364012550996100) (lf 12027736546106338197510) (lf 16846315707) (lf 105564793733166)) (node (lf 1220629) (lf 64327135158341) (lf 3506497) (lf 14966636582)) (node (lf 10805813393) (lf 106390194929471084095471648) (lf 963877533110681628) (lf 13960036432)) (node (lf 7852204085) (lf 1135039063399416036) (lf 9663873040) (lf 882786896999645204))) (node (node (lf 13355835527) (lf 15839346884) (lf 2056415) (lf 7896071254737473241142)) (node (lf 14429905047) (lf 972894631594852500) (lf 3318163) (lf 1004418175557320724)) (node (lf 11745419399) (lf 1990819) (lf 117660831105076) (lf 13557530698)) (node (lf 1515703) (lf 132507057856721) (lf 8855301925681393827856) (lf 945847188998209574))) (node (node (lf 5301739535) (lf 62128917192721) (lf 17248952545) (lf 117661569302606)) (node (lf 14698127515) (lf 15101272279) (lf 3342709) (lf 1004418179181199434)) (node (lf 1053944578863022218) (lf 16577798375) (lf 1080971125435793466) (lf 115462277578826)) (node (lf 105565801365660) (lf 1126035163082014898) (lf 12885426200) (lf 101162855137336)))) (node (node (node (lf 1138821) (lf 581699) (lf 140753999036600) (lf 8043735265026314502172)) (node (lf 3422724115) (lf 133605092909203) (lf 3195173) (lf 9298122900026426048596)) (node (lf 1564823) (lf 68725987057693) (lf 1135014318145765392) (lf 12617678868)) (node (lf 32439284441139) (lf 15906726091) (lf 981901280086278228) (lf 7748380189865518874644))) (node (node (lf 4630683653) (lf 963883583311200390) (lf 14020102025499227619420) (lf 138550143057966)) (node (lf 46732801187861) (lf 64327672078421) (lf 3293509) (lf 14966882372)) (node (lf 15100813457) (lf 1013431976446263456) (lf 1135014318951071772) (lf 118759201898546)) (node (lf 101717107957927) (lf 16175194319) (lf 6715398548333900709904) (lf 7748542319452104507412))) (node (node (lf 1188959098322862084) (lf 43435743043599) (lf 1958079) (lf 105565599039546)) (node (lf 84626873552489231146975240) (lf 48934106587207) (lf 3473761) (lf 1004400584578973734)) (node (lf 15637880999) (lf 860261) (lf 138551552344116) (lf 15570796648)) (node (lf 103916399648939) (lf 1153054011731837136) (lf 8043735258429244735504) (lf 129755661025350))) (node (node (lf 11745239183) (lf 123709085573265) (lf 3195139) (lf 123159530176596)) (node (lf 1279039888305635348) (lf 67626206978123) (lf 3391869) (lf 122609506091088)) (node (lf 131403384971407) (lf 16040911015) (lf 1080969474624847936) (lf 118761215164496)) (node (lf 138551351550108) (lf 7986667575) (lf 13825064984) (lf 138551351550108)))) (node (node (node (lf 1138823) (lf 1663171) (lf 140753059381432) (lf 8265123215508996046876)) (node (lf 10403094675) (lf 8929206034056095482002) (lf 3162407) (lf 8855446078252865290324)) (node (lf 1318945) (lf 778327) (lf 131952334995480) (lf 118757188632596)) (node (lf 1089973376620322978) (lf 15772246187) (lf 1008923977362178134) (lf 7748434233061047418900))) (node (node (lf 13221666949) (lf 1663051) (lf 140754468946108) (lf 954868679756480564)) (node (lf 116558232961156) (lf 64327672045637) (lf 3490127) (lf 14966997074)) (node (lf 1466531) (lf 1925349) (lf 13087653934) (lf 111063023042616)) (node (lf 9076653869361651826838) (lf 16040714415) (lf 864770297587728400) (lf 945837291782946836))) (node (node (lf 9731907717) (lf 131405532717255) (lf 8657838145) (lf 116561118134336)) (node (lf 84628054252200188107194376) (lf 9076798002144061571222) (lf 3211625) (lf 122607492825138)) (node (lf 15570763942) (lf 15906709733) (lf 963877534855512118) (lf 15839297604)) (node (lf 9224227824150620029098) (lf 7852679251) (lf 9298140877041540218896) (lf 882803391284674610))) (node (node (lf 13892968591) (lf 16174948497) (lf 3293449) (lf 131955757547606)) (node (lf 103364831715482) (lf 999919527894007962) (lf 878287698908119056) (lf 129757339123800)) (node (lf 1071961176664227982) (lf 1908841) (lf 14362894422) (lf 118761349382226)) (node (lf 516143) (lf 2023607) (lf 16912449560) (lf 516143)))) (node (node (node (lf 1204363) (lf 1459221259480481796) (lf 16980599027) (lf 11677368366)) (node (lf 14161207443) (lf 64327403610195) (lf 3359035) (lf 8855446081551400173658)) (node (lf 4362346521) (lf 1827031) (lf 878301993364799516) (lf 111061815083046)) (node (lf 3557187605) (lf 139104396091621) (lf 1135026965952036954) (lf 7748461254658811691028))) (node (node (lf 9597689991) (lf 15906463941) (lf 2105583) (lf 16107044916)) (node (lf 5838675991) (lf 119311307530437) (lf 3342675) (lf 1933535)) (node (lf 1368103) (lf 1892547) (lf 1135014320159031342) (lf 15839199288)) (node (lf 35737953558553) (lf 13577380161132323209296) (lf 100065222246416) (lf 81371645837332))) (node (node (lf 11476885643) (lf 1712209) (lf 17249050817) (lf 138551351017536)) (node (lf 6107389979) (lf 48934106603545) (lf 3482023) (lf 122608700784708)) (node (lf 129205167055019) (lf 7047274567) (lf 1080971125167358006) (lf 118760544075846)) (node (lf 106115557187741) (lf 16577880243) (lf 105557411659800) (lf 882806688208945208))) (node (node (lf 114908697059465) (lf 50033618231379) (lf 3391773) (lf 131956428636256)) (node (lf 1319063) (lf 53332555817045) (lf 10939924496) (lf 118756383326216)) (node (lf 925743) (lf 16175145191) (lf 16107724912) (lf 14496268376)) (node (lf 1564847) (lf 16577798361) (lf 864776894657495068) (lf 1564847))))) (node (node (node (node (lf 155653) (lf 1153027620231151776) (lf 17248755897) (lf 138548935098396)) (node (lf 114359947894926) (lf 133605092925651) (lf 3440927) (lf 9298140911126400680014)) (node (lf 1269903) (lf 68725718605853) (lf 1008895936393117712) (lf 11409719316)) (node (lf 925761) (lf 1974505) (lf 1080977171206242382) (lf 15839592552))) (node (node (lf 73733) (lf 12027736550504384708614) (lf 16846250171) (lf 8265006131814288850990)) (node (lf 29139004497941) (lf 46734814781461) (lf 3547567) (lf 1826986)) (node (lf 12953329821) (lf 106390194929471083827036192) (lf 981891931620196380) (lf 1933482)) (node (lf 7852171285) (lf 1957999) (lf 1080943082922508304) (lf 882786898610257940))) (node (node (lf 13355901063) (lf 15839396036) (lf 2023663) (lf 8265006136212335362102)) (node (lf 963870385950048390) (lf 118761551708308) (lf 3375457) (lf 1004421474092253204)) (node (lf 15503581351) (lf 8929278100447367282850) (lf 119859854393396) (lf 13960183888)) (node (lf 1581241) (lf 141303419347153) (lf 113259361976336) (lf 103366039781426))) (node (node (lf 5301985295) (lf 1513271053890756624) (lf 17248952513) (lf 119860592590926)) (node (lf 12550627475) (lf 15101272277) (lf 3449251) (lf 1004421477716131914)) (node (lf 1433647) (lf 15638257863) (lf 12886237248) (lf 118760812511306)) (node (lf 138551351550138) (lf 68727329169461) (lf 954868679756480536) (lf 7969939303522319876164)))) (node (node (node (lf 1204357) (lf 680003) (lf 140753998905528) (lf 8265096193911231774748)) (node (lf 5570207763) (lf 8929206034056162730178) (lf 3260709) (lf 8265123246295321624660)) (node (lf 1564815) (lf 68725718556701) (lf 1597464) (lf 108861583835156)) (node (lf 133603213631667) (lf 15906726059) (lf 1008922877850550356) (lf 747678909788897300))) (node (node (lf 565253) (lf 1035941177349128326) (lf 139105067180221) (lf 8043735274921919152174)) (node (lf 85771907383428) (lf 64327403610181) (lf 3162439) (lf 14966898758)) (node (lf 15101075617) (lf 1153045214564909216) (lf 107214061076526) (lf 15839150130)) (node (lf 101717107957911) (lf 16175194287) (lf 7084333429808762830864) (lf 7969903248337021779988))) (node (node (lf 1188963496839159814) (lf 100949364644900102929465358) (lf 9445859000902036996286) (lf 8043735281518988918842)) (node (lf 84628054144109948558278664) (lf 103367511432038939215151126) (lf 3490145) (lf 1004410480989077554)) (node (lf 15637733513) (lf 7852564549) (lf 12215148598) (lf 1933500)) (node (lf 103916399648923) (lf 1153054011731804368) (lf 8265096187314162008080) (lf 129756332114000))) (node (node (lf 13892722831) (lf 132505178595473) (lf 3219847) (lf 131955623329876)) (node (lf 10478164982626875818004) (lf 51133398212635) (lf 3416479) (lf 1004421478253002834)) (node (lf 855780147877691534) (lf 16577781959) (lf 13826023502) (lf 13959397456)) (node (lf 532543) (lf 2023667) (lf 14227767320) (lf 532543)))) (node (node (node (lf 1204359) (lf 1728707) (lf 8389615707) (lf 9298140883638609985564)) (node (lf 12013707411) (lf 1744981) (lf 3211559) (lf 9298167936022699835476)) (node (lf 2214830105) (lf 778319) (lf 131954482479128) (lf 15838904340)) (node (lf 1089971177395601554) (lf 139104396091627) (lf 1080981569252753494) (lf 8560090972305744085012))) (node (node (lf 2617319431) (lf 8634058124478159274122) (lf 115457138689183988937637950) (lf 1008911876090232884)) (node (lf 116558702747780) (lf 51132995510293) (lf 3293521) (lf 14967046232)) (node (lf 434181) (lf 1990885) (lf 954870335063883822) (lf 114361557975096)) (node (lf 9076653868811560468630) (lf 8855513644349823500462) (lf 9664102416) (lf 945837293393559572))) (node (node (lf 79174032212100) (lf 8781650092566125297862) (lf 2105597) (lf 117660629778496)) (node (lf 1269787) (lf 9076798002144061472918) (lf 3309929) (lf 1004417079266902084)) (node (lf 15570616456) (lf 15638241477) (lf 981891933365026870) (lf 111063962566726)) (node (lf 9224227824150620029082) (lf 7852679219) (lf 864776894657298456) (lf 891810590539431986))) (node (node (lf 1187857) (lf 132506252353681) (lf 3424537) (lf 138552827412566)) (node (lf 221207) (lf 1126021967331868826) (lf 107212047810576) (lf 122610042962008)) (node (lf 8781505959233624260750) (lf 1621357445551800420) (lf 14631067738) (lf 14093615186)) (node (lf 1581247) (lf 16577880279) (lf 981901273039798296) (lf 1581247)))) (node (node (node (lf 1597579) (lf 11953940565910645915652) (lf 16980599019) (lf 1080959575597154350)) (node (lf 12013756563) (lf 51132995625029) (lf 3391803) (lf 9298167939321234718810)) (node (lf 6509830169) (lf 1827023) (lf 10940022812) (lf 15839051814)) (node (lf 7852171315) (lf 16175177957) (lf 1080987066810892384) (lf 7969822183543728963604))) (node (node (lf 10134560903) (lf 15906513093) (lf 2105567) (lf 1008922871206674484)) (node (lf 5838921751) (lf 117112149942421) (lf 3408215) (lf 1826932)) (node (lf 1324114368627269638) (lf 1990891) (lf 107214597963828) (lf 12348981304)) (node (lf 35737953542169) (lf 132507192107241) (lf 8855256889685120040976) (lf 1044916485195890708))) (node (node (lf 13624500363) (lf 62128917192783) (lf 2105585) (lf 8043735284817523802176)) (node (lf 10537361555) (lf 53332287348761) (lf 3178869) (lf 1004417079401119814)) (node (lf 837765199679471754) (lf 7047274535) (lf 1135014320695902262) (lf 13288308806)) (node (lf 139101174472891) (lf 16846315731) (lf 426008) (lf 882806689819557944))) (node (node (lf 114909770817673) (lf 102158438020456222141603906) (lf 3440925) (lf 138553498501216)) (node (lf 1319055) (lf 68725987057755) (lf 13087408144) (lf 15838806024)) (node (lf 4362461201) (lf 1908967) (lf 16913031292) (lf 15839461464)) (node (lf 11806492703664705568800) (lf 16577798329) (lf 105563585773596) (lf 11806492703664705568800))))) (node (node (node (node (lf 9518817189505810874372) (lf 1153027620231119008) (lf 15638143161) (lf 8043708243428550230044)) (node (lf 936836693155233928) (lf 133605361361107) (lf 3490079) (lf 8043744303011894837332)) (node (lf 1826971) (lf 68725987057749) (lf 1008913528579162128) (lf 97866467393556)) (node (lf 925713) (lf 16040960235) (lf 1080977173353726030) (lf 1933428))) (node (node (lf 4630585349) (lf 98531217821735768159698950) (lf 16846119099) (lf 8855301942174068244526)) (node (lf 46731190542357) (lf 64327135158293) (lf 3178821) (lf 14966784056)) (node (lf 15100813469) (lf 123709622460577) (lf 1008913529384468508) (lf 1392756)) (node (lf 31339772796967) (lf 16175194347) (lf 7822122127965194256400) (lf 7748524305053594992660))) (node (node (lf 13356032135) (lf 1695823) (lf 2023647) (lf 131953610063926)) (node (lf 48929945329673) (lf 118761551593620) (lf 3408225) (lf 129757338566676)) (node (lf 8486322024707295297670) (lf 1876069) (lf 123158389325876) (lf 14094401618)) (node (lf 1531963) (lf 1153054011731837160) (lf 123154966773776) (lf 936849888971980856))) (node (node (lf 9731956875) (lf 14027448465) (lf 17248821441) (lf 123159127523406)) (node (lf 12550627467) (lf 123159866687700) (lf 3187075) (lf 1004418179583852624)) (node (lf 96218744414351) (lf 15638257831) (lf 13087801408) (lf 13556940874)) (node (lf 1135012671898730652) (lf 13724904574675183108148) (lf 1008911876090232856) (lf 972885279436898372)))) (node (node (node (lf 1335429) (lf 1614019) (lf 135255501242552) (lf 8855392004271011168284)) (node (lf 5570453523) (lf 8043744303020015894674) (lf 3309861) (lf 8855419056655101018196)) (node (lf 1826959) (lf 794719) (lf 117658683621400) (lf 111060607123476)) (node (lf 133603213598867) (lf 16040943787) (lf 1135023667417153620) (lf 7231925398996240449556))) (node (node (lf 10000343173) (lf 1035945575395639430) (lf 141304224653501) (lf 864791188308672564)) (node (lf 954848892909928580) (lf 48933972254741) (lf 3211591) (lf 14966931530)) (node (lf 1368227) (lf 1153045214564843680) (lf 878301994572759086) (lf 12617973816)) (node (lf 9076653869361651925158) (lf 16040943791) (lf 95667175669776) (lf 7748569341049868779540))) (node (node (lf 1188963496839159812) (lf 100949364644900102929432590) (lf 8658067553) (lf 8265096210403906191418)) (node (lf 84628054252200188107210772) (lf 119311441748119) (lf 3514795) (lf 1004417078058942514)) (node (lf 15637880969) (lf 958565) (lf 13087719478) (lf 1540212)) (node (lf 103916399583387) (lf 1153054011597586640) (lf 8855391997673941401616) (lf 129757942726760))) (node (node (lf 11745222795) (lf 16175079633) (lf 3318163) (lf 119861129461846)) (node (lf 103914654638229) (lf 104576584825608357357961242) (lf 3383707) (lf 129757339074642)) (node (lf 1071961176664260774) (lf 16577781927) (lf 14228414548) (lf 15839395920)) (node (lf 516155) (lf 2023655) (lf 15033171992) (lf 516155)))) (node (node (node (lf 1335431) (lf 1459221260487139394) (lf 8389615675) (lf 8855446047466539712540)) (node (lf 14161191059) (lf 51133264076883) (lf 3309863) (lf 9298140915524447191126)) (node (lf 2214830097) (lf 1843423) (lf 878297595318222876) (lf 101166210285606)) (node (lf 1089973376418857106) (lf 16175177963) (lf 1135024766928781398) (lf 801722105317441556))) (node (node (lf 4764803079) (lf 14027415749) (lf 2105595) (lf 13825065012)) (node (lf 1237015) (lf 64327672045589) (lf 3162451) (lf 1826908)) (node (lf 827445) (lf 1876163) (lf 981891932828155950) (lf 118759604551736)) (node (lf 1515577) (lf 1974385) (lf 1080943082922737680) (lf 972858889547218964))) (node (node (lf 1138699) (lf 8781650092566125297806) (lf 17249050865) (lf 123158187999296)) (node (lf 3959660571) (lf 9076798001593970114710) (lf 3285391) (lf 1004418178778546244)) (node (lf 15570763912) (lf 15906676933) (lf 1008913531129298998) (lf 114362497499206)) (node (lf 9224227824150619963546) (lf 7718199347) (lf 864786790262095896) (lf 945853786067976242))) (node (node (lf 1140973577) (lf 1080987069898670224) (lf 3490073) (lf 123159932829786)) (node (lf 86441664369572614215221262) (lf 1126021967331803290) (lf 878301992559493136) (lf 15839518836)) (node (lf 532527) (lf 197919140266084) (lf 14631329882) (lf 15839412306)) (node (lf 1564859) (lf 16577781975) (lf 1135024762163740696) (lf 1564859)))) (node (node (node (lf 1335443) (lf 1026937276495052932) (lf 16980599003) (lf 7084369475098456277038)) (node (lf 14161240211) (lf 64327672045651) (lf 3440955) (lf 1004400582565707784)) (node (lf 6509830161) (lf 53332555800657) (lf 13087506460) (lf 12349423672)) (node (lf 64324987412501) (lf 16980517101) (lf 783705503086870544) (lf 7748515297854340235284))) (node (node (lf 13355786375) (lf 13960298692) (lf 2056439) (lf 105565330604086)) (node (lf 14429642899) (lf 119311307415701) (lf 3391835) (lf 1004400583371014164)) (node (lf 1324114369164140550) (lf 1925315) (lf 1597492) (lf 13154877508)) (node (lf 12953526455) (lf 132507192107217) (lf 105562780467216) (lf 7748515307749944885286))) (node (node (lf 1171471) (lf 53331750412305) (lf 2105569) (lf 8265096213702441074752)) (node (lf 10537361547) (lf 53332287332377) (lf 3277173) (lf 129757338976326)) (node (lf 1053944579064422562) (lf 6912794663) (lf 12483584058) (lf 15839313990)) (node (lf 139100906021021) (lf 16846315699) (lf 12214255640) (lf 7748524324844804292664))) (node (node (lf 87970662170760) (lf 102158438002440724053245970) (lf 3522845) (lf 8043735292514105196622)) (node (lf 1564833) (lf 53332555816989) (lf 927831143100301328) (lf 1062940780651659272)) (node (lf 7583834159) (lf 16175145189) (lf 954876383787122766) (lf 14496464984)) (node (lf 869299194305118368) (lf 16577667257) (lf 7822284264148849655836) (lf 869299194305118368))))) (node (node (node (node (lf 1106053) (lf 565315) (lf 140753999036632) (lf 8265069172313467502620)) (node (lf 114359947894920) (lf 133604958691475) (lf 3178789) (lf 8265105231896812109908)) (node (lf 1237135) (lf 53332555767837) (lf 1080953530431176720) (lf 101165002326036)) (node (lf 7583834129) (lf 16846266603) (lf 963886881576763476) (lf 7231871355800711905300))) (node (node (lf 172037) (lf 1035945575865442498) (lf 2072701) (lf 131953073193006)) (node (lf 46732801155093) (lf 51133264076869) (lf 3195205) (lf 1564860)) (node (lf 12953329809) (lf 1153045214564909264) (lf 1080971123422527516) (lf 12617924658)) (node (lf 93696104730989123407855638) (lf 16175194343) (lf 783705503489703952) (lf 891794097865015316))) (node (node (lf 1122313) (lf 44535523139655) (lf 1958111) (lf 8265096208204882935862)) (node (lf 48932092846089) (lf 1761367) (lf 3440993) (lf 122605479559188)) (node (lf 12416508041) (lf 7047258181) (lf 131954482479156) (lf 1540188)) (node (lf 11585104751532957909018) (lf 1085498367919587536) (lf 131951059927056) (lf 129754721501240))) (node (node (lf 9731956871) (lf 132506252353743) (lf 3187075) (lf 131955220676686)) (node (lf 14698373275) (lf 51133398278219) (lf 3219847) (lf 1004421478118785104)) (node (lf 131403384971431) (lf 16040911047) (lf 1008911880586788928) (lf 115462680232016)) (node (lf 138551150198940) (lf 112434676543674628493180980) (lf 1080969471201902616) (lf 972892976018292818)))) (node (node (node (lf 1597573) (lf 1630403) (lf 1153056760108089528) (lf 9298113862040845713436)) (node (lf 10134659219) (lf 8929206032956583854226) (lf 3326245) (lf 9298140914424935563348)) (node (lf 8191210140627507527822) (lf 778331) (lf 117660831105048) (lf 114359142055956)) (node (lf 837769598262853778) (lf 16846250155) (lf 981902379597906006) (lf 7305712375291212873748))) (node (node (lf 13221568645) (lf 8486466157489704943750) (lf 140754468946156) (lf 12885426228)) (node (lf 116558702747794) (lf 64327403610133) (lf 3293511) (lf 14966980688)) (node (lf 1400995) (lf 1892581) (lf 11678277678) (lf 108863999754296)) (node (lf 9076653869361651925142) (lf 16040911023) (lf 8855220860888101011472) (lf 7969939277134040809492))) (node (node (lf 9731907719) (lf 131405666967751) (lf 8657969249) (lf 113262583201856)) (node (lf 84628054252200188107210760) (lf 9076798002144061571270) (lf 3178857) (lf 129757338812466)) (node (lf 12349390984) (lf 827461) (lf 954870335600754742) (lf 118760409858116)) (node (lf 138001394393259) (lf 1990771) (lf 9298113855443775946768) (lf 7969822200036403380274))) (node (node (lf 11745222791) (lf 15101206673) (lf 3211529) (lf 123159664394326)) (node (lf 87971467575444) (lf 1126021967331868874) (lf 3506559) (lf 122609640308818)) (node (lf 1071961176664260750) (lf 15503777959) (lf 14228676692) (lf 13959594064)) (node (lf 516151) (lf 2023639) (lf 16107044888) (lf 516151)))) (node (node (node (lf 1597575) (lf 1459212463387459588) (lf 8255135803) (lf 9298167905236374257692)) (node (lf 12013723795) (lf 48933972369477) (lf 3424567) (lf 9298167937122211463254)) (node (lf 6509830173) (lf 1827035) (lf 107212853116956) (lf 12617826342)) (node (lf 3825639475) (lf 16980484331) (lf 1080983768276009050) (lf 7305739396888977145876))) (node (node (lf 4765048839) (lf 15906513099) (lf 2105591) (lf 15033172020)) (node (lf 3691192343) (lf 64327135043605) (lf 3293523) (lf 15571083368)) (node (lf 160535408967684) (lf 1990887) (lf 1008913530592428078) (lf 12348784696)) (node (lf 31339772813337) (lf 7584161873) (lf 7084369458605781860368) (lf 972858891157831700))) (node (node (lf 11476787339) (lf 8781650092016033906830) (lf 17249050849) (lf 131954281152576)) (node (lf 6107144219) (lf 1777753) (lf 3457393) (lf 129757338959940)) (node (lf 102816082649227) (lf 129757943210180) (lf 1080963977066709046) (lf 115462009143366)) (node (lf 9224227823600260169882) (lf 16577880275) (lf 1080959575597105176) (lf 1044932977870307378))) (node (node (lf 5435957257) (lf 1728595) (lf 3375389) (lf 138553095848026)) (node (lf 1319067) (lf 9224371956382669815962) (lf 864780748316999696) (lf 12617580552)) (node (lf 385041) (lf 197919610052710) (lf 15033983072) (lf 14093811794)) (node (lf 1564855) (lf 16577650871) (lf 1080987063388209176) (lf 1564855)))) (node (node (node (lf 1597587) (lf 1630279) (lf 16980598971) (lf 8855256906177794457646)) (node (lf 14161436819) (lf 51132995624981) (lf 3350935) (lf 14966489108)) (node (lf 6510092321) (lf 106390194929471084095537184) (lf 954870333855924252) (lf 1540266)) (node (lf 3825639445) (lf 16980484325) (lf 864770297587499024) (lf 7969876226739257507860))) (node (node (lf 11208351879) (lf 129756332376260) (lf 2056431) (lf 7822284278442500816950)) (node (lf 14429642887) (lf 118761551708356) (lf 3539291) (lf 1004410478975811604)) (node (lf 12282355879) (lf 1990851) (lf 116561319460916) (lf 13289095238)) (node (lf 12953526455) (lf 141303419347177) (lf 7822284257551779889168) (lf 882796794214907942))) (node (node (lf 3154255887) (lf 62127843434513) (lf 2105537) (lf 8855392024062220468288)) (node (lf 12550643867) (lf 14564384981) (lf 3309941) (lf 1004417079669555274)) (node (lf 1053937981793255562) (lf 16040927463) (lf 13087752250) (lf 13288505414)) (node (lf 139101174472861) (lf 16309182643) (lf 12482723864) (lf 7969939296925250109496))) (node (node (lf 936836693155233928) (lf 102158438020455122562727954) (lf 3359007) (lf 8265096221399022469198)) (node (lf 1826977) (lf 68725718605909) (lf 954870333050617872) (lf 129753781698568)) (node (lf 7583686673) (lf 16175145189) (lf 1008919577168183374) (lf 1933404)) (node (lf 1153027620231151800) (lf 17248887001) (lf 119857237147676) (lf 1153027620231151800))))))
set_option maxRecDepth 524288 in
private def p12571 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf4e1e983e48b8b0d4c10e45c3900e170c332825f0b89170e130825b0b85201e2e3866704ba19e2402c33704560a2221bc12f025a05b2144c28905a90f7622d838307890f661ee83d8884b10dc16942f381ce109417947fd88a6102a033c06500ce00823f7c45d02491fa6093849d83861fa21ccc39909391fa622f8814819f030416a409d8236033a04cc09d0132043a06fc1f501be043a0d3c0bb034d03b6076808e89670e2c0af411581be0f7a064c30d05b602e4259832280eb03540f6811501d211ec23b8473033a01d406447bf87621efa0d9c16b020e06ca3f1c38f02c11f06051811301d51e260c4878885e3084c10882f08f7f01c40b841a787d2069a3dcc013015513be1f180a90f7113b60de8815086e10e427641c788e6071a08bc309022d13ae09f816d02d6110c27544ed827e05c4275c107036113a61b78045045912d603884b489bb07d426e431f805a0c7c010446588ca04ac19640dd88c6207a06dc0db01ba1fb224bc12710410346191849701a113961f9844a89bb10840e983d987b2112a265c4a109960c8a26cc38b02b9135e23183ca88db04fc0d881070165033e1918497019d115e22b8474875b05ac0b883ad02c1104e015846d042907ee0fd8413019d135621282f6831b1084071818d03ad133605280ea898701a40b744c180d212da13ec81304f912f620e82f488eb04a4137832c882711d425042ed81ae104c13c82ec896f0eac0b744b5876205ba102c1f3040912ce0ce84c2863f00e401d810e81eb03d418f436d86960db2258c3ab02d9127e1868806874f0c3c1d3449b825a209a103c2071039126607e88048643114c218427d861a0c8210cc1eb0fd107ee0f581fa842f081c10c40298052085a10ac2070429082e105827c8443082411042258412089213dc20b04f5092e189824a81eb133407a448f899a12c223ac4cd08e9121624f848e89071304259447f898212da23cc4d909ad11a627584bc886713ac24d419d89da0672214c4d509b9105627284b4863f13bc21940f5890a03d20e3c48301e9067623f80f4800b11a40024117822e0c3419084c509d611e406a80eb09d2105421484c309da12640ce81ed038d0bb618782ec85970c44165424d8626093213fc20b04fd0ab6186831e852f0ab414b421d841a0872102c12b04091ef6097883487bf07d4418409f87be027a092c12506551e2e01e880c8f1307b440842238412088a059c1f901650bbe1a987fc82db07e40b6417383f205ca12bc31b04ad056e097815a82bf04bc0af415d825e0572129c31705dd08ce1088232812704c404941f78636094a0d6c1f7035906c60fb81b0836707dc0d941d783ea075a0e8c1f503a10516096814482c304bc0b0418f8262063a0c9c13103250a461098290851b084c146422d841e08b216ac31905a90b4e18c82d285a30c6416841af83ee06ba3c3c1f50fdd06460988190832b04c40ca422b841e08aa113c20f044d08a61078228851f084c14742cf86320b3a0ffc1f303fd08060f9820083fb07cc0fe42f7862e0bda179c31705e50bc618b82f085eb0c5c17a4329862a0ca2193c315064d0cb618a832c845f083c117428b84260a2a271c12f1055128e0668497898e11ce27184728903120407a439989c6125a1c9c3ab07890db61f2821b0952137a157c4a30f150aae1b6836508110a961c98399068508be022836f045d086e103821a85330a9414c82af05561e72152c787054a0a843cf47878f5e0adc3f144a389461e2415b87bc89470a94150878688fb07e403480b2882f128c23e43a781b2105c13c82ec86470c34191421d805e08721d2c3a7074a0d0a3c5c78b0f820a8c3df483584220e441a141d383ea074a145c31706320a2a419c36d06d2112a418c41f03a511c626984c108e120be1078363045520b63af8765048e1dba0eac1f503a920ae1c8805b02c105c60fc817086eb0d1c1ba43af875e0eb41a1420588ca0812254c4c1095120a625a84e509b60f92413c35106ca1062412c4650256080a411c0690105208622c8202903f049c10148198832114c22543fb82522062043c3fb0802112a040c08701f6020204fc09f0521069e0f781a688231044253481d804a086220dc4eb08f1106620d84190685206e093881980d2021240bc1f308be06fc102481583e6081212ac31b00e20952409c4a1099713342654811882e03640e344e783ea108c1d2844a86570c54195446f80d2049c03e422386ba00dc111441189ce11ba206c411086e1032407c41d085d203619a832f045511b6254846d091a04da405c1cd021d2026008800900a5201e08b80f5063e11fc27684c2900b03ec07c8171088606c2059c3ab02e102be059800b015d0f361fc83ff08950f1e04780aa81230f1c21c83cc811f0244047810e89a30dd4248c4d1092109561d8825482df07e40b7480386360ec412b44af86360952255c4c1095d119e23384aa900300043ffc35b0275134627284ce88d711ac26844ad88d612b2249c4e7092505ae0fc816a8ffb0af43fc47fb89ca12423fcc20d04391fde1ad83748feb048407747f3817a02fc010420383e6080a3f8c41d01c20bca1e4c3c906a20f2a3f7c1d90246080a049c09303251fb6027805100411fae096833703160512153c72703361d3214bc297054e1ec210bc207055a085a3f4c11f03f5) (ReplayFast.packedGroup 6 0xe7c23881a9010a0e7c0c183b1040e1954327862f0bf6192432c844f04b6045a002c3330892111c21c8009000a00d402880d100d207ec2e98127037a080c0c885db0bba1cac0c481990bbe1c4c3c383c683f7001402ac0550bdd0346004800506620cbc1d98089024e09940fd4089811205e40c185d48113179c0ba85d6806b188c01a405583061782024c1cb021d00d6004843907aa2132002c009000a0ec40b1826901a20d141978035029a051c34a871b0ff61e0a01ac3b100e60d141c08153027205040b386fd0bf21f3401187c9006a0124409400584d200241998331065e112422384390766091403583d5009e01440a681470b82049c0de820303221c6c3c1872303f61cac1ad815d02be093c3c380e500aa00643ae80ab021e030c10480370e260b1c0138089000a08921eac0090702054c40085c084d310e400485d301a209a41ea815102ce04fc3e38657037219121eac32f076216ac34a8163068a0d4c0a5871b0e721e1437f83d484d310e4426800881a300241a2832f02f2060c3ff80d1070209a41d88623028e1a5438d87830eba0d6c268881e8c470e04427815284d3070c198832f0766188c1348822811f023c06140d18ffe06d40c1832f0872110c22783810386070442585c10762213c0a980470d2a211404ec0d1013a02d405b80b90c5a190405382d305be18fa400c331065e0ecc093814704ca2002427c1670e4521362e985c09097060c12d86710762193a1dcc44f07720c8a0e3c1c70199026e04d810e908b0b5c2034823825210e419647ff8872110c1c084088dff00ac3a840098dfe0cc421c87ff07621c8c265874b02ba057c3c381c90012006439585b5015621123ffc6ff06620cbc1d9872302ce1ffa1eac75d0342207c1ea81368fff0e0438d8331065e0ecc0b183450f06054c34a87fb8eba1ffc3fd84cf1025030606081b08dff06143a588230b651bf637f81670df921260e18204908f070c0aa481f86ba207a422c1990e25210e094826f01050a0621c847481e70a0417940eb81e603aa420c4e30481208e391882303921e140cd872a90470ccc198872302c21e1400c819b032a1caa0fdc331065e208c0fd483f8cae19140dc85ee8b5f060c0c285be81c7038c3f645ab87020552265c5af030606140bc85aa83f7132c0414119823207ea3ffc0370ffd20ee41e883a8b831704338c18302f21882248c6710cf20b6c2f7403386b600cc2488372907b06140c185bc8c4f0fec34841cb8206072c0b5461b8b4605dc2eb45b58b6a05dc30d46258b8e05dc31345c18cae05d431345af8c4a17040ba85ae9077171c0c0865690030cc4197880088e3081c0f443fb823e11c2042c26f02520cc419783fb0109204603b88108397073402c83ac8323112422381930322072c04b810e840f0484103481b8146128e2518322840f081c402c10700f9200640d8085810a132e03583b288e311442658218809311c402447f185c609d22e9c1271029009601a8024840f0cc419784490f1601f42e98069076500960128206899300f4417420780921044103447980d205aa1dcc4c908f20ee20eac439088610220e8c167076506a61998331065e10fc0e881a90326004c071814502ce07523c5c0f7020601f234ac03d0455085e1ad8373099e134c3fd84a91002085a127c24f0f1513be090807c83a310fc0e881d302ce01640af40d182360342064c11b01910a7e18584ee81170a7c04546898d2a1a22176c30105d908861a782208faf118c40a428987e60a2210cc45104311f4e18b87f08f7703dc08180828f4f0eb40ad436186be0d842254793805e014a3c7c443087e0f841d24101820203e40774631802602f440245f986ce08aa020c041021d178e2f1819b03321e9a2f1c78f03461f4a2ecc5d90fae068c3c945d9833606643dd45d3863601ac087450f825a083c1b784188a1b143428783428153174c05486310146178a054c0a9014a17622e9c5d30bf2029c2fe47b184f20c043d84839887210fc217483788a6101a40ec1270105080609182008cef0c5418b86750bfe0c2433b408b8116207241ac319062e0b9c33647f9800e1fe2117c319063608ba341c67d060a1a0a246c02b09190dd61ba86a885d706a40c842218056085a09dc247044100ce1ad803302750ba61c5816085170c6418b82b9051503d617582e901e9025618c8317012920c61c583a08cd30c54334408d85ce0232110c03706ba0882145c28d0516002c19987f88d27096c346468f857611aa307c315062e183c34782fd0d2520ae18b831b104f016c1c882328fef0c5418c82e481e303fc08280f08d430c6418b809e8d2b0c6418b82fb060a1a12344c319062e1a2417c8694812b0254148446b86320c5c235437586ea1ada253c485026d11ae04a828c813f084c04f437580560d1c10b84a708d60dd2117c6ab045e1a82114c03d04510dd61a3831906360dd4355822f0fee1a82304c2fb0c11208622e8474903f00dc09d4493883a094a244c3ef05c9033e1fb80ce87ab124c244408d811a0f5413f481d85ce09fa1bbc3b706ed18960bb81810c49204e1ac8372895b12b42534811804a086c20880488c33186431744ad88d60dd2002c4ad00090bbe01e822c806300c4177480d84e2020a246c137091a12a410b437586b20dd230cc61902fa18e2403c0310ff1)) (q (ReplayFast.packedGroup 6 0xb0428280d7049e067214cc1750a610a5e188830f0b1d094e0f581f1081d093e030805f0531086e1078213017202dc1d440ab85ae093c16b821b04a616443f782d7003e083400782130156086c1298521067a0ce419a833f0a1a007c106800f0426161c05680a5052e1e8414a879c84a70b5c16c82cb04a50b6616b87ef0aed0b060f581f100ea14da14cc5810c4614da129c50b05b215ba10dc57105b6142a09ac1eb03e201d429541338266007c106800f04260afc29f80b1053104ce0cc8133041a0844109879f05821eac3d787b505ce0a6c1294133842604d40998770826b08443b14133841a1d3c0998135001e007c05882930436129420a808d0ef1147e1f881ac85e301d429942538422084c2c4849305e20384129858d01ee10d4195851e8a4f12a41104025841a1d3c01284fb80ea14c42b281770fd213ea012c20f069e060437c80250eb1103e03a853083ff117c0ff436d87e2103a1aec19b06d90a8e21e8435081504f61ae813c8533083410982990fca1edc15187e68753156c067859483df07bc0f8852c85ef084410982f684cf0b8c16541f7841e08441d4826703ed01d603a87e90ac9144e10882130abe039c2ba43df841e084c05b80b90aaa033c2c8407589f61594091807486270b7c127407580ea1592165c01f041a003c10980aa80eb08341088241030a06f43118017041a003c108823d00ea0f04029884680eb0cfc00f8335067a15642c2852707420c4c0c985470596144c2b080b7014606dc03a42cb88b2076c16583de8a3f147c18583090b15147e28f83050a49093e1f7824e815702ac160462d87de0b8412744938422084c24946238762083c108807104ad17e610782110752095a070c0e105e106fe107821100be01840df457d841e084c05b80b90a9e033c2c341bf8afa200c29941af837e0fc40d780f9102d0dae3df85f902e10bbe1b583ef05dd00f61d4803c8c430ebc1a1838b02dd0e161c2838b098517b60b880b3000a09f22f4c38b0bd1085e1a382168bd30ba40ae805702e112be034817080d701ac1d4826b095d0e661ce84550725069e0c487890732069a2efc07b1011177619d828e89cb0c6427245db824220322ebc37b07020d0a047c08f021d090e11e8233048516f62de87d103321e8a0b9c12f02e5103e1c1845b0382103a2eac14d00f9174e04185c284470b2411145cd86320c6c11345bf848e0b2433043c5888e10ec1e2823b079509fe1e8827e854316fc3ca82a10f2116fe15b82a30fa9137e23183c489770b8c195446988d212ea113c363044d07f609381fc89ab04a4194441d829a102a17bc41d05ed039e07384d488ff11fc26f411f88b207fa01ac11f00690dbe1d583f6808b01141b743c9800a0f222dec1a303361e321b7c36f04550fd61fa82d28b73073c3f145af875602cc2d7816c87b7073c0f343d787b60f5c22545af80da05822d6c41f03ad16ae1f683eb06850e261f782df080d013622f85d280970fbc1694001809a00040254233871208ca2d4c4e902e20ec42684173825a05ca2d3c5a90302169a2d4c5bf030617322d3c5af0cbd12361c383a087ef0e0c1f9c45b079507461c681d085070fcc141428987e618c2060c3f7018102f605e8288822b077408a40f5861e03d201ec03d0bf10d9e32e85fd05fa196a128c36704a21a521b4c34f091907461b481d087cf0f441f345a388f20eca010c131004113b604c828c899b195432b825b0c9d0dfe0298152827b00dc09e43238616133204bc11f0645008604b802084d305ec2b2417d8a0e05f427b40e5889e09a204dc37f0bd9025e2248447012e026a071c0e501c5033622780cc89a30d9c113449f81f22012104c24f04110a1e21f8443067e0f84143802088e3112421f8447087211c2024c449088e059c0b480488933112422383d50352202a240c38d02bd11c64198144831b007c00e818d07490b4607c82d088670bf406b849e87ab0e340ae4285850a0bca1e3c1850b710dfe12d85e8836704bc096813103650df6096814e866317e416a42eb889a028c18480cc85a3041c04142cf84e20202141c28305a10b2e07b8202850304840358265010509f61c283a081d710fc21c8430819b044c15684c7098a11cc20d80eb019902fe16f80be84d302dc08d81b7103502fe14182d1059e02fc115424f8426083c1674245831e0f820dec1bd09da04fc24c418b8316074a112c12f025a11e2104c7f305a5081e1048175040d082631081770b79081e2d681810c4106a602b815e812309c4048419188661202002c00503220df40d44191832209c40024191840e064400283ab0b7a05d42d64207832200141d5818102ee18820fdc1c902b906a61cd80908247048c24e4191800a0dfc08b411981760b2a004c179030a169a002c009000a0d4408bc4390886070c20440d182f206142d4409d82f206142d64085813a179a004c085001217ba04ec1810b4500260428009000a02740c080d10502171a068c351088610e420382d7081206d40e080470cf2191422880b70231027632b808590760a040c1808510961952042c1830caa00240c18047000a0d4419784390886113c20481c1080e06d416b867107621a5404e85e0806b114413e8218801320ec002835102aa054c0048333073e11c40d482eb054e18e2004c83d000a0d440aa85c102a6) (q (ReplayFast.packedGroup 6 0x1b1c14e82b10d820a2c35f412b85521b0a078c0f106ea201c1aa86b881e304b4099816b02e603c40be83a102f60f04415812a82fb05ac0b9810d087603fc222838b072a04ac0be807d0fee10720bec315063609d2095c10d01fe020c095872082f704cc344817308d6043435883a10782176c11e812b0062173437382c90db505ce391882b100e0902078c0f103be07741ce8447021a03fc2d3807d029617a4351416b86a20d4c120882b0e4504ce09983150c760c5409980f102d619740ec864d06320c5434383170d1610ec07f8815036a069c40b864682d70c54099810d03061a440c085db0b9504ce23586b1053a1aea096c12d052a0a74099412d88d605ac09686ea82d711ac01886ef026b0ac436a413385361bcc01886d8825b0aa4377412b863604ac17c82fb0d0209742e7412b862e0c6c095825d0d0504ae2e483050ba1047e18b831b0d2619f208ec6e305ce1baa05cc0b90595046608c86c703361af208cc1a303321b4204ac2c5012a0afa021c3950736029a01ac25d04be1a4200ac35f06a6134411582830ff100360218035002a00340e1805306f9010e00a812d001a0e0c1bf404180860102073c0e701dd045602d839102bd003e00786208227003c2eb4107801e16aa010c00f0041038e00780e281b7003c06d40f5801e1e3a033c00f00cd03a600783ae81cf003c18f40e1801e0a9206cc00f0749035e007849a81a7003c40c40cf801e106205fc00f0fe502ee00787ec814f003c1a140498092029a031c3eb00c501d622e8074812f114404b40b787d620da056c341050d029e1c6849880c70cdc05f4035803a00d40bd817f0ad100d60be801d8a5e007401a8225014e018c12e80ad0a0d00d62978035025a04bc11284b102d6141c07d849d030613da01ac52f006a158c097812d02d6018607d849c806b0074297818700c602b4030811d025a04bc21b816b08860e8c21f8103020e06cc2ab80350372144201ac45103d6086401a83fb09420b5c247824d0496087c11882d305ea164c2cb83e9017603d2031c063025a04bc2588582803b007429780ad0b3604b4097822502d6140c07d8187093a159a056c12d025e12c2055c5ad03c1029e00e852f00c602ac053850281570074297806304c2097c2bf40a784b613f203ac2e3064d018e03883b102e500762978225086e007400a8439025a0034092805302a604b4202814e803b14bc21b812f025a05ac07d8439003a0cb411b8722803b14bc11284f90a5e10dc21c812f025a05ac07d843f02060cac16b82f5088606cc031813103ae007428d854b07d215cc2b6855d02320c0423483a6803b14bc21b812d0f7e04bc258816b01f6018c21f8103002a041c1a0801d05ea0a3c03a81850b2501d6221833080c710e425d405d825e1c7a026c2e30585009616f804a803f19ec30083030ce9006e2218439080d005e180830b060e1a6a007c4fb0306142c2bc80750a62003c02e80630bf215aa007c00f0aee0c3429e80ad0a9a02dc08d80170af6007c00d851c803f094c02680ab0146071c06980d705ee15d200dc53d015a1534129833f003e064c10981150fa6157c2ba80d903221e2200bc00f0aee01d429e804d01560a64175856502461472007c07500360cf40af801f001e14f4056854d0af20cfc0c980250c5a07dc17185710a1615ac058856f014e005c16c8279062215d40e28189092603840f387c2802f003c0568017067201d40a28579070609cc1bf40758af20134055807506de09641fd80ce804b02b419f801f032602ac0998025009a005c00787cf0386051c029856502ea14c423e8578815b070405683f10af211b414c40cf84da15da056c0ad070615e2056c1550aca005c00787e900a50136026850a80bf116c1c18408809b017c0da804d015a159202fc05f036a0cfc00f80cf00ea06e42a6813f01cd033e067853100be0cfc00f819501d206bc13440e980be0cfc00f819509e606bc0dd856481cf065428f40cf8402153202fc05f015b06ec29e40a587e206c202fc1b50aca117c056807500be14543f4817709e1017e109821101ce083c03a8565036a047c22f80ad014a065c0678297022604ac051804d037e035c09a821b0a7214240f8805f033a11dc07441bf8a6a05dc28041358146044c05580d706061f0423d8477083611cc2628135037e0f7c133857c837f02ac065824f008e009417182f109fe06fc0ce4135889a0ab2095c2130422039c10780cf0aca047c22f80750a92150c29585410172205409a80ab0256049c2a284f3089a017c2194197832e07bc100c1b70a7907be08981ef0ab6153c2a9853b0a5a0c0c189830f01ae15443e080b908ee1fa40ce805f09e9065e28b81b70a3102b60ec8200814b007c149800f015a06d408f82130422039c10780a5019e065c053820d0a52148c29083e304f21eca106c01f0526003c0568213053e16643d88594832f152428b85430a82044c06b82ed097e105c19140a5867e0a4c00f800f015a01d400b820d0672084c0c98145055e065c0db81a50a2e0a84052878c832f0cfc00f8193036a047c149800f015a156c28c853b07c602940cb8794823f047c2b241bf80ba06fa08fc1db023d0bc60f581f105e10c462b882790a25046613c811885b3083c10882130f521eb412387a48597046c25142c1882a136c1f3424f8a4a) (ReplayFast.packedGroup 6 0x4ac1bd81070226033c3fe83210572202402983e100721c840e4811e802700c401381b50296000c050835300260e0c13e83a1071605b42654013847217141a9802f070607cc13e848d07420cec22f849d0116102c07b805305860fbc17a8013052100c63f4823b004e052c00180a10b8a1eec1c18031072e1fd404d80aa821b03f40858082815706d41a9837b020e044c22980cf08160c8415c81e107c207d40e485a301bd026e097813101560172018c353104200c41c183a107161c82018c2d1006101d61f080e8806306d404d4027829a009c11c8738804f01d439d814b000613243978731069a009c0d18137090e119c09d87148007000c0a6803100eb1ccc11d87388063000c0a680310e7208e439840318006053439b82590006052c0a684c90b8a01d4018811705761f7408687de822f09643cd8797021b0c74123866509aa0492018c03105721e6203ac003029a01d4018870680eb000c0a684c90e5e1cd412382590259000e0018785000604742e2811705760af414984c90eba06841a6877500ea0f4441440758efe1dec3ba82e70269000e08e85c5022e0aec15e8293099208ec001876f0eaa06841a687690ece1dac16483d105ce0f9423f827a800708c4001877d0f021ddc416810d0231000e0d0829300061d5c3b88773048e0c7403a866480070d341e883e509b6138420a8485026e000c13f820b05ce0b1c3bc85bf0eb504762e2811705761324099811d0ea504ce09985c5022e0aec15e814b052604743b181a1027a04e438c413d869a0f941e887608273136c23382230ec1047611c811c826b0f44164827a823b1c8c08e84e282671e1411c8764822f045c11d8712825b16fc086c31d021a1992092c20506520c9c07d843908c205c42654117824a1c3a04dc3830fd2029441f84cd022e06ec04d41258e26052c26482390e161c0438687030e12049424a84ab027504961c5813d103e06940b181fb0e09013619580f7024a004c15182f50522001c026412b80ea0e0c2e1411f875a056c390411d85e6209a08cc7650efa16fc3af41178c7218d412d8636821f0c2417d85fe821b0ca419380f90849041622d83830725039e0e1838300be045c1f683eb00860f7206bc35101ae123200bc01701cd023e00b808e81ff005c27640f1802e0f5a076c01706c1037e00b83d881ab005c07640d3802e037a04cc0170131032600b84dc810f005c043409f802e034a04ac01709cd022e00b83cc80ff005c2254041802e043a01ac107081500ae00b80410455005e00b86b4803f194c16d85e0800f001c3dc4017802e00ac00f82b90d6200d435c801f0056005c15e869f003e08e400b82930d761ab41e8834d03460b040454035884e005c00f810500560af407f8034803f1aa400f801705260d3c20981a10d75007e00f86a48057007c21d84450815007e00f843b088a101c0a4802a803f00ac0a38017012a0af4220810d08760c5407f8105063603bc00f842f04760e7403f85c30d5d025601584050d6e04e411786a9002e0a4c1a38037895a085201ac0ef003d00ae06480350055007e18a8317003e19dc17e82fb0c0500d608680ff0ba900ae04a802b006a032400b8293062a0c6c13a85c3080a053437486d3057e0d2c3508037082502561c180c8806f0d340cd86cb0d921b3434e8037102100ae01a802b0192005c18c8317047208ec04a80d50232027c08f40d5802e1a3c15e80d50dce1b9436f82c91069035618a831901aa091c37186e1063a0b2433740d5862a0c5c18d86650cc60c7408e4095805608ec06484050d660c54357831d0c6d00d606485cd0d5500ae01580c906320c6c11386dc8057032420280f1006a005c04a83cf057e09dc14986f50dae0354015835c806b10ec220842f002e0c5418c86c50d1e0af437686f1059200d409582fb0cdd04ae18c83170cd900d618a831902561a5c01a85f482570c5433d82db0be103c6078834d0de903c637a80a10192005c0788277023f101416140f1802e068c0138293026e122c21483d301ab0c6418b86cf013e1bb2064c375078a032411d86b88193043418a80ff0636174c357403585b619ca00bc017088210ec18c8317063610bc064823304720064146803501aa1bbc14d86d881ab0a7409a40358876110400b842f019208dc1ce810d01fe0c5c01a868d030a020c2e4403581e210ec2208017085e0e74064831b046e0354086831501fe0bf433f86af006a020c2e540d5821a03fc30681850106169200bc0f1002e04b43074017862a0c5c00b80d505f20bfc30b40d5862e0c5400b8613060a1842064c0f1062a0c5c06480d5023e04ac00b8307073a1a62095c3170bfd047e17c82ff0602185c1ce861481ab032418a831701aa0c04183867481ab032406a80f1062a047c12d8600823f0c5418b831b0c0e0be430240d582660354235811f056a04aa08fc6c70dd20acc08f4133853a0a6c374811f84761b6206ac6ef0dca0ac411d86d4819303c418a80ff062e04b4307839d0d5a03243068183093a0d9a064c441087603c4096860f08620e7418a8319062e0c6c33482fd0d0a19f408f868d089e060c1b381db0c9607b406a8133049203242f94133862e111c0c2822f02f2172409c84af0c5504b60788315062e04b4304860a825b0c5418b830906061a2a078c0ff020a03c4077412b8256)))) (q (q (ReplayFast.packedGroup 6 0x841d5802902c600741cd810700bd00a6014873880bb01a401080110bb607a202bc84700420e640fc801103c6054c01083ab02aa073c022814302c600741ee845b080e0fac021404d809a01dc0db808c806700cc15982b50fb500ce3ec82b70fc100be02a809b00ba0fec32b86530bf6113c05180b8805b015c32b8367015217ac32e80cd0bf900860fc8011005a0084019808502a205541028143028201c4391884f00ea117c40480530b7200bc03f83eb05de200c1ab87bc810b070c01940778b4206142f7407584ea170c3b6407180e2059413a85c30f9500ce41d80218fd20084019406b82ae0782019c151027e00b40198738804300b40358085009e01a40b1801d03f200440a381c1039612bc221843f000a03a403b81210082008400c81570186078c0c78837059a0f82010c163003a051c257843f00d2013c02881f90176008404c807480ef051c25780770021021623c84c3028e075203ac163003a051c2578443000a01d2035c7e9005a01ac008806909de01de41c81e880d70554034802d03f2004403e84ef025207a40f08453083e011403f877b07de007a02cc3ef00fd00b6008806b005a0d5402c823b107611940438093106100de013871c805b01ac0fc801100b220ec02681c3093a117c424880902a2075407d8143028205bc029808505d216e40168345039201fc2ec85bd081a0bbc24485e3052600da02cc06b02c600740fc8011070a014402787e9015a05440ea8143027e130c01d839f00b201a40fc81e903c60484069815700ee023c08040ad8fd2013c028806902c600740fc8011028e07043df81cb095e17b423c844308720014074883708ea02ac0f0812101de03540588389011d02ae027805102c600740ab81c9017602b414482e4813719540c186788127076c40482e8811b0f1c3224087896a170c13a8720810b058c00e81f90716059c01d406b82aa01ac011407782c600740fc8161017e01da02cc1cd00b20ba203bc1cd008101ae0aa81b502a604fc0088069010211bc03e84ef04b204a40f4842d00ba01ac00d82d700ee195c32a863d0bc203942fd407783060fec33c406b88de0174008806909de07a40f0841f00fa04a40fc84c3008a01fc0e483ef003e1df40cd8728803f007c0c18490803f007c32a405d8c72060c31740578306189a026c639030a16ca022c3fd080601fa019c033030620fa019c62f0c7a06dc2f0403182f21872014c3dd004f20fc0138183030a16dc0db85b0804f009c0c18084804f167c0c285e680030314014841100010096012814b0f7d008e0e1883a80231d2c008803107561c7c1c580230b5e02cc08180270e920d240118717002200c41da8163042e1cf438b80b300de11f41da816300661e4c37b4023802200c41d5871f071607e402e804506a20efc1b280a701be0a9c1df83ab03f20d441c5805d06ca029c3a6834d01e21d1406f872707820da439e82390e8e09543a0829d0006023437b84b90046129a022c01100620eac0fc804504761cf40a183c300ba010c1b480df054d0116008803107560fca01ec66b03061942018c011006201a438f838b00ba00f41a883a1008a00d60fc816706ca00d201ec011006201a40268011006201a438f838b03f2059c09f814300ae01ac418823b007a0da439e406b80ba0e7c01a40578e9220743a18081076e051c41f872c809b17b4022c0eb02e100ee1d08035820e027a018c01100761efc01a8743006209d201dc71f071600440fc805d02ce00ec3a4835101ae0e84043808b020e1ff201dc011009a1cf411d82390e8609541db80450076199a026c3490e3e00440b38165071607e402e813f028620ec412804d0e8609d411b874704ae13a402b874d056200f420940578742143c053845909c900f6199874d007a0a9a026c3b70b8e19142f780770dee0da40a381b70e5900f60d180930e1100d62e18031904a20ea008c74b007a00c40088035024e1004101403580621c7c02685c1077612cc1c585e900b2009a018c0110d4e1c7c3a584b30716006402b805902ba00f4018812701ba125c1018041074210d419981d30356064a018c03d00621d2c11d873d0e9217041da826b00d600d40a98359008a1cfa035c74b0b820ed411d873d0022051c38b835b006b0d2401a8372807b004401cc1c3040d00d629384d2806300440e1874b0e921c7c2598057022a1d043a18011040e01cc0408083028e048438b835b0b8201ac1bb8031099e115423383cb027600f439f403186b61c7c3a5838b02ba04543a083b706ee133c26984670952120c09d873f0d2a08a4197822104c61cf410e80f30e8e043c31481750cb1004638f874b09660e2c02c815d002200d41dd802680231c7c3a5838b02ba12cc02c8011022a00e40fe8749069205442e083b500d600c4022873f1026134c254809b0476088439e409b87ee1702026c36500ba12cc1c58351002201640ae80a70fd610840e9403b8e821cfc1238742806b00d401cc1ff040d00d60fe85c08063017421f800501b2062c238402780ba0de41a883bf0192029a001c0250fd20e0c01380030062067c31740318306067c31c40258b8a009412c812a804b00bc02980130b8a132401d8025001a0e0c01381b506a61db411a82750fe2117401a833b0099004e00983970062003411d8027036a052c2e28353005e) (q (ReplayFast.packedGroup 5 0x1424f878b00a6006c015804a8003002c02f800500220dec000801502960144391801d00f601e41328695003211240f0838d00c2055c1d9401987fe0b7c1f7803102e207d408481e50f4e057416a880f0032177200ec38105be08741bd810d047e00c402d87bd04a202f405d4015800a0004202800b00be0044040805304ca00c439181d1029d00061f7800506f6002c02f80110002052c0288723002a099434a820900d6170200ac00505a2012c26487bf0b810006002838106f6002c02f80730022020424f805304ca012c41787230ef61bec00e838d0226001c00a871300021d42018c38107f20dec04f808b03ca10842118112803b0fbc04f81e880370d8c1fa400b87060016002800d007e002c0738206800b017401f801b016e0e7439183dd025e001406c401b807e017400e801b07b9007601f80110fd2002c018804f00ba07a409081e303ea0db422d801d00ae12cc00c80650106034c1de80590185017601f8091007e0e7403683fd03821fa401f845b0062013c005801103c607a4090801d012a07d4097805702be07240d4807f0032034c002805c803b1fa4033801d02ea158a033c0110fd207a409081e3007e116c018805100de0f2c1e48083031a019a037c271007d01b601f845b0062013c005806f02a100fe01f806c8087010c0db800880530224014861880bf00740bc805e80df0aac20483f1028901b6005809d00d9015e1c7805680db002c312406181c602fc020405f803a05d42b4403980221c8c39c81c9036e06bc02140318062002c01c815480bb030c16680f480af073c0ae4031859e00c2029c0fd021601f2021c0d10085011630d818502f21672004c0090b69010e2dd81770c3d00c64238030807f1fa4018c00b0b8100a641f81b7037600c2010c22d1005005e3be8711056a1de2005c0210016005c03084b680170084008800b00520e4c22a81e28053002c0108011073a078a005c021002e12c40a184b702060eac0b1801d03f2002c22a85ad0726037c070400b80160414010400b8042005c2588029096e00fc03680fb020613040b1801d03f2004400581e8805300a400b80210962050c25b81030756058c00e81f908b601140eb80df0085011621e84068053008400b84b102860eac0b1801d03f205540148045070e108405340298736008200bc021073200841d5801709ae137c02b8029071616bc17481470bbe1f5a014c021002e118c1d581f90022073c03f84df0716058c00e81070042005c1d5839b09bd005e00881e3039a055c0f4805d00ae00840b1801d03f200a405980fb00de002e029800b002d00a600881e302b2017402b813f028e) (ReplayFast.packedGroup 4 0x132c0f980050022070c02286fb0e461ce402b80c70ef6022c004803907a900063f480050022002c02f800106a2000c023814b029a0dec00a806908f21efc0e584af0bda003c00b80130746115c00380ab09c60ba40f0823d0bbe1fd412c8049014202d402a800506e2026c08d83b9019611cc26380970cad005e1c58831020e10b42054003800a00041a8800b00be0dc40088081093e1e2c0298259002a01a41c284ef00fa0e840888129085a10ac132823701da0bd4007810700760e8c0038003080a053c09f81670e3a20fc00c83b9002d00660028371107e060c1dc8643036e18ca001c007000a102c0da81490005001e0038054802f17940c185f6800f001c031801e800f026c16e803c8007000c025802e80070dac2d480070506005c01640018016017c0028011070200040a5814d0e46170403487bf095e210c0018443087203a420580ab10810006005805f000a0044029801500d213bc3918001080a00c40b3814e8003002c000808104de007c3bd401580161702000c00b00be0014008800102420a0400a80190296053406d84c90e4603041c083ef05c2006c0fc8069095e03a4020843f017a02ac1668244803700a439c40198002002c090807d00d2170200ac00b000a00540a5814d07de170425784390815005600082810242))) (q (ReplayFast.packedGroup 3 0x1c7405280428013004c41840078016000400a80071092070c00484b5037a09d42e1804d0f890026005800703860054000871d0e4a0684004401580160014001835100020034008838b1062004c01a8023029d004e26c81db0995003e11b8325097a03fa001c00b0002008c002838106f6000c0fc800b000200340088723001e0fe40038205024601d41d8808b013e0f6a007c723000a0e041bd8003001600040038205093a117c03a80fb0f7e050420583eb07de1ef401040078016000441d40038016000426588490002002c26581f30022000c24e845f101203ec391807500ae0454240825705de01fa001c0010016) (q (ReplayFast.packedGroup 2 0x13ac0438849006d000e008800903f2000400380050006002c404837b0296072c3df8025029a0d44006838b1062005c17485b9014e00ec08381db039207740b483e1035a009c0078243050a169c05780330e0d003e3f8827505c2003a004c005000e0534000800b0996004400183510012052c022849d01f2) (ReplayFast.packedGroup 0 0x280010016001c004814d0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12571 : (runProg 6 (evenMask 217) (s12571,get4 s12571 0) p12571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h22 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u21 := (R u24 (R u22 (R u18 Z1077 18) 22) 24)
  have u30 := (R u24 (R u22 (R u18 Z1087 18) 22) 24)
  have u6 := (R u24 (R u22 (R u18 Z1088 18) 22) 24)
  have u54 := (R u24 (R u22 (R u18 Z1089 18) 22) 24)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s12571 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1655,(R u124 Z3115 124),(R (R Z5153 u36 36) u100 100)⟩,⟨(R (R Z402 u70 70) u88 88),Z2110,Z3462,Z5822⟩,⟨(R u79 Z747 79),Z2355,Z4032,(R (R Z6885 u6 6) u70 70)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R u124 (R u84 Z2688 84) 124),Z4636,(R (R (R (R Z7033 u6 6) u70 70) u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z34 65),(R Z1788 u36 36),(R u127 Z3163 127),(R (R Z5454 u36 36) u100 100)⟩,⟨Z459,Z2144,Z3618,(R (R Z6040 u6 6) u70 70)⟩,⟨(R u79 Z786 79),Z2478,Z4168,(R (R (R Z6939 u6 6) u21 21) u70 70)⟩,⟨(R u18 Z1303 18),(R Z2801 u86 86),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7133 u110 110)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R u127 Z3255 127),Z5602⟩,⟨(R u79 Z557 79),(R Z2184 u110 110),Z3756,Z6148⟩,⟨(R u84 Z949 84),(R u113 Z2538 113),(R Z4400 u90 90),(R (R (R Z6984 u6 6) u30 30) u70 70)⟩,⟨(R u124 (R u84 Z1429 84) 124),Z2897,Z4856,(R Z7387 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),Z2050,(R u127 Z3298 127),(R (R Z5762 u36 36) u100 100)⟩,⟨(R u79 Z648 79),(R u124 Z2274 124),Z3849,Z6608⟩,⟨(R Z1074 u86 86),(R u113 Z2622 113),Z4504,(R (R Z7010 u6 6) u70 70)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z2961 u122 122),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R Z7684 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u49 (R u1 Z1675 1) 49),(R u124 (R Z3119 u122 122) 124),Z5173⟩,⟨(R u1 Z414 1),Z2125,Z3489,Z5842⟩,⟨(R u79 Z752 79),Z2364,Z4048,(R (R (R Z6890 u6 6) u30 30) u70 70)⟩,⟨Z1236,(R u113 Z2732 113),Z4656,Z7062⟩⟩,⟨⟨(R u1 Z44 1),(R Z1813 u100 100),(R Z3200 u30 30),(R (R Z5472 u36 36) u100 100)⟩,⟨Z478,Z2148,Z3639,(R (R Z6064 u6 6) u70 70)⟩,⟨(R u79 Z793 79),(R Z2502 u110 110),Z4188,(R (R Z6966 u6 6) u70 70)⟩,⟨Z1369,(R u127 Z2840 127),Z4800,Z7146⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1990,(R u127 Z3261 127),(R (R Z5653 u36 36) u100 100)⟩,⟨Z586,Z2191,Z3761,Z6244⟩,⟨(R u84 Z1005 84),(R u49 (R u18 Z2545 18) 49),(R Z4420 u90 90),(R (R (R Z6989 u6 6) u30 30) u70 70)⟩,⟨Z1478,(R Z2909 u88 88),Z4884,(R (R Z7459 u21 21) u54 54)⟩⟩,⟨⟨(R u79 Z334 79),Z2065,Z3319,(R (R Z5770 u36 36) u100 100)⟩,⟨(R (R Z692 u6 6) u30 30),Z2303,Z3874,(R Z6652 u122 122)⟩,⟨Z1171,(R u113 Z2633 113),Z4542,(R (R Z7017 u6 6) u70 70)⟩,⟨(R (R Z1552 u86 86) u90 90),(R u63 Z3037 63),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z1552 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u113 (R u65 Z1704 65) 113),(R u124 (R Z3123 u122 122) 124),Z5183⟩,⟨(R u65 Z437 65),Z2135,Z3498,Z5847⟩,⟨Z758,(R u63 (R u15 Z2420 15) 63),(R Z4110 u76 76),(R (R Z6896 u6 6) u70 70)⟩,⟨(R Z1283 u90 90),(R u113 Z2745 113),Z4680,Z7101⟩⟩,⟨⟨(R u65 Z70 65),Z1871,(R (R Z3226 u110 110) u122 122),(R Z5535 u90 90)⟩,⟨(R (R Z509 u76 76) u90 90),Z2153,Z3686,(R (R Z6080 u6 6) u70 70)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2526 113),(R (R Z4332 u36 36) u100 100),(R (R Z6974 u6 6) u70 70)⟩,⟨Z1392,(R u127 Z2852 127),(R Z4815 u90 90),(R Z7159 u110 110)⟩⟩,⟨⟨(R u84 Z179 84),Z2015,(R u63 Z3274 63),(R (R Z5710 u36 36) u100 100)⟩,⟨Z591,Z2238,Z3794,(R Z6448 u122 122)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R u113 Z2568 113),Z4448,(R (R (R Z6999 u6 6) u54 54) u70 70)⟩,⟨Z1495,(R u49 Z2920 49),Z4897,(R Z7596 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R u102 Z2072 102),Z3357,(R (R Z5776 u36 36) u100 100)⟩,⟨(R (R Z721 u70 70) u110 110),(R Z2343 u110 110),Z3980,(R Z6684 u54 54)⟩,⟨(R Z1180 u88 88),Z2647,(R (R Z4568 u36 36) u100 100),(R (R Z7022 u6 6) u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 (R u124 Z3051 124) 127),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u63 (R u15 Z1573 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1735 u36 36) u38 38),(R u127 Z3151 127),(R (R (R Z5421 u36 36) u90 90) u100 100)⟩,⟨(R u65 Z447 65),Z2139,Z3589,Z5863⟩,⟨(R u15 Z764 15),(R u127 (R u79 Z2446 79) 127),Z4140,(R (R Z6924 u6 6) u70 70)⟩,⟨(R u18 Z1296 18),Z2790,Z4708,Z7112⟩⟩,⟨⟨(R u65 Z115 65),(R u102 Z1956 102),(R u127 Z3250 127),(R (R (R Z5548 u36 36) u90 90) u100 100)⟩,⟨(R u15 Z519 15),Z2164,Z3706,(R (R (R Z6096 u6 6) u54 54) u70 70)⟩,⟨Z917,(R u113 Z2532 113),Z4368,(R (R (R Z6980 u6 6) u54 54) u70 70)⟩,⟨Z1400,(R Z2880 u54 54),(R (R Z4828 u36 36) u100 100),(R (R Z7169 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z237 65),Z2030,(R u127 Z3294 127),(R (R Z5716 u36 36) u100 100)⟩,⟨(R u15 Z634 15),Z2246,Z3830,(R Z6568 u122 122)⟩,⟨Z1064,(R u49 Z2597 49),Z4460,(R (R Z7004 u6 6) u70 70)⟩,⟨Z1529,(R u113 Z2953 113),(R (R Z4968 u76 76) u90 90),(R Z7648 u110 110)⟩⟩,⟨⟨Z386,Z2084,Z3452,(R (R Z5783 u36 36) u100 100)⟩,⟨(R u79 Z743 79),Z2349,(R (R Z4010 u36 36) u100 100),(R (R Z6726 u6 6) u70 70)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R u84 Z2680 84),(R (R Z4580 u36 36) u100 100),(R (R (R Z7027 u6 6) u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u124 Z3105 124),(R Z5104 u90 90),(R u127 (R u79 Z1599 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1656 u88 88),(R u124 Z3116 124),(R (R Z5156 u36 36) u100 100)⟩,⟨(R (R Z403 u70 70) u88 88),Z2112,Z3463,Z5831⟩,⟨(R u79 Z748 79),Z2358,Z4034,(R (R (R Z6886 u6 6) u21 21) u70 70)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R u124 (R u84 Z2691 84) 124),Z4638,(R (R (R Z7034 u6 6) u54 54) u70 70)⟩⟩,⟨⟨(R u18 (R u1 Z38 1) 18),(R Z1789 u36 36),(R u127 Z3165 127),Z5460⟩,⟨Z471,Z2145,Z3620,(R (R (R Z6044 u6 6) u21 21) u70 70)⟩,⟨(R u79 Z787 79),Z2479,Z4172,(R (R (R (R Z6944 u6 6) u21 21) u54 54) u70 70)⟩,⟨(R u18 Z1308 18),Z2806,(R Z4748 u76 76),(R Z7136 u122 122)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R u127 Z3257 127),Z5604⟩,⟨(R Z562 u76 76),(R (R Z2185 u110 110) u122 122),Z3758,Z6152⟩,⟨(R u84 Z950 84),(R u113 Z2540 113),(R Z4404 u90 90),(R (R (R Z6985 u6 6) u30 30) u70 70)⟩,⟨(R u124 (R u84 Z1438 84) 124),Z2899,(R (R Z4860 u36 36) u100 100),(R (R Z7412 u21 21) u30 30)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z2056 u36 36) u38 38),(R u127 Z3299 127),(R (R Z5763 u36 36) u100 100)⟩,⟨(R u79 Z656 79),(R u124 Z2280 124),Z3861,Z6612⟩,⟨Z1129,(R u113 Z2623 113),(R (R Z4514 u36 36) u100 100),(R (R Z7011 u6 6) u70 70)⟩,⟨(R (R Z1548 u86 86) u90 90),Z2984,(R Z5005 u76 76),Z7754⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u49 (R u1 Z1679 1) 49),(R u124 (R Z3120 u122 122) 124),Z5174⟩,⟨(R u1 Z415 1),Z2130,Z3493,Z5843⟩,⟨(R u79 Z754 79),Z2367,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z6892 u6 6) u70 70)⟩,⟨Z1274,(R u113 Z2733 113),Z4660,(R Z7067 u122 122)⟩⟩,⟨⟨(R u18 (R u1 Z45 1) 18),(R Z1814 u100 100),Z3212,Z5489⟩,⟨(R (R Z506 u76 76) u90 90),Z2150,Z3642,(R (R Z6068 u6 6) u70 70)⟩,⟨(R u79 Z794 79),(R Z2503 u110 110),(R Z4316 u90 90),(R (R (R Z6969 u6 6) u54 54) u70 70)⟩,⟨Z1370,(R u127 Z2841 127),Z4802,Z7147⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z2001,(R u127 Z3263 127),Z5688⟩,⟨Z587,Z2212,Z3762,Z6412⟩,⟨(R u84 Z1006 84),(R u49 Z2549 49),(R (R Z4430 u36 36) u100 100),(R (R (R (R Z6990 u6 6) u30 30) u54 54) u70 70)⟩,⟨Z1479,(R Z2910 u88 88),Z4885,(R (R Z7472 u21 21) u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z2066,Z3320,(R (R Z5771 u36 36) u100 100)⟩,⟨(R Z694 u30 30),Z2304,Z3875,Z6656⟩,⟨(R Z1176 u88 88),(R u113 Z2634 113),(R (R Z4560 u36 36) u100 100),(R (R (R Z7018 u6 6) u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 (R u124 Z3045 124) 127),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u63 (R u15 Z1563 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u113 (R u65 Z1705 65) 113),(R u63 Z3127 63),Z5186⟩,⟨(R u65 Z440 65),Z2136,Z3500,Z5849⟩,⟨(R u15 Z759 15),(R u63 (R u15 Z2421 15) 63),(R Z4112 u76 76),(R (R (R Z6899 u6 6) u54 54) u70 70)⟩,⟨(R Z1285 u90 90),Z2781,Z4682,Z7104⟩⟩,⟨⟨(R u1 Z91 1),Z1923,(R u63 Z3247 63),(R Z5538 u90 90)⟩,⟨(R (R Z511 u76 76) u90 90),Z2154,Z3694,(R (R Z6084 u6 6) u70 70)⟩,⟨(R u22 (R u18 Z881 18) 22),(R u113 Z2527 113),Z4344,(R (R Z6975 u6 6) u70 70)⟩,⟨Z1393,Z2855,(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z7162 u122 122)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z2024,(R u127 (R u124 Z3291 124) 127),(R (R Z5711 u36 36) u100 100)⟩,⟨Z618,Z2240,Z3799,Z6544⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R u113 Z2570 113),Z4452,(R (R Z7001 u6 6) u70 70)⟩,⟨Z1496,(R u49 Z2921 49),(R Z4910 u76 76),(R Z7604 u122 122)⟩⟩,⟨⟨Z353,Z2076,Z3434,(R (R Z5778 u36 36) u100 100)⟩,⟨(R u15 Z731 15),(R Z2344 u110 110),(R Z3996 u90 90),(R Z6688 u122 122)⟩,⟨Z1181,(R (R Z2670 u20 20) u36 36),(R (R Z4570 u36 36) u100 100),(R (R (R Z7023 u6 6) u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R u127 Z3056 127),(R Z5037 u76 76),(R u127 (R u79 Z1589 79) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1736 u36 36),(R u127 Z3152 127),(R Z5428 u90 90)⟩,⟨(R u65 Z449 65),Z2141,Z3591,Z5865⟩,⟨(R u15 Z765 15),(R u127 (R u79 Z2447 79) 127),(R (R Z4150 u36 36) u100 100),(R (R (R Z6930 u6 6) u54 54) u70 70)⟩,⟨(R u18 Z1297 18),(R u102 Z2791 102),Z4710,Z7113⟩⟩,⟨⟨(R u65 Z116 65),(R u102 Z1962 102),(R u127 Z3251 127),(R Z5568 u90 90)⟩,⟨(R u15 Z531 15),Z2171,Z3718,(R (R (R Z6100 u6 6) u70 70) u122 122)⟩,⟨(R (R Z940 u17 17) u20 20),(R u113 Z2534 113),(R Z4372 u90 90),(R (R (R Z6981 u6 6) u70 70) u122 122)⟩,⟨Z1406,Z2886,Z4835,(R Z7171 u122 122)⟩⟩,⟨⟨(R u65 Z239 65),Z2038,(R u127 (R u124 Z3295 124) 127),Z5733⟩,⟨(R u79 Z645 79),Z2249,Z3842,Z6576⟩,⟨(R Z1070 u86 86),(R u49 Z2598 49),Z4468,(R (R (R Z7005 u6 6) u70 70) u110 110)⟩,⟨Z1530,(R u113 Z2955 113),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z7651 u122 122)⟩⟩,⟨⟨Z397,Z2104,Z3454,(R (R Z5785 u36 36) u100 100)⟩,⟨(R u79 Z744 79),Z2351,(R (R Z4012 u36 36) u100 100),(R (R (R Z6729 u6 6) u54 54) u70 70)⟩,⟨(R u24 Z1190 24),(R u124 (R u84 Z2682 84) 124),(R (R Z4588 u36 36) u100 100),(R (R (R Z7029 u6 6) u54 54) u70 70)⟩,⟨(R Z1629 u30 30),(R u124 Z3106 124),(R (R Z5138 u36 36) u100 100),(R Z1629 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z1657 u88 88),(R u124 Z3117 124),Z5167⟩,⟨(R Z404 u88 88),Z2115,Z3465,Z5838⟩,⟨(R u79 Z750 79),Z2360,Z4036,(R (R Z6888 u6 6) u70 70)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R u113 Z2727 113),Z4640,(R (R (R (R Z7036 u6 6) u54 54) u70 70) u122 122)⟩⟩,⟨⟨(R u1 Z39 1),Z1791,(R u127 Z3166 127),Z5461⟩,⟨Z472,Z2146,Z3632,(R (R Z6056 u6 6) u70 70)⟩,⟨(R u79 Z788 79),Z2498,Z4176,(R (R (R (R Z6945 u6 6) u21 21) u70 70) u122 122)⟩,⟨Z1343,(R u127 Z2834 127),Z4761,Z7139⟩⟩,⟨⟨(R u65 Z130 65),Z1977,(R u127 Z3258 127),(R (R Z5614 u36 36) u100 100)⟩,⟨Z580,(R (R Z2188 u110 110) u122 122),Z3759,(R Z6164 u54 54)⟩,⟨Z969,Z2541,(R Z4408 u90 90),(R (R (R Z6986 u6 6) u30 30) u70 70)⟩,⟨Z1447,(R Z2907 u88 88),(R (R Z4864 u36 36) u100 100),(R Z7427 u21 21)⟩⟩,⟨⟨(R u79 Z328 79),(R u102 Z2060 102),(R u127 Z3300 127),(R (R Z5764 u36 36) u100 100)⟩,⟨(R u79 Z658 79),(R (R Z2290 u76 76) u100 100),Z3866,Z6632⟩,⟨Z1167,(R u113 Z2624 113),(R (R Z4516 u36 36) u100 100),(R (R (R Z7015 u6 6) u70 70) u122 122)⟩,⟨(R Z1550 u86 86),(R Z2989 u60 60),(R Z5008 u76 76),(R Z7762 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u113 (R u65 Z1695 65) 113),(R u124 (R Z3121 u122 122) 124),Z5175⟩,⟨(R u1 Z426 1),Z2131,Z3495,Z5844⟩,⟨(R u79 Z755 79),(R u63 (R u15 Z2411 15) 63),(R Z4098 u76 76),(R (R Z6893 u6 6) u70 70)⟩,⟨Z1280,(R u113 Z2739 113),Z4672,Z7097⟩⟩,⟨⟨(R u65 Z63 65),(R Z1815 u100 100),Z3218,(R Z5510 u90 90)⟩,⟨(R Z507 u76 76),Z2151,Z3644,(R (R Z6072 u6 6) u70 70)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2504 u110 110),Z4320,(R (R (R Z6971 u6 6) u30 30) u70 70)⟩,⟨Z1389,(R u127 Z2847 127),(R (R Z4803 u36 36) u100 100),Z7152⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z2002,(R u63 Z3267 63),Z5689⟩,⟨Z588,Z2219,Z3763,Z6424⟩,⟨(R u84 Z1016 84),(R u49 (R u18 Z2550 18) 49),(R (R Z4432 u36 36) u100 100),(R (R (R (R Z6991 u6 6) u30 30) u70 70) u122 122)⟩,⟨Z1481,(R Z2911 u88 88),Z4886,(R (R Z7486 u21 21) u54 54)⟩⟩,⟨⟨(R u79 Z340 79),(R u102 Z2070 102),Z3326,(R (R Z5774 u36 36) u100 100)⟩,⟨Z709,Z2318,Z3881,(R Z6668 u54 54)⟩,⟨(R Z1177 u88 88),(R u113 Z2635 113),(R (R Z4562 u36 36) u100 100),(R (R (R Z7020 u6 6) u54 54) u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 (R u124 Z3049 124) 127),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u63 (R u15 Z1569 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1733 u36 36) u38 38),(R u63 Z3128 63),Z5187⟩,⟨(R u65 Z441 65),Z2137,Z3505,Z5856⟩,⟨(R u15 Z760 15),(R u127 (R u79 Z2437 79) 127),Z4132,(R (R Z6920 u6 6) u70 70)⟩,⟨(R Z1286 u90 90),(R u102 Z2782 102),Z4692,(R Z7106 u122 122)⟩⟩,⟨⟨(R u1 Z92 1),(R u102 Z1951 102),(R u127 Z3248 127),(R (R (R Z5543 u36 36) u90 90) u100 100)⟩,⟨Z512,Z2155,Z3697,(R (R (R Z6088 u6 6) u70 70) u110 110)⟩,⟨(R u22 (R u18 Z882 18) 22),(R u113 Z2528 113),Z4352,(R (R Z6977 u6 6) u70 70)⟩,⟨Z1394,Z2859,(R Z4823 u90 90),(R Z7163 u110 110)⟩⟩,⟨⟨Z194,Z2027,(R u127 Z3292 127),(R (R Z5713 u36 36) u100 100)⟩,⟨(R u15 Z621 15),Z2241,Z3823,Z6548⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R u113 Z2573 113),Z4456,(R (R Z7002 u6 6) u70 70)⟩,⟨Z1497,(R u49 Z2932 49),(R Z4955 u76 76),(R Z7622 u122 122)⟩⟩,⟨⟨(R u24 Z359 24),(R Z2081 u100 100),Z3437,(R (R Z5779 u36 36) u100 100)⟩,⟨(R u15 Z741 15),(R Z2345 u110 110),Z4000,(R (R Z6712 u54 54) u122 122)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R Z4572 u36 36) u100 100),(R (R (R Z7025 u6 6) u54 54) u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u127 Z3061 127),(R Z5046 u76 76),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1762 u100 100),(R u127 Z3153 127),Z5432⟩,⟨(R u65 Z450 65),Z2142,Z3593,Z5980⟩,⟨(R u15 Z767 15),Z2465,(R (R Z4152 u36 36) u100 100),(R (R (R Z6934 u6 6) u21 21) u70 70)⟩,⟨Z1298,(R u102 Z2793 102),(R Z4736 u76 76),Z7131⟩⟩,⟨⟨(R u65 Z118 65),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R u127 Z3253 127),(R (R Z5598 u36 36) u100 100)⟩,⟨(R u79 Z551 79),Z2177,Z3735,Z6120⟩,⟨(R (R Z941 u17 17) u20 20),(R u113 Z2535 113),(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R (R Z6982 u6 6) u30 30) u70 70)⟩,⟨(R u84 Z1425 84),Z2888,(R (R Z4849 u36 36) u100 100),Z7356⟩⟩,⟨⟨Z300,Z2039,(R u127 (R u124 Z3296 124) 127),Z5734⟩,⟨(R u79 Z646 79),Z2255,Z3847,(R Z6596 u54 54)⟩,⟨(R Z1071 u86 86),(R u49 Z2610 49),(R (R Z4474 u36 36) u100 100),(R (R (R Z7007 u6 6) u54 54) u70 70)⟩,⟨Z1536,(R u113 Z2956 113),(R (R (R Z4981 u36 36) u76 76) u100 100),Z7654⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z2107,Z3458,Z5818⟩,⟨(R u79 Z745 79),Z2352,Z4018,(R Z6777 u54 54)⟩,⟨(R u24 Z1191 24),(R u124 Z2684 124),Z4624,(R (R (R Z7030 u6 6) u70 70) u122 122)⟩,⟨(R Z1653 u88 88),(R u124 Z3107 124),Z5141,(R Z1653 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 (R u1 Z1669 1) 49),(R u124 (R Z3118 u122 122) 124),Z5168⟩,⟨(R (R Z405 u70 70) u88 88),Z2119,Z3488,Z5839⟩,⟨(R u79 Z751 79),Z2361,Z4038,(R (R Z6889 u6 6) u70 70)⟩,⟨(R u24 Z1202 24),(R u113 Z2731 113),Z4652,Z7058⟩⟩,⟨⟨(R u18 (R u1 Z43 1) 18),(R Z1812 u100 100),Z3177,(R (R Z5470 u36 36) u100 100)⟩,⟨Z475,Z2147,Z3633,(R (R (R Z6058 u6 6) u30 30) u70 70)⟩,⟨(R u79 Z792 79),(R Z2501 u110 110),Z4180,(R (R (R Z6960 u6 6) u30 30) u70 70)⟩,⟨Z1364,(R u127 Z2837 127),(R Z4799 u90 90),(R Z7144 u122 122)⟩⟩,⟨⟨Z141,Z1978,(R u127 Z3260 127),Z5634⟩,⟨Z585,Z2189,Z3760,(R Z6168 u122 122)⟩,⟨(R u84 Z1004 84),(R u49 Z2544 49),(R Z4412 u90 90),(R (R (R (R Z6988 u6 6) u30 30) u70 70) u110 110)⟩,⟨(R Z1470 u30 30),(R Z2908 u88 88),(R (R Z4865 u36 36) u100 100),(R (R Z7432 u21 21) u54 54)⟩⟩,⟨⟨(R u79 Z331 79),Z2064,Z3318,(R (R Z5765 u36 36) u100 100)⟩,⟨(R u79 Z660 79),Z2300,Z3868,Z6636⟩,⟨Z1168,(R u113 Z2632 113),Z4538,(R (R Z7016 u6 6) u70 70)⟩,⟨(R (R Z1551 u86 86) u90 90),Z2990,(R Z5009 u76 76),(R Z7836 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u113 (R u65 Z1701 65) 113),(R u124 Z3122 124),Z5177⟩,⟨(R u65 Z434 65),Z2134,Z3496,Z5846⟩,⟨(R u79 Z757 79),(R u63 (R u15 Z2417 15) 63),(R Z4100 u76 76),(R (R Z6894 u6 6) u70 70)⟩,⟨(R Z1282 u90 90),(R u113 Z2744 113),Z4676,Z7098⟩⟩,⟨⟨(R u65 Z65 65),Z1817,(R (R Z3224 u110 110) u122 122),(R (R (R Z5532 u36 36) u90 90) u100 100)⟩,⟨(R (R Z508 u76 76) u90 90),Z2152,Z3649,(R (R Z6076 u6 6) u70 70)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2525 113),(R (R Z4330 u36 36) u100 100),(R (R Z6973 u6 6) u70 70)⟩,⟨Z1390,(R u127 Z2850 127),Z4810,Z7158⟩⟩,⟨⟨(R u84 Z173 84),Z2009,(R u63 Z3272 63),(R (R Z5709 u36 36) u100 100)⟩,⟨Z590,Z2236,Z3793,(R Z6444 u54 54)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R u49 (R u18 Z2551 18) 49),Z4444,(R (R Z6996 u6 6) u70 70)⟩,⟨Z1482,Z2912,Z4888,Z7573⟩⟩,⟨⟨(R u79 Z343 79),(R u102 Z2071 102),Z3352,(R (R Z5775 u36 36) u100 100)⟩,⟨(R (R Z719 u70 70) u110 110),(R Z2342 u110 110),Z3885,(R Z6672 u122 122)⟩,⟨(R Z1179 u88 88),(R u113 Z2636 113),(R (R Z4564 u36 36) u100 100),(R (R (R Z7021 u6 6) u70 70) u122 122)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 (R u124 Z3050 124) 127),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u63 (R u15 Z1572 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1734 u36 36) u38 38),(R u63 Z3140 63),Z5189⟩,⟨(R u65 Z446 65),Z2138,Z3575,Z5859⟩,⟨(R u15 Z762 15),(R u127 (R u79 Z2443 79) 127),(R Z4136 u90 90),(R (R (R Z6921 u6 6) u30 30) u70 70)⟩,⟨(R u18 Z1290 18),(R u102 Z2787 102),Z4698,Z7109⟩⟩,⟨⟨(R u1 Z104 1),(R u102 Z1953 102),(R u127 Z3249 127),(R (R (R Z5547 u36 36) u90 90) u100 100)⟩,⟨(R u15 Z518 15),Z2156,Z3704,(R (R Z6092 u6 6) u70 70)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R u113 Z2531 113),Z4356,(R (R (R Z6978 u6 6) u70 70) u110 110)⟩,⟨Z1397,(R u24 Z2878 24),Z4827,(R Z7166 u122 122)⟩⟩,⟨⟨(R u65 Z232 65),Z2029,(R u127 Z3293 127),(R (R Z5714 u36 36) u100 100)⟩,⟨(R u15 Z622 15),Z2242,Z3829,(R Z6564 u54 54)⟩,⟨Z1063,(R (R Z2593 u82 82) u122 122),Z4458,(R (R Z7003 u6 6) u70 70)⟩,⟨Z1499,(R u113 Z2952 113),(R Z4963 u76 76),(R Z7631 u122 122)⟩⟩,⟨⟨(R u24 Z372 24),Z2083,Z3451,(R (R Z5782 u36 36) u100 100)⟩,⟨(R u79 Z742 79),Z2347,Z4006,(R (R (R Z6720 u6 6) u30 30) u70 70)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R Z4576 u36 36) u100 100),(R (R (R Z7026 u6 6) u70 70) u122 122)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u127 Z3063 127),(R Z5051 u76 76),(R u127 (R u79 Z1598 79) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1765,(R u127 Z3154 127),Z5440⟩,⟨(R u65 Z452 65),Z2143,Z3613,(R (R Z6032 u6 6) u70 70)⟩,⟨(R u15 Z768 15),Z2477,Z4164,(R (R (R (R Z6935 u6 6) u21 21) u30 30) u70 70)⟩,⟨(R u18 Z1302 18),(R u102 Z2796 102),(R Z4740 u76 76),Z7132⟩⟩,⟨⟨(R u65 Z126 65),(R u102 (R Z1973 u70 70) 102),(R u127 Z3254 127),Z5601⟩,⟨(R u79 Z556 79),(R (R Z2183 u110 110) u122 122),Z3741,Z6132⟩,⟨(R u84 Z948 84),(R u113 Z2537 113),(R Z4396 u90 90),(R (R (R Z6983 u6 6) u30 30) u70 70)⟩,⟨(R u124 Z1427 124),Z2896,Z4852,(R Z7361 u122 122)⟩⟩,⟨⟨(R u15 Z308 15),Z2040,(R u127 (R u124 Z3297 124) 127),Z5735⟩,⟨(R u79 Z647 79),(R u124 Z2271 124),Z3848,Z6604⟩,⟨(R Z1072 u86 86),(R u113 Z2621 113),(R (R Z4476 u36 36) u100 100),(R (R (R Z7008 u6 6) u70 70) u122 122)⟩,⟨Z1542,(R u113 Z2958 113),(R (R (R Z4992 u36 36) u76 76) u100 100),Z7673⟩⟩,⟨⟨(R Z401 u70 70),Z2108,Z3460,Z5819⟩,⟨(R u79 Z746 79),Z2354,Z4024,(R (R Z6791 u21 21) u54 54)⟩,⟨(R u24 Z1192 24),(R u84 Z2686 84),Z4634,(R (R (R (R Z7032 u6 6) u54 54) u70 70) u110 110)⟩,⟨(R Z1654 u88 88),(R u124 Z3114 124),(R (R Z5152 u36 36) u100 100),(R Z1654 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12571 ok12571)
