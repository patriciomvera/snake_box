import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s33150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996725959720976) (lf 1062957271447273508) (lf 57349)) (node (lf 88859811084653856798556166) (lf 113254932529176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 860280996443275272) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250566708) (lf 990902975072010314) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11342520455) (lf 927836092177694764) (lf 9003001997752602951730) (lf 11342520455)) (node (lf 15839109260) (lf 927827293198991388) (lf 15839109260) (lf 15839109260)) (node (lf 12618104422856248672278) (lf 76972794044428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105591) (lf 7231790284410349322248) (lf 2105591) (lf 2105591))) (node (node (lf 936836693155233932) (lf 119859854639194) (lf 945866979402203210) (lf 936836693155233932)) (node (lf 1396180759362191382) (lf 6862999537914772619308) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1892547) (lf 122609640030244) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 1062926485121433612) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 6862999522521609830416) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 138546787581998) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1062972119552196658) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195235) (lf 101165002719252) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1597575) (lf 138549404860440) (lf 990907372917112868) (lf 1597575)) (node (lf 7046766631) (lf 138546787385368) (lf 7046766631) (lf 7046766631)) (node (lf 7583965263) (lf 945860934235734024) (lf 7583965263) (lf 7583965263)) (node (lf 135805928259766) (lf 1004423677142073424) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13624270987) (lf 102265520603182) (lf 111063023288394) (lf 13624270987)) (node (lf 335889) (lf 7600833269868454576168) (lf 335889) (lf 335889)) (node (lf 9224371956933029675210) (lf 1004400583371014164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 747672311913824264) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 79170608758800) (lf 12013756563) (lf 12013756563)) (node (lf 101717040857256) (lf 8043618180232095678508) (lf 101717040857256) (lf 101717040857256)) (node (lf 7852564549) (lf 1004400584578973734) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 990893082487259148) (lf 3195205) (lf 3195205))) (node (node (lf 121506840682645) (lf 7600896307069098344464) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630345) (lf 837769592691966006) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 134153237889140) (lf 7449731119) (lf 7449731119)) (node (lf 3342709) (lf 8707773011286746021908) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4630814725) (lf 927831143905607708) (lf 7674737338654227218470) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 7600833263271384809500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 1004384090159480844) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 702640716170477700) (lf 981891933230809140) (lf 8707755023276515573828) (lf 702640716170477700)) (node (lf 133603213631667) (lf 810740297675210792) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441861148) (lf 1004423673115541524) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626117) (lf 9297861653864642740240) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227823600260169882) (lf 94566053838892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 1062954526560845862) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 909804097522712588) (lf 3178833) (lf 3178833))) (node (node (lf 1319055) (lf 9298140877041540218896) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 1135009369001230394) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011731837136) (lf 107764958167108) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3506559) (lf 1098969576328445988) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10134560903) (lf 878304193193394216) (lf 1062942977796407338) (lf 10134560903)) (node (lf 59926403964965) (lf 810733700605444124) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832787605) (lf 1004410478438940684) (lf 14832787605) (lf 14832787605)) (node (lf 141304224719085) (lf 134148204068959) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 927820697673220230) (lf 107214866939962) (lf 9003002007648207601732) (lf 927820697673220230)) (node (lf 7852171301) (lf 9298140890235679752232) (lf 7852171301) (lf 7852171301)) (node (lf 193520556818512) (lf 12819300388) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178789) (lf 666609713080860684) (lf 3178789) (lf 3178789))) (node (node (lf 153933305790484) (lf 7600833256674315042832) (lf 153933305790484) (lf 153933305790484)) (node (lf 11658900732827557789724) (lf 1135007169977434158) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 15906726059) (lf 105014769811498) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 990873288056274964) (lf 3359067) (lf 3359067))) (node (node (lf 352291) (lf 774711497837576216) (lf 352291) (lf 352291)) (node (lf 6241787973) (lf 138546787582048) (lf 6241787973) (lf 6241787973)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147)) (node (lf 107212047761424) (lf 97863514603556) (lf 107212047761424) (lf 107212047761424))))) (node (node (node (node (lf 155655) (lf 94568939094040) (lf 1062958370958917668) (lf 155655)) (node (lf 127004935774343) (lf 8053440536) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858300615) (lf 105015709597704) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549861) (lf 122609103339594) (lf 16980549861) (lf 16980549861))) (node (node (lf 11342585993) (lf 981891932693938220) (lf 909834889216999492) (lf 11342585993)) (node (lf 61026049777679) (lf 8855419025868775440412) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278171) (lf 1062972117002059788) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056439) (lf 747672307484622856) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 13087211616) (lf 1098989367538286666) (lf 1812111379)) (node (lf 101717107859607) (lf 810742497369554988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925283) (lf 12818645028) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 7453232280287582666764) (lf 3195187) (lf 3195187))) (node (node (lf 8043618171440365453450) (lf 810727104206766096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 9297996781644673400884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399416036) (lf 107764488331332) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178857) (lf 7453367392674450538516) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597587) (lf 756690503801831452) (lf 129749620686884) (lf 1597587)) (node (lf 57727112224777) (lf 6641584557038233780252) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 990866691188293640) (lf 62127843434513) (lf 62127843434513)) (node (lf 206716307161192) (lf 1062963868517261392) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7453250302387237781643) (lf 119859854393390) (lf 114361558171728) (lf 7453250302387237781643)) (node (lf 1466419) (lf 774711502937882664) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 891794096455729172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 8117333079141820743688) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 79172890460176) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9297996777246626889772) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 1004410480183771174) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 7305793435686459179020) (lf 3342661) (lf 3342661))) (node (node (lf 8117288054694580748428) (lf 837748703581650960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1712265) (lf 1080963973643943990) (lf 1712265) (lf 1712265)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 8707800032884510294036) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 981891931620196380) (lf 8707800042780114944038) (lf 10000375941)) (node (lf 837764100167843978) (lf 8855211860285916020764) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12470512451469747699730) (lf 860278797688422412) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846119099) (lf 120953259155548) (lf 16846119099) (lf 16846119099))) (node (node (lf 774704907479523460) (lf 107214598225974) (lf 8117477227315245695044) (lf 774704907479523460)) (node (lf 8929061901273753084066) (lf 810740299956912168) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980353181) (lf 1062954525352886292) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 8707745983091911983112) (lf 3277077) (lf 3277077))) (node (node (lf 810733704834072708) (lf 6715371526736136437776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1024059) (lf 1135001672419835948) (lf 1024059) (lf 1024059)) (node (lf 66527500754985) (lf 1099000915765919782) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342673) (lf 936825695286984716) (lf 3342673) (lf 3342673))) (node (node (lf 1269903) (lf 1080943083460100112) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 113257751511118) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663525072) (lf 1062957271447494724) (lf 140753663525072) (lf 140753663525072)) (node (lf 107214463729699) (lf 909820588183601188) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 11208417415) (lf 1134999476013858856) (lf 7453367409167124955186) (lf 11208417415)) (node (lf 3020201997) (lf 810733702887145500) (lf 3020201997) (lf 3020201997)) (node (lf 1810629) (lf 909804096918732812) (lf 1810629) (lf 1810629)) (node (lf 9445872513900345131228) (lf 1099008066416705644) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5435957261) (lf 981897981551394894) (lf 7674755370644922777670) (lf 5435957261)) (node (lf 134702591025331) (lf 9298239969427482083368) (lf 134702591025331) (lf 134702591025331)) (node (lf 876647) (lf 122608700391460) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 7674512144379207122956) (lf 3309861) (lf 3309861))) (node (node (lf 1946378251) (lf 8855211853688846254096) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 1135009369000722478) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 105015709941810) (lf 16846250155) (lf 16846250155)) (node (lf 3244381) (lf 828753600833699860) (lf 3244381) (lf 3244381))) (node (node (lf 1466531) (lf 92365419511832) (lf 1466531) (lf 1466531)) (node (lf 6241787917) (lf 107764958093380) (lf 6241787917) (lf 6241787917)) (node (lf 16577880243) (lf 108858631249990) (lf 16577880243) (lf 16577880243)) (node (lf 878301992559493136) (lf 111063023042596) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1106053) (lf 107214463729688) (lf 111057654333476) (lf 1106053)) (node (lf 1035920284480454790) (lf 113256140750872) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405532717199) (lf 891817738707189768) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513980596) (lf 1098989372571549770) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5033271307) (lf 1080958476085649452) (lf 1062957276547874884) (lf 5033271307)) (node (lf 385065) (lf 1134992876326617116) (lf 385065) (lf 385065)) (node (lf 104576584825608357357961242) (lf 105013292859412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 882780298319003656) (lf 2023663) (lf 2023663))) (node (node (lf 5570256915) (lf 138551552344184) (lf 8707854109065387671632) (lf 5570256915)) (node (lf 135801968320663) (lf 6863008545114027376684) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 129749620613156) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7674611223571009454092) (lf 3424567) (lf 3424567))) (node (node (lf 51129237020685) (lf 6863008529720864587792) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893165191) (lf 981883681256456244) (lf 13893165191) (lf 13893165191)) (node (lf 1135039063399366828) (lf 114362028589136) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3342697) (lf 8707745989688981749780) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 89620667023388) (lf 882806693175001126) (lf 1409359877)) (node (lf 12349415590) (lf 8043537106642709839900) (lf 12349415590) (lf 12349415590)) (node (lf 62128917192721) (lf 122604674154504) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615675) (lf 1099000918584492112) (lf 8389615675) (lf 8389615675))) (node (node (lf 80999653353768227677749252) (lf 131954482479150) (lf 1062970470687408220) (lf 80999653353768227677749252)) (node (lf 92487031319405306755432466) (lf 837761893560336424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935))) (node (node (lf 10182728842672787832836) (lf 702640709794234384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 9298086849239174463532) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 1004413778718703654) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 8117450174931155845132) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489035404) (lf 927820696129224720) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7181295691) (lf 9298086856935755857978) (lf 7181295691) (lf 7181295691)) (node (lf 7584211053) (lf 936856481008582724) (lf 7584211053) (lf 7584211053)) (node (lf 3187075) (lf 1098959680724336660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 89620667629596) (lf 936849888971980842) (lf 1105927)) (node (lf 1053944578863022218) (lf 819740897712652316) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309182611) (lf 860285394758287372) (lf 16309182611) (lf 16309182611)) (node (lf 68727329366109) (lf 1062972122370768988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301723147) (lf 1135007172595253302) (lf 7748569367438147846212) (lf 5301723147)) (node (lf 1482805) (lf 837761896110571560) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 1098959680724262932) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 8117504215927661133832) (lf 3424537) (lf 3424537))) (node (node (lf 3691192343) (lf 756683908678221840) (lf 3691192343) (lf 3691192343)) (node (lf 434221) (lf 98964099989550) (lf 434221) (lf 434221)) (node (lf 13282196222757368004648) (lf 882798991828877354) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277139) (lf 9003074034455920082956) (lf 3277139) (lf 3277139))) (node (node (lf 1564823) (lf 774704900767711256) (lf 1564823) (lf 1564823)) (node (lf 7315529803) (lf 8053850198) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 1099000917779185732) (lf 7852679251) (lf 7852679251)) (node (lf 13087014947) (lf 93465468026916) (lf 13087014947) (lf 13087014947)))) (node (node (node (lf 1122313) (lf 810742494416699427) (lf 8707746006181656166450) (lf 1122313)) (node (lf 3020201997) (lf 819740900531290140) (lf 3020201997) (lf 3020201997)) (node (lf 1613973) (lf 1004417075508805644) (lf 1613973) (lf 1613973)) (node (lf 1139548161054703836) (lf 7231754255613330292744) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 114908697059469) (lf 1135020368882270286) (lf 936857581124190278) (lf 114908697059469)) (node (lf 134152768102578) (lf 927836086473179180) (lf 134152768102578) (lf 134152768102578)) (node (lf 106994141370981130044981282) (lf 111063492804644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 101164465291276) (lf 3227943) (lf 3227943))) (node (node (lf 3959644171) (lf 819734300642885648) (lf 3959644171) (lf 3959644171)) (node (lf 1614019) (lf 131948912230446) (lf 1614019) (lf 1614019)) (node (lf 8389533805) (lf 1004411580500721714) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 801722104512135188) (lf 3375457) (lf 3375457))) (node (node (lf 88255274414891845003001860) (lf 810742494416699416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315431437) (lf 1004379691844468744) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 1098987173548294214) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107212048089104) (lf 129754720993316) (lf 107212048089104) (lf 107212048089104))))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 990906273405468708) (lf 1597573)) (node (lf 2751782949) (lf 119853210615832) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125265038) (lf 1004413776705437704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 945870277333106768) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 1135001675037114412) (lf 108864000032838) (lf 10403029131)) (node (lf 368681) (lf 774711497971826728) (lf 368681) (lf 368681)) (node (lf 121510733373595) (lf 1004393986301149204) (lf 121510733373595) (lf 121510733373595)) (node (lf 1827007) (lf 74773770305544) (lf 1827007) (lf 1827007))) (node (node (lf 12013707411) (lf 79167924404240) (lf 9003074071839315427408) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 819749696624312364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 134155384815652) (lf 7047258149) (lf 7047258149)) (node (lf 3277117) (lf 9002812825677532119052) (lf 3277117) (lf 3277117))) (node (node (lf 86322065875085) (lf 819734303461523472) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630405) (lf 1135006070466150452) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 12819300456) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 9002902902068126203924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 819744752848519196) (lf 101166210678822) (lf 2483134469)) (node (lf 1400875) (lf 774704900902060060) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 1098983321566609416) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980599027) (lf 115455701016658) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321394720901) (lf 138551552344110) (lf 7453376426261984362564) (lf 86321394720901)) (node (lf 102816485367955) (lf 92367030173736) (lf 102816485367955) (lf 102816485367955)) (node (lf 8389402717) (lf 945837291984273428) (lf 8389402717) (lf 8389402717)) (node (lf 3260681) (lf 101164197412872) (lf 3260681) (lf 3260681))) (node (node (lf 10182836931263069331460) (lf 7600761199080276983824) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 855786745484361882) (lf 8855419034664868462636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449927751) (lf 1004418176765280294) (lf 7449927751) (lf 7449927751)) (node (lf 3391821) (lf 7453376395475658784780) (lf 3391821) (lf 3391821))) (node (node (lf 778263) (lf 1134986279256768528) (lf 778263) (lf 778263)) (node (lf 50033081278475) (lf 1080966172667281466) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194641) (lf 1004418178778546244) (lf 7584194641) (lf 7584194641)) (node (lf 3359103) (lf 909818389160312868) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764803079) (lf 774711505823563816) (lf 8117450191423830261802) (lf 4764803079)) (node (lf 3020251149) (lf 1080949679992455196) (lf 3020251149) (lf 3020251149)) (node (lf 2007251) (lf 101164465774604) (lf 2007251) (lf 2007251)) (node (lf 14020088513050675347548) (lf 129755190755432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9731956871) (lf 981886984287633466) (lf 8117513256112264724548) (lf 9731956871)) (node (lf 29140480991253) (lf 8855364989270316662824) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 105014769303588) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 990866691792273416) (lf 3408159) (lf 3408159))) (node (node (lf 12282159239) (lf 774698303832293392) (lf 12282159239) (lf 12282159239)) (node (lf 1024045) (lf 981884780365135918) (lf 1024045) (lf 1024045)) (node (lf 7181262891) (lf 1004413778987139114) (lf 7181262891) (lf 7181262891)) (node (lf 3408215) (lf 882786895388770324) (lf 3408215) (lf 3408215))) (node (node (lf 10805813393) (lf 981870486713761816) (lf 10805813393) (lf 10805813393)) (node (lf 5033730061) (lf 1135026961187078234) (lf 5033730061) (lf 5033730061)) (node (lf 8255332435) (lf 936857580520210502) (lf 8255332435) (lf 8255332435)) (node (lf 756694357259911184) (lf 882803388063301668) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 9740061023700435124228) (lf 819749701120606252) (lf 9002920932959310135346) (lf 9740061023700435124228)) (node (lf 11611226252) (lf 837755300651417628) (lf 11611226252) (lf 11611226252)) (node (lf 16443285653) (lf 990896930777956364) (lf 16443285653) (lf 16443285653)) (node (lf 974959) (lf 8707493781512778776584) (lf 974959) (lf 974959))) (node (node (lf 114909770817673) (lf 131954482479190) (lf 1062958370959196230) (lf 114909770817673)) (node (lf 1499191) (lf 1080958476085477420) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 114355585286180) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 936825693676011532) (lf 3195179) (lf 3195179))) (node (node (lf 10537361547) (lf 79171280027664) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 8053850158) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 990896933328093234) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490145) (lf 891813891221798932) (lf 3490145) (lf 3490145))) (node (node (lf 30239724199943) (lf 94564442800152) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 74773166325768) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 936859779543466058) (lf 68727597867061) (lf 68727597867061)) (node (lf 1080953530431176720) (lf 936856480001851428) (lf 1080953530431176720) (lf 1080953530431176720)))))) (node (node (node (node (node (lf 155653) (lf 1135014318145765392) (lf 1098986069003108388) (lf 155653)) (node (lf 88859811120682653817520134) (lf 119852807602200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197523471) (lf 1004396184519131144) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549875) (lf 1004423676739420234) (lf 16980549875) (lf 16980549875))) (node (node (lf 92918464454789) (lf 927848737165393964) (lf 1098976173398753330) (lf 92918464454789)) (node (lf 3154468903) (lf 85768350122012) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248573974) (lf 122604942589964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105583) (lf 7674512142180183867400) (lf 2105583) (lf 2105583))) (node (node (lf 936836693155233928) (lf 1135026963804553306) (lf 990902975675990090) (lf 936836693155233928)) (node (lf 101717107957927) (lf 7600869300864496861228) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 120959097602084) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 1098955282677268492) (lf 3211569) (lf 3211569))) (node (node (lf 12550627467) (lf 7600869285471334072336) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 837768492509249588) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057823917) (lf 1098983324385181746) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260771) (lf 1062950677062189076) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1204363) (lf 138551552344088) (lf 120953259130916) (lf 1204363)) (node (lf 57727112241161) (lf 131949449314328) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 945830694914506760) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393833) (lf 114362027933776) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476885643) (lf 107214866432046) (lf 1062960575082758218) (lf 11476885643)) (node (lf 925737) (lf 8043555127638289121320) (lf 925737) (lf 925737)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 828755799051681800) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 981863889643962384) (lf 14161240211) (lf 14161240211)) (node (lf 12416630964) (lf 837764095133827116) (lf 12416630964) (lf 12416630964)) (node (lf 7852564517) (lf 105015709843494) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 101164465848332) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682637) (lf 837748701299949584) (lf 121506840682637) (lf 121506840682637)) (node (lf 1712325) (lf 9297996782744185028662) (lf 1712325) (lf 1712325)) (node (lf 16175194347) (lf 891820491177246788) (lf 16175194347) (lf 16175194347)) (node (lf 3252619) (lf 7748569341049868779540) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 927848736091652124) (lf 7674755353052736733222) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 774704903586414620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 105012755988492) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315707) (lf 1098993765584724050) (lf 16846315707) (lf 16846315707))) (node (node (lf 774698310208405636) (lf 107214464090164) (lf 9002902928456405270596) (lf 774698310208405636)) (node (lf 133602945163411) (lf 8043591156435308150824) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353243) (lf 105013293416468) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 7748515291257270468616) (lf 3457297) (lf 3457297))) (node (node (lf 10537312389) (lf 6346436645261274316816) (lf 10537312389) (lf 10537312389)) (node (lf 483381) (lf 1135001672419639340) (lf 483381) (lf 483381)) (node (lf 16577781927) (lf 1062972118746890278) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 8707773006888699510796) (lf 3211601) (lf 3211601))) (node (node (lf 1564833) (lf 1080943082923098128) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 113256140816462) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663541484) (lf 107759119622212) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539327) (lf 101166478606372) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208302727) (lf 107213658783784) (lf 936849889508851762) (lf 11208302727)) (node (lf 3020251149) (lf 8043591149838238384156) (lf 3020251149) (lf 3020251149)) (node (lf 16443400389) (lf 891789698409218060) (lf 16443400389) (lf 16443400389)) (node (lf 141304224719069) (lf 134155384815720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 1135009371618508858) (lf 1062957271447568452) (lf 1187857)) (node (lf 7852171285) (lf 1080956277062631464) (lf 7852171285) (lf 7852171285)) (node (lf 843877) (lf 14966784036) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 828743704692031500) (lf 3195173) (lf 3195173))) (node (node (lf 153933305790472) (lf 774698306516647952) (lf 153933305790472) (lf 153933305790472)) (node (lf 1564859) (lf 102261024309294) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 1098983323848310826) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 81370840072212) (lf 3391835) (lf 3391835))) (node (node (lf 417827) (lf 92362064068632) (lf 417827) (lf 417827)) (node (lf 7315529797) (lf 1135039055815180400) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 990900776048754758) (lf 16443662547) (lf 16443662547)) (node (lf 810737552788455440) (lf 1062947375842476068) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 155659) (lf 107213926793240) (lf 1098987168514752548) (lf 155659)) (node (lf 127005875298439) (lf 138546786975768) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967755) (lf 882810539452432392) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664461493) (lf 1062960575552520266) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 756683911430455428) (lf 94568939520044) (lf 936856486981271620) (lf 756683911430455428)) (node (lf 11142328842320922066958) (lf 9298140883638609985564) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 67626072694811) (lf 1098983321835044876) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056431) (lf 765686706262540296) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 138551552344160) (lf 9003074068540780544074) (lf 3422724115)) (node (lf 135802102669479) (lf 8855247897879028072492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990851) (lf 6980100132) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 7674593209172499939340) (lf 3227955) (lf 3227955))) (node (node (lf 1286173) (lf 8855247882485865283600) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 927840485727911988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080994218402152620) (lf 108864470450246) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211625) (lf 7674728321559367811092) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7158066364012550996100) (lf 878294296783290396) (lf 134148204068900) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 6862945485923151052828) (lf 7046766601) (lf 7046766601)) (node (lf 7584096337) (lf 1004423672310235144) (lf 7584096337) (lf 7584096337)) (node (lf 206716307144808) (lf 1062972121565462608) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1155085) (lf 10939531310) (lf 1062963873617641552) (lf 1155085)) (node (lf 63225878454323) (lf 9297933724652820332584) (lf 63225878454323) (lf 63225878454323)) (node (lf 1810525) (lf 1004411578487455764) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 7231925392399170682888) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496403) (lf 1134986279256260624) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959840811) (lf 927836087681400876) (lf 3959840811) (lf 3959840811)) (node (lf 16443547845) (lf 891817740720455718) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 7453367388276404027404) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489084564) (lf 9297996761853464100880) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 114362498449544) (lf 1135007169977778230) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040911055) (lf 909834883244310596) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 9002947938064399990804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 107212853477404) (lf 9003074048749571244070) (lf 13221601413)) (node (lf 1053944578930204834) (lf 774704905868115996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12470512453668770955282) (lf 1004393985764278284) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298289549712696230074) (lf 122610311299164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 981891933365026870) (lf 909834883848290372) (lf 1171471)) (node (lf 8929043885775664726162) (lf 9297969753449839362088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138553297944732) (lf 1062930883168428052) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293461) (lf 9002893888271801679880) (lf 3293461) (lf 3293461))) (node (node (lf 1237015) (lf 6862945479326081286160) (lf 1237015) (lf 1237015)) (node (lf 8389091381) (lf 837768490630152238) (lf 8389091381) (lf 8389091381)) (node (lf 66528037642341) (lf 860285396771553322) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162451) (lf 990868890815528972) (lf 3162451) (lf 3162451))) (node (node (lf 1564827) (lf 9298239956233342550032) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1135020364117508174) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 1062972120760156228) (lf 1990771) (lf 1990771)) (node (lf 107214597963811) (lf 936842186350477348) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 13355901063) (lf 1135014319756378152) (lf 7674728338052042227762) (lf 13355901063)) (node (lf 7315234853) (lf 9297969746852769595420) (lf 7315234853) (lf 7315234853)) (node (lf 2007261) (lf 1004413776973873164) (lf 2007261) (lf 2007261)) (node (lf 1153060609606975724) (lf 5460866824533992112136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5435957257) (lf 113262784675918) (lf 8117477228414757322822) (lf 5435957257)) (node (lf 134702322573461) (lf 810742494416715820) (lf 134702322573461) (lf 134702322573461)) (node (lf 942183) (lf 108864469516324) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 8707529812508821061644) (lf 3326245) (lf 3326245))) (node (node (lf 3959660571) (lf 774698308798349328) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 113256140750894) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187)) (node (lf 3293533) (lf 7231889370199221420052) (lf 3293533) (lf 3293533))) (node (node (lf 88253503491431971867082756) (lf 1080956277062172696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315529741) (lf 129755190755423) (lf 7315529741) (lf 7315529741)) (node (lf 16846315731) (lf 1062958376529264710) (lf 16846315731) (lf 16846315731)) (node (lf 837759150552727568) (lf 114361557975076) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1138821) (lf 113262784528408) (lf 1062960569982205988) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1080977167783411736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 891787499385962504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147507) (lf 1098989367538212938) (lf 8121147507) (lf 8121147507))) (node (node (lf 2885804043) (lf 1080971124496269356) (lf 1098986073566904388) (lf 2885804043)) (node (lf 385041) (lf 1080949680529866780) (lf 385041) (lf 385041)) (node (lf 104576584825608357357895706) (lf 81370236092436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 909801896485879816) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 702640708586242064) (lf 9003002014245277368400) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 7600878308063751618604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 129757338239012) (lf 7315726437) (lf 7315726437)) (node (lf 3506487) (lf 8117333081340843999244) (lf 3506487) (lf 3506487))) (node (node (lf 6241361941) (lf 7600878292670588829712) (lf 6241361941) (lf 6241361941)) (node (lf 15503777927) (lf 8855419039062914973748) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 114361558098000) (lf 1957999) (lf 1957999)) (node (lf 3195245) (lf 9002893894868871446548) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483101701) (lf 107212853067804) (lf 891813892429758502) (lf 2483101701)) (node (lf 11342758024) (lf 756690505747988508) (lf 11342758024) (lf 11342758024)) (node (lf 12396716473473078771728) (lf 1062954524547579912) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8255332443) (lf 990907379560972370) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321394720907) (lf 10939727918) (lf 1098999267706437724) (lf 86321394720907)) (node (lf 102816619602099) (lf 927833887449923624) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389369947) (lf 936853735786283028) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 909828288926007304) (lf 3178761) (lf 3178761))) (node (node (lf 10182836931263069331474) (lf 6641530507245635469328) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138001260109995) (lf 94564443144236) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 936853736994242598) (lf 7986815079) (lf 7986815079)) (node (lf 3342663) (lf 882782499758440460) (lf 3342663) (lf 3342663))) (node (node (lf 221207) (lf 9298086833846011674640) (lf 221207) (lf 221207)) (node (lf 5302214667) (lf 102261024538682) (lf 5302214667) (lf 5302214667)) (node (lf 7584211049) (lf 1004417079266902084) (lf 7584211049) (lf 7584211049)) (node (lf 3219847) (lf 765703198936973348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 107212853674012) (lf 990893084500525098) (lf 1006706695)) (node (lf 1417261) (lf 837755296490569756) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 801717705861644300) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389566573) (lf 1098999268176199772) (lf 8389566573) (lf 8389566573))) (node (node (lf 5301723143) (lf 1135014320695902262) (lf 8117504248913009967172) (lf 5301723143)) (node (lf 3557187621) (lf 8855274917277769089064) (lf 3557187621) (lf 3557187621)) (node (lf 778327) (lf 1099000914557960212) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 936823496263729160) (lf 3490073) (lf 3490073))) (node (node (lf 5838675991) (lf 8855193839290336739344) (lf 5838675991) (lf 5838675991)) (node (lf 434205) (lf 1135006070465789998) (lf 434205) (lf 434205)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 765693303332306964) (lf 3293523) (lf 3293523))) (node (node (lf 1826967) (lf 85764994203672) (lf 1826967) (lf 1826967)) (node (lf 5436432397) (lf 138546787385430) (lf 5436432397) (lf 5436432397)) (node (lf 7852679219) (lf 909835989198389318) (lf 7852679219) (lf 7852679219)) (node (lf 89619861536784) (lf 1062942977795899428) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 13745036271623) (lf 810742501865848876) (lf 9002893911361545863218) (lf 13745036271623)) (node (lf 7315234853) (lf 9297978754052024352796) (lf 7315234853) (lf 7315234853)) (node (lf 2007189) (lf 945860934504169484) (lf 2007189) (lf 2007189)) (node (lf 1153060609204256988) (lf 7453115184498247565320) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88520417976457) (lf 119859854393430) (lf 8707800060372300988486) (lf 88520417976457)) (node (lf 1098979476296319124) (lf 94563771727916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1892581) (lf 111057050353700) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 882782497342259212) (lf 3309863) (lf 3309863))) (node (node (lf 6107127819) (lf 837748699420803088) (lf 6107127819) (lf 6107127819)) (node (lf 1630403) (lf 119853210615854) (lf 1630403) (lf 1630403)) (node (lf 7584194605) (lf 936846585403932722) (lf 7584194605) (lf 7584194605)) (node (lf 3408225) (lf 8707664924895688933396) (lf 3408225) (lf 3408225))) (node (node (lf 88255274414894044026257412) (lf 837764092583575576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315628045) (lf 666607518017028104) (lf 7315628045) (lf 7315628045)) (node (lf 2007157) (lf 1098987168514957382) (lf 2007157) (lf 2007157)) (node (lf 981891930814890000) (lf 134152767569956) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 1138823) (lf 13087014936) (lf 114356189265956) (lf 1138823)) (node (lf 22542605918217) (lf 1135026961187029016) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 936853734980976648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 1004418179583852624) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 1135014320024813612) (lf 1062958376059502662) (lf 11476770955)) (node (lf 368657) (lf 6641602578033813061672) (lf 368657) (lf 368657)) (node (lf 138003542139035) (lf 860280997248581652) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445859000902036996286) (lf 1062924286098178056) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 810727101253746704) (lf 1062970465587101788) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8855256905078282829868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 860280998456541222) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 882806691430170636) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 8855256889685120040976) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277897) (lf 1080962874669400116) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 12348883039) (lf 7584210991) (lf 7584210991)) (node (lf 3178869) (lf 7674755343157132083220) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630618117) (lf 878301993364799516) (lf 7453367402570055188518) (lf 4630618117)) (node (lf 32438747504683) (lf 6641602571436743295004) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948497) (lf 1098953083654496264) (lf 16174948497) (lf 16174948497)) (node (lf 16980599019) (lf 122609640210514) (lf 16980599019) (lf 16980599019))) (node (node (lf 95117487743109) (lf 837768497676632116) (lf 7674737355146901635140) (lf 95117487743109)) (node (lf 133603213615283) (lf 1134999473395974184) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510321693) (lf 1004418175557320724) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 1062950676256882696) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626131) (lf 702640713149677584) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 981879284820557868) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 990896932522786854) (lf 6912794663) (lf 6912794663)) (node (lf 3359055) (lf 7674737324360576057356) (lf 3359055) (lf 3359055))) (node (node (lf 1288081172219478030) (lf 981863890047156240) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 58829979607051) (lf 102262635233338) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584161873) (lf 990899682979577924) (lf 7584161873) (lf 7584161873)) (node (lf 3383707) (lf 936839987327189028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 92369915854888) (lf 882798992432857130) (lf 4764852231)) (node (lf 7315234859) (lf 85769960407068) (lf 7315234859) (lf 7315234859)) (node (lf 1728661) (lf 122607895674892) (lf 1728661) (lf 1728661)) (node (lf 139105067245805) (lf 129749620686943) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892722831) (lf 981891933633462330) (lf 9002956971651933814852) (lf 13892722831)) (node (lf 64324987412517) (lf 1080956277062549544) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585320401457348688) (lf 122606955348004) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 8707854069482969071624) (lf 3440927) (lf 3440927))) (node (node (lf 100065692762246) (lf 6641602564839673528336) (lf 100065692762246) (lf 100065692762246)) (node (lf 1024029) (lf 100062001020974) (lf 1024029) (lf 1024029)) (node (lf 16040960235) (lf 936842187357421610) (lf 16040960235) (lf 16040960235)) (node (lf 3424599) (lf 891794094777729044) (lf 3424599) (lf 3424599))) (node (node (lf 10805805200) (lf 85768349646872) (lf 10805805200) (lf 10805805200)) (node (lf 7315628107) (lf 1135026961187274842) (lf 7315628107) (lf 7315628107)) (node (lf 8255332403) (lf 1004417079401119814) (lf 8255332403) (lf 8255332403)) (node (lf 774708755769425936) (lf 891810587452260388) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 9740061028098481635332) (lf 878301994438541356) (lf 936846586007912498) (lf 9740061028098481635332)) (node (lf 15839109290) (lf 9297996768450533867548) (lf 15839109290) (lf 15839109290)) (node (lf 1098999269451923604) (lf 990868890211549196) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974943) (lf 666607514057605128) (lf 974943) (lf 974943))) (node (node (lf 720655664502898824) (lf 13087211606) (lf 8117504252211544850506) (lf 720655664502898824)) (node (lf 1396146124410372118) (lf 94566053429292) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1876131) (lf 122609505796132) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 945832893064970252) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 1080943082922688528) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 138546787385390) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 1004423675128807474) (lf 139104396091627) (lf 139104396091627)) (node (lf 3514795) (lf 909828289731313684) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 1080958476085461016) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 122604673597448) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681396) (lf 1004417079669555274) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 1080971122617221136) (lf 945863679390810148) (lf 1080971122617221136) (lf 1080971122617221136)))))) (node (node (node (node (node (lf 286725) (lf 89620666875928) (lf 909835981346619428) (lf 286725)) (node (lf 100616656707719) (lf 6442827800) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 860285394489851912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 111063493050442) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731907717) (lf 107213927137324) (lf 9003074055346641010738) (lf 9731907717)) (node (lf 3154436111) (lf 1080949679992782876) (lf 3154436111) (lf 3154436111)) (node (lf 1794139) (lf 1062954524816015372) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 666607518621007880) (lf 2105567) (lf 2105567))) (node (node (lf 936836693155217544) (lf 1135026965952036954) (lf 8707854105766852788298) (lf 936836693155217544)) (node (lf 101717107957911) (lf 810742496698466348) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 120952655151140) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337))) (node (node (lf 14698111115) (lf 810727103535677456) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 837768493180338228) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091565) (lf 1098976173398679602) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309923) (lf 1098979474081218580) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335435) (lf 756690501989851164) (lf 1062970465587003428) (lf 1335435)) (node (lf 2751766537) (lf 6346436651858344083484) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192783) (lf 1004418174752014344) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693419988264583272) (lf 114356189388880) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13624369291) (lf 13086933038) (lf 1098989372101787722) (lf 13624369291)) (node (lf 925713) (lf 774711501327269928) (lf 925713) (lf 925713)) (node (lf 9224371956933029675162) (lf 882786897200971796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 7231889363602151653384) (lf 3219847) (lf 3219847))) (node (node (lf 14161436819) (lf 79171279847440) (lf 14161436819) (lf 14161436819)) (node (lf 12416630952) (lf 8855274919476792344620) (lf 12416630952) (lf 12416630952)) (node (lf 6778560549) (lf 122607895887910) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 1062950676525318156) (lf 3260741) (lf 3260741))) (node (node (lf 121506572181645) (lf 837748701971038224) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027366537) (lf 9298086854736732602422) (lf 14027366537) (lf 14027366537)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343)) (node (lf 3375481) (lf 8117504222524730900500) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 107212853395484) (lf 909818391173873702) (lf 10000343173)) (node (lf 102815948431499) (lf 8043555121041219354652) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470512453668972421186) (lf 76972189581324) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 774704907479523466) (lf 1135006073083625524) (lf 7674755369545411149892) (lf 774704907479523466)) (node (lf 133603213598867) (lf 810740298346299432) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832853149) (lf 81370840555540) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 8117450172732132589576) (lf 3178773) (lf 3178773))) (node (node (lf 12147990677) (lf 756683905322778640) (lf 12147990677) (lf 12147990677)) (node (lf 483373) (lf 1080958476622889004) (lf 483373) (lf 483373)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 9002920912068589207564) (lf 3244369) (lf 3244369))) (node (node (lf 1826977) (lf 79172891050000) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 981897974907617358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507124990160) (lf 122608700686404) (lf 132507124990160) (lf 132507124990160)) (node (lf 107212047671312) (lf 882798990016725028) (lf 107212047671312) (lf 107212047671312)))) (node (node (node (lf 13355786375) (lf 1080971124227833896) (lf 1098979476094484530) (lf 13355786375)) (node (lf 7315234859) (lf 810733701276532764) (lf 7315234859) (lf 7315234859)) (node (lf 14161584277) (lf 1004411577950584844) (lf 14161584277) (lf 14161584277)) (node (lf 141304224653533) (lf 1099008064269221996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973577) (lf 1135014320964337722) (lf 1098986069003403332) (lf 1140973577)) (node (lf 64324987297813) (lf 1134999473396383784) (lf 64324987297813) (lf 64324987297813)) (node (lf 876645) (lf 107764957872164) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 7231790286609372577804) (lf 3227941) (lf 3227941))) (node (node (lf 153933305774088) (lf 8043555114444149587984) (lf 153933305774088) (lf 153933305774088)) (node (lf 1564855) (lf 1080966172666970158) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 1098971775352168490) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 1062930883167944724) (lf 3490139) (lf 3490139))) (node (node (lf 1368227) (lf 810740295393411096) (lf 1368227) (lf 1368227)) (node (lf 5436383245) (lf 105012756471820) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 1004423676470984774) (lf 16443662515) (lf 16443662515)) (node (lf 878300893047848976) (lf 1098976173398310948) (lf 878300893047848976) (lf 878300893047848976))))) (node (node (node (node (lf 286739) (lf 10939121688) (lf 936859778536783908) (lf 286739)) (node (lf 819747502366670982) (lf 1080962874132037656) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405532717255) (lf 882780300131205128) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 1062960569982378058) (lf 16980549813) (lf 16980549813))) (node (node (lf 1138699) (lf 107213927219244) (lf 990899682509815876) (lf 1138699)) (node (lf 385069) (lf 1080949679992864796) (lf 385069) (lf 385069)) (node (lf 104576584825608357357961290) (lf 1098955282677751820) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056415) (lf 801715503818375176) (lf 2056415) (lf 2056415))) (node (node (lf 5570207763) (lf 131954482544752) (lf 8117513262709334491216) (lf 5570207763)) (node (lf 100617327796375) (lf 810742498980167724) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 14966128676) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 747674510937079820) (lf 3309875) (lf 3309875))) (node (node (lf 1946378261) (lf 810727105817378832) (lf 1946378261) (lf 1946378261)) (node (lf 12027736550504384708614) (lf 8855364995867386429492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399415980) (lf 108863999959110) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3228009) (lf 8117450179329202356244) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1089541) (lf 774708756574732316) (lf 1099008059235991588) (lf 1089541)) (node (lf 101716168335497) (lf 7600815248872875294748) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510223377) (lf 105012488110088) (lf 6510223377) (lf 6510223377)) (node (lf 2056315) (lf 1098992671106433104) (lf 2056315) (lf 2056315))) (node (node (lf 1946296333) (lf 13087014958) (lf 1098992670636671056) (lf 1946296333)) (node (lf 32439284424723) (lf 810740295393460264) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510321755) (lf 909832138022010900) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 9002812823478508863496) (lf 3293443) (lf 3293443))) (node (node (lf 15944596496389) (lf 6198808649475800924176) (lf 15944596496389) (lf 15944596496389)) (node (lf 8254873643) (lf 8855364991469339918380) (lf 8254873643) (lf 8254873643)) (node (lf 134156258156740) (lf 1004411579695415334) (lf 134156258156740) (lf 134156258156740)) (node (lf 3211591) (lf 7674728317161321299980) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489084556) (lf 927820694518611984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 1080963974181027894) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 1004413780731969604) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3506553) (lf 8707854076080038838292) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 1080953531236483100) (lf 9002812842170206535722) (lf 13221666949)) (node (lf 1053936882281627786) (lf 9297933718055750565916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16309248211) (lf 860280996711710732) (lf 16309248211) (lf 16309248211)) (node (lf 2072701) (lf 1062970471157170268) (lf 2072701) (lf 2072701))) (node (node (lf 3154255887) (lf 107214598307894) (lf 8707773037675025088580) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 819747496929968168) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1826911) (lf 1062972117538930708) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 8117477194329896861704) (lf 3326229) (lf 3326229))) (node (node (lf 1677910035) (lf 7600815242275805528080) (lf 1677910035) (lf 1677910035)) (node (lf 8389091373) (lf 98962489376814) (lf 8389091373) (lf 8389091373)) (node (lf 66528037642281) (lf 105015709876266) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195219) (lf 8707854071681992327180) (lf 3195219) (lf 3195219))) (node (node (lf 1826971) (lf 1134986279257047056) (lf 1826971) (lf 1826971)) (node (lf 5436432453) (lf 119853210615894) (lf 5436432453) (lf 5436432453)) (node (lf 7986913395) (lf 1098986074036666436) (lf 7986913395) (lf 7986913395)) (node (lf 13086933027) (lf 945849385739436068) (lf 13086933027) (lf 13086933027)))) (node (node (node (lf 13356032135) (lf 94568939110444) (lf 7748515314347014651954) (lf 13356032135)) (node (lf 368653) (lf 6863008536317934354460) (lf 368653) (lf 368653)) (node (lf 1810581) (lf 936853735249412108) (lf 1810581) (lf 1810581)) (node (lf 1153060609606975708) (lf 630578717038575624) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389073414974177288) (lf 113262784872526) (lf 8707773038774536716358) (lf 10035389073414974177288)) (node (lf 134702591025301) (lf 819749693805674540) (lf 134702591025301) (lf 134702591025301)) (node (lf 843843) (lf 108858027065380) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 747674506507878412) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 9297933711458680799248) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 1080977167783411758) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1004410480989077554) (lf 1941613) (lf 1941613)) (node (lf 3342685) (lf 7231925398996240449556) (lf 3342685) (lf 3342685))) (node (node (lf 88255274414894044227608610) (lf 1134999473395925016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7315628101) (lf 134153237332063) (lf 7315628101) (lf 7315628101)) (node (lf 16846315699) (lf 1062958370959122502) (lf 16846315699) (lf 16846315699)) (node (lf 878304191582781456) (lf 120958627840036) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1204357) (lf 10939449368) (lf 1098989367538040868) (lf 1204357)) (node (lf 1035927981061849222) (lf 6443155480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8191291231262545068174) (lf 1004411577682149384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147495) (lf 1099000918181838922) (lf 8121147495) (lf 8121147495))) (node (node (lf 5033517067) (lf 94568939716652) (lf 909835988728627270) (lf 5033517067)) (node (lf 925743) (lf 9298239962830412316700) (lf 925743) (lf 925743)) (node (lf 121510733439179) (lf 122605478903828) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 936823494652755976) (lf 1958111) (lf 1958111))) (node (node (lf 10134659219) (lf 756683904919994384) (lf 1062963868517335120) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 819749695953223724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 134153237332004) (lf 7852597349) (lf 7852597349)) (node (lf 3522871) (lf 765688909446594572) (lf 3522871) (lf 3522871))) (node (node (lf 6241361933) (lf 819734302790434832) (lf 6241361933) (lf 6241361933)) (node (lf 1035941177349128326) (lf 9298140896832749518900) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 120959098355804) (lf 7584211051) (lf 7584211051)) (node (lf 3244397) (lf 7674737328758622568468) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 810737553593761820) (lf 936849888703545382) (lf 4630585349)) (node (lf 101166412513416) (lf 8855193845887406506012) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174948559) (lf 1062924286098661384) (lf 16174948559) (lf 16174948559)) (node (lf 8255266907) (lf 990907373118521426) (lf 8255266907) (lf 8255266907))) (node (node (lf 95117487743115) (lf 13087211566) (lf 129754720993384) (lf 95117487743115)) (node (lf 100617462112403) (lf 92365419561000) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241869853) (lf 936830092729516052) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 936849886690279432) (lf 3211529) (lf 3211529))) (node (node (lf 10182836929063844724740) (lf 6715317483540607893520) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109979) (lf 1080958476085805100) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274567) (lf 1004417077253636134) (lf 7047274567) (lf 7047274567)) (node (lf 3162443) (lf 8707745985290935238668) (lf 3162443) (lf 3162443))) (node (node (lf 221199) (lf 79171280355344) (lf 221199) (lf 221199)) (node (lf 7181393995) (lf 981886979791339578) (lf 7181393995) (lf 7181393995)) (node (lf 62129722695761) (lf 945863686705791044) (lf 62129722695761) (lf 62129722695761)) (node (lf 3391869) (lf 101166210138148) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1543577607) (lf 1134996726765027356) (lf 101166479114282) (lf 1543577607)) (node (lf 3020251173) (lf 981870486713909276) (lf 3020251173) (lf 3020251173)) (node (lf 1810643) (lf 1004400582834143244) (lf 1810643) (lf 1810643)) (node (lf 8389566557) (lf 1098999263142862940) (lf 8389566557) (lf 8389566557))) (node (node (lf 5301985295) (lf 927843788759089210) (lf 936856481612562500) (lf 5301985295)) (node (lf 3557187605) (lf 9297996775047603634216) (lf 3557187605) (lf 3557187605)) (node (lf 778319) (lf 105014500835364) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 8707800026287440527368) (lf 3391773) (lf 3391773))) (node (node (lf 5838921751) (lf 756683910288834576) (lf 5838921751) (lf 5838921751)) (node (lf 1024053) (lf 837769590141796398) (lf 1024053) (lf 1024053)) (node (lf 7315742795) (lf 891817740988891178) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 801722100888141844) (lf 3342675) (lf 3342675))) (node (node (lf 1564815) (lf 837755296490422296) (lf 1564815) (lf 1564815)) (node (lf 6241738821) (lf 131949449314390) (lf 6241738821) (lf 6241738821)) (node (lf 7986896979) (lf 1004413780866187334) (lf 7986896979) (lf 7986896979)) (node (lf 107212047581200) (lf 1098971775351734308) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 13745036271621) (lf 810742495423397932) (lf 9002902918560800620594) (lf 13745036271621)) (node (lf 59926403915789) (lf 837755299040804892) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482309) (lf 945832893937762316) (lf 16443482309) (lf 16443482309)) (node (lf 1007735) (lf 8117197971152999383048) (lf 1007735) (lf 1007735))) (node (node (lf 114908697043081) (lf 10939531350) (lf 9002947965552190685254) (lf 114908697043081)) (node (lf 134152566751380) (lf 981879282806931500) (lf 134152566751380) (lf 134152566751380)) (node (lf 1925349) (lf 122609103093796) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 891789696731217932) (lf 3326247) (lf 3326247))) (node (node (lf 6107389979) (lf 927820693310390288) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 1135026961187029038) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 1004417078058942514) (lf 8389501029) (lf 8389501029)) (node (lf 3440993) (lf 9002812830075578630164) (lf 3440993) (lf 3440993))) (node (node (lf 1368103) (lf 927836086473162776) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479684) (lf 1004384089891045384) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 68727597867123) (lf 1099000917913403462) (lf 68727597867123) (lf 68727597867123)) (node (lf 89619862126608) (lf 891820483057057828) (lf 89619862126608) (lf 89619862126608))))) (node (node (node (node (lf 1204359) (lf 131954482479128) (lf 1062963868517138468) (lf 1204359)) (node (lf 57727112241189) (lf 131948912312344) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 936823495659749384) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 990906280049344592) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 107214463729710) (lf 936859785516154954) (lf 13624254603)) (node (lf 925741) (lf 6715389554328785485864) (lf 925741) (lf 925741)) (node (lf 138003407855819) (lf 1004396185324437524) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050865) (lf 1098953083654012936) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013723795) (lf 819734300642705424) (lf 1099008059235991656) (lf 12013723795)) (node (lf 101717107974313) (lf 9297978762848117375020) (lf 101717107974313) (lf 101717107974313)) (node (lf 7315693637) (lf 1004396186532397094) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 819734305072136208) (lf 121506572230797) (lf 121506572230797)) (node (lf 1712327) (lf 1135006070466347060) (lf 1712327) (lf 1712327)) (node (lf 7449960527) (lf 129755191378028) (lf 7449960527) (lf 7449960527)) (node (lf 3277173) (lf 8117477200926966628372) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2483200005) (lf 837759151358033948) (lf 7674728331454972461094) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 6715389547731715719196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131955422773392) (lf 1099000913752653832) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980599003) (lf 1062964968028889170) (lf 16980599003) (lf 16980599003))) (node (node (lf 95118293082253) (lf 927848737702264884) (lf 8117459212916736180292) (lf 95118293082253)) (node (lf 133602810945683) (lf 6862999535715749363752) (lf 133602810945683) (lf 133602810945683)) (node (lf 68725987057693) (lf 990896931314827284) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326217) (lf 1098979473275912200) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 8855139796094808195088) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998078618) (lf 9298140892434703007788) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911047) (lf 1004423674323501094) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 7674755338759085572108) (lf 3408207) (lf 3408207))) (node (node (lf 1319067) (lf 8855419019271705673744) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 1135009369001033786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107217) (lf 990899676537126980) (lf 132507192107217) (lf 132507192107217)) (node (lf 3408255) (lf 91266444738596) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4765048839) (lf 107213658374184) (lf 9002893906963499352106) (lf 4765048839)) (node (lf 3020251173) (lf 1134992876326207516) (lf 3020251173) (lf 3020251173)) (node (lf 14832787653) (lf 882810539720867852) (lf 14832787653) (lf 14832787653)) (node (lf 139105067245789) (lf 129757338239080) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892706443) (lf 102265520914490) (lf 990899677141106756) (lf 13892706443)) (node (lf 64324987412501) (lf 981877084186689576) (lf 64324987412501) (lf 64324987412501)) (node (lf 193520556818524) (lf 105015306240036) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490079) (lf 1062924286098735112) (lf 3490079) (lf 3490079))) (node (node (lf 13745439023113) (lf 6715389541134645952528) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389042205) (lf 1080963973643681838) (lf 8389042205) (lf 8389042205)) (node (lf 16846266603) (lf 990896932791222314) (lf 16846266603) (lf 16846266603)) (node (lf 3490135) (lf 909808493555646484) (lf 3490135) (lf 3490135))) (node (node (lf 303139) (lf 1080949679992307736) (lf 303139) (lf 303139)) (node (lf 6241738765) (lf 131949449314400) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 945864786217418822) (lf 7718199347) (lf 7718199347)) (node (lf 878296495001272336) (lf 936846584397053988) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 92918464454791) (lf 837764099630121004) (lf 9002947954557074407474) (lf 92918464454791)) (node (lf 129753983303820) (lf 8043708243428550230044) (lf 129753983303820) (lf 129753983303820)) (node (lf 65426781003847) (lf 1004423672578670604) (lf 65426781003847) (lf 65426781003847)) (node (lf 1720442135784570974) (lf 6567707497755597504520) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 7674566190327676371080) (lf 138551552344150) (lf 936859780147445834) (lf 7674566190327676371080)) (node (lf 1396180759362289702) (lf 1135001672419229740) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1925351) (lf 115461539381284) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 990868890009763852) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 79172890640400) (lf 14698127515) (lf 14698127515)) (node (lf 1876165) (lf 131949449314350) (lf 1876165) (lf 1876165)) (node (lf 132507057873069) (lf 105015306682418) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539297) (lf 936849887495585812) (lf 3539297) (lf 3539297))) (node (node (lf 88858040197222780681601030) (lf 1135001672419213336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028331806791) (lf 860278797419986952) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724918087124272316468) (lf 945866978798223434) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 89619862323216) (lf 990899676335603748) (lf 89619862323216) (lf 89619862323216)))))) (node (node (node (node (node (lf 90119) (lf 107212852920344) (lf 936857579513495588) (lf 90119)) (node (lf 127005875314855) (lf 131948911902744) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 1004400582565707784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662517) (lf 111057654505546) (lf 16443662517) (lf 16443662517))) (node (node (lf 11342520453) (lf 981879287706239020) (lf 891820490707484740) (lf 11342520453)) (node (lf 7449468943) (lf 981870487116922908) (lf 7449468943) (lf 7449468943)) (node (lf 51133398278219) (lf 1062926485121916940) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 9002677715489687502856) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 131954482479200) (lf 1062960569982451786) (lf 1204243)) (node (lf 135802102669491) (lf 8043591158634331406380) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 122610311200804) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 7231871351402665394188) (lf 3162419) (lf 3162419))) (node (node (lf 14698373275) (lf 8043591143241168617488) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 8855274923874838855732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127590573) (lf 107764958822468) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342691) (lf 7305793440084505690132) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597579) (lf 756694358065217564) (lf 1098999263142838308) (lf 1597579)) (node (lf 7046766629) (lf 756690502392545308) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412305) (lf 990896930509520904) (lf 53331750412305) (lf 53331750412305)) (node (lf 206716307161204) (lf 122609505992784) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13624500363) (lf 119852807602211) (lf 990906279579582544) (lf 13624500363)) (node (lf 11216124825265393434640) (lf 8855211866882985787432) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 7453250292487068925960) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 1080943082922508304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614568) (lf 837764096744439852) (lf 12416614568) (lf 12416614568)) (node (lf 16443613413) (lf 882810541465698342) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 1098979473544347660) (lf 3293509) (lf 3293509))) (node (node (lf 720662262378037388) (lf 8855274904083629555728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613961) (lf 100062001283126) (lf 1613961) (lf 1613961)) (node (lf 16175194319) (lf 1004411581708681284) (lf 16175194319) (lf 16175194319)) (node (lf 3408249) (lf 936830093333495828) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 981874339434151964) (lf 936839988938145830) (lf 13221568645)) (node (lf 129205167038635) (lf 774704904257503260) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470404365078690807826) (lf 122604942032908) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846250171) (lf 120959097700444) (lf 16846250171) (lf 16846250171))) (node (node (lf 774704907278172292) (lf 1135014320561684532) (lf 7748542345840383574084) (lf 774704907278172292)) (node (lf 6863008549520194945170) (lf 8855247895680004816936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139103053766813) (lf 122605479460884) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195157) (lf 882780300735184904) (lf 3195157) (lf 3195157))) (node (node (lf 12147925125) (lf 6641584550441164013584) (lf 12147925125) (lf 12147925125)) (node (lf 483357) (lf 9298239971626505338924) (lf 483357) (lf 483357)) (node (lf 1108016365720617126) (lf 1098969576328912934) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293521) (lf 8117504218126684389388) (lf 3293521) (lf 3293521))) (node (node (lf 1269911) (lf 1134986279256850448) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 1080977167783559246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541456) (lf 1062957277017636932) (lf 140753663541456) (lf 140753663541456)) (node (lf 107212852977692) (lf 891806189405683748) (lf 107212852977692) (lf 107212852977692)))) (node (node (node (lf 11208351879) (lf 107213658980392) (lf 7305793456577180106802) (lf 11208351879)) (node (lf 368677) (lf 8855247889082935050268) (lf 368677) (lf 368677)) (node (lf 16443400341) (lf 909832137485139980) (lf 16443400341) (lf 16443400341)) (node (lf 139104664527069) (lf 1099008059235991647) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1140957193) (lf 113262784593998) (lf 9003074065242245660740) (lf 1140957193)) (node (lf 101716973740181) (lf 1080956277599633448) (lf 101716973740181) (lf 101716973740181)) (node (lf 942181) (lf 107758515421220) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 7453151215494289850380) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 774698307187736592) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 102262634922030) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 1099000916034355242) (lf 16846250187) (lf 16846250187)) (node (lf 3178845) (lf 1098959680723779604) (lf 3178845) (lf 3178845))) (node (node (lf 1400995) (lf 981877083783626776) (lf 1400995) (lf 1400995)) (node (lf 7315628113) (lf 12818571300) (lf 7315628113) (lf 7315628113)) (node (lf 16577880275) (lf 108864469794886) (lf 16577880275) (lf 16577880275)) (node (lf 819744752043212816) (lf 107764488110116) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086605336) (lf 990902974870536228) (lf 77978150488493595035746308)) (node (lf 1035927981128999074) (lf 1135009369000722456) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 113813078204559) (lf 1004410478170505224) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 1062972121162809418) (lf 16443547829) (lf 16443547829))) (node (node (lf 2885787659) (lf 1080958479508570156) (lf 107764488405060) (lf 2885787659)) (node (lf 3154485265) (lf 85769960816668) (lf 3154485265) (lf 3154485265)) (node (lf 104575551798932480008470554) (lf 1099000914021089292) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056383) (lf 101164196855816) (lf 2056383) (lf 2056383))) (node (node (lf 5570224147) (lf 138549404860536) (lf 990906274210873424) (lf 5570224147)) (node (lf 135801968418983) (lf 9297969755648862617644) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 129755190755364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 828755799320117260) (lf 3359031) (lf 3359031))) (node (node (lf 1946329101) (lf 9297969740255699828752) (lf 1946329101) (lf 1946329101)) (node (lf 15503843527) (lf 1080962874132316212) (lf 15503843527) (lf 15503843527)) (node (lf 1135037413930598572) (lf 122608835559494) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309929) (lf 882786897804951572) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 878296495806578716) (lf 9002812839971183280166) (lf 872488965)) (node (lf 101166412513416) (lf 756690505076899868) (lf 101166412513416) (lf 101166412513416)) (node (lf 7583965201) (lf 74773770788872) (lf 7583965201) (lf 7583965201)) (node (lf 8389615707) (lf 1098992666073096272) (lf 8389615707) (lf 8389615707))) (node (node (lf 3020038157) (lf 131952334995502) (lf 120958627938396) (lf 3020038157)) (node (lf 92487031301390908245950482) (lf 819747494782418984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 909808494965243924) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326211) (lf 882806691161735176) (lf 3326211) (lf 3326211))) (node (node (lf 29139004497941) (lf 6346382602065745772560) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104749883086422042) (lf 927836089292013612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 909832139229970470) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 7748515293456293724172) (lf 3260743) (lf 3260743))) (node (node (lf 990878240020267148) (lf 8855364976076177129488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107553867) (lf 8855364999165921312826) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 936856487451033668) (lf 1974385) (lf 1974385)) (node (lf 3539321) (lf 1062930883168501780) (lf 3539321) (lf 3539321)))) (node (node (node (lf 882786900221427845) (lf 1080971123422527516) (lf 882806693443436586) (lf 882786900221427845)) (node (lf 8633913990596238000266) (lf 810733698323693596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698569875) (lf 765688908842614796) (lf 14698569875) (lf 14698569875)) (node (lf 8389615733) (lf 1062970465587028060) (lf 8389615733) (lf 8389615733))) (node (node (lf 5301739535) (lf 107214598504502) (lf 9002920942854914785348) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 8855256902879259574312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 1098983322371915796) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 8707773004689676255240) (lf 3375385) (lf 3375385))) (node (node (lf 1677910023) (lf 756683908007133200) (lf 1677910023) (lf 1677910023)) (node (lf 8389091357) (lf 1080962874132037678) (lf 8389091357) (lf 8389091357)) (node (lf 13282160193960349040680) (lf 882810541734133802) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227987) (lf 1062926485121990668) (lf 3227987) (lf 3227987))) (node (node (lf 1237135) (lf 756690501989793816) (lf 1237135) (lf 1237135)) (node (lf 6241787979) (lf 131948912312406) (lf 6241787979) (lf 6241787979)) (node (lf 8255348851) (lf 1098986069003329604) (lf 8255348851) (lf 8255348851)) (node (lf 119859854393379) (lf 990885382684229668) (lf 119859854393379) (lf 119859854393379)))) (node (node (node (lf 7305658333200028598407) (lf 107213926809644) (lf 8117450195821876772914) (lf 7305658333200028598407)) (node (lf 892973) (lf 7600878299267658596380) (lf 892973) (lf 892973)) (node (lf 2007237) (lf 936825694683004940) (lf 2007237) (lf 2007237)) (node (lf 1153060609606910172) (lf 828739306377019400) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 79724190736521) (lf 1135020366734786638) (lf 8117504250012521594950) (lf 79724190736521)) (node (lf 101167217918100) (lf 837764092583591980) (lf 101167217918100) (lf 101167217918100)) (node (lf 843811) (lf 122608834625572) (lf 843811) (lf 843811)) (node (lf 3211559) (lf 765688905285795852) (lf 3211559) (lf 3211559))) (node (node (lf 6107127827) (lf 810727101253926928) (lf 6107127827) (lf 6107127827)) (node (lf 680003) (lf 113257751363630) (lf 680003) (lf 680003)) (node (lf 8389501035) (lf 891817741525762098) (lf 8389501035) (lf 8389501035)) (node (lf 3318163) (lf 7305712375291212873748) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 94561087356952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241689613) (lf 630578720997998600) (lf 6241689613) (lf 6241689613)) (node (lf 16309182643) (lf 1062972120894373958) (lf 16309182643) (lf 16309182643)) (node (lf 927848735286345744) (lf 12348882980) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 1335429) (lf 13086933016) (lf 945870276460675108) (lf 1335429)) (node (lf 1384489) (lf 131948912230424) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 909832137216704520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 945870283775557712) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 107213927415852) (lf 990900782021443654) (lf 9597722763)) (node (lf 7583686673) (lf 1134992876326813724) (lf 7583686673) (lf 7583686673)) (node (lf 138003542139083) (lf 860278798225293332) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958079) (lf 990866690986508296) (lf 1958079) (lf 1958079))) (node (node (lf 10403094675) (lf 774698303697911824) (lf 1098992666073170000) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8043600165833586163756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 134148203995172) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 7231925394598193938444) (lf 3359035) (lf 3359035))) (node (node (lf 10478164980977407000588) (lf 8043600150440423374864) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14027382981) (lf 1080962874132398132) (lf 14027382981) (lf 14027382981)) (node (lf 7584211047) (lf 120958627864668) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 8707754996888236507156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 878300893853155356) (lf 990893084232089638) (lf 1409392645)) (node (lf 12349415560) (lf 9297915703657241051164) (lf 12349415560) (lf 12349415560)) (node (lf 14027448465) (lf 1062972116733624328) (lf 14027448465) (lf 14027448465)) (node (lf 8255135803) (lf 1004423677276291154) (lf 8255135803) (lf 8255135803))) (node (node (lf 95118293049483) (lf 138549404860462) (lf 1099008063799459948) (lf 95118293049483)) (node (lf 133602945179827) (lf 1080956277062221864) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 1004417076045676564) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227913) (lf 990893082218823688) (lf 3227913) (lf 3227913))) (node (node (lf 10182836931262867980292) (lf 6862891436130552741904) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260044443) (lf 981879283209945132) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274535) (lf 945860936248999974) (lf 7047274535) (lf 7047274535)) (node (lf 3195211) (lf 9002893890470824935436) (lf 3195211) (lf 3195211))) (node (node (lf 188431) (lf 1080943082923016208) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 9298140900131284402234) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194665) (lf 945863680263340100) (lf 7584194665) (lf 7584194665)) (node (lf 3416479) (lf 882796790993436708) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 1135014318951071772) (lf 7674728333653995716650) (lf 2617319431)) (node (lf 368683) (lf 85768349794332) (lf 368683) (lf 368683)) (node (lf 1728709) (lf 105015709630476) (lf 1728709) (lf 1728709)) (node (lf 8389501021) (lf 1099000919389798492) (lf 8389501021) (lf 8389501021))) (node (node (lf 9731956875) (lf 107214866661434) (lf 8707800059272789360708) (lf 9731956875)) (node (lf 7852171315) (lf 927833888658145320) (lf 7852171315) (lf 7852171315)) (node (lf 1827035) (lf 122606686879780) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 9002947931467330224136) (lf 3359007) (lf 3359007))) (node (node (lf 12282159251) (lf 9297915697060171284496) (lf 12282159251) (lf 12282159251)) (node (lf 368669) (lf 927841584031383598) (lf 368669) (lf 368669)) (node (lf 7315742763) (lf 1004411579963850794) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 101165002162196) (lf 3359063) (lf 3359063))) (node (node (lf 8191210140627507527822) (lf 927827290380009496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480645) (lf 1080983764853325914) (lf 7315480645) (lf 7315480645)) (node (lf 7986896947) (lf 936857586962661446) (lf 7986896947) (lf 7986896947)) (node (lf 878287698908119056) (lf 101167015542820) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 22541666230281) (lf 878300894926897196) (lf 7748542335944778924082) (lf 22541666230281)) (node (lf 130303739125901) (lf 8855274910680699322396) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832672917) (lf 1004418175020449804) (lf 14832672917) (lf 14832672917)) (node (lf 1007727) (lf 630578721601978376) (lf 1007727) (lf 1007727))) (node (node (lf 114909770817677) (lf 13087014998) (lf 8707854103567829532742) (lf 114909770817677)) (node (lf 134152768102548) (lf 94564442816556) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990885) (lf 114362027737124) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 909804095509135372) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 79170608939024) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 131948912312366) (lf 1728707) (lf 1728707)) (node (lf 8389500973) (lf 945860937054306354) (lf 8389500973) (lf 8389500973)) (node (lf 3473761) (lf 882806691967041556) (lf 3473761) (lf 3473761))) (node (node (lf 30239724216359) (lf 981879282806915096) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285802430476) (lf 105012487553032) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727597867109) (lf 936859785985917002) (lf 68727597867109) (lf 68727597867109)) (node (lf 107212048171024) (lf 909834881834975268) (lf 107212048171024) (lf 107212048171024))))) (node (node (node (node (lf 1335431) (lf 13087211544) (lf 1098992666072973348) (lf 1335431)) (node (lf 2751782921) (lf 8053850136) (lf 2751782921) (lf 2751782921)) (node (lf 6510223439) (lf 1004417075240370184) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 990906273606893648) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 107214597963822) (lf 990902981044699210) (lf 11476787339)) (node (lf 7583670289) (lf 6862963506918730334248) (lf 7583670289) (lf 7583670289)) (node (lf 120410684874907) (lf 860285395295158292) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249042672) (lf 828753600028393480) (lf 17249042672) (lf 17249042672))) (node (node (lf 14161207443) (lf 927820693310210064) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857256) (lf 7600896322462261133356) (lf 101717040857256) (lf 101717040857256)) (node (lf 7315693605) (lf 860285396503117862) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 936849886958714892) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 9297978747454954586128) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027382921) (lf 837769592020877366) (lf 14027382921) (lf 14027382921)) (node (lf 7449960495) (lf 129757338861676) (lf 7449960495) (lf 7449960495)) (node (lf 3309941) (lf 909808495569223700) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630683653) (lf 878304192388087836) (lf 882796793409601574) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 6862963500321660567580) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 860268902083624972) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 1062972121699680338) (lf 16980598971) (lf 16980598971))) (node (node (lf 95118293049477) (lf 107214464008244) (lf 891820485338775620) (lf 95118293049477)) (node (lf 102816619585683) (lf 7600869298665473605672) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369885) (lf 990873288258060308) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 7453367386077380771848) (lf 3244301) (lf 3244301))) (node (node (lf 12147925139) (lf 702640714760290320) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998013082) (lf 1080958476085887020) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 105014501376038) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 8117477196528920117260) (lf 3457359) (lf 3457359))) (node (node (lf 1319063) (lf 981863891657768976) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 9298239979323086733370) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419347153) (lf 1004423676336767044) (lf 141303419347153) (lf 141303419347153)) (node (lf 3441023) (lf 1062940778772611108) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9597689991) (lf 837761900606865448) (lf 8707800044979138199594) (lf 9597689991)) (node (lf 24741897609229) (lf 6862999529118679597084) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482323) (lf 882782499154460684) (lf 16443482323) (lf 16443482323)) (node (lf 139105067180253) (lf 134153237332072) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13892706439) (lf 1080966176089964602) (lf 8707854102468317904964) (lf 13892706439)) (node (lf 3557072917) (lf 8855419032465845207080) (lf 3557072917) (lf 3557072917)) (node (lf 1585320401457348688) (lf 122607492284452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522847) (lf 9003074032256896827400) (lf 3522847) (lf 3522847))) (node (node (lf 1261021641035644936) (lf 6862963493724590800912) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8388976669) (lf 100063611633710) (lf 8388976669) (lf 8388976669)) (node (lf 15906726091) (lf 990885382885965866) (lf 15906726091) (lf 15906726091)) (node (lf 3539287) (lf 936830091722522644) (lf 3539287) (lf 3539287))) (node (node (lf 319523) (lf 1134992876326060056) (lf 319523) (lf 319523)) (node (lf 7315480589) (lf 1135039055815114848) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 945864779774967878) (lf 16577896691) (lf 16577896691)) (node (lf 89619861717008) (lf 990889780730806308) (lf 89619861717008) (lf 89619861717008)))) (node (node (node (lf 9731907719) (lf 878304193461829676) (lf 8117513246216660074546) (lf 9731907719)) (node (lf 129753983303820) (lf 8855364982673246896156) (lf 129753983303820) (lf 129753983303820)) (node (lf 47834326425623) (lf 105012756545548) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105595) (lf 828743704423596040) (lf 2105595) (lf 2105595))) (node (node (lf 936828446616682632) (lf 119859854442586) (lf 8707800062571324244042) (lf 936828446616682632)) (node (lf 1396180759362289686) (lf 6715425585324827770924) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1990887) (lf 115455096930340) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 76972793561100) (lf 3326251) (lf 3326251))) (node (node (lf 12550627475) (lf 1134986279256440848) (lf 12550627475) (lf 12550627475)) (node (lf 1613957) (lf 1135039055815114798) (lf 1613957) (lf 1613957)) (node (lf 139104127639725) (lf 1062954527366152242) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162467) (lf 990893083024130068) (lf 3162467) (lf 3162467))) (node (node (lf 88859811120685952419553314) (lf 98959536537624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535523106831) (lf 1004393985495842824) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724936101522781798452) (lf 1004418179181199434) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 107212048367632) (lf 107759119400996) (lf 107212048367632) (lf 107212048367632)))))))
set_option maxRecDepth 524288 in
private def p33150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43a5467d8f8619f23dcc7bd0cf91e1e3e0867c8f0b1efc33e47838f7219f2278c78309e11e063c084f08eff1dfc27846df8f0e13c236ec78509e106ee36e81ba8db71b7c0dd46d78db606ea357c6d70375003e357800e8d5b1ab400746a78d4e003a350c6a1001d124626884908903134c240448389a6120a203c4d5080d112e1b7844a89b7133c26d51e389ae478a8ecc36323b11e3626b878ca37f07948df51c983ce47228ddc363237546962ac91a4a31f0dd48c7519186ea46428cac5ef2329461e1ba9186a2c3147c8b0518d86ea46328bcc36b22f1461626b91848d530d8c354513f898e44fa20dc4d9083509260f38248849b079c126424b83ce092a250c4d709410f2e1ba83ca878b0dd41e243c386ea0f0a89ec1e92279105626c841488271364209441989b2106218ac36506290c661b2831886370d9418d434186c60d0219dc36306750ce61b1833884270794109420f83ca083a10ac1e50429093e0f3824e858f07a416342cb83d20b2a229c37708a508360f2820c86270d94189431786ca0c5a167c1e9059d0b260f482c8859b07a4166425183ce09421cac37307290f1e1ba83c687930dd41e444a989ae12a2252c4d70949128e26b84a2894f135c253513386ea44ca8f0c37323c146ce0f391b2836307a40d851fb874603fa8f3d1e7020547e60b091f78eea1b463d586d08db31b640dd51f5807e0dea8d1c13723460dea8f9c10d23a11d763bd875c8e231eac38851f182f6069a8f7c5fd23db0dec393879ea3d7042c8e851e98d961e7a8f3c067042147962bd85810a1d478e0c2878ca3c301b42a28394a3bf07a431f8639059d0dee1b4837a89bb133c26e5125830644928eec63d098e19b28edd1db12860a744a951db85360a9455351d98c7e0cea270c4cf09c1475e2d285a30a1d47563ba87a98f561ea28e9c0bd035d3d161eb83f11e8947461b4803f026a468c1bd51c7a38e29e41a28a4aa39f05e405b81a6a39b1a742c2866a90cf219c40f80770ffd472e34e9181237a143a8e4c3750ad6143a8e3c357068e2c9a19ec36306791bfe38d86fea38b0064010808aa38746f48df51c183060cfa8dfc063042546f62a1853f0d350abe0f182aea37718fc19e51818d3a46028dcc78f0d771dbc35d433f86c60cfa8dbc3630c7e0cfa8dac17b035946ce2b580a7049d46be0ec80bd02013d360f0808f04793d0e7a191af1e620f5c7a651af9e8646bc1ea8f34a363145c1bd51af87b63d0e7a18f3f07da3caa8d6c3e907ca0f4c86451ab81d203ac73751a987ba0f6486f51a786c617842f2833aa34b078404a82428e4f1dbc39346cb8ede1b2a8d1c7290d9b1c6c36651a189fa13fc325519f817a02dc3398067005545be28d803322dd46768a386e0a3370dcc26c8394a333025412047078f621c1a082c5730ae22d0a07fc105038203fa8cbd1970a46147c8735197a002146c8015195824a114a8c9c02b22820b0c18b5191813a0f128c7c17d02f20f12380c7bb0e01137e26784df032e1dcc36ac7b70da9032631d86390a1d03160628013019108460f28210a31b02741e3518b8c7a131c337518982da124a8c3c09d07914616320844d09491de63bd8778a307012439a802aa303168c34d517f89ae0d8c324869a836317bc09282ca835f06bc0de81b0a2fb0b740858136a2f714640f851798a7601741c651778146140c28084fd04a205fc0155175843645ce0f7917180f21b8c35ac7b30d6945be0ee82e104e607ca8b6c0f5018145ae38f837aa2d318fc34d5167845207ba8b2c6a30e3d458e113825503dd45860ee803904ea07ca8afc1dd05c209740f9515d81ea030a391c7230f2b1e8c3ca515b85c2456632985fe8def456437b46ab8d561e742ff51598f621c7a8abc10d026d455629182e503e5454e0dd84dd0dae1eec3b8515186de1744086844aa29f04dc8a6c6e70d931e5c364514b82c618a48a4c6d30ef61eb289bc5610a1e009c127479382a2186418086290e1e1eec3d2478d8c7a1292381c3750e05172639a81488b8b171434185c88e0715ac05383c68d53191c19d46a58b6e144c1378653054e1c0c38286a50d521e4c3c68579224313a42a74735822e04540eb46f58e0e1ec43cd46eda2921bb2339c199033e02dc0eb81150de919c6338867f0ce51bd60f280c1005606640cf912085d707a41759136882f136420b46b18d621bd2398c76f0e611cae3d887348d471a8c39551498f621e228a3c7b10ded1d4635587508f1714d41c5472d8d4a1e2a384c6a50e591bbe37787b30e111be637787b30df145163d886eca2871c2c37dc7a30df51b0e3bb85918f321b0a2c6c59109ea16328a0c15902ae00aa89fc63d02fa129289ec2e702320b2a89dc07d010600aa89cc5bb0b7242d289bc1190bca0b2a89ad135211a0f6484f513587ba0fbc844513382f205f41e45131a262428c1f89088a2630f7c1ec9090a25f07940108501042944b60e081c9035942ce85982e11fd944ae181832283df07740f7512983ca13fc1608214a24b1a1c33f8245067d4196343867f02f60cf23fdd12511620a4c3fd4fd7a0ca0b5c1708fd6a0cb3fcc1699064a24f0a541528972a0c7418c1698feaa24b0a5415287e0a247019c890c06903ad447e14a82a512f939ae88f8e6b005e00cc7704e6ba23e39ec01c8e6aa23f00c401b803d1cd9) (ReplayFast.packedGroup 6 0x4bec01e92d505a24c0c374530599aa00f496a82d108de349c29293050dd207cc983c29903e14c1666a92fb007a4b5416893038d96064c09b5301831e04da97fc7130da60582978c36506494b4666a92f104a6335497592e925a14bf62358d3aa5e7174c9798d1ea5f704340858d371a3e4be61b1836525ef04942f782cea5eb157c2c452f386c60d942e585d1059e049469b52f184aa346a977c7950af14bb666a92d505a207cc2918d4505da348a975c36325b54ba61b1922aa5cf095c1958b28a5cb0a4c5a752e38bca0b225c4c34717114b862b58250a5bf0d9419152dd94be0d2453552db813609228a6c135229a1dba96cc53525af01641c652d586ca0c8c69152d38f2e1b9a968cd4104ea3122967c365259b018c10652cb887245aa964c6310f0548c62f69230a58f3df485682e51fd54b1601e81eaa46b035491a44f18ea213c2961c6810d22170a960c61702a6120a93cc0cf24f2138295fc61702a6058436786d10eae1dd424184e1070210741d552bd830e192425252bb81ae036401552b98c3e0c6a95bc4ad075e107c87d52b58c36055418052b382a6185c24052b18dd61b7a957c2a90be60bd2956cedd044a40a2955c52506f54a9e95392a9845608947f752a79d72089c747471589c24a8438a877ca54b450401582b5062d4a8e15c833ca53f004406351838136079c8c14105a53e041459f52a182a21864180529f820a15dc5ef529d895e277a94dc6170c4d2c560a8815316294a660a8922482473d0c3d990c907e2441208fc123023e075a94bc15324492a2e25c84bb095a2a2a94ac4370e054a4e008801b018d4a465e489c5083e26c25e4c42d08462f22947c36302f6075a92cc0df0b4e4962946c17b067d490e33f85c6a42f44a49214ac9849a16a45644b6fa42e2dba936c15524d94a2e16892771fad48a604d9288a42f48a420e8bdd03b2485a944c561049948a620e869d22be2dbe9148b6f16820a345bc4b6f883e2dbc1468b2ea50f093404f809b020148a620e8b51083a48a45eecbdd138a10ac4e4528582f646ea5eec42d085e2f72941c1550c3606ec38982fea503149c308527f873a106a93ec1630da61c4a93dc4b9097e2a3a93cc4050e7f1cfc3bb527782320b1a93ac7150cf949ce06780cd16dd49c61bb8375094549be0bd81aaa4db186c17f526b803a0522934c18103ad499e25392658392105a931c1c9094d49863968720a48f01c4923525d8112040a07ec1af225a06b492e80fca4bf1a3c337525d808a01fc9245251814e0932927c647048e0cfa919c363246548e6022917b0055467e8bd808a9737161491c4b0d8392040a564c56b082d29a620e80fe931b26345348ac9017a2c32564d251233e2b24906898c94d32c345349251249e2d445cd4b9d830e0cf25a8c5850b892c36586828d16a129a6534835b1739494e1229252a4b71d6c3ba52598722106282fcfcb04e6417a92bc7630ee5487e90f837aa4a3263421d9250a4ab1d5c3b884e0a4a70afc01552519736493e14a8b50a49b04a40b0524b80e2058a924c17702f200aa923c1f5046949160a88162a4870c34165473d8ec61cf2920c17b236d48fe0bb813d035548f634086890cdd26364c6829316a148ee2c285c2a47318fc3375237875e48d62d08404a467190c19e92318bd21a6a917c72d0dc548b62b4825083631e340d891baa45715841255229817a4832788c2691e21489e3c2875b0905489627091f702c5488e03881f5046548860f8921f8dd61ca290ec637075e124a041c083017603fa90dd1410631486632484a8a42f022490552158b06143a909c0bb016a00aa908c0490181483e06c8102a41b022407f520b81b6040a904c0630421481e0be84a6a40b16642025203839203f2900c16d096e47fe3178492a3fb0e8408151cb830e192425351c3808646c604e80c6a35318f4253519f85222d428ccc6cd0dbd464e3a88724892318bc248518987b23fe28c0c7270db945f63c18770a2f7017c03081d6a2eb1ab436e516b8b4e10628b1c01b0115457e2d385c6a2b710ec2e25155824a17bc166515383ca472a89bc049233d1f0e290916a8f830d948c947bf899e454a3dec1e523851eee01991748f6f079c89b47b58a46456a3d9c3df23511ec601a91b08c7718ec8c047ab8ab246623d1c4d123111e2e1b5878a8f3300f48aa477b8a46457a3b7c1dd22f51d9601f917c8e3b14648b141eb83ba07aa11fc1e1047d090e0f082428483078412043bd86da0ef21c3c36b070d0e361b5838c8407077c10141ff83be07fa100c1df040107f60ef81fc83e307740f841ed83ba07b211ec1e1047907ce0ee81f28563078c158444986de11221c4c36b07110e2e1b5838a888b0dbc222444786de111a247c4d1091d124e2688492880b1354202448d89a2123236dc71d0db51c5638e871483771dec0dd471b8ef61d92369c77b0da5003e38d800e8dd71c6c37546bd8e361af2356c76f0d591dae3b7876a8e8f1dbc3a346c18ede1b023a9c76f0ea51cfe3cc873e8eb71eac3ad479d8f6e1ed23b1c7b70ec51ce63db87388f071eec3c146af8f761aba3b0c7bb0ec11d5e3dd87568e771eec39d47178f761c5a387c7bb0e1d1e5e3cb879c8e331e5c38c47698f461da23a2c7a30e891c163d187048d7f1e8c35f47438f661d0a3bfc7b10efd1a863d886a08e97)) (q (ReplayFast.packedGroup 6 0x347c10a84fd09fe0b3c011811904a2324466c803f03c2155c8c0837a9a3f0da41b1836500a2006c00e8063059e2fdc28287b104a21c7c66c81e11a3d31261b18365041a083c00e8c48984301042ebd21f03e10986695836306ca175c610826105a234fc6f3801d00c60b3c27f85e5041e37346f88c391a2a399410b80351a81379e13082d11a7e0d941068215042e14bc6fb8ce51b8e379c6eb81ec9bef0d94106821705a234ac98b8df7262a33aa98bcd0f262b0104989d21f0edd37de1b18365042a13fc16781190a5e083410b82d11bee32446cac03f06f636543904df7808235068a6876e9a7f34ac1b28d6b1ade33746bf8041261e083410b93110edd0986695836306ca37dc71192e319ba35fc0208d4109fa4c3c1068217262207bc12982611a7d4c4610b914ca61f350427e804106c6006c0318251180a352c114914d04c207ba6a0c04106c60d941078215042e006c8a681ef04a609846a052e386c60d9472fc2c9058e13fc723c01d0429388e1b183651b9a4b8c6b54df786c60d946b792e31be1379e67282731b8d30861b183651b82342472f8e591afa01042f282c905a209cc98145d78552175c6e081d183a230846164d4581360942610cd2b1bce016468480411cb20d94112826b03de1b8437486a30d7601e407180e707ae31fc702809d1c5a308410a801104f6030a610c4fd0a5e46341fc838a83a339641b2912f03ca07440e58063042a13f41f183ed07e20f5c7118e4718fe3814021809d01ea461c01580c1092a069409345d78bae35146108c0b1b3b4b3c1168d8698433084619cc33259e08b46ce4c2187ae305c7168c210aae3004967822d1a9930861eb8c17261a17746104c1780824bec60b826b259e085c6fb4c2186ca4c3c10b820d041e4b3c00d84fd18420f2424a83ed184d4c3e02092fb04d637da986c3d700820da497d81e30f021b7c38486eb1822085c985c26b03dd30466958365041a083c9678051003613f46088c17078e0fe43c552fb9a560d942978535042a018c6084d458bae34ac6728bf719d6345468792cf0a6a085c2db854f0f1235141eb8cf09a8b0da40f18e2d19b2155c97d877e8baf078c695836306ca175c10b8229041a083c6728ceb1a2a343c028801b09fa14bc1b4825119b2155c1eb8cf1078e0fe43c5870925f61e022ebcd2b1a8a175c6d18ceb1bd6374e98583d71ba54c2e0208d2b1c5a35541309305a43e07ba2ebc5d719ca343c1eb8cf10a6a0dac0f18e2d19b2155c97086dd25f7177467e83ed08be340a976c4fd04294b8601a8be98e4e0dea2ebc53500b20dac695869703aa00cc9708be91b8e4bb42eb86e10dd21b8c6a786a30d761cb4716878b00f2153c20d92f381c616bc214843d1b5d4bb6169876ea5c300cc96ac53500b20dac3d887290e421af4375872d25a301e40f7829f0a9d453629a8dd69c5b0d8c70bc56b014e09426fbc1ef1baf1b8c6cac72d1b2316dc2a74d4586c637346f88bed1a2a39941b480410bae358c1f883d71916384404e92e08baf14d402c81e30aae09840f786e10dd21b8c351877f0d761cb43c5838d0bba176c2eb807b0a9e15442cc92b30eba1e1a69bc03305b61dba68fc53506d61a8c3bf878b0ab2155c1fc83c71c1532ce917854e98db085427e83c6989313fc16748a786c2312468f83a70746229a60dc7510e5d229e1b288a7064a3642453cd2b1bae306c02c836b03aa1a5c20c8c6d042e115c238846908de34dc7118e171966387471691910a6a04342e880310a2a37dc243844b0eaa1d3435e87090e5a01e43c5854f0766003c14b88a69a3f0d846248d1e8377135406a81ba9a3f34ac34b81d5074611a469b84191c3a347c1ee8df69a8309246a54d3f8496352a69dc10b05b24532691c6ad0dd1312620e8c491a46347c69bc68f0396115c23484a49a47107462484691a460f3c1d38c171c0a107434b81d50d0e070c2e3810301d616ec699c9c31a5f107c4d74d2b86ca349e2a2806d0429348e1b28d23064a3652691c41d03aa070c92e841d1892348c1d38c269a47391c0e5868f094e1a1c20e86970b8e03ac2dd89af13864adc4de4d1f86ca346e1e183c519ab13f464bc01b0429312634b81d506ca10641c7839104292ff62af918686c34bec64b836108e2349a38cc01b01810d8669b8d3b25f6325c66a92d505a21a3c1b181cb00820fb41f783d51a823124697855f009202748c38251094a346c97c8d1f04aa4bb4373871917fa03040c5832b1a460d8417686551a892ff697d8c9719aa0d8c69b8d3b07aa34bc1f78c49013a0fb46a0855f04a2346c1f08d3304aa010497686e90d7646342048d2b01c603d45fe8059044a01e269bd2d119aa4b5416893051a4e149402081f30dc21d2c69f8d3325f6325c1f283e3079a31246a08d2f0abe461c24284951a6e348c17682e71a8a347c979811308954c1697d8477192d34fe9828d3ea61309ec0635305a5a2335496a82d10a320e8c693804103e61ba43939304a60f1024381530599aa010428c837aa607487c0f943878a6a0e1a97ec495230d4bee97d93070dce1e5c96a82d119aa00f437486cb026e4c1498192fd1a894c0e96a82d125e60d6c2ff52fda6064bf2982d30519a94c1e9688cd5007a4b5416881f3260b146469f530399aa00f40ee92d505a24c146a2852326064c1c3cc530399aa) (ReplayFast.packedGroup 6 0x2542ac82571a111bf62828e6519b213dc0e883630c9a163c14186551a061bf404a8cf117fa0d241ad84c514a51bf612986fca6171a8436246fd83a20a0c168834906b6338411e82e70dfa3244365803f026d36766ce8c9105ce3382684d1471cca336498581d084cb14147328cd925f233f42e882d103a2155c684800b0ca609942ff879b228e4c2e14182409a1314147328cd90aae4be467e85d11a121d4c985844aa2b34be41b18365058e49dc16480230bca4562684c36903a2077c36e85371a114c2e24283d7230e33c28acc3630a0a094466c8d1519220744171828306c62d2c23d8349068e2d4c2648a4e9c8300fc8f687a0998745141004c8b8bae339428b8d088ef711ac68145d784c245643bd8c8b19860104720930b2622175a6d0c01b0185175e98580411b42175a98ac015004603026d0c36306ca0b4416485e51b4139061b28325042e01041b28e4106454c4e23581aaa6230b942eb530b84320742982c36306ca179417482c8a2b3322c6e047a18ba245623bdc36306ca49dc1738d8706ca0d8c93b82d103a201043bd87a10dd635a610c81f08ef70d941b1927705ce315c1b2836324ee0b9c1688ddd0a0a172c1548e651ad217fc3bd865508da35723bdc041243e1dea732c3631a89390616885d6991707441b18365043a4c140208c8b24ee0b449894d6380f24bec1004c8ba60a322c020836306ca358c16882c70592008c282825119360dec3948e118dd61c72645d3051916358e02081d1043a4c4a645d3050082074429b92f906c60d9416882e5058e0b2408380230b9614142f282511916358c720871d06d207440ef86e10e961dfc22585570ab212147328bfd1c214c16154836306ca4c1416892771c460b946515305a5f236d41b78c5d03a214dc10e81df06c60d9498282c724ee0b2408380231946172c282803d04a21dbc6a786e10e961dfc22585570ab212146e38bfd1b514c1662e81d1043a4c140f68de784a64bac6f3530598ba1b8437386e3228a1e5c396930b18164c449828dc6a623074429b821d0a9e4c346a781d10a6e08742dd82831b5e080402e839f1b454c2e370914518ba074429b821d00ae08049858dc7261a4c3e1418d4ea61b0d8c2b08d44a6171b9c3cb9305a60a37341748d86a60b4be46da85d10f694bee14b854e84eb09d40f752f389fe0852214c53500b2153c03c842907154b8e29a85b50a9d4b8629a8df6a5ab01e48dc854e9bef16ec2a74df18a6a153a6b4c3651b420bac6b44deb8a0a09426cec10b021a337497c8cfc914f00d44534d1f850209e42b0825099ab1cc436e4c498d461c7c1bd4c338d561cba608c95b18030a4c5754be997d21e3a5fbc4fd0b1d229e03c86bd0e520dea1b0c36306ca092c66a824883a3229c0e8826184c2146428b8ce484c337042928d0883a3229c1b081d104c22fdc6008dc1008236646198c110bad30e638886d6985b0a4c54c4c11844a30b2602c4fd0b1130061b088a717ee07441308c391a3e07441308bf7184201041b481dd06c60d9410b8229041a083c9678c4925f6006c27e8c0504a2174c6008d9d0dc21a8c3bf8559182136761b182510ef6300268fc361114e347a695c2f71bba0bc268fcd2b1b4614d46ce8c0b0066016411481f10dc21ba437186a30d761cb41c580790a9e0fe49794c3986c2229c5fb8d1f03a209841b28deb00820dec39486eb03e207cc10b822904a6083c96784f309fa30e4306858e9bd7229c1b08dcd0a4e18346f5821704524b3c6054deb86c234ac4538da30a6a07741b28deb0dc21ba437191470d761cb42a785af0b12163427e855f0ac2094c10a8da91a9e014403187ab181600cc14b80789bd70d940f881ed0066094c605858f00c64bb26f3c25d1a9d37761b183651baf04641674dd382a64a6c6aad14902c12fde6728bf71a11352e2d7854e99d7157c8c64bf79a5633ac6a582171aaa37745fb4d6f8c1a16226aac53500b20da43d8871f0d460e2c1fc87210e5a1ca435e803500f2153c07184290b5e10f467b4d4b86ca0c946704d1f9a3e07441308d551ade352a6bfc05900f535be1b28d6f1842085c9678321181135be6f892df1b31355696f8d2b1b15352e1b283231b0d3506282861084c30b44971826119ca0b4c6b5426184c20b4468fd2df19c1098616882d304c130ce11692ce84c34b8c6be8261042e08a49678c0484c3098460bc0412609098612992e904ba352a0e8c26103a20b449718c171866342416d8d7c98670b449718d2b186633ac6878cdd0ba6379a619c2d125c634ac1b282db008235bc6bf930f041a085c988930a982f339416d8d6a83a334ac0e88da31b8233946e385351b3a302c11480331bae07c20e8c2611a56347c2e981d1186633ac6f58c170452374a60bcd2b1bd60f5c9868c170aae38b46aa4c3383a235046878c331be3010411492d49a8307442e98d411bcf37745fb853503c60da41eb8cf11c5a33642ab92e10db93776967822d19c135062e9836306ca308410b8229041a083c967930d003613f42ab82511801074615481d09a3f098468f8d091afa010462482170bad347e1b48d2b1a3e33ac6b78deb03ba010497c8c491bba085c2e881f10dc21ba437387270f2e1ec42ff92fb1a7f15bc3bf4d1f9a7e312410b8d1f1842343a68fcc49042e4be429a836906c60d946108cfd0ba2))) (q (q (ReplayFast.packedGroup 6 0xf0c046801b0aa613f48cd84790b6e2cd459c8b2d11220fcc71b93131bc911e6375851903ba394471f8def07de0dbc29a8dcb0dbe11e42e88e68a66f04640a4533580721464134822703dd34361fd8c30995732ac2368d0ca66714dc02b82230401459e28c9166a66337bc8f08d42a5c714dc29a8e3b99ae47846774d0d996234341ec8ca69a1b0e8c1e98cb6995738ec6864c9989b214dc29a8c9923c232aa71dc4711c760fbc971532789b214dc29a8d3123c23752989c443070a1a82986c1ad02914b8e1ee8daca3db136429b85351cc734a48f08da69beb13646a491e11be9397626b92e29c9704641664e3b9c0611c41ec8dbe9c4f1364453854f01c616bc21e4e0989b214dc29a8dc59a7a47846f24d0d99820f746584d09890e1eaa175c30305d51c36292870c9907135c26c91908d7f1afc2358c831c95331e26b86670995320e6418dc507aa4c4a618c05d0a760e2a50cc5d11432455a35fcc831b8a1afc70483d51c96398c29084d71c4e30c401a8e5d198e343422a8e3b0ba204348f685ff0c9a342426551ed990637147138c311cc600d429091ec9cbb320c6e286bf1c120f549934e279906371435f8e09079a0ea47134c83a61a4cc464183d307d63972998c4d709b2464470483cf08d2392a53ec4d709b20fec2438a7ca65f4754314532d89ae455c995c5ff262f062c98b4e5d9cba38223b2c5d30d9a148416e8765021617fc1a782b0a6531d6c36b532788da392a992c153264747e426e532180ca466a98fc0570d414c76355872497ef13cc5fb4d0d85ca343298dc4d709b20f141e180230a0a114a98cc4d709b2029c2b583ca9cbb45a472e53178c9a132a8f4c46b0cd5284e2158a1281a7034406986a09443135c9624a1b8c1a19b250cd1e90bfd27664ec8a21143212f450d4a21896212dc51053138d7e3822988d2c508f54c361d18e26a5f310ec2e346bf89ae13648c8916919060fc472e46b78d7e1ada971c11b08a54a766418517253a4b8c620803f06f61ca436686eb25f24c34647846b18fa064c09b82df188d4c3617181f1188d4be626b8107021a042c63b8c550bde114a971cc830a2e11b4239845b18fa323c63b86550ba24b8c1bd87250f2e17fc1708c46a5c7010462352c586ee465294ec227188d480e390872d0e521af429a80590a9e0a7c03c4c6598ca4784625516989ae13648acc55f07853a363248187067d176e2ed8631056139f625c86271ccb475426e4e4183ca08c2719c4350831276e8ea862693b3276494e89da9bcf1a748b44ddd845636426cec1bd240535de02e82009ad30c0c10a4d159a2a0b6c16e8e7a9a2b39f41728e8c993f09c464f4cfd99fa04da681d14f22c133f6225874b0d8933c660d844499bb0b8413881f299930b8c0c79156997b18f42504cad8ac2162a64fc2df031e453c0f94c9b8abe0f1a645c56b079131e628992e318e748bc0f74c518a6a01641c542138606084a626c303059530fe305866a8ef70294053833e8e1b01040f94705807200cc73846f1848a060c19c46ef82260b4c15886ef03e50a9e10082a70e0a1bc2385c023018d08fe10c81ee83ef1bf413281f700821494385823f18a230fc62682d9021607cc37086e90e0e1b2c09b8193068e31e4158845f0bba31ca11fcc8b05a60104292877b0dd21b2c37091471916327c3868c9b04ba0cac8d28cad0d1e072c22c846b094a2ff411f4c9f8e0e042c09b819308d6116471985dd068e0ac2645c5250082327c16f877b0dd21b2c645819319791c2e29280410e16487c3bd4cbd88d635e2645c137021a11646bb470b9916327c1728d82847f32f41f68cc883ef1bf41328c5d1ad607446518cdd1b0e042c16c803d19e21dec27284e70a3e371c9868d4f04ba0cac96282b103ee1c2c37d823e99e335ac651810b05b200f41b286e90d9604dc0c98dbb08d60bd41914cdd83a2086408582d9007a333c6e68cdd1bce07aa66ec10b0dc21ba438386cb055e04dc2ee81931b6a117c6dd4cd98046030a667c5230ba607c415786ef8e0e1b822ebc5d70dc207c427384e3055e1bbc0ff45d7a28a1c1c2eb4c9180460942642c3d71909322e16d82d9199d1eae08985dd089507ee14187aa837706ec3c341f983a2077c1b181fb03f21b7c3508553011a0942626c25304ba09cc62692e91909002e00582b09887157c2c7477b9ad20742386ce2d261a32b41eb8cc88dfb09946728c4319c24b7c66e877b19221bf467082ed1a2a14841688c8b0656174c158870d0e161c1c3a986fb0f3617fc32686530caa343c68181a519b246946788bfd090a12542258cfc8ef733740e181cb02520bd4989877a99b30d8c1ab835914f51dee30681d106c61dec687930d19b20cac1418b6906b6294a3bdc3ed0ef534260c591a29917044c22d8cfc8baf07fc27582ae84cb175c1328d15260a338237eccd91c5a4c3467883d71a1d09962eb92f919fa17446458c4322b20b4467282651bba32441b18365059e041c37e85ff007e34246ce8d0f17fa121422587550d9a0d6c09b4d9d8bae4be467e8c8b188645641688ce504ca37747208c909a1333f42e886fd0bfe00fc34781cb09523424392837a9a13193401f86c90ea204dc225818b096e132c68146fd807e47b2132d2f919fa174416885051cca33641328d0f1b3a1bf42ff879b0e96112c242918719e2) (ReplayFast.packedGroup 6 0xbac5c68b8f172607b41db844125610bae169809305d619f2299c05501a109a60e984ff0a3209a42768503807a327a276c4d7020e04342298bfe8263074c2808df509da0e8409844ed89ae17442e98bff232a024a098ccef03ba34b40318df50a2a074c281850109fe13f402a875f026211e462082270222011472e84ed07962ffc6ea836f0efe15646ab809b005604642998092826333bc6fa82e5007a04c23afc5150e3e1d7c01e83a706f6369a3afc6e11a5a14540e984ff1882089c27681f100821d7a276c2db012619f4181913c83a7074c27680928ebf0e9c6d345499a9610f2277c043013645b20e9d3211a5a018c0e98693055213bc18b82148a670aa40f1809b263237541b6868d039a0cf413381ed0dc21dfc2a98555049e09dc6f744efa64234b41169208826301541d48ddb01a314641138df7245e07c202ac52f0a6e14d406880550dba4c840988c41199a13bc04982db1cd113be29785370a6a015436e84ed8cfa4c8468e41318a6e14d402a86dd01a214bc6968ccd05b2024c647867c80ab034429a853700aa37d41708ccc8127136463240558a6a14dc60a91ed006a14cc27184eb09da13bc26684d908e63264235845906f638245ff871f021a1d2c224844b090e1224993931900aa0574241875f0db6014c35080932625015629b853508b22ffc2358e0909d611cc64c810d182a47b401a84e306f61c7c3a5844b0912112439486bd0d9a14cc2668131096201542a48a1e80ab01ec02a80532652120a60acde10a6a14dc60a846f1be9305617180d18a6a14dc06891ed074e1b7460a8de188e2310260ac031182904d60868449026a112c2ff81530c5e489a60ac5350a6e03448f6845717fe14dc29a80d123da30546fa84e31ae211a47044d718326195450c4c1581a211bc8f646ff845207c2068cde1007e14d429b8c150a66138c27584ed09de14bc26684d91c8a37d41bd871f0e521d2c3668d7123c2466c1d080510dba48846908a2105d22ffc086844b0892474409b86a102da054c24186ff01a24ca26b8cde1007e138c60a85350a6e39146fa837b0e521bac38f87070a6613ac2978d2d23de46fc36e92211ae20ba44c6854903e23332910c03f06f61c7c3a5870702164744157815d06021c4c22c875d17fe120c22451ef85f20c0c6b8810b055d39166f0803f1b1e333271fc0eb114d363e27184eb1b1d378629a853709c613ac6208ccd08e601046fa8d8fa3de0dec2a492209acf4b4c0f84d1d9a5a323e116806304251b1e35a86c698cb35c48f08d20982b14dc29a867c97ff136469c91e11bc11bfe26c8b8b08d612c470446dd89b230548f08bfe8cfb13646c791e11a490cb61148d3683ff2c1c58484b11475044626c8c64821f11e435f84d90dba14dc29a8c650d7e1b7429b8cb10a6a37d4299853109da14bc27481ff1882135c5fe9327198214640ee82e714421a340e684cd067e49dc1818d391a5a34748cd809504ba0b8402880651c7e2ffc0f680330dc21ba435691470d76043c08891a5048201e419680cd0db619f236ec6bf03fe146462082e702322884658847909ae1bfc6478e4500922ff470a929d1a9208740a481a51cae121c6608a211c8a0dbc0ee868d039a359c19f855904ba0b342e5877f0dba1b843a981ef0006112a94ec2e70d1a07341818cc1067e49da8dfc22d237d48a68a286b29c7f08741148bfe8dff1afc0ff851918820b9c08c8cb10d1a1a140e68e3f009205240d2866d0dfe094c13b8227067e0b3428284f70b1216bc2a787910dd6336e17081ec8dff310471f8cb10dfe336a71fcc4108f24a742388c6099b704643468685039a01240a481a5067e19b41668cab8a0a13dc2c746ff9882046423c81c5039a1584914824d1956004c98641ff9882288465884790d7e311c68c8d010a2a17440ff8ccd24521bfa666c4d925c51bfe26b8bfd19ea336c2ac81e10a2a288468085d106de1b7c37f8cdb09ae2ff467a82e70d1a073419f92770606335c0fdc1e104ae07ea0ffc4d717fa33d45108d0106de0b9c34681cd04ee0cfc66d927703c2156417c830319ae14dc11082830dbe1ac40ff4cc18ac209dc65dc09b049932c62398c4099434a746304c9d844e1afa620c4790d7e310464a8cbb199a327465042c986060b2264ec51908de329c020837b0e421cb439486eb0a4e4ce438e8c9c9943334c35f8c950a323284653804119820dea650c3a319a6328426b8479188232ec6668bfd19620db435f8c950a32077464c8cb71c7e329c294931b0f021cb46fbc519044e37da99cc5191932158413b82271a96162a98dc4d708f2310465d8ccd17fa32c434a86850aa6156464e82770b8e162a71fc4d717fa0f346584cc18e521bac11382e103e132ee23c8c4109ae136465d83d1196e0e8c1eb8ca68797135c26c809d079532ee8c88cb09943135c2e885d319764b146504caba53a11dc6304c71874631c25edc4ad17b511e665591691c7e11e466084692635330671f847907e6330298dc3f1194d11e671f846d08f14c4e6ab91e11a3939a62398df488f311c423c4e3f84d2344a59cc283054d224601181488f77015c3dd4269995645a435f93350dc61cb41138519195609a464c8d91199909a634a86850b861afc236826888f30fc41f98dbe84d34c64055827d266a1b84134803903ba135c26c931b078a)) (q (ReplayFast.packedGroup 6 0x93269ec3030f7934ee5a383491649084e27b84f30606084c69cc01d059d34de0f291368f870da43e146ef8bba1bba681c0391a0534d626992829a631a2c92147c18a161f02696c0411b1d1e8617187a09a53144c6ee4d258a3a4532690c42724f1347603492168f7b4b3c3de48158242205237fc5190dfd09d601c82749a13145c8fa4cef86c6379a664c0371991338e06a923699af05d490e4c2582b23092667c03322cd33362d38e328e0b010438247b186d21ec23ccc1dd0f31331e06d92ca993f10d492c4c9989ae44fa647c881083e222a63cc1bd0392040263bc5350a6e4102471cc7711c60d1c42a4c7786920d6c41e4c65851a0a4442c4c5b802e00648eb4c55892a0f2207ec1d901f90bfe30c82fe989705f42524c378d221a2c2f891d6984b081418c4c1583b203640eb4bff82160baa5f8c537040129f653e82db05b23e6253ecf6f05ca41d2530ca6121060b947b84a6185b60b647d84a2da1860b6c8334a1fa182430c32890bc902f0b9c0d54815839a072c91882cc8f5f136406d81d68ecb12c426e475f902a205c28746dd86860d1c532467d86860d1c53045fd8ad6029c26383c88bb7171c11985a5042915462d4850e89db029424c83c88917026c127447d89ae49a223ac03d05ca28621d8c36b0d461dfc1d88c50884b174c15743cba4aa4aca1c6c277018504c617482ca821f32c4237810f19d2146422c8db9021a00f40988c9f18c10cb62f2861085d700f48a781f08263043c2378ce9007a11646dc82eb1b9604c402a832d1b660b7c068432d807a043428c81dd012601541d48c0f00b20cb435986e10f124b42196c09300b2135c5fe8dad06d61a8404a8cc11aa50bae087846f19d20bac6d980550752176c60742eb821e11bc26b84d905d611e463083d1232236b2175c10f08de33a40498131007a09ac63c41319962043c22c8093038a07340948131044e33a46808c83074611d467a8cfb1a0e06ac2768a7c826304c428c803d08b211bc6dc8c61021a327a098c46f19d1043e2fe838d08e63104086832d042e0bac08783cb05d204c21e5c03f0a2e0dec39486cd044e311c1e59300871b338c113832d85d6145c1c68041065a316c1bd87290dd64cd2196c38d00820bac28b810f08e631041bd87290dd607c416882d9084a4cd462a832d17e110961c680410a2e024c1bd87290dd60154390872d0a9e07bc02c829f114d0e361758c4719c6024c02a851708f200dc1bd87210e5a15442a787290d7a1c7c3a586a30bfa043417585f3021e13342128bfb00b231446bf838d114e16640ae847d2536033c3d287af0db61e0c24585d90895109609481c5039a136411683a908d633ec68381a9032228b42128a328bfb0bac28b845918ee11e401b837b0e521bac99a8d008a674acc190d29b0eae1e92175c09305d632c401f851706f61c84396845900aa0c8461283a91a0237dc70d43218a2e0dec390872d0e521af438f86a300aa016411584291c4e386a175ccb106420bac29985fd044e344a2fec5fd0cfa11ac683467d89ae2ff41ea8cf48bfb0bac19082270a6700fc28b837b0e521bac36684d70cfa2ff4293853307961794308866705be17f233ec0930a2e00fc1bd87290dd6043c68981f103de0b649018d9f1b020cb461b45fd99ea0f546834533821a04dc0f8818b198e13b2190ccb105a20bac28b803f021a0dec39486cd0dd604dc0c58321198e17f40f884ec8643344c11381f085d70bac2398c41021a11cc620803f0a2e0dec390872d0e521b3419083cb026e11ac29985fd844e13b2299c0551b210c8628b810f00aa0c0c1748321042e3642276c1931a0d0f2e16a82df19bd0bae175822719c50bae28b805508e63654620410f8a66310423c8c4b19ae116c69c851903ba024c1b580550bfa35242e88d2508e234a4276837b0e3e11b43a5877f1a7a154c17583cb1a8634c40878d091a4117f665885338bfa34a4276851706f61c943cb87290d9a14cc69c867d1a7a11ac6a482e30ba24cb233ec5fd1a52135c26c83d51a6245a48c88d4307e6312a2fec3a308d234f469a83cf1a62320c625916907d6350a299c53308ae34a2299c51709da0dec39287970e521c7c38384d706ee465469084590eca3522276c04119ad0cb6116813084d3108456b41d398a2044639886e88127024c088413585c635c2088c4d91c75024e2768df502221b74019851900aa176c29981350dfe0cb41728093021e19f209ac1d317fe13b46fa85d106de044436e80330452146402a84cd0dc21ba437386e30e961b2c39387970e5a1ec42a7855104d216cc311847118820b9409a45db806614646ee826b0f221bac8b3453389b24cc2276ccb102221b740e98bff06de00cc28c846f04d21ec439486eb05be1bfa233d19d2349074e0e984591be9074e26b8377232a024c23381110dba08a469b86e70f2e0b6c01981d3199e1b8c39686e10e0e174c28c8055099a17f42ff8d3b0c464a842ed87110f0a16cc2a7446788b63102175c5530aaa0f2c698426989b2398a0e9c10d021613b45ff85ef012504c6181832082230e8408883a91bb504461d08cef02220b442dd80550a32089c1338cb303d904461d085bb0d0a107434a85c71a5a04c40e984fd00aa33bc28c8269044e099c08883cb1baa0bac620803d05be14ca175c36d03ba135c26c846717fe) (q (ReplayFast.packedGroup 6 0x452639a815a86d349543de8089229208cc11b92e7063a0da2973c32325a30df4307852ca29349543de8295011213d4279868b0b5a036c21b80ff020632ec0de81d925a228e2898d14902c53d468988f251e360f5c78e46fb9ea21b821b4c6fb06d14b8e14a8af6a5a30d1c19f8aeea59f00cc667805922e14b2e35d8078a563058c8a48626a53b1e248a28d76a50713d427985aca4f301040f84cc399861b82934d1ed0bf9496634586830cdd49568f692438bfa398a91bd2ef0dc91b0e36180ec9aef14ec6bb4e87a20e3d3c1ec90e28f7b485c3de4d159a2a3a1c16c8eaca45300f40f747858c5e1e1261fc68b0d0630fa8f6c29d23d9489e89c90ab0b6e42a2805cad9083e2b8a7edcfdb1d72088474f4fdb8456087c81c4f5ba0163d6c16e8fdaa4430274061521da0023c041ec90129aaf355c80083e51e01485e14e92169f7f3efc809900107aa409290bc299051a2ada74cc06d04213a2674482211d311bb629b93330dda153a74ecd151d39276e2fc89db09c1480e1468b76a3df0a345a751ed85360a344bd51db8c320544270877523a31b4438887a905fe058416e8626a37f1acc03c51b98b6e435a8cac4c90cd145f61d08414a2f3018c030831aa2db18bc3c146f98df20802398c6f30e6245e28b3d16d0b72459a8b6d0290b7640728b3c5b72035401614a89ee9feb3fd41eb9004a2bb0164453514f80623a428a6c0d30f3544fe8fc84e0a26f14dc2a742cb82320b2a885c1cf01f541068dc80789f630ea488c4df589ba18dc8be4d3d825e4afa564c4370205182e1e58b048bfb0a541528958811b023469e8fef1f6209bc6fa852b1ffe1a2c3419041168e19bc3058b0b06d22b241a98a490bfa4052820c68b0c9a0d541ad8d3b161629240bd82e9067937d67d8852b1ffe13d46fa83f11dfd37d62dc901b1bea40561eb90109f631a2c341866b04de3ec45a3865320553ec681586531f613f0630c86289f7f3efc7fe83db1fed3efe1eb83ed201d3ec6137868b0d0619ac7b7c29515f93d4608686a09c8b47542704d6382f60cf26a4c571155534f6046902895f325b454cc34912bd1ef63de8aa705222be23dec2a3052a2a62046c08d1a7a09bc2db84f51ac614ac7f387bd046e08c40318d4906d22c2c564824d014e026c7224d4989e6352410a4d4b86aa2d1a3dec6830d161a545538221254e3ed43de8d4b1a920da45648b0a9a9313d43058d3b05663522731c9691c670a4c57c4d638b6e1a0c345866b168e194c7f94d3d811a3fc2594c35515f9084e109877b86aa0d0c5944411968a0b2614a8afa81f30d2454f408d81f2023413785b709ea1044164852b1ac6182c37d82330ef6355c69e8e331c8f39147fb83df1de539161f883d71ded355e1f183eb1de534f67fc83f11df12b26345928d06a629223bdc68b008634f2164c41109ea1a2c341866b0a5a2d1c32982c91c6640541ef8f511e050b26345901f07a20fac80a8f030ef6012c8c682c91899104620883690c1634ea208c68b0d0619ac69d42c988222b22046c4f51cc603e43458f6f0a56400404682c90df608cc6ab83a92039355e1f28089010e3c046268b278136030a37dc4f709ea13cc6a486a78606122e72382ca859302341b485bb203a0b24205c3a904650b2627b84f504963f4c1648fe30c12084c1aa92e686d32c2c1a18b24811b14ac80085f309ea0c74176860b05d23d946b18fe30b7640746a4810b03c600fc1b484f5164e3efc119840b073e404c804805d011a0f64780408d9c8a122c0468fd30d4e1bec0fd4b2783ea092c7e9832b164e27cc58892a10c321c3c6ab4f99852a28e27b7c37d0a593d46345804b1a7939a61d1852c9bbb10dc2d64d8f837a072407d4d71a1ce442c1ec8f50881713d4279840b0b5934f665d8c4d867e4a340c180c684272c3c1a48b0081f303e42db8213044208ac13784f509e634f42958c4d07c63edc9048e90989b14ac27a8d710c162c2c1a18b251b1e13dc27a868b1a9631326c7cfb71f760f5c7198fb89a7b1a2c34a86830cd62d1c69d86531f823a7469e8d48842709bc55340f99b1e03e42dd82131bb903e627a80f91cc7365412b8cbb1fa5389e01a8057266648a403c421384ae3f4c27a8cbb1b2903e680e84f50d161a0c07c866b0c1614ac54d900104260d0c54f8e271c66404c1ec8cbb1e01391607a8043018538ce345840b0ef60f1a713cfbf1fa60a0c54c421389ee13d43458d4b1fa6084c626c33f1a9205fc626421384262a7c1958fe281f31a2c5558de706922a7c19e80f905d237ba07ccde70d162aac1a48a9f067e4074296902d0caa409423b8e331d3603e40238e269c672aac6f3868b06922a7c19f8e331e02391407389429c8b3c047b2818f144a38ee0ec81a69c6713d465d4e099c122a9a713c09b22b938262bb8ae89beb102c8c64def86aa2a6a6f3caab06922a7c0bd8d7e8c6318c493a4ddd954e363e110822b1b1e3efa6b1c68b1a762d1c6b182e9067a0d6c0bd8a489ae334ec5a38d711a91367e6b18b469b2b09bc1368f009a9713d42798d4a81f33c047b280f9031e289207cd1db069203e48f88a9e9b1f13cc9048e9a9b03076407d4425821610926bfcaab06b628926b8c2e91ac70d545854d578f4a189a35ec0570e3e1ca439091450d7a1cb46b14d4b8422006c1264d498d16350e19d833d0146) (ReplayFast.packedGroup 6 0x23443b89690fba1f6c2d391d7273225749a1937b12c5063626784e1227e1dc40c686aea7330c744ad8353125e30061a1900512bd21de9a38c2d042e0b2404685931c66169c9a680cf084e13843b8873b080e3004398c29309c21dd4437886d15da475c38a88770e613006616831d18024e5e1a99387059238cc046900505264e4235cc4c90d714e461a18aeea00b168c345817b251a0cf40f3824d058240129c3c29314714dfe2d1868b067a0cfc0f482bb049a401601391d685930b2480252698a0e16b292ec68b251a4e3c0d351f7a3ee13727b7c1c706810d7692e83ca85930d74164926925c618642d7808d0d161a0c9c38f6f085613843ba87a90c4e17cc9bf53878d1610ac27091db0eea1c4414a9356a4d30a545764af3809205221aec35d059216bc04692e324d24e443459395270e4b8c21584e10ee2133c2c992c90c2e2bca9cac17b27270acc19e526985920d742d7842b09c21dd43d4808d0d161a0c93484c915e64a6c2f9937d0cd149a69c082c91ede17e494d8af286bb3e6416492e324d20d729c8cf6f271318349c4538b811208d2934d2691ede18349c5538d83ca07a418a52698b5e1ef418e84cf24d21a2c2c98691097a13743ba87710da24e3418b8af30296071c0df81cf0c2e058c9648071270e03ec1a0938f8aca32ea9c6c2b3069e4e1a1aecf99270204bc1ae85f31ba62bca8ead1d50c550d767cc938106ba3dbc9c5c5af011a4e26345868326fd1ee63b187b895e70a545795387852a2bba9c2c089046d4e0e0199171199d4e0614a8aeaa6ff19ac9bec55b0b1515462d58550a4d316bc934525d883a49729bdc4e110ee1dd29bcc2bb06794dde2268c4a90ef1ea40aa85f3253521ce43b88730a1d4dd622684a0a6e7481c59d53718d161a0c335529983d20ddc2f7850ea48f1c549239298a6df2024405850ea6db2204441850ea6d7222c446850e89030adc18b41558c36055434586910eb61c4424046b98c0619b2355c4e10eea1ea43b884cf02a6185c1c2929b227e18a43c186b90a2a193c17186aaa3fb0e748fe536985820cf29b3c5ef08f50e1627087750eb61b4430b8153090648940b08385006201e2240c48124da10fc15485f0a6cb185c3145353a6a625aa9a3d34712cd4d8e07081d6a69712e426d4a9d885a4d0a4f0c09f049902364f0934b011a169c21d915b0a52160454e9361a6c20a3414c8abaa6c32bf41488aaa8e7b335c39e8ce2a6bf2c0c6718b06a6bb054499e535581fe176c9aa935b8022006c0ec80c693c30d644f05359a3c20eaa9aac10301b2176a554caa905222bea750c22704323a824f0d34b011a169c21d915b0a522a74046934b22b614a421d89e10b4e13cc9118af1269e2aa2175c10d05d54d461ad8a46a4eb18bc93a534fa69e4d524f0d34b011a169c21d915b0a52278454ec0890756478411949e1811a169c4f08af1153a379e552829115ed2bc69a8829115e127864f0829113dd2a76326868b09c21dd41aa83490e224d5c1488a9f1bce2a6c54e833ca6ab406c10c9046a6a32a9420f8aa0a3cf48248f34af195e2107c57b534f844e08847dd4fbd8456087c1128fbca6974d2c9a7935512cd4d3e046934b269e4d44146896f06b24d644bf53518b4e1a2c4b0895912b64d0c27087710e7648d467183ad12ca4d449acc581187d4d464b68af906b6061c9a8892ea69f4d2c0468351269d4d561468978a69f169c341896112b2259c9a184e10ee20d541a9873b12da24bc6718581231625929a5c29b269e02349a49359269616041499354a6b34d4c9a3842d09c21dd4388868b05264d5e575834906b62bbc51c817b067a0aa4159931915d94d5661f8aeaa69f0a6c9a7935385262bea9a8c4c5094d4d3e04685a7269e4d04147842d268d4d3e14d808d268e13843ba87730f521e749a7835526960a4c9a85207898e481a9a8c5a70d06164c57883531a4228e41d7918b15e94d3e2b68581269617e425c86270cea19629a6c29315e14d2e1498afca6930a4c4f7534785262bda4d0c9a5083e26824bac975083e25e29a2c93b083e24e29a1c961083e259a6aacd550c4d4d06216842316d54cfe1d48236a67b47e426d4c2d985a4cf414c829112b14cf66168943051a2512616c2a1053630b2993c4a7256b11542545223a4123a641d54e9d82a21b443d4816304563f0269ed223253129865308d3d256a40aa68acd151d394ad616e82e51fc11cc63988d76a4eb186c93a92b4811b02343de4e6385660bd2046d327011917f62c880ec811b17f404680891cc54cee5a3835b14914ce6264866ca6630c7417b45fd8bfa1ef2996c31d04614ca6094847a8bfb17f4993d32723d917f62fe932781120232990c2b323754c6e159931b2375480e901822b044e3a5298dc1c706352a7615482b3153a4c660a882fea6270aa417f5203a03608947694f5b82a2058269eca611ec529f653e8f5a95ff2bfc1a98a3c86d30d6c58e408d8f7a495427a84f30b5a036c0468529046e08cc9898369086e0eac081839103b2085418e829d240647bc1468b7d14b234f45b85313886e036c08181d9262627ec59f8a4907560e4410a8b35063a2d1469e8b0aa6274b8c1d58391042a0c741649005052a28e45758d3d15e54c364f7829513f50da614e828d140d0236046826706d14c0694e8df0a5df0164973d0411be1))))) (q (q (q (ReplayFast.packedGroup 6 0x4272589ca83150e29c454884d324e929065e68bd309662902586c68b0d22142c2f8845100552bfe5548afb949e0d6c5a94a6795f6299c1a38b8695f70d4c1a18a7695e314049344aa995520a54564c35306aa2972554c35306aa2a524f7c6970d161a5434189ee953b0a545a64a4388d619ba520cbcd17862e9c5d98619080d27de34b869513eb026404b81d6929b10b420f894c93df46f410a49738ee21372497c199018d176e11b831d0bb5228e0de8b0c912f071c18b4895a526085243dc451024d0a6e0aa828d053521be234866c8d73099c12b8fca853721bc046829b112a29649be86b90fc31a2c34186f48d730a6c437815506b22dfa164c4b909b90a6e3f0829b112a168c0aa808d06a20d14164887b112e07642649241197646d2164c68b0d061ae41644897914622848eb42c9949e0b24529489586ae055243dc8311066475a43bc1bf10ed1f862d1829b011a21ea14dc155053622540aa91ed011a1f843ef91d706a225bc164834512e522561468154911b180c2f8487981b6022456447bf896205b43df487386ee4af4482486f853a0552405c56524a12026046937c89bf12ec26f47b98576358a3b1c4c526ed1d6626181888db3054430c91d08c63138430b932e891f13fc28285ac880f135466b86370f710bfe9c3892e8593168c34582bb1edd0556164808d0d161a0c203815513f627bc404880b13f2168c8eb82ff13a21ae443d42ff8b4e27d4404880b23ae1a2c1ad89f713f9055620382c9011a05545a28aa905fe292c2d38b2f16822bec345937f16de13843b8873b246a338c1d6937285ff2bec2d38b2f1682225444b91d70d160d6c5a484bb083e13743b8873b246a338c1d68c0116750556164808d0d161a0c0aa8631167e2bdc445888d1bce475c17f86b9148d120618e848085ff169c59580d5111622348eb868b0d060d4c58486050eb22c640a8866d0b4e2cac26a888d111612ac2618b3702da0ebc36c86d70ec61c4424782ff087e0aa461b4759911622348eb86050b4e2cac348831d056e120461b81c7166610fc22691bb25662cdc5918759096a1d8c66b47dd89864612318c1550d161a0c31887dd0c1a4ce23eec63102aa101c04687dd0b4616945208a4310de180c43991db10f121be2d385a303b21a2c341866b23ba16f443792872481290e2d38683083a2bc404493549483055431887dd0b4a168c046868b0d061324520860310e60d0c802866f10fa21fc8f24a418992221634586830cd921be27087710e7621bc9af8aea90df4e441a18b21149a2c7a3eec08d0d161a0c9be86f5899219ba318c155011a18c444287dd0b4e21bc37a8a3d1482107c9bd8a428deb172c30685a705a219343458683068e19b425584c309ba1dd43b886d10e221ea439d8a9d02a218647e0816105fe189c28a810b05621bd42ff4a9d95da2c4c58b8a4d883e338a437c5a50b4e168c9b6887902a221bc8eb886d105a323c06a818c90df21bc41780d5083e0632522c2bb173928fe25d84dc910b023434586830d224e643ee860d110a0adc2f8866d1477118417a48858b4a169c2d1936d23ae21bc41780d5083e22140a9818c8fbb02349c4463182aa0b24046868b0d061f74191863115fe054451d86030cda12ac26e87750da21c4474e816102c64a8417f807103ea0b5411a8a9a947716942d18873147e16942d1887323ae0d4c41647dd82aa0b2404686310fba1e163c28a3b068e2c023eec5a50b461a2c9ab88730fba28fe1a9882e8fbb1a5c34586950d22475c8a981e703d21f723c2c353068628fa318ca4906a62c2a0aac2c9011a055459f8b4306ba18c49a6873186922c8a318cb4306aa2c221aed3511685055620382c9011a05540ec8d9f028a0d749bf8d3a86bb05ec92e415586ba0b24046933b0b46169c9ba8155163a293457e8b3102a2035454e4155899e164c1ad8a3d105e20b40a8861923ae055415482bb05fe18c451f4155905a20bc8eb86070b2630dc521844d02aa1e14522435d85920234345835d1b3e05149ca8d3b0b4616949cb93610e620c7415b860705e54e5e34893990d164e549cb834910fd4e66436938d063a31929cbc68b272a051404691d7056e181c1a482f315de0c741488a9e9b3f101c164808d1b3e4dfe2d1887a862b0c5c18a815904210d7620382c9011a1a4499d85a30b4e16949ba835d26c2293457e8b310e620c7406a848102962a7654e818c86bb0234345869106b628e4417882d0522475c51282b70c0e0c742f88481148610fc0df81cf06b94dd69ba8b0f06a629329bac35b06aa28ea9abc2c11a8521ee21d887aa69b05ec9bf4f6fa6fe0cec719c183049927de25d841f09b61dc439d8ce3246a27dc1d68c0189864dd257cc1cf02052a7620e887b8b1e171243cc87b10f2475a43bc1cf02011f767b7831a8e63226444d850e880f0b240468c2d268e4d4c9a48877080e25a42d3873112ba4d0c92347318b4e2a744ac85a712c203543ed87dd23ae1a2c34186910e6224bc600900512b62be430293388e630d4c0c6895b02961202203d353269221dc9a38c2d042e0b2404685931c66169c9a680cf084e13843b8873b080e1cc4348938d26924d1c1648e330b4e4d3421384e10eea1c44046868b272e0a4c4378aeb26ae2bf48eb8481056e18140a582f3025244fa9a4d349122d21de9a38c2d0592) (ReplayFast.packedGroup 6 0x4e1c3fc842d16761fec18e92e5016e02fc34582a5052622bc1a18b6502f64a3419e934d0102494a59dc9b116b91fe614d8a4307222cec18e939f1a7a1fec1a180b7017e1a5c34586950d0645ec3fc8e7d134d45ee05b80bf0d2e1a2c34a8683052a449c3ef8e7d82f64a348da8277269a494c33781a322f537d63ce86589a7b0d549cb4b3b8536290c1c893870ffa1fec267868b0d06164c191899b0c3226c49cc93a3052a0b2420f89af0b5216ac59d82770b0e4a3428789a70c0a19b48ee8b5f895637d44de4b3b8d1630fc9cd42c9899e4e5c1648e7d16761dc2521ca4316be0c749728bc9854a2e06149835314b12d7e52183910ffa4e1c5ae842d13612d761528b5c94870e44521831d14b74dcc14a938894870e443fe93870646266c0a889b114131c649cc8b9d052a01c449e8163097647da4dfd39d12f526c669e871492534ea43ff47fd8ffa26341c8829b125227241aa899d0b0a290a4bec3a90b8924fe1498a5a92531ff44c6839105361a2c341897d125227242d389b125220d544e68585231619bc4df84ab19c61cfe39f84da92530e4449f87fd06a626323fec3910ffa282449447fd87220a6c4e485a70b4a02ac34887fd11664ea49398b41133a2d7c11b823100e2010c03182151bce2f2405b927b0d852d7e3fe83911392169c18e8b8117920a6c1c889c9275222cc5a0899d0b4e49cc05584e10eea1dc43bb87110e0216440768071046607d45af829317630d245b34b5f8d16164c0bd928d067a08e4154828b165e2d7a5c0c29b072227249d488b3168226742d3927301561c6493d8b9d00e22f24361c6c309b526761498b808ffb0e4414d89c90b4a1ffc4be87fd168227344ce82370462018c10a889713530d244d4499d85361ffc3fe8b41139a169c4d880d5099e1a2c18e899d02a24ec494884b909b61dc439d86af19c6059c4df834913522914946833d23ae09dc1748e6917612d063458b410b0a30fc8eb53b1927e0d6c4e653af850640d29d6d31515e54eae14a8930912f1a2c34882b3112e0cf29d0c6d32495266e9d0899a92674eac1aa835b12654eae4a08353131d274e14989d306b6282a9d4c293116922ce14988b2a74f1fd43fb91d6a74b0a4c40753a3852a1fe25aec29316b94e8614a8970a73f4e7c4b752e5854a4b929cfc29513154e769cb829506b624f29cdd39104f54e66215897aa72f25fc14a89caa723079c6a287b90a1d4dce498835312dd2dc65b88977a72225da5becb7d26e52dc61498b7096fb0a945be4b71854a2dc29b9d37313854e4614a89b6a23f0a4c5024b7985262de2504c29314112df61498b769393272488f829316f9272688f89c8a70f4e1c152829512314e264c5835312794e1e4938293140d4dfe9bb829315922d329bbc98906a624ea9b9c29512f14db698a87190182056c4fb5351802e009406052698e322e727a0c5bb0f251c660088718872302241c84bdb835a11b40d34bcb8276069a5dbd22f03d92ec62c185c49677193c3c14b2387aa0fbc7a042a780ba0a9a589c2b30de12c36293858895ff181415b82f0950308b41919141063529be18b822d0635286e0518d9e93af16e488d488d911a2bfa2edc37324d10e46591855b0536094c34583910b4e16142c185bd01fe228c05e8cc1231a0cfc11981f503ca08dc45185a701c6085c34586830b2647841d5837108de11a422b84a7186e44ac18185db00a2286c4eb8b13068e0d6c5de49d78d16129c54089d70eea2a2c26e49d7883e1c4458689d7254229ba586c35b068e2ec2540c41f15020d6c5e54a1b94362a2c58984b5068e0d6c5db4affa4f62f8250dced120324e0c887488da4f62f6a1c8cb230ab62cec2d6935111461a2c59180ff19820a6c19f80b5017a020c2ad8a1b161a0dcc1c8823704660794895802b15fe1624446855095ff161c57f8a66a6bf41f4169901e961b49a411b823307560c8c0f2912b0a5211bc1028b0d0aa14d5622c84a494374d4459180ff14360e445ce4a3b8cce28ea50dc0db0ab610545fe8a1b0b1214a41d54a1b8d161a0c2618a1aa6a32c8c2ad8437167616b2597c15105f52c8e11b829b165e03fc05a80bd22b6228c9a88b2306464d349aa5357a69a09ea9aac68b067e299a9a8c29b165e03fc59180bd22b6290c57f534da36a4cee1818232a67301644539090a65f0f647c852a5852a2dea928d2531a76367a521c68b0d06290c3354b2fa2b610dc14d86970d161a543418b2e9647456c34b868b0d2a1a0c5ce8233003646f40368b2311460eac34186970d2a1a2c8de829b24a209ea943d2870b7616dc76a52879da616e476e525186fa4942591c29b086e2c8a93acd9f04f549a61ba8af124bb036c20a525183ca15946cf91b50b5a0acc15d912f0aa12bfe14a8afea3a30364037488d8d161a44228888ca36b1a2c19e8d9ea2a714d4694510b80b2401601991729edf00cc8b881ea9d3b01a44f74a89897612b45444ba98c2e18645d44de7984a4a926cfc56504a134966928cce9ac7076405e80fa9a77008c1664c8f837e442a600c0d902b201ba5d3c01f00360044102914100dd2e761198237063a27ba5c3c68b0d06180c3354b6f943a0a545024b418c0a47323e0cc250f8129ee1a1835306aa29ea57cc1bf15f12cee29f8232965f08cc8de8b238b5a159413d4b21951a0a5452b4b1787ae)) (q (ReplayFast.packedGroup 6 0x22ae1c8831d112e24da2c8c29b003e09e40f38281072227245be93870dea1f844d887930b7610b45be87fb137e24f42c3841f068e26bc4d385910aa11fd630282f48deb2d744cd45918d161a0c302866d0d220aec51d85f080430a4c505401f803e0e44010911f1249008614d85910042161437a470191561fd237ac91d0d061a2c37a80218722007c14d891d080e008405b80bf0e022714564829306aa2dea4e2c9c5138d1c0618e8a5a80430e4400f829b123a101c2c880b7017e1a2c010870104ee16142c1928d0fc2290404088ab005604ec52148ab852622aa521d1d70056181c15e82f49483271c1a489a48e0300844be8590880f1fdc14988ac80430e4400f829b123a26cc2c885a30b4e46340c585af042e1a2c2c9823303ea27bc74e80670e02008413b8585251a1f841688407148618640a892a10e261c3c3ae86d30f4a058c0b086290c4e290403a851509064acc4cccdf122ae1b343c84407935a271c4cc89bb080e2692010c591053624742d185a500421f82564c293169900863458b9d04f6008496893909503033c0668b6a94870a4c5ad49c586aa26224d9cb791389268602180c09243026c13d491d8b220a6c4d085850b8a0ea414d85911342161449083910fc2076c4ca89f7123a03024d0c01f12420e449bf4921872224842c8801f05364d4438c8b9d008603040138b41131d101e30c84b3080d263e1498a5706b62dea490c3910536263c2c885851242007c9bb4995846e0c24119492184f6026c4908d9e926f0d241ad8936931f007c1c8893b92760d6c4e3493188462f1a3c9c1510f263f040fa87ad274208ca490c7190d162e7402180c101360a2a3fec2df1f551f861918a428d570c7499682070a1e0adc355477785262dfa2c8c391003e2df2145c099067d057e2ad858881db107c4d9401f82be169c00f842d051602ac27087770b2203b403882368ce70a4c5648afa8bfb0a4c2fe835506862da22fecb4b06922d4a145c0ab0ffa057c2d3801f09c21ddc2c880ed00e20a6c14586730156169c27087770b2203b4038823303ca168c8c6831d173a44bc0338b410bf91c0634b868b0d2a05f425381a303ad17f605584e10eee1644076807104663a743ba87a90ee2133c2c982930bfa18644d887830c4e193c50545fd8d161a542c98b6116ae0d246908b55075e05ec9478b590346129a145c0ab02be169c00f84e10eee164407680710722076c14d86970d2a08cc1458323040a0c244fb80e103ae059c2fe87e10b0a1c023f0c5a7015613843bb859101da1f8448ec68b239a2e1c3048c5a8fc3059c380c0e509c21dc4267829313a61abc564815d09be293a2fec39103b602ac0af85a7003e13843bb859101da01c4119828b06460c244fb80c0851702ac0af85a7003e13843bb859101da01c43f040ed81da17f406780cd1401007e0af85a707220a6c345801f051610742e282770b0a08dc02189210b4e1a2c0608099067e21ea355c60705e10a2e49883910536007c14580bf016e1aac348829b016e02fc00f8e4114861f04118806303ea057c2d383910e0216144be470189c21dc438080bf0d16164c3f1817b251a0cf413b9251123a3092498c01f046d1f8e3f18913931e0d244c046ab94b608dc3ea80710d550a2e00f815f0b4e0e4414d8593122624cc2c2823103ea0a2a489c71903b639045ce80710086030401389f71682052c91287f992560d6c489401f8722057c2d3801f053610742e2858504ee1a2c3fc8921a51a21ee20f89a1069226ca3fcc1db124224ca3f1c355068626aa00fc01f053624c405b80bf02be16942d183910d2219cc04087f90b0a160c3f1887b12731f9448ec35510051f8e3f18355100121ee1918a8100560b0c28747f982be24c400f897d0ce51aae94b87f08ce70c8c14d80b702be169c2d285a3072208cc8958309040a038435585bd0b0619cc3f3c37306e20eaa339c1e5016e02fc34b8695005619cc287817710f51aae05b86ab02f649d2355c0b726ad007e14d8931016e02fc0af85a50b461ff41c8831d09c21dd43d4801f010225f42c187e90d561f4c4d887e68fd31fa44d887d48d5700ac28782bd02760bd42f98627253618644ca401f863a169c10b8b9d1272008400f858323ae1fe42e5859326f62474355899292732e7401085a30b4a1a2c2e2939b04f635140bd833d05d239a2498c39103b62f244988071008603044fb814b244a244c1a9891a92632f241c8829b02be0c8c0ed85a70b2608cc0fa830913ee0304025828b0b7a4d62145c4e10ee21c0461284e10ee21c041a98931051624e2612c96f13060a2e06a828b047209ea5e4c39103b6248618e87e100864db23fcc921136226523f0c39124d117f627092250eee06dc2fe415f8ffa0e4414d8691270e1fec3fc8e410fc2057c9728bc9017e02dc216924716ba30948a0802b062e0afc152829306862d920afce41270e1fec34b86950d2208dc1188a4300e2010c6f380b70132025c21681db09c2075c3ba814b061a1b440af8a0982520bba3f0c7f91c820e443fd829b0d22282405f80b714b64e7c69e8a430f82450418c82070fc239f62ad8b3b8b0e143a52dce410d22379c5214a098ff20e449c381db14b61a445218c251c821fec5ce931500e2010c01589f7029628249124a43846e08c403189ee8ff30a6c52187fd0722) (ReplayFast.packedGroup 6 0xc9498d860d0d2e1a2c34a868303ae27dc18d81210cda06743ac45db939a176c528c43b01fd280614882a314b20d1c5b249cd8d161a0c4e68a0094870d1c5dd4a0394060c9229fc53f041d28ee53883471741286e14882a316ed27362ad89cd0bb603fc21b880910dd2806306866a939b28042ed82810c1a286c4e683910bb61a44647855b086e202418c8a3b0d161a0c17b866d025212ac5218a4526ba2192522c9eb052a278a521caaf052a2b3a51dc5db14d1286e50085db0502156c2ed80ff086e20246c78a1b05ce38ec40483910d220c9498d88b09437176c64783910d222462505c519140b01644064a0385d20c6a500c3910f791bbe19586ee93a7478c64d49cd81fe176e14d85db138b10ec5a849b39d5e26c61eb8eb292770a0c49d45db8c1a176a437cfbd1d423a222edc5db26e11ece34586830f65202629f85ac8bb7183440485db10de14fc2ad8ddc93571c342928041243d26964d28324933f1484815486f933e1834345868310dd267e1c8899f0c1a176c40449a985d246d413d45db8bb61a2c341866d0cd602d405d839108da0bdc17a832503d20ad48a082b724264aec73e853d00dd269e17b89a586060bd24cfc53f2445267628e85172051266e1e683e32025263e28c851f0a4a438a4bbc53f042124fe80e83d7201924ee1118e2690f7086c43d49398ba617fa495c46d0cd91c2e00a870a924b17442ff4923851a2aca458c8b1052a247e5138347156122c656983471469219657182951569217642e82a3052222c242ec865052a217248cc31b0649227e34586830cd630fc30291d6912f16a48c3925c90f7015c406c03322e207c23f4c03d1d011f8e28f81f08bb72bc421b85da8fc310ac54447018e0229241a28a7685fb186417e47d38c1a1ece336877788da0bda380c357068e2c92339d1d91c6646ea334c66906920d6c53a4669977a0d1c54842a78a760a9a2fec5fd06920d6c53c45fd952e0d1c5e045a38a4e0cb22c8c3d92139120675e80e71e4d0b26722929a82971a5c34a856504a2286c04f81d682470a943bb40ed898619a2010cf4302461ecc1f983ef2199007e14d85910592169c2d285a3127e16142c180ed003e00844bb80cf274a1a2c2c98293101a28149a0850f0972136c3b8873b080a0ebc3b18a02803f03b414d82c9127e160c2c285910b4a168c1c8868b0526007c20387011276143c0a583551591052e3dc834916c5007e076829b059224fc1498585003e17f43f088b906aa227200fc0ed05360b2449f85a705264d042c185850b2216942d1801f07221a2c34882790ff219cc27089b10eea1b443e98d9f0036009c5ce850f00e2058c0a58897069212045aa47d38d161ee49ca889f23ad19ce49486730a1e1ee45d840ed85360b2449f85830b0a16442d385a50b460e4434580ed125624943ea8919123e1f4c25c841f0a1e136c3b8873b19c61d8c49147e185360b242c185910b4a168c00f868b02f60cf43fc850f05821f82076c39105920a6c2c880ed127e16142c1801f0d161f8c0bd833d0ff21f84160893923ad03b614d82c9127e160c2c285910b4e16942d1801f07221a2c3fc80ed0fd21a2c4c7850f0f7221ea4c7c41f0fdd03b614d801f0b221fe413c82c9127e160c2c28391131e03b434587e9938e4e9c1a487b9134903b62c185850b4e16942d1869109c226c43ba86d10fd2367c00d8027173a143c038816302961204076834913211fa634587b9272a1fa48eb498f85361fe42d285a30d1624a4339850f0f7226a22c8c59105360b242c2893e92ef0a4c500493f803e0a0414d4935a3563c7c0738eb4912f052c0a8848112691fe60f382788ce726744e6420380ba080a2c8c3910b2219cc49945918b221fe444b893e928302b4361493f852624fc1ad834914a524fe52e8937868e2da244bc897126e263a49dc29316f524de21689d3136224d4149835b14a124d61498b608ff31fe41c888ab926e22aa459ce1704f922ae4d5834712811fe62c882c90b4e0e4444b893b0ff203b41ad9345136224d2076c0ed1362267a44bc31d112d16461648591127e26744558293069e2d9a455c391136624fc4ce84bd116624a414d85a50b46007c34582810b7a160c216850f015a29142658f468b230e449d842c9803e1644164868b0d0613243368473035d1aae0a9913125350b2616482a50eee1aac1aa92e48d570e4414d801f16fa1aac13c8e170502156c128809f0036057c9418b9d075245f2355c59107224e1c4e482c90d1605ec9ca833d0dea0aa40a889b1263203ac93e42c98b220b241c89387003e1a0c4e4868b099206bc33681290be6374c4bb42c987220b2469e939e85930e4414d8591270e1fec4e4801f050209e40f382c90b0e1aac37a8b7d099e1fec34586830b261864455899b0c0a1ee48ee866d16be269a4cdc5511a5e26c2164c591072227245be93970d160b249ca899b0692269a4dfc145035d266e34582c9272a4e5c1a49126923b13dc0af42c98b261bd430c82c8915710ac4d84591937e0e44455829b003e16443fd899b123a2e0497249bf854a22aa4cdc8ab054a1ddc149835b14b122ae1c887fb0b22007c14d88ab123a266c49e839106a64e7a4cdc3910b2222ac14d801f0ff624749cf835327552476348831d05024e34355c55b0b0e1aaa455c3910b224e5c4558355273d))) (q (q (ReplayFast.packedGroup 6 0x35140fb8b770dde4bf45c08d050a1e15046a346ef898638d22f3c4cd18d22f9463d855f0b16163c34e864d0cbe1d0437785e70d36202c627825702a9179e2e585e70bd231d462982d719a217fc3a9879e8e831a745f284cd0b4a1a6c2a08be70832028426183c88ddf0dd48e4850f189e00940f48c55188a314c63a804104ba1bba39bc09d231a2db4061443398c60e845f7434d9b920d3462f8d6519cd0d360638515069a094c67382e10b76089c3a281ed0e8e30321a6c26b018e10741a6858b0b1e1a74219915f09aa1344267918d14d22f12219c5af09aa133c06280e308661d043a4872b0dd633046a883bd1b5646c40218049181a339c6578ca4877b135426880950ab20ef21a6c4d509a2133c2a9855d0abe15846d58d51012a0ef439b8743069a34f4062434d966629a41a64b3389a2134c2678bcc869b4a3426984cf17662ccc1a68bd297f3038c219447589fa162a207c457184509ae2078511018e11d466285b509aa133c1d3826b17f203ac640843284d716d4113826b0e8a336c37086a3070e304e1cc8c128e8b135426780eb0e8a333a662c52909aa133c68885bb074e336461a4c818e821a8c1c3839919d911d62078475190214a41f58e5a88eb103c68585291cb613d40638d8503160f9c1e88e491c0e4bf40d28e39198a194c23a4d85881e012c68585291cb6031c26a84cf0b7209ac6c280c101c610cc3a486eb0f3233141f384771c91361604e83d11c0d359626a84cf0b764cd407487448e8f1b84351838707423692207c40f1b86103c063874719cd34b6184815a8e8f144426a84cf0b76089c3a392e11b4a0e846068cd981d610cc3a486eb05c21bfa3a3c5bb09aa133c3c4878f0d461d1c1c384331b4a03ac1d08c0c881f031c66c840f1a59357e1f18e4e9a5b14441f08d050082351471a845b197e0b946964d478082378c1c38cc10e6638446af4caf85ca1bfa5f3c4d509a6133c5e1440f87ca32bc66c80c70a2231146a38d4519a200b401a803f0e9a1c241c383cd09f613e427a84cd17ce2fe46498ced19e601940d2809d231a00ac08a840e9a8f32bc22a8cfe995f3364063852d07ca0b8465782530a2222c269ec0e30b7610ca657c3cd0a2201046a284f51a7a16346a38d65018a069465782e5008234b669680d09acb14440208d4508aa31d26a3c5af0a22010426a84cf01c6351a69ec3cd0082144426a84cf1a7a038c2dd8d4788661d0c390837a9a7b34f463484c9018934f628880411a8a13d469e8c75092a0b845dd8c4f04ba22c269ed2fd230e32640624caf995e4bf465c4cd9818e14441f283e1079a336469e8d4586f6464c6684d3d89ea32047248e0725fa38e266cc0411a15103e0219187081e027424c81d701e60302668c5d109a2134c2224c8d813a00aa063c0c719a213442698cd91b9e00fc1f283e107c60f346468e551cce384c2af92fd1c86043422387510e4a0dec28b8e6099b339840638cd108ae390c66c872f0ea23472697c097013a105a1c3c4d509a60e1a68ec4d109a604342234cd989a60e9c1cc8c3b25b237ca08dc11b0055322e35192d897db01641c4421b8dd6333a063c0c708e2373a063cd170a4a2fb461d821b1be601641f283e1079a323472a8e130092069404e8225018d086e68b8bed1876086c6a3806d06e60794020852507ca0f841f183cd191a39547338e130092069404e8bfd236200ac24a825304ee04647218d650dde36125f6cbed07ca32325f6c0451a2e2fb426683e107c60f3472a8e671c2606942af809d231a470c06080db04a603cc39a8af305a226aa3a2c4330e8a1b9210dc5250436015c71f42af8bba0aba62dc01d040a0b1a11fc525047d30fe0178078818f00cc06380c104a6038c8b94c2589c2496c2414bcb8ca6146c2bc4bc98afa48525e0c5610b1d2eee0538c8a976302342e34015802a33625d0d12304292e765ce82e505b63db25cecf5905ba3f625c3cfad1f220f547d04b818bd6179c34d45df8bc2177c34d4b3b8afe2cea5bcc0ab034d2dde34e863b0d3618f48c34b6d8b4e10e45b5c69d0b8d2d865b08ab70526254a5b3c5410d352d8e972939e96c30a9414a894496bf086481c4b5d8382072405e8e3b1796050495d4b5b8ace0f0a5acc4c90ce12d5e345867f0b852d56055827e827312ac26e410f821e1afa099c139000604ca5a6c1dd0436015c69181ea968301642db851304564b9a0dac1b508092bee5138295146928ae1a48a2a95e314a42c44ac9814e385c951802a951f0d2454a4a1b97ae2f7c25b8a8c90cb286c43244758a4611d23d0c51b0f4129e608e8d1c901309148e045658aca20224cec52513391bfe01986fe84eb147c13a47638c821d8a3dcc6430f7129a631e920694b7151474c43b18a6a0ec2521c66705ed280e5018a4307c60fac78d4a439e3e0fc48454a03a15642441f28f2493530f4484443918c1a0e423d9ca43151d0e461c887b28eb30fbc1f08f1e8bb703d42e243918722176c3ac8a010d161a4414d8585239a09ec1408a030136071c4d44a0180c625da4fbc3d51e79273677c83cd1ded22c602093028eb327342ed83a90eb221dc63c83910d220c9498d831b05ce38ec50088b0939b176c03f839112ed09a6805842b04d124ae1488b6c8eb30e442ed80ef01e601fc4bb868b0d060c943068759060a24ac17a47598d22) (ReplayFast.packedGroup 6 0x36a40fa83db07a236ec6d781a5123e13bc119423d87be31720fecd8706c600246e381fd23664bac62e83df1b5107f60048dc71a9e26d412d836315de1a3c343834906562bf46b593050cd500261b181c3039600249748d4f136a095c5778d8706860cac1a38aeb1ad628e4173800b96f20992004c36319ca00244da856104ee094462e8d8700160b4417082d31c45002e6728039004626d40e8821904a607ac37086e90dc61bac36586c10e5a002c6b581fd047a062c0ca8dbb0e0e008c00983631c2e36a41b6814905da11846e68db50a46174c0fcc11303f20aba11ecce500720d8c4da8e171b5202440e8821901620a5c6e08261226d07f61b189b51c2e36a404882531946063c14980b080170d8c1b292f7260a0ab46da8dcd1992328a004cce504a60d8c0058d4f1c2e158413b8da904a231741b6809103fa00246c341fd8072074410c825306c6070c65191cf05be063c0f58a5306922a0c52e82a50b0a2962004cc5d0072008c0e88219055a35ac169823d03d6175c3708009228a07f2156c36306ca0b9c163423d98ba00e40e8821906c60b4c0f586e1228a1c1c1568b4b047a0bb42e98dcc855b074410c803905a607ac37091451aee368c1568b4d18162954541c6e90d820d1c058423d83a20ac40048bf11b81002e0e88ce50432094c1b1823904f202ac13281f71ad60cac1698b4b1b0e0bb46e685230ba607b437091470e0e002c11e4a5581d20e7c6d749b5a61e074240ac33510291d0e3a18d069163039c5a047438d7e146464e8743116216ec71048f588562caa458cc9d0d7e26d447a8dbf04ce13641d2843d1856038c4589382936b26d428c86be936b16bc64e86bf0e871d0c47a8dbf1906380c13380550a9e1e243c886a30dd607bc667800118560e6c6f2878b07f60e8c71048f5936a16bc47a8c2b0a4a099c35f8c9d00aa32cc66749b591ea30ac458852500821d0c13384d9136a388421e80e3044a45ca4dac4d709b20f344da48f58a4a01043a1826709ae136435f8c9d00aa07bc371872d0a9e16bc47a8a1589b203d421e48f591ea26d68c88e0291eb0f34710474391ea36fc3a1852308de395a3a1cc7d08f21d0c28148f598fa0f6470183f122d23942458c4d900ae01646e247498a46359c4924743821a042c6bd8a211c6d1be62e8844a89d314a497a44e580960302271c08f09d2139427186f9048113a60f786450dc213a48a382408c8b330c0f745c193d628d40978ac68a57076405e81ac88c7475c2e3418596ba46ba0c0c185030106e60218c8c802f2f9c00b81b9166619fc237845908d64af462587430cc2133c334440d852a29520dcc01709a2134c267841d179a23dc47a88b103722f4c301863d0c12154493383bf0a1e1d2426784d3002e06e45e984d1179a22c431e81c926a906e626984cf0b822f3c32688b109a22f3400b841d085e26d406d840d0372118c322440d899e134c45885c115062f3c2b88a150c9a23d447b84d1179a005c26683bf081a2c343a18beb0a56177c2874a83899e134c5e7842f136a036c2b8864d09a22f3400b841d24ba10641df868b161a1d0c7278463097e312c5414a15899e134c20e85ab085e26d41c787468b8322c426784d311ea23dc2688bcd002e10742d385c106b62a0c3b1817d142a2ddc0a281ab0b4e10740e0874896ef169c2e087630c9a184250ac6410a1e0efc25348b189a6133c2688bcd098a2a0c261835b17a5178e2f085e31895202e0c386490679170629385c08e87202c3a1474592a210bc57147439abe36f2322c41d082e19143a285a702be1d0a405c3e107ce3722219c3750a4e10ca3a2c0170a4e14ac32287439c1a0f346e4464587a20f8c6d54181830200aa135c413082a1a2c93141b98942128c3459264818f061c90c40178e8a005c13580c709aa134426984cf083a23dc5e68bc311ea06e43458551089a1d0c25481c9082906e626984cf17a2285426a8bc30e8a005c20e8417038206e2320c6410c8a143a3a9c5a7082d1d165f384d1099e134c5e683bf11ea1d141ba801704d6107450a8bd1037206f40e091850aa2143c3a4c38f083106e626984cf083a06e403880eb241626d23a3c0db08311d1600b80c7166612543a184d509a637a471c8747074e370c2908d4519a200043a247479c721d0c6f484d509a630bc02c8cd10e8b306c1c4474387320e846178dc31c721d0601a87378a42351233dc0a5079106e633d81b92295005e20e80170b6a15b426984cf0b8a2f3a1a6c04b013a030200bc34d002d1bbe2ae855f094110ce2af850e869b031c1a6839908d2115c6f18e35070e306c668434d818e14541cc83a708e2115c1a68cd10e9a1c241c38c131952103e0188134869b103c6ef8cb9070e1ccc3758caf19fd005e1a68017018e14542198d4519a200d43a68c350e120e1c1d08dec88670f8471e84551c9d005e0638515002e0f3437783e507c210cc04e873704a61d0c3a08d048e87157c12992fd19fe1d0617088b08e6f145426a84cf1a8a33440168041007e1d346828c930e8606942dd8bf9018110ce28a8c7b08aa31d46a28cd1006a1d342198709070d1bbe1298cf30bcf0b844d54017818e1454135841d07ca0f841e685e7002e380428a86ef08aa37f2377cd45008233ca00bc515099a0dd42af8bfd231a162c2c785a70d3a1cdc00b802d0092)) (q (ReplayFast.packedGroup 6 0x314460d83b1083e0fd2144c5d50bea189a0b8d3251191014e388875b05a24acc029816102a22322029c4cf06e20ddc094803108f612ac26e87710efa014c08481370d8a1c1c0b888f302ea2324100c6192632328c313417186ce0dd41bb80c7098a20fc3e3883b02e24c7c95040538ec212ac018837506ee124447980c7098a20fc494883b259218a498c86db25420a24298810b00a6088c10081370d961bca06ac4931046244443984ab09ba1dd43b886d10eb61ea44448857098a241406a8857028a12c4168817511ca23f495988b911a60acc179831d02c64d94115886a917312c49228fc10bba0584449c0310a2a2862444c37506ee22240b6816b120a031c472488990e612ac26e877101ab208c25884cf11721abc06680d511e121ce41184b109260dc41bb847b0252051442b91f9147d12c60a988fc892717cc2498911096211ac6a8890510e612b426e48738eea1ea42ee44b1892624442f9885708d612c42eed29b11f912c63d687790eca21cc1a388e48927124c23585f306ea0ddc44484a109621772444c89324e212c444449298c2e2112449c68b0c5a133c1b9837502ce072420d8889097a201c4298833108a210c0a98617037522262f985dd89ba0d6c3ba8853108a1ea494d41bb8b4206ea249cde70be611ac25c85dd06b2124a441d3a50fa9177609491d306e60dd426e87750f52220c20e8889039205ec20a929125361772444c41d23a60dcc1ba81ab03821054948929b1bb9220e09491d31252474c16487f105262292249cd510252009c00c8373111218bc26e87730f3a06bc32c85710186224c66381d9110606ac1d7841f02ce124a6f3c46b1bce05146fe4df59bea1dca6fec2d106b212e41b88f8d13563d826f3c4731bce12c41ba8f9d06e23e342f984dd0eea1dcc3d4879d07ae196433a862f0c4e24026f3c37506ee031c1a4835b107d23c64018da911e137964568295120d235e14b87f08bbb0d2446b41138bba044a6eec7f1084e239a6e9c0db0835373e83c8f1907b241ca6e6c1cd0d350ac629292788227044c19582b1228646925c4c17b067122f648584b311fd227645e889c94f72e2453d48bd819a03543f28da91179138e01c84e29917322c38f4dc78a4a07ba6e2c59b1169080e29d82029b830a4c45c4dbf883e22f26ddc4ad0e7936a61b983751b5136d62618d849b5f0dcc1ba8d5e9b5310dc92e44b19af612c442b4da382a623da6cfc3d721f512c6258890a9b0f241c48682c911f112c625889049b0b0dd41bb8cbc9af735ec25b84bd11fd35ee42584af109135ae0a2847a9acf0acc1784bb3895a2eca6b2c1c7037e06aa6afc5a7082535460be927082ef05dc09d81aa9a9f2d241ad8a4a9a8f391c90e4b8986b62f9a53dcbe714f62e22609cd4705c2304a6a3cd471ece0b5c7aa4d4785aa0b8c7f24d458cca197c34d4d4192a234fe1498ab49a7b0acc1934d0b9cb20fc463f4d0787e20f647054cfd998a330c1ec8caf99fa08646574cfd9e1a089c7764cf19fb21eac7fd4b9d893a11ea2ebcb9d0bad33965638295155933762ad855d0d35216e1ad892c8fb31f64149885a982f27d49b14c05928e0a4c5564bbf89e63012547c525182d29de5478a7706b62efa547c347151d336e66d9001079a404a66dc3e307a23fda4cec4f51a81263e4c7899d2002144c7ff498b972e10b44c545b98b7216ec8dc45b9a1aa16e48714ae995d20d6c57d425ba11603a478d400784b6001a120cdf7245e4cd2003c2830aae2fc4003824099b30f8c1e890ca99933d8c16a8fe0998b33147db82211ffd33161138219207d330e661822704324112661d01104423ee2657c2211dfd32a61518291054225ea503c291140d035e06d80d7078d328e2e982b0993b42a41f28f2299273bc41f28fea96bf2d7c7da82211fdd32362e2829b16d6163a5afc22716bd320609d80c0924324841404c7d8d021a442e34c698b0a09ea62ec28306562bba610c525184131563338b0c98a7036c2d38439082d175e2eb9002989f10dc3a34c45848e191c1a04c3999e24b62458c02f116130ae24b8b5a9837146c2e88d3f1249304e16f82d31ee9302e324939297f3054461c931897d708a49674be794f64b725f2c28326652f4691882ce979f13dc2c44bcd8cda2f0e293858a97670ebc31b817509252e062918cdc942707640d54503821a140c16f84e719f9046e022811a8db7054436d4a11942628742108a109427107c5094b79895a0ebc2494b778c3a0c6418d82b7064d124e26d925709252d5693087b0969b088c3144b418c864de2599c0571507145c453453f8a7e171a157c113055d295628c81ec936b26d48c4900c936b0f4c1f28ff6933f1a445008318923f157c1e4466ba292075a2c8c5911e363c7c1e68f1c8b23164484583d3211116461f285908baf2e7483982d91f2513be2928519211d118628e85170a424472130c517133d08f61f283f1203907f628484fb0b1107e68eb85c2801307f41328d6b03f226d46a780091b8e0d8c34b86871b82170c2db832b16c907f60fc81fd00122d520fcc0091b8e0d8c70b8da9047a00246e383631c2e36a41b681fd04a60744055826519ca07dc6b582190a3e0b4c0f686e10dd61c1c13083db07a236ec6d781a509de302c01984611b6a17740fc426183a2339410c80ab0012371c0fb83631c2e) (q (ReplayFast.packedGroup 6 0x16428a8139075617fc20e879f0d7608ac1c240cd82a6134c36786d10eae1dd495992c109ba13843b2848910860ffc36b40738052009c00c800502a60334094913f025a01cc3eb412d82a647e43b240cd8c1a054c269837106ee11ec25584dd0eea1d6c96080cd025a1efc20e837306ea032c1ff8415085a1fba066c7750e221dc43eb81710d5e0334419417182ce05d441f91bb26420aa498c883a825b0dc4306837708f612ac26e87750eb64acc221844102a61efc1b8860d06ee11ec25584dd0eea1d6c960864d02e21f1406ac05b02a6185c1b380d5059218c40968515027245342ff417189ba1dd43ad92c100b6193406782c90c6204e628a8c330f1500a60a98027003200146da88371182230c44e87be804f00640028027102200a44618139085a1f9209cc41d11860dcc1ba925d1b7d00a600280270992230c0a9837106ee0b2489f85f32651009e264837106ee18346b54019800a006440d80271b0a206428584f90a0e1404256800d09b61dd43d4835125364dbc2f980290ce10036216841f001a1f52014c0050b0a207414a880e804f006400284c906a6201a00cc15305a2185c002835306a20d0c0da877502e6009c193801903be20ac151884e803300a400c885c80530b441a183510a1600a4166887f10c23f5c150847302e1009e00283530c2e054c0da877502e60d0c1a881390d3a007c0ef8019247621fa00cc69d004e006431f817b0cda19bc2398585035e284c06141df8d3a20bc5cd883e836b1b443d4816105c6189a0b9c4ab09921374425413982720dc41b983ab01121fea09cc41d027105c68e987ec8273054c002813906a6054c0b985f302e2132414a883282e70b246f2417186e20ddc23d8129227e379209cc9071b0e0b8c89f40d586e20ddc6aa81610be61b4423d8775027101ce20e8431084e01cc427400581aa05c444d8005118e2444411835310ae05cc1a188e502f614ac6e0880282e712c4255890b09ba1dd436887a902c20b8c2ee4171800a03541a888c682df322c3d840d586aa00144088005131a1f24461835b02de20dc3ba877901aa1b443ad87a9118218bc25788bf099e0d9c30b815325364c9495993650f0e058c2fb85f5076105be26e84af06b6230406a88368213054c0b040739b5e210a002c00502e2212c03988ff01ab13146a8407382e2001442581451216242440d8485117a06d4425881b00e6035405e8e3b1b1e0ea463c40d59216142c27c85070a020d649b540738be6121445e84d11216368c3e882d106ce1fdc06a82a110c60bd499882a9119a4c645fc871302de05cc369871b02c605840188073261604220dac62f09a206d431387a50f4e1e0c3ce86590aea15bc0da86270f5a1d746d187d105a24ac46aa803111ee0d9c95984830886110429c83f4836b185c47b4171800a0d6c48540d5819a22b2002c0d506b600120a6c0cd0fe500366d48812800b0354249837106ee0014403814508f612ac26288190c5e0034409841f09b61dc439d805399c6203a006c81f099e142c27c85070a020dcc1ba880f0ebe185c26e87710f06164c2cd8413086a2072002c0d509260dc41bb800510a6051423d84ab098a240447d84dd0ee21cec3ba86d10c5e054c00686790c36233c02988ed083e2de41d781b480a7133c6d488b50ffe0334357817511c20acc179831d10ce058a006c4dd0c5e1dc4267837306ea003447687830b26371420984351219003626e87710e76107c67188b4800b035424984cf06e20dcc1ba8377000a1b3c36887570eea138426e841d095611ec0a289291af6031c135883f10864b241fe92c11089001606a849305a20d9c1b8837306ea0ddc0298171028a11ec25584c509ba1dd43b887a90ec2001430986150c2e1f34479800d0c5617dc0a6816302c200c408486c50d921a8c3bf8725076a0dec96b90b8821304dc8ab816f0921003630b87cd0c2a184c33a84dd0ee61e743b8876106ce188c32c85130ade05343bf81630f1234a2002c4dd0eea1ea43ad837106ea18a40848005001a077c0f187cf0f9a054c99292c102c604dc36286c90d461c9462887b1075e41a481d83032111042626e87750f52189c2fb85f50c521dc43b0875b06ce0a2433b8531029a058c0b0803107624acc4798491091a04241da83f5a33204da1d8c0310a6204348ab86c50d461d2c3bf84490b3a3144960414d86ce06cc0a9814d11e612448ff8449076a13c2144c4dd0eea1ea431387710eb61de426782890b3e0ec40b1815307e9167e26e8771099e4c941fad16d11e50a26959828911e50ec60188779021a455c362874b0df20a26317878682e30d9c1b8837306ee1f1c494884502a6058c0b08071025200c423d84ab09ba1dd43b8875b0f521cec96092b30512189c314853500b204342fb91570d8a0eac351874b0efe1a8420e878b0df20eec069859d0809014e1b8837702e211ec25584dd0eea1ea4029924502c6054c4644171825205140b081511075014e26782d106ce0dc41bb871100a60a240b881510c324c647e092a102c2189c0f1810b0a2a088c29b8057025200c48ab847b0d8a12ac8a287070efe13745f882010ee2167c964417180a60a243ad82d106ce0dc41bb883b0f96051423d84ab09ba1dcc39c8171021a00c409b86c50d921b2c351874b0e4a1e7c22492c125364d9429a8d090bee) (ReplayFast.packedGroup 6 0x17de0028b5c8beb001490d45dd800a2f222ecc005113d175600292528b3f00145d34551800a15422cec005186d03f600280fc8b37001495d4593800a460a2bac005247115be00292128a8300148f2453b800a475a29cc0051a6d032600280c88a6300148a0450f800a44ea015c00500551436002850e8a17142c12a8f108a173f2c12c8ef88a0f0fd41ca450383963732076c63d01d908fe020823e8a03026c8da43418a1a0d0215fc17f057d13e60208dc689e315041ca44b180722e02130c52504c10ab608c82ac802f005c65a4493802e36c2248c0171839123600b8e248913005c70f4443802e35ca220c0171b2510c600b8d5a880f005c67c4403802e31ba1fec0171c510ec600b8df8870b005c70c4383802e38ba1bbc0171bb10dd602087c2869f225c3a343418c3a1f0211dc229270506de1148a0a804b07a40f381b723b20ddc012823b068a0e145b688dd083e235211dc1b7004a0e0c44583770856107c4478b6d110100960128295068100961c181e903ce06dc8ec83b106ea00941a084fb0a12079c46f858b0476417a012c375069e06dc1d8837703d2079c8ec80250a122db41e38a69068a237446a88d909924ada1d8c377070607a40f381b723b210ec1d8437587060ddc1a781e903ce06dc8ec8341004a142443e888f16da222c44083c714d236ec1ba438386ee0e0c1a743f581b6105a1c2c8df085623721bbc37707090dd61ba8886870b0fd40db838503ce0d1463487da87eb07a40f381b723b20ddc3f5437189c20dc43ba438586820a4c9d1437785260d021bac375036d0d3e1a781b703ce0ddc13d858506820d1c14a884c86ef07a40f381b723b20fd21a7c34f03d2079c0db91d910fa07a40f381b723b20d0413d8585052a237a0dbc1b7069f0a341a041bb9a461bfa0dbc1e903ce06dc44c83fd06b60ce40bd882c836f0d3c72081b703762314203835310a906ee0db81bb070a0d541bb41bb836e0d541ad8834836f079c13d87f9068207a418e840306b61104471880510a220e40db833b0672054430c8bfd108e18b40b384d1037610c442044418ff2079c13d840306920d041c280bd05261faa201c34111a2208448781510c32100c1a081e903ce238c0db833b06722ff4481862d02ce13440dd88ef08634d4462981fc869f0d041a78c64880f1fe41a08403817a0a4c400434f869e0d0414887d90ff202f4413434f8806101c1a08291069e217a203c4070681100e1a08403080f0a44434440383d2079c19c817b06820a441ad882687ff183433843fd869221f21fac3f5105a0d1c43e43f5868a0d5c41e43b1911e0d1446f4377918a0d2445d434186ee21b41a2835911420d0445b4377876220c41bb835b116d0dde1ba8376876b0e8466343b1870a22841bb81e704f616141a488b686ef0ddc45b835b069220c4450838583d2079c5c44377915e07a40f391d911420d1c4188377070702f43fc4377854a1f7a1bac1e718d106de0c381b6868307a40f391d8857f0afc1a04373800a367405c9248830b00140c243718c32054436887110f52058498c862702524aba1b3c33d067215a465d42f3834a0a2604e921084d7016429d821f1671078e2de85bf0bbd077e0e081c9035506de0f481e70c920d020b9c4bb085a25020b8cca916c105be0c7850282d714841bd414d80b22a0a09cc1d917b504b630c8626825744d479040d58d1219b2066d0dd1e660f7486540cb9ae23d1486783df1e6d003620f8dba800b003445a800d000a0a4c3ff4005801a242400288b480a70e0c2219174800b00340028db512020dcc02984e10ee21cec14a890d198e338c4764053801a0dcc1ba841d24ba107c47640298722170a006c029001a00141b8837300a6032c1d588f91b6a23cc20e84e10ee21cec066841d11ce338c45240cd9b52235c45240cb875201c4006805311f200a4283850109f2142c3af80051b6a23cc1b983750196239c92e8413003e4712065c42b09c21dc439d83af240a01ce0db922480a700a400680051b6a23cc3e6836706e20dcc1ba8053075236bc47384ad256e107c1d784dd099243a48628771108a11b43b087a321fa3e6c31a86330a2e342429a918080a700a400680051b6a23cc02984ab09921374422877102da1cec3f3841d087610d43f888e7019e0ebc5bc86770809014e6da88f306ea014c6d792b711cd014e1b8837306ea10d447384ad075e43ac8648ecd02de440a014c00d11ed009e00f84128033132423d400d800a36d41b983750032009c01488111032201c039873b1036220c1c8800d00a6374c4094073800a36d440c87710eca206a014c00506e20ddc0a980290c1a01cc06586cf0ee20334926847a819b36d425584dd11fd032e0028db5004e01cc424802902a6134c387875701961abc0b3816b11b64c848dd93131195032e96092b3000a36d403987cf004e21240a980190c2e134c326837111fe032c27087750ef21b4406688e908061e1c2ec924b257e04a409580d4819b36a40a688a88197032c1b98375083a0ffc20a88e880e701cc2038073000a00a43068153004e185c425816d1b5223ac269850b09f2141c28088ad037618b46f2828d239a4daa039c005005218340a980270032185c326837106e60ddc03980e31b520334925816302c204a423d84ab09ba1dd43ad87a925664b0431386290882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e462386bf08f232541bc802f02690246225855901261d0c04881bb88da3102048c44b006607740fc82ab01261d0c26b84d908be456427a8c611b5a0db404884551b72043435f82550375117e15580930e86135c235846908aa31846e58dd1232e36e48b08487021a1b9c68187972655112e0498743089611a460741f983f2024c3a18469181e2fec225c2ab08961ba4133870c8897010439392aa83f31a14049874308d20aac35f81f91b66154c67d41f98d0a1a4c35f825500aa024c3a18469055611e40fc8c41026a077428c86ff0a921b8437486eb0e960db4049874308d611546e88db9090e043422586df07761ab209ac2ab01261d0c26b8ce90a2e11ac22a87b11a3234043948725026a043436687970bfe4c5c09b42438556024c3a191f31c36117c5108e31048635d2349cc8301261d0c2348c191b5a33d46fd86bf0a93149415582550452203407185488d0b1074049874308d21a5434284d90b8e0eac8f0886f046609a22a4c5250556136402a82290dfe1b8c39685488d1b1b8c3968df08ab30aac1128c208aa708a461042438a42090a2a0c22b0cf10aae15585411a320b7c23c8cd28a830b841718479192913d604984690e85093e011824e896f00449354479812611b43a14429808a4cda155c09308d61d0a121c2dd23d507e60fc803f006a2fd20fccca70062303a0a4c045029107864e4938716fa4afc5b841a98a460b6c49c41358ba2174c6808a2119bd043e0a9913e812b141427b858a8127043c04a84ab0d1a1a1426c8093079e0f741ea81a9026a36cc650843d142a038c60781e11aa6158413b8bcd0b19078635f81f919d104d60878093026a0e8c1e783a7183d04d62378de10d7e043c04983cf08ae0e8c0188e311c36145409a41a9821e024c1ea83db09ea0e8c6e5410fa2d21eb2049c09509b2043c3e08dad1c1e0f841f78dfb18d610f450a80e31832024c6608d5881271afc115851712764574049410f874e043c1d18dfb035215846ac81e10aa61afc02a8c19073211bc23884571baa38546208dff06d614542e880310f021c2439686b5045610a20d4c6bf012a13640d48243087a0e5c1d28dd5055616dc70742ab9832038c294858b04a62fac67a42438b7637ea0d4c1a9074e30620d4c6bf00aa025467a85190452153c3c886eb199e094c08785290b15043e1d184f4812b1a5434285c7012a136426b810f078606a404a810f0485095602b80590125090e35f851709b2135c1e180550b5e33d4113804117d2153a0fcc03304aa1c745f586e10f86024a04ac6950d0a07e497c809483f31a5434285c2812b0f541ee836d0b5e1a6434a868d0d0a1a4c0c886bf00aa0aac27f8095074a0e7c630854700861aec674838d0df637440ee82271aa6153c2ac82550f121e443bf86eb0ba21e646dc8e5d1881025635f87c7012a089c1158bfa812b1afc34a8693012a024c0fa8547072e33046078ce91aa6146414186ec812b13fc35f805506da1a6434a868d0d0a1a4c1c085470d761bec2a787890f22451c37581f9181e2fec61e804b03ba0e346018559012a09543bf824303da1e642e9832905a231047258c0683f31afc02a86fb0a9e1e4437583a303f233a2155c19107ba1f1c0c886bf00aa00941ea836d0b5e11e41d2804319d20e340ee8519044e354c2a78559012a09543c487910e5a1e048a386eb0b96090c0f685dd06520aac1688015059a35b223cc1910d7e01541ea85af0746303c67482250a32153c3c882598dd607e61338cce839b12dc5cc410f821e064634a86850b8d043e0fc85610abe13f428285090bba15040878d59039a06440948cb119ea385412a86551685073626b84b9095a2dd459e828f087627020e2c0111b41064625581c5039a06ac0c841a9874636b20c8c4fd0a1214140fc85410bba157c08785611ab2064421d80c4832312ac0e281cd09ae31ac23c8259025206440d48a8b148d043e1ee810f0f8f0e8c650410f8746043a3e1d14517c91bee28a85191a31043e1ea836d03f21afc2b084fd0a0a14242ee84d71aa6078404a843b021e0054008802d0092010c229919b1882303c6748db91b4e016437d871c890f17442e98db9144235b2087c3d503f215846a981e109fa141428485dd0a8216bc26b843b002a030c229801b1b72121c3e18dd1021e0a0c5b987c589722dd23e1c36d0d7e015427e85530a2a17443bf87890a9e085c113822104223eda0fcc68503f11f061f683db1b5913d627a83e707b637ea27ace0f079e38aa0fcc4f50a1214140fc47ad89ae13648c887ad0f820f9c1f98c708f831eb464483e9074638aa3d6c7ad1b960fcc63047ad87da0fbc6444497892e2e723d3c35b069227523d1ccd7083e1d843b8934a8f3b010c8cf4765a3ce4d6c108475f85260a8455a475d9d1a0b3a3abc4b909662e4225bca65096e2e4238dc5a7086a171a379c4c507911b5e0c38c0a8363061c0d8424d814e15ac12646c9886e0fd235dc1f5021e46f2350c0df00550e3604d838c8cf30164075904125c119de04e804b018614a42af858f16da162a32cccd507151906086844a8c6b185419b81888c670c742e4462f813224ba315c62f095e1e0c4b9453d8a7a2d9a002c0051591188e0028b3a8237001408d41b9800a06e230ac0050c8107e600281f8830300140c04463800a118a309c0052491) (ReplayFast.packedGroup 6 0x3dc0788134857f278427e847883070afc0c147f38c3a06423f6c7ed09951c2e3858af28fe33be46108f2c8fdf472c3f6c455018d1fae92d92b28fcf076c192830902691f960dd82aa824f049c01547df8aba190c28647db8876076a3d1c4b90f451f669978fa08faf3b9477583d71dcd187630f861d0a191f4621587d08fab159c0c847d1885a34ca3e7cec9036e43023e6c5610a191f2e08f847a8f93246c4c292bf13111f1e5068b8f07962e5a3d6cf410e291e060e181d502051bee04f80e08df31a1c34b85c28c7300d428b92ee8b1f163c31c850c8d7b19b4344854701911ae64518a128d63188426c4679814a326a2ecc62109e9112e34e829b0b85103e012869d0bb2170a1fdcea71d520f54752436d89ea143216ac4cb0c2a4ad20adc02302b50a760fa81d1026a14c423c42999d764ce484d428f87ea4782146c1c1035509be0d1819d0269099e4d2832684af0ae40154255830e4612125c5270b1e160434e81e30cb61bea124c2c50a1904c628c87c2811b099c0468d9504a6095c1378fd3197613f404d82491a1e092c09886f90d7a08cc12a843b01ee09b414e80f104de343c12b8fd3063a081418191ef06da3f8c16a8f6484db085423c817b2525095665d84fd013609249c792550b8603143d68b26849704c4133808d1b2a1be412985c50496228c12b826f1fa632ec04d824909fa0d9c12a8233242d0956687830308f208540ec929e849702342e291ec8263099c0468d950086094c09885db164e095c1378fd2826347b40449216811b04c41d1824b198209b413382571d16023409886bd073a3f1c02c8fd1042e038c5418254826309b41258cc104ce095c7e88e8b026211bc22b847108d23f547e68f531f9e1454207413184da04c4119828d011a228c12586f904a60eac693831d06060a6c1b385c70d3a478443c81d906ae2f9a098c28d0496330413382571fa209b474586b90b76023412986bf0eca3ecc0988fc50a5232342bd835926c10a361258cc10d72099c12b8fd10b76023413688a304a616348db828d068a2d92136c24b1982023404480f501de0e8435c8cc104ce485c6668ceb051e095c7e383fb1f91092e133826d04a6023414c80ff0876163490b824b046509b612b826d1ddd092e13386f904a64a242b087810036092c2798d690ce50a6604483a104ce094c90b86bd198e0a3c12b826d1dde3be477a824d07f63bda147c2991245095612b8fc48263015c29b822b006a145c147408d84ae099c04683a9026233047e88e8b073a3f1c12a83a31f89095612992550b5e30b410b87c68263094c616826704ae09b404683a9046649542de85bf0b5e085c0128eff1dde39b494485610146092c12a839d1dea1f1c77985290b1e14342a1844a811b094c616821724aa09b412b82670df21ac411981f503a202346608fcb02623f140259221018603147e48099079e3f3c26481a317ee121c4ca84788263095c6608fcb04a60f341f080c51f923f3c2628bfc811b3bfc7778ef91cda4a242b0801b0046028c125808d0b8e19fc19e9129060644f40988d271cd63c0c77a85150cf11ac61298c2d04ae099c04386b1198248847e58fc9079a0e9c7e246b184a630b437c822d24aa16bc10b826d04ae099c77f8eef1df23bb41268ef70f923bcc1cd8ef500ba343439986b1051a2fc23e4cef70a6e3be428b854f0f121a8c68683a11de91f1e28b87c396aa37c23e0c28326010a3e376854f051e41023d6c0111ad2419235ec2530d7a30b23cec3031a4d1e2e02b853725a91e061298cad1b291d0e698833e8e6b07e410a471d890e030a37fc69d25f11bee0fc850c811b0094345808d0a764da44f746f984ce095c137826d1f863fc46608ef08dbf046401546bf89e613f464646bd8876485a35dd38116151ad61498aec8b43168469046af8302129234dc59b015200aa33bc67725ed1a6608e815a8d2b0a444bc4693866e0942342d1550cef472c9624183830600aa22fc45f2525193e0ab81268c4b19d432786248cd701a403381348b5307248c791330b52106231dc42111e918ce29091f48bbf08ac29b86bc884b0b7421245c9814604d22c9c2e5135515d61e383c50ace12921b6c0f706d9015602a879c8ab30154319453d80aa14f20f1c05503c5152602a85c88a73015460b44f580aa337226cc0551a89135e02a866a899b01545e8448780aa27d223fc0550bbd11e602a8ba088bf015460a444b80aa33ba224c0552461100602a928e86db01542c9411f80aa047a155c0550ae9095602a92328487015431d41f980aa46f20ebc0550a7106ee02a87348323015434d413580aa075a049cecd1d7e0fbc7394091813a19dc64d405b80aa06642e4405580aa024c0dd874280ab04d435f851700aa00fc02d837b0e421cb46fb805b026a0f341f184d709b2344c8ac8cf480b704d404886bf0a2e0e841d48ddb00e20aac0498743099a11b465b803f048611ac22a837b1c62386c38f87290e4a174408686a30e961b343cb84490df204dc492847f02da058c36787610d5e480402d84010f1504d627a80910752064404883a11b4e36cc09a8dad07f6136412a81f9178d09566d980910742369c09a8dad07f6064426c842d085626bc0448ad90d7e089c67441f98b761afa09acdb322d2320c6e583eb18c10246048813509ea33a209ac09117f6)) (q (ReplayFast.packedGroup 6 0x160c0f4857d0c3a01f45bb85dd0a76151c21d83a101fd01f61628029105a02ec05a80250a620d04044843b22b6228c6988c7d00fa0c6c10382050bba15bc228864f08e617c2427cc010add01f601485830afa187405a80bb063a44ac11980f301de01f44274341858a00a48ad857d0b0620b405d80b5068200942ee861d040e17d2391d38d0be90486090856e8af31c8c2bc40f981f2413a1f4d0ab21160fb485340f9a10e03e481842fd8eb2225c1f48f1a858b0b1417e9384915f3fb4610908c858b00a44e282c4915b0f5c84f4249804a092419f48a9a16242341f190a6913b048409a488985760cea162d15b11120b1444e802904ee10ec43948a582fe1fda450ca8b108d21ce6988872913b00a42ed80f504ee34c4012833b067e048403f856e858b0b14528459b804a166a162c029050210ec444802904f209140128d3118f20cf463e80290b0601fc042802b058a217e2ee853b10bd222644e8029111202f417e889fa54e221a44ec029111202f417e92cd16be221a44dceaf07e23aea2fbc5f71ac5223e443888b911e222a444c89b14a1221e4448886913700a417e843b074e0e84663859111331c0c13c48978eb2423217ec029138a0bf236ec8970dba0d4c5c248978dba29d2447c29106b624da445c29114a60d2452e488986b60d1c56a4887945628da436c86d269d0bf617e915a86972b94562834b15a10bf621d82fc90e7228c19f42fd9a620c94014887304ee02f417e808911460cfc334488390aa1fb4916481d97320d245c2409387ba024a409c6150be10bf601489c505fa456a124c24704920cf217ec43b103a00a4439827711461d0c40e887306460bf41924807900e0bd217ec8a3005215b405e80ab046634c40fa8d27198e0eac675837908e211bc42a82f5094e0aa454584dd15161dcc39c83f70eea1c442fe82fd083e204c5d2449b8936132a440ce17168247223e5c1810056132c3e5487d8be21772439c81d14a1218e4318e7307ae39e2431c3f107b23b3a42cc0a304a1215695a84ca90270d241ad8a6c876b089481142a79bea136a05cc855235a204a014c0290876023405c40f985060a9a014c43b00524e142e28d31076a02345558355153635fc0ec814501f24a3466091f0805310ec01448338d3a07d40e881e51065055638a8b1c8053023401480b98d3a0552014c02901720c9c116915b01fe34c48958cc1067620c60468212817302e4014822d15f2228c07f915b063a07d40e88d27075611a45fb845f10c6225205cc3b5011a35fc0ec802923ce2fdc2e2402990e621f405c8029087308cc19340298d3a0d941da808d106200a41c8831d083a10e42c0857b10b22a84552861d2636064454f863d17662a8a05cc873046621f405c8327076a023418e8d7e817321cc05c8233076a21fe0468def155502e6439887d076a023418e88590876076407f8af918fa040c05c831b056a166a43ec87304660c9243cc9fd06b62742439c43b10e620c4044832690e720740448327076a02345558d3106b603e49ca8a24903b022419247659fba405c80681131f951bfe91784f88cdf1a74337453f814a0f121dac3b5042e10ec29f80ff16d616943b2886f0a7f085c1da853f0722280410b832716bd14fe1da869d0a7e03d42e3453f876a14fc10b843b10ee1bfc1c88327133d1ede22a846d0c9d1a6e05980b90055182e584898d0c1627c21dac3b50a7e0d9410b843b22b603fc4518af910de2fdc22f8210876b10ec2e28bf7004a085c90482170b8a0ed45af8327269e021403f8c7d0a7e207434d8ceb074e21b234dc87718f22ddc41f831b0a1a1edc15a855f0d3520762e2934f0a522074675886d99860f34662481d8b8a14a49a78caf07ca331229fc43b042e0c9440e869d042e14fc5af481d903a085c046829126c20d6c51c435d811a0d7240ec217064a2d7c21d81d9103a08320aac1550b8d21ae52d83aa90d327f41a489f290cf04ec0a0802a90c707640a2837290c311c423789a6855f3b0c1578eaa90bf4b341d0854690bb07d410781f983a207e242bc5150f15215686991ad1e6109c60c084a284c73bf41318fce84bb09c412e8f1286b30d441ac8a6a90a712b425d8a3086e700941b981aa908b12e44224345868a0d5c52f4497892e2ff2428c649264d213e1b28531005604d4090831a909b056c09a484b830219ea420c9b510823bca424ceb7215e08a47f643cf87d20f3c1f08f2a908f2b7425a8a32908b12fc5194843957a2afc5628aad001a2b0a420c9b513991d663ac90a707ca3c8241fc3191a7a0c6a41dc519006620ea41ec53106491e2e111878a907708a49774499813a12641e24839804a00aa18ac3650a1a18742248314906f1e9c4ef4833840e20ca41ac47f08920bd2419c57b0b0203243f948318d3a0e442e3482f8b363602416c08914a1143e079850e9057187418b482782a24bfc95048238e0a1d22407c80f172d208630e831a903f1134265481d80fe483a287c0ef0376143a40dc4f50b1518be024862e903304fc0154813879a3cfa408c11f08a5203e50e812f1519201e97b847a900b1a742e1480388fe4a020adc01b02b500a634e802881f7070c0ea80fa8bf317e416448019516286a3ffca8b14ae12fc5bd47c78f8e26323fdc02301c11fe63fb848703110d862ba8020857f0d840e082be8fef) (ReplayFast.packedGroup 6 0xb5e80182d71fb1237e7ec8ffb1f8a044c7fb48d98e622d0a0b2cd5702c9235e46b8f3103263b9246bc195031e3e323fac2b70fe9234e330865b0dd922f658688738d3e13d242fc3ef13ed11f627b875c80ff10ac3344005874e22f403f885f000a02f4014805506a620b2079c3f9186101fe00288bd00fe03cc42f8025027e15ba079c005117a03bc079807f08fa2274012856f015607dc08e82ee88fb11f4192486d807e468a29fca450546281a23ec365000a22f407980ef10be01fc012856f008602d441e8135074203d423e834f0a7e05fc08e80bd10e609ec17a9177241221b43068886918b107c5964873864a001445e80f5074200a442f80f301de02ac0fb807f004a15bc08e82f50a4e21cc3a38ceb023e02d405e80430a62193c0bf88c510da2ddc95c8623110d227601487bc823b047444e48c780521632462c527117a00a44638d6e8f0b1e142c647d99a3e0cc413c405580aa33923ebc703025744d409588c507aa3c723eac7d70fb20f7c1f88f888203023408045c18ac60f0a002c3a9000908f62b183c8800b0e9c00241659ff208f477c40558546234a002c055000a0c9c04690a921163fac080c227151d01561d388bd11ae2364002805500e20bf450184ab0abe22d406b810103b217942dd822713d62b8c2e081648ac7158c3ea48dd933a2c3246dcf2d07ba43123a2c745085a10ac4a948d9874e164446bc005064d235616b82e11fb905968fb816491a70a445a748d185361362467c51918e523361ec90e891972e5c20f8b8c9193105420981c1039e052a002c3a70009231e27e9208918b44d478d48a9808222a23f9c4f50b111bb61b287f2810b3d1c0c78fa4800b0ea445e885f004a0e8403f808518f21bb413c87030e8e1a2c00246ed8dda1642461c56b04a2202c5dd48c18e0609fa45fc57f0c3a22e2416c82d05462bea41cc86504d20a8c20f892a8ddb217c14083a900aa009442f88bd030a31e403f80850dda09e404682d1027e11b422d802b014e219442083cf0172128c4d588bf10a51bb61d48055004a217c45e8185064a0d9413c85610dda0bd44d38307056620e4053886519fa2bec25d83cf1172221a45fc22721a922f602a81709177018c78583d9208522e61c884d88ddb0d9429386ed0cc2196c30e8391032122de1988deb059d22a601c803d1dc905ee0bd885891132eec4058e1691031a4434585f10aa121de14a8aba90e70e440af412583ce049497b82450055217e02a87bc907f154420c4839875201fc042887700560ad418d482d95f60a4452c481b85660cf4344883e8f0b149c330881a89e746840fc447589e611d2391c61d0e451bb62c68b0d0ac209e236bc505179d01561d480548c870b7c1698f708bab0c0c22485f489e313c42ea8ffd07ba3bca2eac3d507b23bf2278cef71fee0fbc80744e39fd23bc41ec8fe686970acc19d425f84be138a05cc41d01710d163c2835106890b1e3218888847f023411f406b80d613c2135c087010220e20fcc1f503f1096e046826a82df00f40b7422384461bb207ec1e90ba9022e01280fc80ab0154032c0291859018e81e903b07a63c1a030c94d1a810156014825b0086022c03185c5105a0304030806518fa17d45bb832516be09dc698928d193e00742c2805506960b1c4a69063180917d62c180250bba14ec2a3405580520e9c021808b00c620b406080250bea01543038583004a217a02ac0ab05ee0bc40cf819904ca015212dc25b064a0c9c0148d31074e17142be8585105a22041e38d1f272a1b5c26588729103096c192832700520e842e2882d0b4e104c48f86d71a3d096e1d3859104b609e22f2cc9d211d096e014882d0b8a326c2d38c9f011601141d08ccd038207242c28583034e34c470b833d123e31f4012825b16be151c2ee88810bca301496388a1824210b4499425b8116011412992cd22521b5c3088121126610b412d8feb258e26aa447c2df05c23e12416c01322c520ae0708134902b20541f18b16902b428c1e690aa849305fc12445db828a484221dc56b109600121a0c34111510b1674692c4824320b41aa835b14c901f617082d71fbd00a621d807d102a00a48ad82c5017602d40128531024215f42c1861d0636296c41583270bb621841d5488b9da2089480c45db858a0d9440a80ef01e600a405d80b5004a14c409a80bd024201f42ed85850afa160c30e9179005605fc44745db8bb6205640a8a50905720ac0f28312894f12a422e84a6902b048403e82c5005210ec03f808518f221dc63e8b511a620c5c18d81e5064e06140f283a7102a21542538873879e1ffc14888a0902b0c9c0028278879f02e487d8f4707b2434a05cc3cf01710fa6123827a86830fa41f083e72121048621d85c5068200a416281e90b0615f430e8121056a0adc2b785dd0a76082c1c98546824300a41a082c5016a07a405d85310b0615f430e8365024216fc2de87f7102a0642090c029058a0d941a080b503d202ec29885830afa187403e83270632048413b80bd0b0a21cc44f412183d203cc0778063024204d21a0c43b03d200a416283410566161403e8185110e00a42c2888a868310ec1a080290b060b140f4857d0c3a01f443b80ff0632018c13c80850baa482412884ff1a7522d66498fe6912f3fac547908a905b2a441a98b9886830b1418183050052))) (q (q (ReplayFast.packedGroup 6 0x9e408b80bf016e00945008a03075615140368d270f3a188c503c613005611443274a03a48215fc2c380bd004a280c47580bd13e9280e1818e5e940309e408b89f783ea07440ebc13d03ad045e08b8438917f219426f882c822f09e445f81f503a2237436b8a7b1d1a045c191881106060ce2408c1c9037a204208bc04915e64cdc08b83388f9703c407b87cb0fed27d66098b6293e72bcc9d68115022e1fda45fc279117e10e42bf8587004a0c8c30e8303064e081c102856f0c46182422889cc917f15fc2c38279275a22fc4f6c02507562d8c0b882330f3a349c609801f11a522fe5b181710466009419188eb0606304a0e9c1d3199d200645f83248fff1ffc14a880093d313c44f3ca8f13c342f45f58ec493bf4a945ef49d586160c8a4bbc4150826037c4bb49d396fa4e1c4e487150de920ae69383aa8fa319ac184882a879f1f441e749cd8c4603242f849c581ce1fc24d9c31d1a4d26be378891c935349fc21e499f867629ea4a6c94d0db9262e26481ae904304a40f045a38b4626744108322931307240e081a6930b07d40e8482f827a050c41747f386161fca4bad1a7250125ce74a89ab1d8110867c58a8f1ebd0f3e1e789ad084234ca03fc07f14ed24464e3842f17bd0abe278891113561b84066870704760aba4a9c9ed13ce12bc4f4492ba01e3f3c7ef811320411a86495819081bb0374350494d8856299a4a5d0d3151e4062475c6030c1a10f447583229293183419347058e0a1d2483687050a4607cc96981a8908f214c42348e1951e23824a0c45b05ce17c249dd31105e924e6341854681ab1a0406a461b97522eb430d8bd4926f274c8ac493183f2188a0d0d07907b23c620cdc1a1033604d2497c841151e0b7c1708f92925707e42d648d58ba230e23b2c765151e235245fc3650b0e22fa466c3e5119924a645d83e5079a3c22491d0db219e41cc089905c87a7432c1e98f328eb349dc89e85ed25190cd609a83350eb12476298831a92370984291851921c9244627887050e1a07cc28c80cc903b41bc82c90d9022643221a1c81d06aa0d0c5de490da1ba3d2c1ec9102920f1d5c5cc490582fa128a477c48f106923ae2a888d28a7b180c32d853d0c45235682b906b218a044c86842c585ea11ec1628806916b23549af407d80fa409c16990808cf7157c33d47fd91d6262a3f7c7fd203e0b8c7af47c1814e0ccc128434b8c8e0d2a3c5cb3106922c7a37fc1f503a2068c0ce866b0a7118560cf871c8a73068c0ce8538849f15a4199824f099912a630a84a88c73027c09a45e585262aea2efd1590171172674687030fdd01962c280648b83259c0568a4689c723d44aa425b813e1722111c363257a170210fcdf509b907ee19988ee826325244aa8915116a254207cc5af1fb604c40fd85df04a6087c1ce825b04463abc07c8f1a8447145c1118e9f1d621f0475142238a2e138c0738f0504463c3a271c0350a2e18e43c5903284b73ae481c8f2321324154073825a843f04c42ef8253043e423c7578f1b12363f9c073823a843f04c42ef825303f610d43818fdb151e138a0fdc08d0bc904c67ed81310b5e247410f843519d6177c129839d03f640c47f3904f09de0a0c48341fb920a145c37f85370a9e1e243c891470dd608fc7f481fb1f851bfe28b90331f6a1bfc6f84905a0723fbc8509055047e46740fd45df846a019210fc91d046a16bc0328253124624142ef8eaf12363f9c10f823a920b41449d7890c8bbf08d47ed891d00ca094c2d789230a2e00a403083e10b4e34bc48289110c022a3c1bd8e8f0bbe3ed2491ceb9207242a47f780eb09de1eea48eccc10261242e4ab83491295241648590370506414a111c283044504c611a85c5073a10d47ed8029011a04c413d8c2c8263263c2d78703120a26cc098908f1fce421c10dc21b1be124460d2921082630f5c850909502623fa245ac3711169216e42d895681f3039c07c421fa11603ac75740f9843e03e245ad1db128d226e44d8e6e854f12e415345e59fb616bc2f288b50a32244438281ee92373abc02b903092231b8c396854f0a6e40c481a83e51e09243e05081348def1bdc8d2490ba11a42bc75b890b206d2436854908b206a3ad4485c517044523ee47d890992120fbc1f890b092133c941f68f20920f423c7578223206123fe9468e8d16b522b648388ff07da22b2483d09121620f54851444f889e312a482d09b216a424475d81311fe1240e236846b05ed168655f8aad158a16844a349019012095c19d46098c061824286421b84361e4247fd08d07b6422247ec1db090e030247dd091211a0fcc78d48f985e2375c17b48f78276075a47ac293157123ce14889748af314742bc837a843f3abc10f9030906f48dc0f74815902a42444d4908a8f4f1e9c41b8347141d23c66a48aa691df15a432543198c3a0c62476c1910a7a18820c4c01b031219aa363c5170a3a42d2300c035007e39fa2fdc60109ce17ea099c6c7026520660a388188d9315443644759823a0b322b9c5731c110bf617e8759211523ae217842b131123a62a8841291b72c345df86070bb1217e266891d059d2046265881108f50b6683d82d9203511f648f847d25e91ff617087fc879f10bc49840b981720f3c42f88da91cf08740f648e59e2e0b6c79b48e3885610845c542d785ae238617082d320e5) (ReplayFast.packedGroup 6 0x1bc41e7817f0265212e0a892b08953060425447fb85c20b4c6e7414983b605243fd85488c3f021c640826a898f091415c826a84930c8c99b8a6e8143046c050417f81ba06e420a411b8192007c00240a1819221441d48005014202241e7807110bd02860408087011200942bf8587082610640bf884b0382028406e931517fa3264263811b035505fe1168279026618fc122826b049205fc2a3833d0c3e0ae419148c3804a4c540dc48bd81722eec13c408981120012452cbfd10961e3229ec6610a79217e9c38b7d252e2dc2428c3a1019120f61b188a4905f148c0f686e70f2e24940d4906d20fe0f5483b481b8d4e08ca408c123272d203654788e485b73b2c16d8eaa8f8f02ac3e34801896a2f623e4c7c913191ffe16089ae8fb3385c46447cb8326065477447c780122a3c37e475d883216a4146413384f2347c70b81328e0b2df44e4938706e21bd237bc2d1064504ce04f841a80f704cc03d4605900e472c49d45f98456089c74b4511929e255c4aa85f912a1136603e8467087511f6265893a88cf039c20b443b9d8a26ac74b44179dfa3d2c0808f3087bb3d1c0738ed0855f2aa45b1414f829e3d647b58f8908ce07b20a7ca8f06f63d4c37b8f5c822f007c0c84113806a00fc73d40c9855e044c0f382770192073408b80ff083a323c6c780e304a610dc1928703064e053c43783dc829f0c9c16882f906061814094846d08b6053a1eec51106490abe2c3811303ce09dc06481cd022e03fc20e8d8f01f6038c2b08253086e1c0c19282f90c3a0c9c4a488b905a246a449d812908b60b9c0a7c865055e20b429f814f09764cf21e0c86f110d07366c7882f1c75045e064811304ee03fc21b87030466159408b8561161a2efc10b8d8f01c6094c34f839d02720f74191912b06160fec53d917f039a238427841cd87822a2c0e643fb8fda29ea1eec7030466085c129831d042a006c68f888310a21ffc1e0c9e912190aee5d1834714e5045e08980c9046609dc07f84370aca1c0c2c38217083a363c07d856103ce094c08b8139064644ac46982070616273426c843f08b6304c3e384f1052a2a3c46b8a4e822f044c064823304ee03fc21b85650e06193410b8d8f01f6038c0f3825305a22834353831d057646a449d845b05ce13c454780cd0e0a045c4f042bb917219942368543106a188214ec9e121b9045e86783dd1e6d03260b8801f0191037e4e289728193032408980df07561a7c08b8e17014e38b436b8bbb118619248bf830711d9045e06480df0756044c13b81710466478420b81c90382027c5ed8d1f0fda02e206fc0c90226107406f80a71776385c461869f22fe0c1c192823303ea274a06fc1710192044c11981f503a2037c895869f100609dc4d481c90382027c5ed8d1f1106472c5be8b63151601f206fc0c9063a08cc5df843d1352037c10a40c981920eac08b86a713e9045e0648587022615840f38323064e18741198207225618244e6845b13d903262c381130ac2079c47580c913ea0e7421e858704ee079c08b804f13160bd44d381db02960a7404f80dd0572347a14ec1f503a210f408e89a923be06220a5c1e70aa23a7415d814a831307d40e881e717760f0421d87d90cd5045e0f382e7028e04fc23680dd110a106c5dd83c1118503260f385610b0e23ac21e827706460c9c30e8233040e44ac06486230be2116c2288455089a013c06e8885177626a2089c11704f20094055818908fa02d405d80bd022608cc43783fb03ee0c9414e883d1146144640d8886853b0e740128325053a20f460087ca87f702f44378233004a0b9c1fd88a30672221a1fdc39d14010a761748b0d0d52221a089c18904f211f405e80bb016a045c0898a0303ea074436b8bbf004a03c407b829d0d3e181446d821505ea00743ae88108227045c501827908fa02f4012845b031211b408b82e7025207d40e886d7177e038c1688253083a10dc07880f719d606ec2b780510cd6059c34f8801042e0c7431084f50b12144408988df114e3a5c1ea8e92822720344d583fb1d7e3b0c0898eaa900302ac45f45e9816e02fc015447d93ea062408b82790bd2280c0fa81d1177e1a7c30288db042a0bd400d801d00ce1c6423e885f13521a2c946460583ea074418588bd134d17a613c811711ee26ca0c4c11704f2009405585870afe062411985e9072220040fb89190756282c32d86610c0a234c4764a0b84f2045c0c482330bd2200448c83ab05ea0c9401287f5056a188c1c9856e923302ac0fb8025073a03c407b89190c1a0bd248cc0bb016a04742b7883d23a1200608b85e904f20624119802505da0b9c505839d15f2200406a891894170094500c13f109e0c922f4c9f50313045c13c802503ea07445068a010d4e0eac21b80f101ee33ac0c482f5023a15bc0128a0d134e0bd40fa81d1064a0b1410488b90bd2188a0c4c0bd03ea074401282e708b606ec8ec856f031211b465e4a0184f2045c5009241004a282c506c65b0cc218144984a0b91ee0bd44d392f7003123de0fa81d111ed280608b82790e324c544d98a0114071a9c1d54a018c1a0bd44d3821513de13fc167875d236e2ff40e489a893674c5438c81f503a2012469688fc8d4f26cc52d411784f2045c3538233017a05c24fac23302e11a9e13c8117017a28044fb8bbf0dae237435389f49403)) (q (ReplayFast.packedGroup 6 0xb5469883a1098a120413b8119251a244a240c9890b2233348ac42d588da0f4c05b82fc809f013c1d1845706fe11a411b832306ca0b544998481132a23f2240c3dd14f6048495e8a8a85ab013c2388237064608cc8958207040a1f7a12dc3650b7e16f41ce85d483af12041718e7f01ce3b8a027c1d7003215f42c18025046e08cc191912b06ca18741038205061217743ef81db009e09dc12d847b0bd6267a12dc4cb103e204a027c279009e222416a847b08a2096c01542d58996060416a47df9826009400c85dd0b0615f430e87c1035e11542f887df1226237e14988e706922d2a3e0c0bf016e281a1eec7c107b91f2625c84ad1381075e22d8019004a08dc11981d718fa34c441588df0bb9075e00c8233046e075c13b80250f921f2c47283228f930064119823703ae10d4381827708b611b40948253120a44ac0a587c909b21d5c473c29316a5239611985bd0b7e15f42c182070dda1f7c68f48dfa25617c2031c11500c60a4c48948db92de261c4c0873d1305235e26289be91a739b474983d91d212336334842d1155230e1c7883e91770eac52d80f8916f2af41a48aca91532a24546476f8ede14646594093812639c2054c9890151180e301865b0cc224c2452c97514f5117e22f81c480b7072c02d459783ce165a003c221000d22469458118911f1c6446145ab897616aa439c70311fd217e28c88e68ff3028c45b477b86a21dea227c4c5089d0afe0e482be8f9b0c7400246df83d21b7a1b7c1e70f99014e1b780528cb303dc3fc424b83ca092a136c36304d918ae268862a8c6b0dac32c437383b20dca02dc1bd00b515661b285588b2f028c31a45958b2a165c3bf485182324cdc7eb435987420d62415c3ab0a8a08ca131c82b0465095e17a804f04ad097612e8262832b06540c98ee29083472c97b47fb922e2574413896a8fc30e8411b45478c2606b21acc22d0a8d0d5e9ba835706b11f2e009889087a7050c09e802a810b1f2c042435f806e1fc40c7842106be0f4a1abc35726e91f0607580e91ce919ee198866a8ce71584339922a849f093c0c8442f885e056c48f461f9e363084778442f8cf6243c48f41e183c210ac216896883c3259c2178b3e82971fec2784019a4aa052c00c413391ee02dc30f822e803300640f0814502651d2686a8a8f2035078617b801980322d8c1aa88108233223c7f982e31ead00660a581330e9210743fe8fd7003204641e7847102e2007c0948025028607841d080dc80331f043a481330ffa3f5c4c582772482455400c47c18c7205c23a4c171267e0abc5b1471390d63f6a160c005254d04ce0998170855f42b41708fea826704cc157814b0f821f843898fd7004a1d24099857f0b0e2144160884090a318742868551040e0e3c2a34841929a4cfc96347e18f82052c7eb8133085208da3e9c7df067d1f060998b628e9304cc0a58b6316fa272437a9387055e491c36c877509ba12ac3f0842b0362299a389c43d079e4b1a31cc3a7046d04ce0a582f705e204cc36b8d2b0e260acc0a381db0f8223f413c8d1f0ac2216431c4713829604cc17b874905e104ce0a5802502662bfc38986228267052c17b82f1023204a48ef87d3028e1a1c40082790266020438292f30461200638c869911f91f0618682308e931b5c08c82cf0e9208dc26382788e932efc38c8215046104ce11781f502651c4e10382308da73df48568feb0b26422a2d5c4bf100105e61c785ab082502a60bc80a88cfb12b425d8a628bb30e94119448394b625da190c413082a019c4f74189874602820a5c14b02e1060e30b81530642120a0a5c14b092e02820b7c1831889052e0fa81d1004a0284294814b06060c2c103816f08ae27320b7c8730b11052e050837f03ea07440b785290646052c23483a308ae06242c48bbf0dae1a7c2ec41899a4e07d4012857f110a0624209841900ce22920a5c37f03ea11a41d181af03b6052c0c4c3cf13a5052e29482791a4e158417a814b08261f040c44125824a082494c4497874e08ca01bc497006e00f477c44979ebe00e477443d39f563d7c3a48fa2849319f45c141ed8dde16220ebc1f503a209e40eb93ac81ab03544e6416f88e20282099d3870dea209c4e4411b804a1b5c97a88e9079d045648d8261200614547ff40a182360282068c13f022a04f41244063908222a40f686e1228a04cc0b7806307a614dc068416f82660f3449483e51aee3ce2099c8bb1aee3cec46690ba81fb2444215842d1395037606e84188193032407e90db1f263cdc0b7900281fb2a3c1f28f0281930b8c1708ee107ca3d62050c0c901421b5c00281330da61c4c94083a9011221441918365060e03f413c8b630d3e1fbc0c883cf092e104a07ec13301920c8c05086d7000a1b4c043808104ee03f416680231a3d1c4e0438081227a10a408c8e4b04d603f405b82788da7028436b8133250203243698c1301122d8a369c0a10dae04cc94080c9000a022442886d304f24eb405b813d04d51b4e1d480891112104c5b183cf116904ce0648005042e0ea405086d7177e0224012885104a60b440998527161a10cc17488e90ac211641e7876482670324002831d011201c409982f505521b4a382c561098e324416746d3a70e1bd44e493190e261b4c92241338192001418e80870102214417383a90112009409f88190e0a) (q (ReplayFast.packedGroup 6 0x16fc2de92df10050a9e3ab84ad1729037e0ba804f0a4e009430385dd0a76037c63e82a706b208ca153c22d0a8a04ca06fc175081615f40278435013e009417480df08b211ac4df890504ee2e2410540df804a013c30385dd02ea08b42a285bf03f218b40fa857d086a027c20e831d05d20b4410b85f304a615b4237845908d60a9c405825b01be10ec486846713d10a9e2fe86690f4e1c5415382ba82eb013c2398175064d018e4228063146d05d6002804f05d205d415b8b8904ee11ac0d742b7856e05d402782e9004a181c09985dd0a8a11ac1928d6525710ade0ba804f0afa009421a809f0c0e1774174845908d60c946b2890504164ae20bac04f05d205d440586f10996247c12d82b71a620cec19e827703920f743a9885b11e6222a15bc175009e0ba4405825b0996076c19280250b7e013c293857d0b7a1bb430e82e906c6078c21a86f11016247c168825308de11641ce85f50fa20cdc40e89ab1255096e2d58a8b152212cc543413388de0eaa06fc277103a2a3c495409fa31a2262027c04f0b0a0062027c01901be0ea4698804f0afa0014040808704b60bc417b82310dbe202409982790146027c0fa81d1028a076c16a830d026904ce0fa81d1026623f4186869884b7037c027800500320ea46988c7d0742160c11685f504b609dc1d48c7d1a62096c27f8005045a1f340438081042e0e841d382d10b5e094c012894105ea0aa426385ef1c2e201c46484a909560b0c2ea828b822a00dc3f8874918ee153c3c886eb03d626d212dc005010e02040128279120202ac3e683a107520e9c012894105ea201c0fb8699057a20040bf853882eb221c15088aa814b129435784a1014a327c1e3414792160a4c55d829306922ac206fc04f028e0bdc0ba80df1cc60c9206fc0df02ea013c0a382f7064a269c1e040df82ea013c0a382f505ee0b4400c857d0b06094c01283250c3a269c15b825b056a21bc2fa85dd07320e4c1c78061121617a406f4175809e051c17a80190afa0094119933103ea0744145846906fe0e641d184571a6205d40ed880104f20b5415c8809066219ac01542d584a2216404f884c82eb34c4119933105ea0aa4168857d031606bc6258277230e4a341908175042e0b542ea82c394820b0c4d18349137105d61a183c508fa10a45ec8175177911f61a183c5150210a45e98d35175510a6259834917690f1614984ad0f890d0e3e489bb0966271a16ad10f1f4a443480c91130a2a0baa161c4dd0eea1c44936899312e2264400689968517013c0a3933104660bd400c828b04c610d416185c908f90b0e0fa81d10b7e16f42668023262a347a145c04f046607d40e8933105ea00642c1802505161ee42ee853b041220ac2a186990b7e10d40c8917f066624ec29c827885174cc41198807098a098c105c1f503a215f42df85bd106a177432581f8828f11c40278253028a051c105827724220264145836306722c4c400428ba422026404b871903b60914145832506ca0b0a145c2170ab21f1c26b4245846e227a105c04f028a076c22d814708da0064238857d0b06009413c828b06c6091495e8819193e0b541a182e7064a18744d787d104160cdc43e434386c60bc433d80f885ab014409482d104a6085c1198237040a07d417382d50b562764545888d104e29c216ac115087613644538f6f1ff90a2e13c81db009e00642be828b113e0c941b28d1f10b2027c161c7e707810a2e2be8233046e07d418e81d110b2385c1318479094616fc27941d7a4f62a5c25d8be0829312e425f8a6480c712ec572404f809e001400c8253064e05244998063126a09dc9d6811903ae0dfc53d8d31051603020ebc6d3085a0a845624063803205240278327000a107421a83a301f207d40e8806313e64a9c08c8acb06b628a2031ca7b00c611b422d87cb02564af41e24149809e0c9c00280190292075c13b88bb08e2046469892a7251a22da0ebc32703ae11a423881ae83af001407c82fd08da131452d84808293013c193800500320e8c07c8149254e27dc08c8c0482930e8c00c8435083a013c19381490fae09e20a4c327000a11b40a481d704d70a84602414981d21444148835512fd03a64a3829112dd018e0028119254e27945608947158a187c0739296809f006402783a918fa0e84043802500c603a411683230bea1ffc53d40e980c6006402783a91a6203a413b89a101320cfc53d40e98032018c499804f02920ea41d3821704a603a20a4c3a91a620e8404380810b060094236845b0f9610a4357891f0b3a171c20986870291018e00c804f075231f41d08087074e020410b802505aa08b419185f50ffe1d8c1a18063016e1f04161826a80c7094c4c48279199a1c0c2c880630baa1fba2c8c92f12250d0e1d483a70102009423683d3016e22f216ac04f00320ea469883a7042e0b542f58591035e09dc08c928d115e239c25c83428b2317ac16a8019009e0ea469883a1074e085c12984c50b2209dc9468897085a0d0a2c8c57d131233341e1859081d3225c08c80e90c3d17ae00c804f075234c41d08087074e02042be802508da116c1e986af016e44b466683c301711756149934085ab009402780870102184c00c83a91a620e841d3821704a60b542ea81af035609dc0e0889702324a346668343083e260a2eac025009e02041d383a90032) (ReplayFast.packedGroup 6 0x23409b41a38e060afc1378604826f0bd415482c5251a12ac4348b1511b2136c3ba871105f6058c58e40a98752051c11981f5001a2d5c207831d042e045421a841d00e6023405481370e06181422a81a303160b443ea8d4713560324073833c826f10740548435058a068c46b928d026d068e21a841d099621e42e4835d238e1c5415d816386922c420a3c073185904de3c5813705262bf457b87a315dd04de1498af480e700344be807281bb16bc06e8fbf184207ac37386e30f2e1cb46f890c320ce287c0d440dd8b5e115426585f1090a1434297854f0f121e3c3c8874b0e4e1bac1bd81f119e101ce00680dd16ae47342e284350df208cc18e828104f6248409b85db04721c0c302845500e6068c0ce866b0d321bfa039c4ab055202ac00685c5073a10745ab831d042e16bc98a84cb0fda2154167848502ce172c08a82d10bfa1e9c33488ab06e2138415d87750ee21dcc3d487170e7201cc0a386310c4a0cbc5cf407380e61b0a0a3c14707ee194c86d90c3059230e20a3cc210f621c843968df11fea402209bc2811242176c17a40dd801a2d5c8e682811242176c4d2886f064a398c0a340d187da0f5c7ce40c99d923afc1ef8e70806f02349a9400d84ae09b4006804f0af61604646400d809e1634136804f006e0b54012846b048a01ec69880870102116435785270742085c02782d105d2181c5fb843306de357c19d808d0eca175400640b9a6ce304a01bc03704da091403d8d31010e013c05c80c9071a31343bd40c9806e09b405c824500f631f469883a1010e020410b804f004a023414d80c908da116c06886af01ba177a064cc13019211ec3429155258a093424f8742819311543f7892f0192121426591591312333205cc04f03ad00de0278cab048a085c03d826d05a2088c18e8d31010e02040278025006e04dc22d81450d5e03140ed842f017104de162824d0c0900de122821700f609b41688223063a0e840438081045a01c4027846d08aa0bd434c8037018a068c38e4037809e0a6c04682f5055212ac1688025006e04dc66680dd13120ae4466413785864a4458a81630d9e1b4438787752632137458c4037822a16bc2108749006e0d7c1458c770a9e09342af84ed0f1e1d0c36582cf020e04da136c3a900f701ec12bc04f24a9088e0048c2119ee0f9437e42139826075a03dc213048a01ec34e871b046647841d585bd10660c8a0ffc1ff044500364af895912c22594006896684472c0c5758b070e7a2c02109c245063a01ec34e871b0b02013c012860d046647841d585bd042619b4306831d05a2193410b863f0c7a201c8ac845b028a0b9c33980c5011a13c4610882f1245084e0fa81d108da197c0fc82bc815325744b58343122d01ee122807b0b7e1a1c33f804f1956084c940832304662654895808d03ae088c609824f01720934054422388da304a109c245063a01ec2df826280f7013c655802500f62ec423141d7811a3042052c55f192e0f1a03dc245009e1c6c1ce807b046607d40e8846d08b611cc09485af042e02340eb832322562654185824b049e02941118212814b13c40528a8f145a0b6c41d80cc849f03140248614849726344f88b05257e2c220ebc08d0252107418e814505ce03140a7c8790ff62c5426c81d7104e44fc58c407b8b5e01ec6559281042e0234119912b06423042054c33b042501ee03d8bf719560c7431085bd046607d40e884f50322092c23d8605093a0f0a03dc45508d62fdc655831d0c4216f420e8217022a08cc0fa81d109ea06446158331098a192c17a824f00f6068c136407b8652062c04682d1004a39ac0548257029e014419b833d00f63a441758ec280f7023403d80e712ba25ac1a1c71512cd0cf679782eb1de50cde610837b11a61ca445386cd01ce455c77d433197ee32ac31085bd03ea07440c887db093611e2196c57509450c8608a8a6114fa175c3e18d1485df34c433642d58a4e32ac30842c393f210b448b42bd906a18841b642b7828a49bc40342a78aba23b212ac04f0b1909160278c2c841713d435041e38d1a07ba0bac2a7120d04c61da8ed8814b13c4547880d01ce0b6a027c025009e029409881750c0608c20e3c3a307321052098c04f014a16140984175814a16140b8411b93ee4eb2052c04f02ea0294293846f03c6071c10b87e104a6046c44b41e382ea0ea411b81c7814a05c20bcc681127105d602780a5026311bc05040df8bca255a052c04f08de15f40278527004a1164239846b02624a0419685e102ea037c04080870752029445e8277114a359405b81278c26049a06fc0df046d05d602781312502037c00280f903ea07440f188ba8263013c235847308b2037c2be8253004a0b4430385dd0262085c99f82ef046e08c46988081010e081c357870504f2461c0bc8897115e17541a14131804a013c30385dd0a4e14ec168846b08e6116406f857d0be6001407c81f50a8a150c1d5841d0b7e10d404f82ef254e05d4159917f026222bc4a98d3f11ea1c541648acc82eb03e410589050489037e027847301be013c293832d250205d415b8d31004a11bc2358323058609542d181c71aca461412d4255804a081415e825504b50b0e293832d2502009416185a3038e359419e8a7a8587085c1298025040a252c45082bd8f8206ba12ac5e304aa29ea15bc0df009e))))) (q (q (q (ReplayFast.packedGroup 6 0x11c4135845b08da1284338825b053a051e453843a819746ec40584ca817302349718b3e80e701cc07f80b90646051c1198029017a02e418180ca828f051c05c81a2828f051c05c807304660794451832322560814103856f0c9e114431187b70ce1051e05c8233225602e403980290292304c2c6802901420534274815f08d20fd40a34149817201cc01481770196009413d823311461404444820507ea15bc32791e108ae0eaa0a3c149028d05de05c8322828f00a4071814707320aea05cc07300520c7417a8185017207640d380bd099205dc9378671012a0b3a05cc07301fe01cc0c281e9063a00a411980b908ea225208bc08d005229245258a3d13a21eb452340b991460e4418e80290b0e028413b84570732045c23487470f1a0b4401480b914220934215841f175e0d1c53f424d964228ec3d983470f2616ec5dc40b98052038c15d80b9049a064c59084ad081909367af8f951f4e06dc74141e98ce20c740f441a783b2069a0c2c2f500e6061412641a79b3a069a126c029063a08cc07f88a315f207d4353845f13de1d1c04680ed049a076440b81e988d2098a0c2c31d005208cc40d80ff1146061413b86d7177e053410a81171a71061607f80b5046607a40c282d1005209ec198807f07d200a434f807f066607e400f84490e8e188435043319146038c00f87470e06220c15d825b10820cb2126c08d04990ade04680ec829b14a4050411d88d20eaa039c2b72676053415b811d00e600a4119809508ea122a15bc14d18260474124c02905890536119814d05ea0c7408e80730052025423a82150022006c00e928923be0b3c6268d8f067d053608e88c700e5047603980c980520622039c39d023a01cc064823305ae0c7410b843701ee03c41d18115029a01a4949826f056d053620e808d05a200a4071821509fa463419b8249066230840a6433796362d141b88b3e866309242db8c2120290476039831d019203dc078823303ca09ec17a811d01d201a42b7414da05240240a68e9a849309242db90bf1d8e28147ff4249a1c61f3c80040738346032411981e5042e0c8c8958995040a304c2b7898d107a0e8c05e8029083a038c12486dd14ce18c42db85b3052a01cc4ff432f95fa0a545a3424d90f2353c1ae871506d228f2064c32f063a08cc1408217011a363c353843705ea00a41d180c9049a346c74692f706621a7c47782cf004600741b08c2b0e690cc62618670865f0a040d1c233005244ac065cc130589032607180c901961f546a381a30b26016479490b907be430215cc29d082e0fc415c40b991522a2405c4329886e1592190c5bb13ad0bee1a982bc85bb14c419142bd811a0af216dc56f073a167a0fdc44903f6064216bc08d00524c3216ac0290e02023414a8a39068e2bba06bc56301ad066e2cd819a858f025423a86b0858b023435d42c3927e3fe2064c86301910a7614e8ffc857f43742db90de819b243459180cc8147028c28185690d250af67cc8a488577443c76890ef036e4062036c1e500da00aa15ccedb204a43dc0db911a851b43cc76a901d036e4452145c0250fa509f6340868923d248f2136c2df135509ae2309196826f1aa409b414f8d0e497a0a4c149029d092e7e582831f7508e63218cc88447028413e42018a424c720f8c1f11e663d3c1f68f4a83e307c487183ef223507c61f983f121b9068e2919004826317e4098419d905a12ec432414f94d612ec5cc414791c6232a06ec67d01b904de163850c823715bc6474117804a2d048db924f177e1432076c63b118a2cfa074c135023a1fe206eca65096a2e4205cc4b517ad01ce30b84cf252e054c08783cb09c20b246128031021a1dd43bc805900f21c443d48a830d6641c4383874b0f0e0b7421287ab0c6e0802016c00d0b8a02e401683a900e644ac119402d875202e4016846d00e603741918365042e04a40068995049e0234125807d05ae23841f783ed1e0103761d4802d00e60034119811b050102e60398326815309ac074402d815201cc191802d086a00345ab80dd01da031405c869d232902e620e9191002a02e423d868508a614146a188308173071406283650956067429c830506ce02e2076c00d005a112c06e800d00e600b421a841d01da0d5c43981d70faa0b8c06540ed94f606bc25580b98ef602e206ec00d00e60c8c19383a9005a107407680dd018a131423d843f04660c0c609808d0c1503b634e80ec81bb10d42e4807314f613140d7402d801a2d5c8e6800d00e600b419392c316ae085c191839d075210d420e85af004a04dc05b80bf0a62037423d8117258a0c6c10282070a5a0c843e086130a1a05d462280b8822f05f4227802b051a167a06ec6ff046502e646f88da805b00345ab91cd026e01cc193832306ca1f6c1d48435029e11ec016809d2322127c0a3402d801a0ea4039832706460d9409b84350fb62d5c0a781172586085c016825b239629ea016c47b0d0a4c541ce8253004a29ec40591250676114c060824709ee02e401681151f7e037461090dc822f4b0c5ab8116829f0d941fd809d0932051e3e88232826f0034140407380e602a600685c480e70ea420e8073001a051c18e80a9025211b41738145018a19c4119808d03ea053a054c2f5028e0c741d48435083a01cc006840f0df22d5c11981f5015203140e286990346) (ReplayFast.packedGroup 6 0x4043802500f640bc8418537043a1464003907d1b0616d42a787890d460e6c83a8d0d071641e41fc809d069a017c2d4819f0fc9086603d902f210614dc7f2821d000e068483e40878112021a0d0c08d119e37da043cfe501c601ec81790831d5a015c046823a800f01ec8178fe5000e1b8411f83a320e5001e0d09079052e3f94043908500f640bc10c9147228a35dc83a9307209a001c841429780f640bc141904d058a06860439085210616dc03d902f0a6e3f9428f821907ae41cc6598fe5011a333c16040879fca01ec81781a120e608fc3709145010e086484182411d5a03d4021838d209a0e841418d7720e9090629b823f0dc61cb437091450a4a0864046933325f61eea0d0c07b205e3f9410c808d074a420c75683970a3214dc019805720ea1eec32282970435021e78c83a320e6021c7f28f19007201ec817808d047e068437086e9228e1b04444904d011e0a0c05883471e99021e07383a91d5901ee04382a500f5021e7f29083010e04048394087a10602347f28087074a3ab410d839720e9021e03d907d01d60bfa03dcfe52106023403d80871d5a2fac52d9074810f01ec7f2808d2106089c120907309f21b8c39685190742022483a83311be216dc842407b848241cc03d8ead0112021c1d4907d07ca0f8c1e68f19210a41e4027922080f73f940469083048241cc6c1807117d608dc83a807300f642141f1839d20f90cc602789428483090417fc3a71d5909067f29083011a2fac12042dd80b230fa10dc5190452086a167c5190d1a48a2162c88920f10b061d28eac827704ec0504241873241d2023c089009e003402383a50736420c83e90750a6a0014116902f1fca09041608f190f1248843518d0d20f10b060068df7074a41f215ec89d18590ae61ad83551451053e0e68263029e132447d414f857a07341318253017a02dc16083a9099248f40a788ad05720fe420482c507da42bc75b88491fda349484b42c5a11e3abc84381d31fcd0af60e68263058a0af41d482c0858b098c84884c912110af613181cd057a0b062648340857b073405e8ebb04c6424485a822b0d8e0af43e1839d21350af601a85af087a0fe41ce909b1892314215cc43d04860f1a15bc0250bed0736027808903990a763898268839b013c05e80250399098e131804f017a0a7423b808b0a560e946c7429d84c6013c05e898a84c711bc5ac4231a6e220120dac5a115860ebc55f4169a3aa1382086c75d2319024e044809281cb147c41b40d1970e03447c683db1f1101e6191859f064d01d6118800480a7085c160400f93e221d4438861702a601d4585842b09c2182c61282c9252e18c489f87710a6a14542e880590a9a00c4086873b0ec2034c35986c50f3601e48ab8925097a014c62886350e661cbc007875102d219041dd91fe80a710fc26788710b32348496483ad1602031c58383b9076e014a069c10d006214d4351874b0b2a1dfc6288641076e034c202407581ca00a44ad85af00ea27c2072c029085a256a03ac153252e03940c680750369093603989850465082e1a9835103d907fe014802c80ef013c140407582a601dc27087750eb64b043d483cb0c2e4a5c318810f2536276c03a8515133101de03b9224836b13843ba81530c2e0f2c1648631252e043c0da889283db0bfc01482bc83d3157c5e141bba41a06b600280fe834f001408141a3834a27ca02dc0f100b61fda0cdc0a10b190616050828082ef341c6428c6682bf435c86283db21a5052e1f68d9e829300a44a780290b8a107448a80290b5e25444aa84e1021e18c416492970eea00c428a875b25de4b020a0c22d000904ee014800c81c31614050405f80be038209bc3a3001904d62b988f0822f01cc44e40cd80e600a406687bc81ab2b4456b8ab50e7a2b72066c281004a01cc19282f5073a0ad4181884e812707646c781ac80e7035407f80cd0126045c014858d01aa0c8c03981d90052363c6478233035a1ebc18586650cbe082a039c09300e6033408b83230052163406a8d8f04660234895830b11a20e8c20e87cb251200a42c691b7086e326c8d4814b03fd045e01280d5039a024c03980cd06ae04562368670819b00a40c480d5050102960c8830b0e69024e06a80ff011a045c03980d508da00a40648475063a0b4410b80e304661a9c10a8051086e02941d18115019a13c480289e71842024a08bc07301aa363c647811703b206b409d81410335045e03980d50502023418e8233074611b40fa82d10052038c08b86a7017212ec15c40d5826e01cc014813501aa1c2c31781d915f208cc3d7912b056e22d416240d5826e057c09a802500e6012401480bd029a028411984b7266e11dc23281490a8a085406a869f0fe5057e09a8137004a01cc0af870b0c5e02cc57c845f07a5057e09a813700e6012405e84b7266e0524451823304f6151428088890a0d04d609b802500e6012407880f713e6016c09a80b305b904de0398137063a11c4131413f827e01b40a4c471075504de0398149046603dc18e8029026e18bc23a8478826f03c407b81bb05ce009401480bd0ade0534050827700d2082423b8465026e03540f68658829301cc07880f705ce0c7411981490c5e19ac26b4149846603c407b81bb05a20094024821701c6094c05a80bd0ade09ec03680510cd6082444492d10b2e)) (q (ReplayFast.packedGroup 6 0x11a47a583e707463d220bcc51f0eaa1d2c375879b05fe07ca076c0ed005205e2139c2c707ae0c1c13982cb05dd09ce16383d7060e370c1e882d50aaa0c2c7c782e5061a3b1c139916f0ca61b9c37287970f2a1ed42fd8bcb0b9e17342d887830f4a18a2186c3a921a90c2e23682ee860f11a417743058182248406242ff8aee2492177c2c707a20f5c1ed82ee85ab0b1c1e883d707b60b54177d10f0746437216ac2c707ae11a47ff42cb88d64392163c2c721960fb4881846d1f3e147401f837b0e4a1e5c881846b08aa44243d09100858f0b1c1d190fc858f33641f3846922050b1603e850e823b199c08e41d58a2e37c20a5c3e30295035e0ea80d683cb079430142778d1e09da160c0670df5011e014804682df191c0b7417f808605fa15cc0250a8d09de2f68334835b01f44f9414d805205320c4c029017a0536140813f808e09e209cc5c7026e170a039c3e307c20f34882405f80e60c7a023c1390b1a158402f8139027e2bc4050938508da240c023413f82721584660814d15e204fc0c4419d86b620b20cac2b915960d4c51b4189835a4a54095417b80a6221a0a6c13f267e33040dd413f827215840a68588827333040ca808901fe0624660808901fe05ec02f8139027e4cfc02a819d216504fe660805f02f60bdc238813f08b64af45dd812a827f017c17b847105a2330404480ff1b1e05ec32681391c2e46a422d933f00a613c44238c21027d06560448276831f0654790818f1efd09de02f87bd25d203220f3c08901f505ee02f811c827315840bd8cc10271017e0448527195a0b0411b82771b1e323c2b081e7161a1834301805e858309dc0c480fe855f013c04491fa852f183402842618aa20fd2127c55b0b5908fe2948c42843b087480d85171ff1087628c852521a907e6181888883c7022402741cf80821464046822703c506d60219220824714dc3b7409783ea074438c806700d209ba043c5810052021c006933f0af61614646408788de11a41d1807f8d3a0bba016c0c5033e01f40cc8049018602742368b27028a11cc238802d16b222b40438339106100b60e2819f00fa066412781cf09ae0514016847308e20064006807f00ea0c347eb81d680ff265445d402d88e611c4236845b004a01f402483a92442048c00d8097013209c41ce80c5033e0514016848709ae22b400c80f9086a0c344ca92a71fae06d2016c145033e025c012807d001a00b4043852d00fe10f2091c049018501fe440841a80fb11b405581a704ca07e4239868f0d0e19b410e807d1ca601fc071812325ca098492a407f88e608740d381f9015609946bc8e5300fa1a1c347866d0dfa0024292823f00fe20445b182618ca60bc40508e4c80ff02f403f423fa5d616346ae8e4d0ca608fa03fc07d0d0e1a3c33681d106c601fc70e80f510f6309a10ec68708e61a3c33681f904a2087405c89df017a12fc590421d83f21a1c239868f0cda094404684b90976098405e8145043a2c3a130ca5d052a2a52128cb7d0972204211fc1d106c60a0c1958b68834f08fc0fc8171074608fc0ea81c3034d08fe0e8823b83ea125a10ec3630ef507e634b86870b8e170c01481d103ea04dc1d1807501f106de9768250834714640468bb71bed02a6054802919c905e69a18423085a2caa0b3c4ad09662b920a3c1471d1e3fbc7f38b331f69051e2778a8f1d5e1eec818413f9ffa436441190e0822f022402880fe819301cc11b40518192014404480d5849a2272064c0d50192014206ac051023a0224014878100e603540508587110a0094192839908e20c9c4d387f50d7a05e431140d581121e0408b805180a2022404fc2371139014608e80ab0ada022401480e30afe073413b80b5046e014c09f841d086e027c02881cb01aa27cc02340d582ce0bdc09488be80a3094c01291b72352211c85980d51086136c17b877310321ce402883f706f209840a3413f80a6022411b811d04ee02ec05a81cd0b0e15fc012802911462be48db81b70c4604fc0d1809f04d246a41578842827f009417b813f063223e20dbc88500521f745fe83f504d2211c85341a381b6230a08ec1a3011206dc0fc811d046e296a0fcc0250cbe19940d181f9043a188c2c3857f036e02240148437046e07e442e848f062908760db846d14860464007c08d001d06de0d181f503a2022403981f503a206dc45c8326836f0c2c19241a38346132404481b7046a0224039836305a906de44e81a3843a022408e823b047e161c2bf821d01121ddc0d18c8f1b1e017a0d1c0250052038c05a80bb0e4606dc0d18046836f0d8c6c58d991812338444881b6847f00a423480a084770224014938b014201cc2ec8780843b08749c5821d120611b410e8381011200a47ed8119131a2b044f28ac5158e054c30b842b1849087601482190722087497888b9073211b405082c7060e0bd210ec08900e6070c0ea91fc843302240d8c32725be01ca007c98d1612003c5824087890e026c182875880f715742c7405f8b0e053c012831900be1f2c68f91bb266e0b2c02687dd079211b4095405f84f2017c5dd8e17098606c202fc585000a013c07f83a302563154023c11900a900e604682252009001e7f2807b205e001c83e9083043a14dc01c8ead0066068201cc07b00724214023807480733f9410c80391e3200f47ba804120e6) (q (ReplayFast.packedGroup 6 0x123209ec437086a0952057c08d005e0b5201dc387065630ba00bc46f0003005c1d1816b015e000401d829f027a06a40bc83ed04b20f5470642598092096426884cf24420a24129818b0caa0b8426082e70e1905e6057803b053e05ac09e81a90092000412c8e4f07ae380491082530bcd04f6057803b027a096419a81788353000468283ed1a2105e60008339197d00ee0b580af0076000412c84d1099e317c6e48dbd0ca20f6c6d581a90dc21d9c260818b05120314652825302f106a63518017027a0cac1ce8da4827b04f419f8c0c827b06a40b58025015e000412e8e4f18520c5c65f83d71c0202741448199033e04f41104317815e005c12c803f073e378c18b8e48867f0ea400b433987da332a12ec01700020fb41d48c34835302bc14f416b815e06a412e80af007600040b58c5f1b9236f4652833908b636da19cc2590ca2146c00b84d1099e33443a7874b0ed21e6c260892503160b440d6416b867200d400b825907da0e746f1832b22ca05aa19cc0011996000419c845b1c790ce63a08258866b0cfc19c8335002d097612e8071005202bc00083431b9236241268dc3099e16dc1158ae28687005c12c833f06720cd61f683348673005c0008338867f0cac8b2863286730e746f64335873a378a12ec0af0353005c00081a9053e03d412e429f8076000464383ed18f5097661483ed186906a600b803b18be03d460640af815e11b465280011b92096426884551b6e06a48a841798f32339a057c46d002e0ea400b8259015e1cdc0bc839d06b105e612c80af0e6e05e422a8cb882f318cc38f84550d460cac61140af806a00fc5f94017815e00041fe825902f2124c12e838519a21d2c3cd84770f42005a12ec0af02f211742494179815e096400083fd080e0d0c0208cd105c205e20d4c74b0f361e82057c00107fa122405783ed092502be12c83a7091a1344269849108ae0e641c288d506ed00ee01d800107fa0fc424983f308d2122201dc00100760e8c1ce83a91b9236946e188b1181900ee057839d04b200ec00083f1062e37b2057c00107e2396a000c25903520d7c1ae8361015e000401d87371c7233fc1ce8ddf070e1a8c1ba400189aa134c63a873719a2000401a874d17de1c241cf838918c502be12c81a9067e0d7c1ae80af06c20ce40068c58815f096419f835f06ba06a41b084d509a2133c1b180af07de0a7c0238437178a2cac24a825c853f003414f84951b2d02be26a84cf00520cd421a80af13590d8e12c835f06ba0f6401d816b0e521bac2588cf286c3100c01d8737070a11541f7848886bf096426883a3073212341bb83870e5e1d44238801722a2115c1c2435d8926135426783a91b8630346c48137049a10dc56b822919cd0cfe19f81a9055d0cfe0d4833f06a306ec027434388aa0e1219fc343067e096401d813b1b360c5c1a8435988aa377a1a8c39d1b190d0e09d8d88867f06a409d8c58867b053402743378752303218bc16b22ca0e1a173c6eb0ed906a619b804f062e135426781a901ea032421b8bc705462b5a0d4c48d066e101c12c82e1198210c4129822714aa1b8437486e70e561d2c3b58797077a0ec42af8bfd1d1a13442678cd1070a4bf422684890caa13040d481930886005c22082e71c950ce626a84cf086e02345954337862e16340289255062f00a4027808d0052133c9a34259870609641d48c3a84b30e0c18b8e611a2e0e1c12c8732866b13542678029086a013c595429f89a2133c59b89bb053e2f5a198c51302963642195c4d509a62fb218bc39d1be50446046804109aa134c112805903de04441c442778d1209dc18b40e980d20814074431f9d763ad41f58e6e86330234076410f84e64452069c1530c2e138461292250eea1dc402c87a90e76054c30b8c2507964a6c318810f244a17442a5803101a646fa02fc2330d4e08da004c00900bd032600480c880b7002402d40a580120292066c009019907ee00481fa854f002415340e9801203a218ac0090a7909be004826e847b002411e430d80121e12162c00910690ab60048658855700243fb4283801219aa13cc00908bd0996004854884bf002427a42438012121a11ac00908fd088e00487ae823f002408f422180120aaa0fbc00904850646004819083cf0a8c43b41d5858a00120e8d319255e04b20e5c04f0b89070e027827a834f00a402792c28123013c04841778b8a0f3a0a5c217000a21ba09cc217000903ee0a590ff07aa444207cd29d03a902863f08a5a80fb1614118407784e640a203ac92113420a0202ec27321c500260d380088017053403b400980fa01d407d800924aa0284186400986c6002c70b8009008e05da005c00b02723532005c00b03a20884141813901f2315c67083a104be01746c5413981f6088c0f3925481f71a5c3438029027101d60e881f500ea03e60e881f5046a03e407d8170801700241b1800b00fa31fc1ec8e051c2e09e2005c36303a207dc91581c30396358404682831b322bbc19583471afa07b4156800a83ef07441b181f701564b6c132808d1ac231746be41f79a16002203ec0ab00fa07da186c00906c622cc0bb430b811a407c88c8ed7222e43d42db821a85ff0e7486042ef805227aa172c70321990b5607380b0859702340f64201807e08040b540f381e61c0a163c1f307d60e641d190f083e7) (ReplayFast.packedGroup 6 0x8dc02684730499013602282bd046e4954026847303fd026e04684108127024c398871502c5024e0aa8b428123107401d4085835e0214165407f8a1213ec2c5401b813e00a404481bb0036066a037c041022500fe01f803d229d0186027823e809700641d380fe807700ec2388469003206ba01dc46908ae0e6401d804b00c2115c23492bd011a00641cc83a701fe0f3c0f087d904fd01862348457003214a437783510b15012e2e28d31094212940e4916b0cf100ee0468019073200ec02585c506a20a6c076823f0825012e01d825b08d200641d380ff07ba2f7407e8255064224f449389bd136e270c4bd81530c2e1efc143862a80770234234846f003201fc1d380ff03c20d443384019874e11a400d8237074600642e2845700560244698804a8033006c11b802b00320d3402b8399074616a400d92a70e8a429c0b3845708e2129434585670075006600c806f08ae012e00d92a709420e641d1802b00c2006c23790a702ce015c025406f803608da00cc3a30056006c23783990d16104c1e790a7003219c4128404b804a012c0628719009e09c43388166807704341a6402b8056006c2378399074611c423484570d72228c01d834f0ce2464412d90a7213e0f44858402b8052006c23783990a5211a414b80510b1207f42748bbf0746115c47486390dde01bc9538269214d006e23483a30056006c1cc88a308ae00ee25284a30d1602743a3857480570e8c00d839908de09340158469007607641a780930136096a049c2d10052038c41c82ba80770d3c8c882d10136024c0b3825b0076480a049c02901c60aec134814b01262efc8f3409b80a219c2049c5f904b901be0b3825b029607648f3402b803611bc0d8401b88d201bc012804b0466006c06080c300ae013c238802b10c2077c1d181cb0d3e024c0be8156812709ec2378bbb038e15940d482c50a861882015c47108ae012c00d80c3009e0304037823308d200942378399074609ec0ef8093037a01e401540939aca077c02b818b0466085c01281ab080205f430987d918b6024c609830b02ea098c14f402b864607e4015401b80de08cc04d815b0386006c92a821507461afa0adc06f02b608cc237831d0606076c23880b7042507e6181864e82b7090c4ca815a82cf059c0fc8ae084cf09cc88d406f85120ae4237839908e211a40ef8025064a099c193806f05ea0ad42f482bc85730a2423884691ac90a7e80c8fa505d64432030c0611abe1d120abc3a30732115c1be8763107e0cb208dc15702350a5e01480510dad0a2602580c50182013c49042638a46146c8124225811a4d220dac4cb16ae129a050c0a11efa06d41d18f76836b3d5c1128f83036a39fc7c082290a4a08dc04682411ed20914071910b14b63de2112c2890c0239fc7c082630e421cb40508f7d22a60892144c0a1051108961ce8f788437057c2c640a181423ddc20e821a814302347ab852507c63e0c0da8e7f01d608943dd910b1ed202847bc41b5836a3ddc1d2821a836b078c04481b505130ea47be41b587ca0f3477181b51ef5086e10d83a71cfd086e0468f811efa16ec1cc8f7904363d5a131c51d06f508961128f5684bb0c1c95642598cba198c0c8414383b248fc012869b035e050c15c423188d607fa0e5c029039507ee3af869512a107e625c8adc835309ec0fd82f482f33a1474081011cf5005e00b895c82ef25ac4ae801712cd05ae1f683e32031057e02b80c4828f00cc3f4411186ae4a3441840e981f6057a033c06701d103d604482e901c344ac21c40b99fb6051a043ca5b0295015e02b80870579015e070808700ae02e2000c0010db50386070880501e9040e11b89d5046503d602b808724a90386043829a812710740bb4087829e132413180e100ae49644028093010e0a0413d89f7064607e40778b62810f015c13180e124b220149c38171046601c404385f313921aac5b840ef9f7e0b7c068409384c6038492c8805247a021c2f98057004a0ba41408921017e024c48e86f502e2272430c8233270e01c4425409384c6038404382e9250a0bb40ef827b24b2201402b81711c2e1a9c5be89c9270e0c7420d86f5079e0dc2043c0870992015c00c8670810f08c404380928173021c92a409f88e20032049c09300ae30b2049c05700fa05c202bc4c900ae024c14b83fe80af015c04984c9004a076491f869b005202f407880f5013e47f42cf87bc813f03d4191809e8127132404940578376015c07780d9004a02cc1e984c906e5015e0ec8089020500ee05e8318802f245c30c8151002e00ec36887110f521b64922816126320c040968fc1169a015c01885d30a2a17fc965879e8077005c4b6877509c20a6c20e8b6b24a9005e1ad835503da256c0a2801712ca12bc26e87750e221ea40e8401786b607b40be84c50076129400b843f12c61fac26e403b8c922a6200bc35b03da13140be84a5087e258c32a8532800700a405c40018002000c1bb80170746369200bc001000637a40808cec8007000c1cc839d0925000e1ce848d0202101a000c03b002e000c0008db719fe149408883a91845000622c80008077000400184590709000e00b8003000200ec2398ca4807734743a687090006124c19583368007000c38f86a30075000e26884d302d6111c222800309ce0dea0b5c74d0e1200ee1c3803b0752)))) (q (q (ReplayFast.packedGroup 6 0x3340598089083a00a415e824d063a17cc031934b09721dd410f87a9013619d431340cd811208dc05982bc818302cc0b740b9801a022406640b381120ada054c0290269025648183fe812702cc956409184e63a1a045c019050101b6289912101c90196012856f029900f604581cb211602447fc85b9012a085c86a809300da01947c582df007a2d8c353812320790196045809112420a040368064812b01b40b840938116024c04890d5039616e400082271ff1024e84583ab042e42ec046800d045a16e47fc90d5043a40f46f887890f22451437580c110be0be437b408381ce4012036c089012a06f4045809301063fe4071808d1d8203fc05a80a9049a43541198beb217601b4693879d08e6116432740a9846e024a04ac08915f2228c1118ec101263fe4071808d21aa08cc5f591e12175024e0448ec1012200a486a85b904560002045c08b21ae0246006908a811715b486a85c500a90136014804c810b054492681d080ff00a45b7407b88d202441d184710032013c0424063969227f41b88b1c808b0114132403f801a0a0201dcb7d13920b245b8401b807e3d6200bc703087a018a006c04f0036015c00680a91781003600685290036015c0278095005200945fb801700f6065a00bc0950036015c027800d0a522fdc014802500f6022c18e8137251a01fc00b803b0a15005e01480fb006e055400b842d0476024a03fc0190019006e0278095005204dc04a800d00fe006c014817508d200ec042407f812a1a7403f829b0b8d02a6294800c812b004412b408b8022091203fc3a30019018e1e780e8809f0044027400182e20254000808b146a0d4c563860d00a3014433840018956022c51a82ef15c60d4c563809509862b7c031808b146a0bbc1a98ac709ba18341a38ad3156e05b43ba87110da21df403f812905ea0aa41598acf00020a14597407f800a0bbc7ad807f09bd0256574808b83120af203fc0ab159e363c99040638e8a09a41c88c4f15b60e0403184dd0eea1d6c96080fc80d716dc120904880cb00b4908400d8022003202ac5b7008f02340184041a05a42dc1d390e700820504825911d0a6e055c7d8402b805214fc416812f00a9004600880290056163418680890c1a040c15e402b802200a4015806508d6011c22c806b177e1b5c58688dd0dde4e1434f825f0c4201fc1088311003a022c05e834b0559022e014813e80ff00ac129804b022d01ae015801104a6012c04480e303ca02e2032c06b002200a4025808908d6022c015802504a60eac2938459062a237436b8b0d25ea08dc16882610dde096c054806480d70044014804b01120eac293802b008e163423a809500fe0c340f4858b26fa198402b826100d647840b18313072a183400e9293059a36748db4011811200441d188a30056035404480290022014411b8529177e011c14580d9017a05ea06cc0d5055e0042054c41d05390046015808901aa08dc0148051177e0044107811c802304ac015805100521a7c044823701d62efc1278211002203640ac812d02760c3c0c8810904ee02a40ec885082773f5c17880a8825b00ac029412b8056035408ec253022f022408b410985ee359c0a2888681d700a402886d703fa03540158089046e03ac084808904a600ac08bc0e301710426014852909d21b22075c13d011200a424184e910d5014606a80eb086e0142075c0d501d60146028835081d70354015811d00520e8c0e68051025624dc22d818f270a20b206ac0290b1a015c014858d00a2035401483a3086e1634015811d011a07b4095893708b6063a06ac029022e1632015c02b011203ac06a402b811204ec1d1802a81d702240758025021204ec1d1831502650426075865b008e03d419d8057068a1834075c0290b1a11bc09d408b817a022a06fc1f31e9d00c659f803101be12ec0f640df80ae12e45a3403189ba1dd407586d10f52037c585812d00622c6c1598b3524aa0b5c5048108806327ec26e87750da21ea406f8b0b025a0af40188b44825b0af418e925513f604b458d40df81be352a096d24500e209342f9812d168903ae3808b2500ae0d245a3403189ba1dd43d487110da205447e09245248e4a840969323006203ac42b40df80ae082a032d0191356434a031c06300ae037c03284b903f5037e06f806582ce018c255817d03b206ac295814510fd018e03184ab00ca211c069895103320a9457141998c7a0af42c2866e81a700a44324065895612ec429863d00ca19bc51a842b033203f44e788251052034c51741998cde0a9451a406580ca273c51a842b048a28bc0718a35104a20a406980fc828700641d540b38456089c74d402d88e611c40ff819f034a48fc0128199016600b405b822108e22082059c14508e600940d28199017a050c05981d504f20564004419b9cca4a6a0cbc1d7251a1dea0afc02902bd0586123816081f70b5c112407380e603ea0bac04f0189051e020814682df085c15e41638a0a0a9a0b0c50902dd056e11381a282af089c0d04155811a4d1a02dc04900b5027e02783a9013e11c4236802d05f9054e0f182bc82273d3c0f981f081fb03f401484e2821b1dd43b986d10daa05840d9819681fb2b9c14a8ab880970e8c025402b805603fa061c089111d030681e8203217501160248281008a012419e404d811a0cba022c2bd008a) (ReplayFast.packedGroup 6 0xb0206dc02502fd036600187fc81af000c0e240d580060f3a069c0032441033600182f28197000c92a40c9804a06e2063c003069903160128612802b000c00a40c1800605c205ec0030de902ee0018b628173000c5b840b580064e1a055c00316f902a600189c8814f000c98a40a38006031204fc00303b5026e00189448113000c4964087800625b201cc00312b100ae001897e8053000c4bc401d80062582008c00312ad002621e80038006022407f800903b202f4043400980560024008831d0112093400e80030052228c01c80f52376253201cc02b0022002418e809b0241002600480db00220224015824d00060c8c3078607004a20fc044805e8013002401c91e1011208cc015409b81120044015824d0be60074014809b0856277425d8a170336288a04dc09b00220224015824d013e0074014842b06b60d4c5f1860d1319027e00e802908562a4a04dc089002200ac12685f3003a000c014809b085604cc1c081831509026e0448011005609342f98009015612ec26e819b0eea04343d4812f0c4e00ac00e842b002200a45c7831d0c3500ae015809a810f00740448003010d026e0148001003a10ac432408795f2228c046822301d90046044800301fe004400e8089000600a49c28143010e44e4000409580160af2018c08d0b76013c018407d809e0044046806124850136026815f00c220142d281a703ee0094304404d80fa057a025d2591009011e0308148808b107403140398112000c0a1401d803a011400680470006459a00ec04b012a147c022800d008e007404480030052038c04d928700aa1a9c01c805921e1012e04a851f001201140068047003a0224001802901c6013404d928700aa00e402c90f10f3a012c124409b803a022411982bc812b01140068003012a0024168804d05be3ea2026c045003a013204ac045001a02240018ed5222a038c14683990aa600f2022c045008f00a400e804680ff062c43682d1133a1bca035c061100901961d480638b8a018602780610632018a030c04f00c610740328029004a00342d38d5f0b8e1a740308cab17ee0eac04f8433023201fa031c063075201aa03fc2f703ad01ae0318153074e085c006808d112d01961d08063809e0af4006823680b70f8c4cd83e102ca40941798f6480970b647d3401d8006022400e804b1d29014600c803c80970024001801d0112006401e81011da5008680e846d02d5007602580890042007411b402180060044025803d0042459c4c7825301c61eec028808910d501460359046808b00440019226804300a401080010057012c0448003010e0eaa010c04b270a007604480030756004413d805f0466000c070801f11120a3a004c08901fe000e00480030112040c010818900390086028800301120c9c95381948013002402880290d3d00260448009004200740158d6301ae00441d18f508043022400181b108d60082015c02100a2000c1fd84370022007400488c08043002400883a30042002400e801104fe00ac0538437078d00ae004801d00220e8c010856b04fd002602d8009003a02f4001805114f6009405a80bb01e20224235802b064e0c8c298883d05b500ae00883a300c600aa004c05b0012007405e805100220e8c0228063803a02f4001805114f602240c3880b055629e41178fdb03290116265802ba30e22b2004c025003a03c405e800301ee011405a80bb00a200441d18089049a002429882ab14f6061c26591870056034202dc01d017a000c028801104f6091c53d405180fe000c193832300ae014407a85f3003a00441d18089083a00a400f806304b20094032831b0502081c10280bb00b60aac13d860902c206042b580ef1f7e299c36e898d01ba05a408082be80ff4e1400e814f00a2000c01584730141018e008827c80a310dc00e801100a21c0c13d40518112000c0d88051003a004400183a3029e3d440d6802b01410146008867100a212ac261801d011209340a7821700c6004400183a3083a038c7a881ad01420e7426d826b0ee21cec03f82e3053200a407182730b6e1a945c68a4d172501fe85b909307ae4292028c70300a2130c00e8011232209fa032c1590235018e03180570052000c407807f164204bc54e40638022018c08a80a080c7000c10c401d80060924014801d00ae0bea026c02d0e150076001824906aa0132001c0030c1a000c00e800d0ce211b405c801d8006004404a400380c602a40a680b50176022400880032612009404d8029086e1a7c0648233046e159418e801d00ca082405140a98136079c00180290339026e05480290002022411b8029000629dc05480290002022412682e905da018c008827b0136094c00183a301c6202c02f88891512132c7df80d104ce278416780b3a1ee0f5c87540a9854600a410b8003033a0a445bf409b81a6026c99f80290d3e018c044800d049a0c74012814d04f608cc00e856f04120ca4051c0f70ade0a0c11a8621014500760318089049a053405d80f701e2003413d83a305d222241198921063a085c1298003003a047c10a81b7018e45dc065825b057e2a3c7df409b80522f7c014800306b62a32031c003011a07b41ad804c8007015c06680a9063a000c059841d0052026c04681050ae2018a054c003018202cc054400380ae000a04dc029008d000e059808d0006)) (q (ReplayFast.packedGroup 6 0xe62db865700d900c601d8007000a017c1d54007800a08dc01a8031005608e42398006806300d410b803b00720104046803500562a3c0184039801a012401382d3009a00e201dc019001d00e601582df1ee5001e01582e1000d00ae0158019012a00ac00c8005046e003e006800e800316dc000402b8012009c002801b011a085c01c803500560034119898f0f3a07bc3718a8f0e5a0b7c0bc8f871f22454c7c74039801200ac18e80050466017c0fa8005075600b40128037083a1c54014403185be031a013c01d004e00ae0118008804f003400982808047001411b402185ea00d2005c069000b007400583a90096007412983a70752001401e8021002b085c547400587420ea40028081002a070401c80db082a106401180a70d221a0c345844f0479005600a80710062007400280810076010c1d083a900de004c13d80c5035600e401384c51775005600283e300760ea41d38071042e020400a8253008a011c02882e308d600aa028c3e107c62a3c812404784a62a3c02d404580760e9c4c7821707c20f341f183a10752011c02d82b10dc61cb40288053008a11b403940458102027406180e50089014e9708f9680a33ebc88d80cd220d011e01d83a70102263c1d083a9008e030c064818b020e21b2023c3cd07c6441c87680750a6a056a00ac3a10752005406d8038804304e4010815322ce0002010c04700420064040901b043a00f401d901d00ea0134028816b013a030c064814f1ebe041c03f4047803200f41d082172036401c29a800d028240748b38fbb066203e43c4824b008e1a8c079405186f20142010c02100a601f48b3405180ea03340b5402180fa0084028405380a2014c0068fea80a73d7c80f86330e421cb480d8515203a194c171820109d604e42a7404786f201d40e7810e8077013c0234003800600ea000c0030001005e0018016809b000c02a404980060612022c00301b100e600180d4806f000c05e4035800602ea017c003017100b600180b48053000c0554025800602a200fc0030d3d007600180ca801f000c14080ca800f0b4c00340038012000c030800f00ca08dc009c02d009203c2007c0650006006411b800300c60e74077808d0026085c03085af03fe015c22c801d0146007c13d8703013203440c9800e803f000c02680290026085c03085af0166128412d8098803b000c02680290316077c6b28c4b2322003c00e80b7005d003e03080d1011a004c10b85af001e3efc08082cf21810076001804d00f200bc05f80e10049003e009851300c2034404682170b5e0b447df809902020bac1ed90c68007007c035808d00060d540298afd0526021a001c00300a6003a001c06100f60194031841d063a08cc0fa8281011a00dc07180fb003a000a017c08d001e0d54043808d05262ca200ec7150d69004e03183a30026094c10b8061003a438c5479028803b09cc07787030026018413d4013805e0234077821700c2004c38180348027007403d8065046600a4017808d01ae0134077821700c2044418e8039002631b401a4039803a00bc046821700c2034c01ac077151e0172017c019003b023403d8061003a015c089401d81de018400e87030069007600e8217005e0fc40318039072e416c02282751ffd01160478397073e3b1c0c586e90d8202ba01cc02f07e200e403183a907463b1c02c821700c2263c0418ffe80730b1c85f402f80c200bc8304035810a0242017c01d011e062c031821700c20ea41ce8edd21f2039c01780b10d6e0b7200ec04500c600d41d4801c806b018c03083a3012100760778703011a07b41d680610b5e00747a78e7701be3c547998557006a0d6c2bc401d83da02b40748039003a12ec39f9234810b0e8c031407b80ca08da018c07b00d200c41d48815211e00c41d4803d21223f9c11383eb1e3616dc0468341019a028416783a1210d00c61d48061211e00c401e407b874e01a603d8eb500d20e8c757407b80d23abc03d841d00320c7a034c06900fa3aea034c06907da3ada034c069010a03344d8406986f201a2042c379011a0284747826d1d5d01a62b6889a80af11a4118405380c20a02025c0630181011e03080ec808300b4075402b80823b7a014c06116ad004600f800980120a4c0048291008e0302004c01100a6012c060806100220af45ab814b14b600a402b885d041a4b3434e8069005612e400440578022052c184804b01820184008814b14b60af4002828101260024026865700550026030814b01de09ec140813101ba0134137800880970a84008cab50136030407a804b002203040308ab501fa015c513934b0eea1b4438887a906aa2ab44f1808506922abc5588b572729015e025835b0021012e02b80890182018455a809b01de012c55984ab019e109c0b980ad09b6278c0c6815d021903d621380ef156502265138293011103be21a806280232aec149801080db08a4667922f00d901d666d82c280df028c0068074803701bc0a3801a818f0b4c7b640b3933a463204ccfbf01a20b3c05990bc8013050c0068435046203bc04c80c7036a0022001c00302ed016e001805a804b009409340f180060c1201dc003007503be00184e481db000c10d40178006005a075c003275903a600185c080eb000c03a40e5804a219a04bc003012d038e0018154806f000c01b40dd8006) (q (ReplayFast.packedGroup 4 0xe0138007009e002c4c780090be60014015801b047200b4012802f0006060c2a086aa80130024609400b809e022a004c0050055001e01380070be600240028033026610740014007809e0054005803f000a09ec49080210012004c11981f5001e003400f867109862eec0168025005200dc0038714801f008413d81bf0382027c13780bf0062008c00b8677077e0492006c01300ce06dc19980110149002e00c803e8003002c002800d001e4aa411b80008067017c01a4007800e336a018cd6b006900ae16880e0804724ec01a4015a5a200d2009c31d0069003e0038fee801b3fc4003c0090046085c00382d118420014003802b001a0054009800f00763b24019821705a202340f5803121c641c47c8810b0dd2077400e827b073a43041b5805903a61ab41fc83b305c90056007800d007600147648f3501ce0234871803117d60bfa007c027007200540078217000e0b44002803b00361f8c371872d0a3e0c74763803d1d8a08cc2db80970a9e14bc10a403d800e00ec10b82d1000a0054740802b1d56147c0c98bfe8073001c1688217184100560468015000e00ec01582f5007200f423590dc807b003401d801d04f600ac1ed8889219500e6003802b05ea11ac01d8217000e0b44002801b0fc61b8c3968031011a454c01c839d2179) (ReplayFast.packedGroup 0 0x74001804f0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33150 : (runProg 6 (evenMask 217) (s33150,get4 s33150 0) p33150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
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
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h32 h38 h82 h87 h88 h94 h96 h100 h102 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u32 (R u30 (R u24 Z1617 24) 30) 32)
  have u16 := (R u32 (R u30 (R u24 Z1620 24) 30) 32)
  have u64 := (R u32 (R u30 (R u24 Z1621 24) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R Z7255 u82 82),(R u1 Z3 1)⟩,⟨Z940,(R (R Z4958 u76 76) u87 87),Z940,Z940⟩,⟨Z1990,Z5970,Z1990,Z1990⟩,⟨(R Z2991 u42 42),Z6615,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u100 Z177 100),Z4282,Z7629,(R u100 Z177 100)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5170 u124 124),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R Z2212 u44 44),(R Z6091 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3249 127),Z6738,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4704 u124 124),(R Z7805 u116 116),(R Z403 u88 88)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5328,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2532 113),(R Z6212 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R Z6915 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),Z4814,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R (R Z5508 u87 87) u124 124),Z1765,Z1765⟩,⟨Z2790,Z6444,Z2790,Z2790⟩,⟨Z3767,(R (R Z7115 u28 28) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4118 u76 76),(R Z7279 u82 82),(R u65 Z27 65)⟩,⟨(R u24 Z977 24),(R (R Z5053 u76 76) u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z2033 38),Z6006,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6640,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4322 u87 87),(R (R Z7664 u28 28) u116 116),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5200,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨Z3317,(R Z6776 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4745 u76 76) u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5358,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2549 49),Z6244,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3633,(R Z6978 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z710,Z4841,Z710,Z710⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5594 u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2826 63),(R Z6490 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3849,Z7150,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4158,Z7363,(R u1 Z45 1)⟩,⟨Z1046,Z5080,Z1046,Z1046⟩,⟨Z2095,Z6032,Z2095,Z2095⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4404,Z7739,(R Z295 u102 102)⟩,⟨Z1274,(R Z5229 u107 107),Z1274,Z1274⟩,⟨(R Z2371 u42 42),Z6156,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3378,Z6841,Z3378,Z3378⟩⟩,⟨⟨Z502,Z4767,Z502,Z502⟩,⟨Z1499,(R (R Z5413 u112 112) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2634 113),Z6286,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3689,(R Z7013 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z744 79),Z4897,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,(R Z5707 u124 124),Z1912,Z1912⟩,⟨(R Z2906 u116 116),(R Z6558 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3885,(R Z7187 u82 82),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4208,(R Z7486 u116 116),(R u65 Z116 65)⟩,⟨Z1083,(R Z5109 u107 107),Z1083,Z1083⟩,⟨(R u106 Z2169 106),Z6064,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3214,(R Z6707 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z349 u87 87),(R Z4508 u124 124),Z7765,(R Z349 u87 87)⟩,⟨(R u30 Z1306 30),Z5306,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z6186 u28 28) u82 82),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3488,(R Z6884 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4791,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u30 Z1525 30),(R Z5442 u87 87),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2733 113),(R Z6338 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3733,(R Z7049 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4921 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1935 38),(R (R Z5871 u112 112) u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z3992 u87 87),(R (R Z7224 u82 82) u116 116),(R Z3992 u87 87),(R Z3992 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4058 u76 76),(R Z7263 u82 82),(R u1 Z9 1)⟩,⟨Z953,(R (R (R Z4964 u76 76) u87 87) u124 124),Z953,Z953⟩,⟨Z2004,(R Z5982 u28 28),Z2004,Z2004⟩,⟨(R u106 Z3008 106),(R Z6620 u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u100 Z186 100),Z4296,(R Z7644 u28 28),(R u100 Z186 100)⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨Z2302,Z6096,Z2302,Z2302⟩,⟨(R u127 Z3253 127),(R Z6748 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4716 u112 112) u124 124),(R Z7816 u116 116),(R u1 Z411 1)⟩,⟨Z1375,(R Z5336 u112 112),Z1375,Z1375⟩,⟨(R u113 Z2536 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3555,Z6924,Z3555,Z3555⟩⟩,⟨⟨Z669,(R Z4822 u112 112),Z669,Z669⟩,⟨(R Z1787 u36 36),Z5531,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2800 u102 102),(R Z6455 u28 28),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3793,Z7129,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4123,(R (R Z7290 u82 82) u116 116),(R u65 Z32 65)⟩,⟨Z986,Z5059,Z986,Z986⟩,⟨Z2040,Z6015,Z2040,Z2040⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),Z6647,(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z244,(R Z4352 u87 87),(R (R Z7670 u28 28) u116 116),Z244⟩,⟨Z1235,(R Z5206 u124 124),Z1235,Z1235⟩,⟨Z2347,Z6135,Z2347,Z2347⟩,⟨Z3322,Z6789,Z3322,Z3322⟩⟩,⟨⟨Z459,(R (R Z4749 u76 76) u124 124),Z459,Z459⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨(R u113 Z2573 113),Z6256,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3641,Z6992,Z3641,Z3641⟩⟩,⟨⟨Z719,(R Z4847 u124 124),Z719,Z719⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5640 u107 107),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3860,Z7156,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4172,Z7381,(R u65 Z66 65)⟩,⟨(R Z1070 u87 87),Z5085,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2107 u42 42),Z6038,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3166 127),(R Z6691 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4448 u107 107),Z7744,(R Z299 u102 102)⟩,⟨Z1283,(R Z5233 u124 124),Z1283,Z1283⟩,⟨(R u106 Z2393 106),Z6162,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3417,Z6846,Z3417,Z3417⟩⟩,⟨⟨(R Z506 u76 76),Z4771,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5417 u124 124),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2656,Z6292,Z2656,Z2656⟩,⟨Z3696,(R Z7019 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z748 79),(R Z4901 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R (R Z5833 u112 112) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6563,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3918,(R Z7194 u82 82),Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4250,Z7589,(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R Z5113 u124 124),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6071,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3224,Z6712,Z3224,Z3224⟩⟩,⟨⟨(R u24 Z369 24),Z4632,Z7769,(R u24 Z369 24)⟩,⟨Z1318,Z5311,Z1318,Z1318⟩,⟨(R u49 Z2514 49),(R Z6196 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,Z6894,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z620 15),Z4796,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5453 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6402 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3745,(R Z7056 u28 28),Z3745,Z3745⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4933 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1939 38),Z5915,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2953 113),(R Z6591 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4000,(R (R Z7230 u28 28) u82 82),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4068 u76 76),(R (R Z7269 u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R Z966 u87 87),(R (R Z5032 u76 76) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2019,Z5994,Z2019,Z2019⟩,⟨(R Z3013 u124 124),Z6626,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4303,(R Z7650 u28 28),(R u1 Z201 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5189 u112 112),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2318,(R Z6102 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R Z6754 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4732 u124 124),Z7828,(R u1 Z424 1)⟩,⟨Z1387,Z5340,Z1387,Z1387⟩,⟨Z2541,(R Z6227 u82 82),Z2541,Z2541⟩,⟨Z3575,Z6939,Z3575,Z3575⟩⟩,⟨⟨Z689,Z4826,Z689,Z689⟩,⟨(R u100 Z1798 100),(R Z5577 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2805 u102 102),(R Z6466 u28 28),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3800,Z7135,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4130 u87 87),(R Z7333 u28 28),(R u1 Z37 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5068,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2050,(R Z6020 u116 116),Z2050,Z2050⟩,⟨(R u63 Z3128 63),Z6652,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z268,(R Z4360 u87 87),(R Z7683 u28 28),Z268⟩,⟨Z1260,(R Z5210 u87 87),Z1260,Z1260⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨Z3328,(R Z6820 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z481 u42 42),(R Z4753 u87 87),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1490,Z5396,Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z6264,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3649,Z6997,Z3649,Z3649⟩⟩,⟨⟨(R Z723 u94 94),(R Z4881 u124 124),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1874 38),Z5686,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u24 Z2863 24),Z6543,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3866,(R Z7171 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u124 124),(R Z7427 u28 28),Z88⟩,⟨(R Z1075 u87 87),(R Z5089 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2119 106),Z6050,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3194,Z6696,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z315 15),Z4466,Z7748,(R u15 Z315 15)⟩,⟨Z1288,(R Z5254 u112 112),Z1288,Z1288⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z6865,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z518 15),(R Z4780 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z5429 u87 87) u124 124),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R Z2671 u36 36),Z6311,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3703,Z7036,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z752 79),(R Z4905 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1927 38),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),Z6568,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3958 u112 112),(R (R Z7199 u82 82) u116 116),(R Z3958 u112 112),(R Z3958 u112 112)⟩⟩⟩,⟨⟨⟨Z141,Z4257,Z7595,Z141⟩,⟨(R u30 Z1093 30),(R Z5123 u112 112),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6076,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3228 u94 94),Z6721,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z383,Z4648,(R Z7779 u116 116),Z383⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5319 u87 87),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2524 49),(R Z6202 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R (R Z6905 u28 28) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z632 15),(R Z4800 u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5496 u87 87) u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2767 38),Z6416,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3758,(R Z7104 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z888,(R Z4938 u76 76),Z888,Z888⟩,⟨(R u38 Z1943 38),Z5956,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,Z6598,Z2961,Z2961⟩,⟨(R Z4028 u107 107),(R (R Z7236 u28 28) u82 82),(R Z4028 u107 107),(R Z4028 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R Z7274 u82 82),(R u65 Z23 65)⟩,⟨(R u24 Z971 24),(R (R Z5047 u76 76) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2028,Z6000,Z2028,Z2028⟩,⟨(R u63 Z3025 63),Z6631,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4310,(R (R Z7657 u28 28) u116 116),(R u65 Z225 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5193 u87 87),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2330,Z6108,Z2330,Z2330⟩,⟨(R u127 Z3262 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4736 u76 76) u87 87),Z7832,(R u65 Z440 65)⟩,⟨Z1392,(R Z5348 u112 112),Z1392,Z1392⟩,⟨(R u49 Z2545 49),(R Z6232 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3602,Z6970,Z3602,Z3602⟩⟩,⟨⟨Z702,(R Z4834 u112 112),Z702,Z702⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5583 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2814 63),(R (R Z6482 u28 28) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3830,Z7144,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4138,(R (R Z7340 u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z1023,(R Z5073 u87 87),Z1023,Z1023⟩,⟨Z2066,Z6026,Z2066,Z2066⟩,⟨(R u127 Z3151 127),(R Z6663 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z284,(R Z4368 u87 87),Z7733,Z284⟩,⟨Z1267,(R (R Z5220 u87 87) u124 124),Z1267,Z1267⟩,⟨(R u38 Z2362 38),Z6147,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3355,(R (R Z6826 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z485 u42 42),Z4760,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1494 u94 94),Z5409,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2606 49),Z6272,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3672,Z7001,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z737 15),(R Z4893 u107 107),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1886,(R Z5702 u112 112),Z1886,Z1886⟩,⟨(R u24 Z2875 24),Z6548,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3880,(R Z7180 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4190,Z7449,(R u1 Z92 1)⟩,⟨(R u24 Z1079 24),(R Z5099 u87 87),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6055 u28 28),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3198 u64 64),(R Z6702 u116 116),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u79 Z331 79),Z4494,Z7755,(R u79 Z331 79)⟩,⟨Z1296,Z5289,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R Z6878 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z555 79),(R Z4784 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5438 u87 87),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u49 Z2719 49),Z6320,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3718,(R Z7043 u82 82),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z786 79),(R Z4916 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1931 38),(R Z5865 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2929 49),Z6575,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3982,(R Z7217 u82 82),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4262,Z7611,(R Z164 u36 36)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5136 u124 124),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u106 Z2182 106),Z6086,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3241 63),Z6729,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z397,(R Z4684 u107 107),(R Z7794 u116 116),Z397⟩,⟨Z1341,(R Z5324 u87 87),Z1341,Z1341⟩,⟨(R u113 Z2528 113),(R Z6207 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,(R Z6910 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4809 u87 87) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R (R Z5504 u87 87) u112 112) u124 124),Z1712,Z1712⟩,⟨Z2775,Z6434,Z2775,Z2775⟩,⟨Z3762,(R Z7109 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z934,(R (R Z4948 u76 76) u112 112),Z934,Z934⟩,⟨Z1977,(R Z5963 u82 82),Z1977,Z1977⟩,⟨Z2978,Z6603,Z2978,Z2978⟩,⟨Z4038,(R Z7250 u82 82),Z4038,Z4038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R Z7256 u82 82),(R u1 Z5 1)⟩,⟨Z941,(R (R Z4961 u76 76) u87 87),Z941,Z941⟩,⟨Z1996,Z5972,Z1996,Z1996⟩,⟨(R u106 Z2997 106),Z6616,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z179,Z4284,(R Z7631 u116 116),Z179⟩,⟨(R u24 Z1130 24),(R (R Z5179 u107 107) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2214 u44 44),(R Z6092 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3250 127),Z6741,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4706,(R Z7812 u116 116),(R Z404 u88 88)⟩,⟨Z1369,Z5332,Z1369,Z1369⟩,⟨(R u113 Z2533 113),(R Z6218 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3546,(R Z6916 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z658 79),Z4818,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,(R Z5526 u107 107),Z1782,Z1782⟩,⟨Z2792,Z6446,Z2792,Z2792⟩,⟨Z3771,(R Z7116 u28 28),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4120 u76 76),(R (R Z7287 u82 82) u116 116),(R u65 Z28 65)⟩,⟨Z980,(R (R Z5054 u76 76) u124 124),Z980,Z980⟩,⟨(R u38 Z2034 38),Z6007,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3073,(R Z6642 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z237 65),(R Z4324 u87 87),(R Z7665 u28 28),(R u65 Z237 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5203,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨Z3318,(R Z6781 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z450 65),(R Z4746 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5359 u112 112),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2550 49),(R Z6246 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3635,(R (R Z6979 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z712,(R Z4843 u107 107),Z712,Z712⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5597,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2834 127),Z6534,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3854,Z7152,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,Z7370,(R u65 Z62 65)⟩,⟨Z1048,(R Z5082 u107 107),Z1048,Z1048⟩,⟨Z2096,(R Z6034 u82 82),Z2096,Z2096⟩,⟨(R u127 Z3163 127),Z6671,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4408 u112 112),Z7740,(R Z296 u102 102)⟩,⟨Z1277,Z5230,Z1277,Z1277⟩,⟨(R u106 Z2380 106),(R Z6158 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3395,Z6842,Z3395,Z3395⟩⟩,⟨⟨(R u106 Z503 106),Z4768,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5414 u112 112),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u113 Z2635 113),Z6288,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3690,Z7014,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z745 79),(R Z4898 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),(R (R Z5824 u107 107) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6559 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3886,(R (R Z7190 u28 28) u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4240 u112 112),(R Z7571 u28 28),(R u65 Z117 65)⟩,⟨(R u30 Z1084 30),Z5110,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u106 Z2170 106),Z6067,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3215,(R Z6708 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z353,Z4510,(R Z7766 u116 116),Z353⟩,⟨(R u30 Z1307 30),(R Z5307 u112 112),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u49 Z2509 49),(R (R Z6188 u28 28) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z6889 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4793 u107 107),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5450 u87 87) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z6346,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3735,(R (R Z7050 u82 82) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4922 u76 76) u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1936 38),(R Z5872 u124 124),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),Z6587,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3994,(R Z7225 u82 82),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u76 76),(R Z7264 u82 82),(R u1 Z12 1)⟩,⟨Z963,(R (R Z4965 u76 76) u87 87),Z963,Z963⟩,⟨Z2006,Z5990,Z2006,Z2006⟩,⟨Z3009,Z6622,Z3009,Z3009⟩⟩,⟨⟨(R Z188 u76 76),(R Z4298 u112 112),(R Z7645 u28 28),(R Z188 u76 76)⟩,⟨(R Z1155 u31 31),Z5186,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2314,Z6098,Z2314,Z2314⟩,⟨(R u127 Z3254 127),(R Z6749 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4720 u112 112),Z7817,(R u1 Z414 1)⟩,⟨Z1376,Z5337,Z1376,Z1376⟩,⟨(R u113 Z2537 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3557,Z6925,Z3557,Z3557⟩⟩,⟨⟨Z671,Z4823,Z671,Z671⟩,⟨(R Z1788 u36 36),(R Z5562 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2802 u102 102),(R Z6458 u28 28),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3794,Z7130,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4124,(R (R Z7291 u82 82) u116 116),(R u65 Z34 65)⟩,⟨(R u24 Z989 24),Z5061,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z2044 38),Z6016,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6648,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4354 u87 87) u112 112),(R Z7671 u28 28),Z247⟩,⟨Z1242,Z5207,Z1242,Z1242⟩,⟨Z2348,Z6136,Z2348,Z2348⟩,⟨Z3324,Z6808,Z3324,Z3324⟩⟩,⟨⟨Z460,(R Z4750 u76 76),Z460,Z460⟩,⟨(R u30 Z1452 30),(R Z5393 u112 112),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2575 113),Z6258,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3642,Z6993,Z3642,Z3642⟩⟩,⟨⟨(R Z720 u94 94),Z4848,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5649 u112 112),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u127 Z2849 127),Z6539,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3861,Z7157,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4176 u112 112),Z7397,(R u65 Z68 65)⟩,⟨(R Z1071 u87 87),(R Z5086 u124 124),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2108 u42 42),Z6040,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3175,(R Z6692 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z300,Z4452,(R Z7745 u116 116),Z300⟩,⟨Z1285,Z5234,Z1285,Z1285⟩,⟨(R (R Z2398 u102 102) u112 112),Z6163,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3418,Z6847,Z3418,Z3418⟩⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨(R u30 Z1507 30),(R Z5419 u87 87),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2658,Z6298,Z2658,Z2658⟩,⟨Z3697,(R Z7031 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z749 79),Z4902,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z5837 u124 124),Z1923,Z1923⟩,⟨Z2912,Z6564,Z2912,Z2912⟩,⟨Z3922,(R Z7195 u82 82),Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4252,Z7590,(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),Z5114,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6072,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3225 u94 94),Z6713,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4636 u112 112),Z7772,(R u24 Z372 24)⟩,⟨Z1324,(R Z5313 u87 87),Z1324,Z1324⟩,⟨(R u49 Z2515 49),(R Z6198 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,Z6899,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z621 15),(R Z4797 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5484 u87 87) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3747,Z7072,Z3747,Z3747⟩⟩,⟨⟨Z885,(R Z4934 u76 76),Z885,Z885⟩,⟨(R u38 Z1940 38),Z5947,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2955 113),Z6594,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4002,(R (R Z7231 u28 28) u82 82),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u76 76),(R Z7270 u82 82),(R u65 Z20 65)⟩,⟨Z967,(R Z5033 u76 76),Z967,Z967⟩,⟨Z2024,Z5995,Z2024,Z2024⟩,⟨(R u63 Z3019 63),Z6627,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4304,(R Z7651 u28 28),(R u1 Z206 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5190 u124 124),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2319,(R Z6103 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z6756 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4733 u76 76),Z7829,(R u1 Z426 1)⟩,⟨Z1388,Z5344,Z1388,Z1388⟩,⟨(R u49 Z2542 49),(R Z6228 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3578,Z6942,Z3578,Z3578⟩⟩,⟨⟨(R u30 Z690 30),Z4830,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u100 Z1801 100),Z5578,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2806,(R Z6467 u28 28),Z2806,Z2806⟩,⟨Z3811,Z7136,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4132 u87 87),(R Z7334 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5069 u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2055 u36 36),Z6022,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3136 63),Z6658,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z275,(R (R Z4362 u87 87) u124 124),(R Z7684 u28 28),Z275⟩,⟨Z1262,(R Z5214 u87 87),Z1262,Z1262⟩,⟨(R u38 Z2356 38),Z6142,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3351,(R Z6821 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z482 u42 42),Z4754,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1491,(R (R Z5404 u107 107) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2596 49),Z6266,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3651,(R Z6998 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z731 15),Z4882,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1875 38),(R (R Z5694 u107 107) u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u24 Z2866 24),Z6544,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3868,(R Z7173 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4184 u124 124),(R Z7430 u28 28),(R u1 Z89 1)⟩,⟨Z1076,(R Z5090 u87 87),Z1076,Z1076⟩,⟨(R Z2135 u107 107),Z6051,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u30 Z3195 30),Z6698,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z318 15),Z4468,Z7750,(R u15 Z318 15)⟩,⟨(R u30 Z1293 30),Z5255,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,(R Z6866 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z519 15),Z4781,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5430 u87 87),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2700,Z6312,Z2700,Z2700⟩,⟨Z3704,(R Z7038 u82 82),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4906 u76 76) u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1928 38),(R (R Z5859 u107 107) u112 112),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2921 49),Z6570,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3974 u76 76),(R Z7200 u82 82),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z146,Z4258,Z7596,Z146⟩,⟨(R u30 Z1094 30),Z5126,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6078,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3229 u94 94),Z6723,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z390,(R Z4676 u107 107),Z7780,Z390⟩,⟨(R Z1337 u94 94),(R (R Z5321 u87 87) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2525 113),(R Z6203 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R Z6907 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z633 15),(R Z4801 u87 87),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5499 u87 87) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2769 38),Z6423,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3759,Z7105,Z3759,Z3759⟩⟩,⟨⟨Z889,(R Z4940 u76 76),Z889,Z889⟩,⟨(R u38 Z1944 38),Z5959,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2965,Z6599,Z2965,Z2965⟩,⟨Z4032,(R (R Z7237 u28 28) u82 82),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4108 u76 76) u112 112),(R (R Z7275 u82 82) u116 116),(R u65 Z24 65)⟩,⟨Z973,(R Z5050 u76 76),Z973,Z973⟩,⟨Z2029,Z6002,Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6632,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4312,(R Z7658 u28 28),(R u65 Z226 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5194,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2331,Z6110,Z2331,Z2331⟩,⟨(R u127 Z3263 127),(R Z6762 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4737 u76 76),(R Z7849 u116 116),(R u65 Z441 65)⟩,⟨Z1393,Z5349,Z1393,Z1393⟩,⟨(R u49 Z2546 49),Z6234,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3613,(R Z6972 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z704,Z4835,Z704,Z704⟩,⟨(R u100 Z1848 100),(R Z5584 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2815 63),(R (R Z6483 u28 28) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3842,Z7145,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4140,Z7354,(R u1 Z42 1)⟩,⟨Z1025,Z5074,Z1025,Z1025⟩,⟨(R u100 Z2075 100),Z6027,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3152 127),(R Z6664 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z285,Z4374,Z7734,Z285⟩,⟨Z1268,(R Z5221 u87 87),Z1268,Z1268⟩,⟨(R u38 Z2363 38),Z6148,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3357,(R Z6827 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z491,(R Z4764 u112 112),Z491,Z491⟩,⟨(R Z1495 u94 94),(R Z5410 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2610 49),Z6278,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3680,Z7002,Z3680,Z3680⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R Z4894 u112 112),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨Z1891,(R (R Z5703 u112 112) u124 124),Z1891,Z1891⟩,⟨(R u24 Z2878 24),Z6554,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3881,(R Z7181 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4194 u87 87),(R Z7450 u116 116),(R u1 Z101 1)⟩,⟨(R u24 Z1080 24),(R (R Z5100 u87 87) u124 124),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6056 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3208,(R Z6703 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z335 79),Z4496,Z7758,(R u79 Z335 79)⟩,⟨Z1297,(R Z5300 u107 107),Z1297,Z1297⟩,⟨(R (R Z2476 u16 16) u44 44),(R Z6176 u82 82),(R (R Z2476 u16 16) u44 44),(R (R Z2476 u16 16) u44 44)⟩,⟨Z3463,Z6879,Z3463,Z3463⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4785,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R (R Z5439 u87 87) u112 112),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u113 Z2727 113),Z6323,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3719,(R Z7044 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4917 u76 76) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1932 38),(R Z5868 u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2930 49),Z6576,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3986,(R Z7218 u82 82),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4264,(R Z7615 u116 116),(R Z165 u36 36)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5137,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u106 Z2187 106),Z6087,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3242 63),(R Z6731 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4688 u107 107) u124 124),Z7799,(R Z400 u88 88)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5325 u87 87) u124 124),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2529 113),(R Z6208 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3521,(R Z6911 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R Z4810 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5505 u87 87) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2781,Z6436,Z2781,Z2781⟩,⟨Z3763,(R Z7110 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z935,(R Z4949 u76 76),Z935,Z935⟩,⟨Z1978,(R Z5964 u82 82),Z1978,Z1978⟩,⟨(R Z2988 u42 42),Z6604,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z4040,(R Z7251 u82 82),Z4040,Z4040⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4050 u76 76),(R Z7257 u82 82),(R u1 Z6 1)⟩,⟨Z951,(R (R (R Z4962 u76 76) u87 87) u112 112),Z951,Z951⟩,⟨Z2001,Z5978,Z2001,Z2001⟩,⟨Z2998,(R Z6618 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u100 Z180 100),(R Z4292 u107 107),Z7632,(R u100 Z180 100)⟩,⟨(R u24 Z1135 24),(R Z5180 u107 107),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2295,Z6094,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z6745 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4708,Z7813,(R Z405 u88 88)⟩,⟨Z1370,(R Z5334 u107 107),Z1370,Z1370⟩,⟨(R u113 Z2534 113),(R Z6219 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R Z6920 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z659 79),(R Z4820 u107 107),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R Z5528 u112 112),Z1783,Z1783⟩,⟨Z2794,Z6447,Z2794,Z2794⟩,⟨Z3773,(R Z7117 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4121,(R Z7288 u82 82),(R u65 Z29 65)⟩,⟨(R u24 Z982 24),Z5057,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6643 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4348 u87 87) u107 107),(R Z7666 u28 28),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5204 u112 112),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2344,Z6131,Z2344,Z2344⟩,⟨Z3320,Z6783,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4747 u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5360,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2551 49),(R Z6248 u28 28),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3637,(R Z6980 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z715,(R Z4845 u112 112),Z715,Z715⟩,⟨(R u100 Z1857 100),Z5631,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3858,Z7154,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4168 u107 107),(R Z7374 u116 116),(R u65 Z63 65)⟩,⟨Z1057,Z5083,Z1057,Z1057⟩,⟨(R Z2104 u42 42),(R Z6035 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4418,Z7741,(R Z297 u102 102)⟩,⟨Z1280,(R Z5231 u112 112),Z1280,Z1280⟩,⟨(R u106 Z2381 106),(R Z6159 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3412,Z6844,Z3412,Z3412⟩⟩,⟨⟨(R u106 Z504 106),(R Z4769 u87 87),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5415 u124 124),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3691,Z7015,Z3691,Z3691⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4899 u112 112) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),(R Z5828 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6560 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3894,(R Z7192 u82 82),Z3894,Z3894⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4244,(R Z7577 u28 28),(R u65 Z118 65)⟩,⟨(R u30 Z1085 30),(R Z5111 u112 112),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u106 Z2171 106),Z6068,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3217,Z6710,Z3217,Z3217⟩⟩,⟨⟨(R u24 Z359 24),Z4512,(R Z7767 u116 116),(R u24 Z359 24)⟩,⟨Z1308,(R Z5309 u112 112),Z1308,Z1308⟩,⟨(R u49 Z2510 49),(R Z6194 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,Z6891,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4794,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5451 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z6347,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3739,(R Z7051 u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4923 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1937 38),Z5879,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2947 113),Z6588,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3996,(R Z7226 u82 82),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4062 u76 76) u87 87),(R Z7265 u82 82),(R u1 Z15 1)⟩,⟨(R Z964 u87 87),(R Z4976 u76 76),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2015,Z5991,Z2015,Z2015⟩,⟨(R u106 Z3010 106),Z6623,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z194,(R Z4300 u112 112),(R Z7648 u28 28),Z194⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5187 u112 112),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2316,Z6099,Z2316,Z2316⟩,⟨(R u127 Z3255 127),(R Z6751 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4724 u124 124),Z7819,(R u1 Z415 1)⟩,⟨Z1381,(R Z5338 u124 124),Z1381,Z1381⟩,⟨(R u113 Z2538 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3560,(R Z6929 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u30 Z677 30),(R Z4824 u124 124),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1789 u36 36),Z5563,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2803 u102 102),(R Z6459 u28 28),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3795,Z7133,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z35,Z4126,(R Z7292 u82 82),Z35⟩,⟨Z1004,Z5065,Z1004,Z1004⟩,⟨(R u38 Z2045 38),(R Z6018 u116 116),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3124,Z6650,Z3124,Z3124⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4356 u87 87) u112 112),(R Z7672 u28 28),(R u38 Z262 38)⟩,⟨Z1247,(R Z5208 u87 87),Z1247,Z1247⟩,⟨(R u38 Z2350 38),Z6138,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3325,Z6817,Z3325,Z3325⟩⟩,⟨⟨Z470,Z4751,Z470,Z470⟩,⟨(R u30 Z1456 30),Z5394,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6260,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3644,Z6994,Z3644,Z3644⟩⟩,⟨⟨(R Z721 u94 94),(R Z4879 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,(R Z5650 u124 124),Z1871,Z1871⟩,⟨(R Z2855 u87 87),Z6540,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3863,Z7168,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4178,Z7422,(R u65 Z70 65)⟩,⟨(R Z1072 u87 87),Z5087,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u106 Z2115 106),Z6042,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3177,Z6694,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z308 15),(R Z4456 u112 112),Z7746,(R u15 Z308 15)⟩,⟨Z1286,(R Z5241 u107 107),Z1286,Z1286⟩,⟨Z2401,Z6164,Z2401,Z2401⟩,⟨Z3420,Z6859,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z513 15),Z4776,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u30 Z1509 30),(R (R Z5427 u87 87) u112 112),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2665,(R Z6302 u28 28),Z2665,Z2665⟩,⟨Z3699,Z7032,Z3699,Z3699⟩⟩,⟨⟨(R u79 Z750 79),(R Z4903 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1925 38),(R (R Z5853 u107 107) u112 112),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2914 49),Z6566,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨(R Z3950 u107 107),(R Z7196 u82 82),(R Z3950 u107 107),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4254 u87 87),Z7591,(R u65 Z130 65)⟩,⟨(R u30 (R u24 Z1090 24) 30),Z5115,(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6074,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3226 u94 94),(R Z6714 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4644 u124 124),Z7774,(R Z375 u16 16)⟩,⟨Z1330,(R Z5314 u87 87),Z1330,Z1330⟩,⟨(R u49 Z2516 49),(R Z6199 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3498,(R Z6901 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z622 15),Z4798,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5485 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6412,Z2753,Z2753⟩,⟨Z3749,Z7097,Z3749,Z3749⟩⟩,⟨⟨Z886,(R Z4936 u76 76),Z886,Z886⟩,⟨(R u38 Z1941 38),Z5951,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2956 113),Z6595,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4004,(R (R Z7234 u28 28) u82 82),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4098 u76 76) u107 107),(R Z7271 u82 82),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5043 u76 76) u107 107) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2025,Z5996,Z2025,Z2025⟩,⟨(R u63 Z3023 63),Z6628,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4306 u124 124),(R Z7652 u28 28),(R u1 Z213 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5191,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2326,(R Z6104 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z6757 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4734 u76 76),(R Z7830 u116 116),(R u65 Z434 65)⟩,⟨Z1389,(R Z5346 u107 107),Z1389,Z1389⟩,⟨(R u49 Z2543 49),(R Z6230 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3579,(R Z6943 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u30 Z691 30),(R Z4832 u107 107),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1817 u107 107),Z5580,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2808 63),(R Z6478 u28 28),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3813,Z7138,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R Z7336 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5070,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u100 Z2062 100),Z6023,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3138 63),Z6659,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z276,(R (R Z4364 u87 87) u124 124),(R (R Z7685 u28 28) u116 116),Z276⟩,⟨Z1264,(R (R Z5218 u87 87) u112 112),Z1264,Z1264⟩,⟨(R u38 Z2357 38),Z6143,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3352,(R Z6822 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z483 u42 42),Z4755,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1492,(R Z5405 u107 107),Z1492,Z1492⟩,⟨(R u49 Z2597 49),Z6268,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3661,Z6999,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4890 u107 107) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1879 38),(R Z5698 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2871,Z6546,Z2871,Z2871⟩,⟨Z3874,(R (R Z7176 u28 28) u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4186,(R (R Z7431 u28 28) u116 116),(R u1 Z90 1)⟩,⟨(R u24 Z1077 24),(R Z5097 u87 87),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6052,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u30 Z3196 30),Z6699,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z320 15),Z4482,(R Z7751 u116 116),(R u15 Z320 15)⟩,⟨(R u30 Z1294 30),Z5257,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,Z6867,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z531 15),(R Z4782 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5431 u87 87),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u49 Z2706 49),Z6314,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3706,(R Z7040 u82 82),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z754 79),(R Z4909 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1929 38),(R (R Z5860 u107 107) u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2926 49),Z6572,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨(R Z3976 u76 76),(R Z7201 u82 82),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z152,Z4259,Z7604,Z152⟩,⟨Z1095,(R Z5134 u112 112),Z1095,Z1095⟩,⟨(R u106 Z2179 106),Z6079,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3237 63),Z6727,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z392,(R (R Z4678 u107 107) u112 112),Z7781,Z392⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5322 u87 87),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2526 113),(R Z6204 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R Z6908 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z634 15),(R Z4805 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5502 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2770 38),Z6424,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3760,Z7106,Z3760,Z3760⟩⟩,⟨⟨Z917,(R Z4944 u76 76),Z917,Z917⟩,⟨(R u38 Z1945 38),Z5960,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2966,Z6600,Z2966,Z2966⟩,⟨(R Z4034 u112 112),(R Z7248 u82 82),(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u76 76),(R Z7276 u82 82),(R u65 Z25 65)⟩,⟨Z974,(R (R Z5051 u76 76) u112 112),Z974,Z974⟩,⟨Z2030,Z6003,Z2030,Z2030⟩,⟨(R u127 Z3057 127),Z6638,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4316 u87 87),(R Z7660 u28 28),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5195,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2338,Z6112,Z2338,Z2338⟩,⟨(R u127 Z3292 127),(R Z6763 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u76 76),(R Z7852 u116 116),(R u65 Z446 65)⟩,⟨Z1422,Z5351,Z1422,Z1422⟩,⟨(R u49 Z2547 49),Z6236,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,(R Z6974 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z706,(R Z4836 u124 124),Z706,Z706⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5586 u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2820 63),(R Z6486 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3847,Z7148,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,Z7355,(R u1 Z43 1)⟩,⟨Z1044,Z5075,Z1044,Z1044⟩,⟨(R (R Z2080 u102 102) u112 112),Z6028,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3153 127),Z6667,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z287,Z4392,Z7737,Z287⟩,⟨Z1271,Z5223,Z1271,Z1271⟩,⟨Z2364,Z6154,Z2364,Z2364⟩,⟨Z3359,(R Z6828 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u106 Z492 106),Z4765,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1496 u94 94),Z5411,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2632 113),Z6280,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3682,Z7009,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z742 79),Z4895,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z5704 u112 112),Z1897,Z1897⟩,⟨Z2888,Z6555,Z2888,Z2888⟩,⟨Z3882,(R (R Z7185 u82 82) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4196 u87 87),Z7452,(R u1 Z104 1)⟩,⟨(R u30 Z1081 30),(R Z5101 u87 87),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u106 Z2167 106),Z6062,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3209,(R Z6704 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z341 79),(R Z4498 u112 112),(R Z7763 u116 116),(R u79 Z341 79)⟩,⟨Z1298,(R Z5303 u112 112),Z1298,Z1298⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6182 u82 82),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3465,(R Z6881 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z567,Z4786,Z567,Z567⟩,⟨(R u30 Z1519 30),(R Z5440 u87 87),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2731 113),Z6334,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3722,(R Z7045 u82 82),Z3722,Z3722⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z5869 u112 112) u124 124),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),Z6578,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3988,(R Z7220 u82 82),Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z173,Z4266,Z7617,Z173⟩,⟨(R (R Z1125 u82 82) u88 88),Z5167,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2203,Z6088,Z2203,Z2203⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),Z6735,(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨Z401,(R Z4692 u107 107),(R Z7800 u116 116),Z401⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5326 u87 87),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u113 Z2530 113),(R Z6210 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,(R Z6913 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4811 u87 87) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5506 u87 87) u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2783,(R Z6438 u116 116),Z2783,Z2783⟩,⟨Z3764,(R Z7111 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z938,(R Z4951 u76 76),Z938,Z938⟩,⟨Z1983,Z5966,Z1983,Z1983⟩,⟨(R Z2989 u42 42),Z6607,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨(R Z4042 u124 124),(R Z7253 u82 82),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4052 u76 76),(R Z7258 u82 82),(R u1 Z8 1)⟩,⟨Z952,(R (R Z4963 u76 76) u87 87),Z952,Z952⟩,⟨Z2002,Z5980,Z2002,Z2002⟩,⟨(R u106 Z3001 106),(R Z6619 u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u100 Z183 100),Z4294,(R Z7643 u28 28),(R u100 Z183 100)⟩,⟨(R u24 Z1139 24),(R Z5183 u112 112),(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨Z2300,Z6095,Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z6747,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,(R Z4712 u112 112),(R Z7815 u116 116),Z406⟩,⟨Z1371,Z5335,Z1371,Z1371⟩,⟨(R u113 Z2535 113),(R Z6220 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,Z6922,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z660 79),Z4821,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),Z5529,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2797,(R Z6454 u28 28),Z2797,Z2797⟩,⟨Z3774,Z7128,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4122,(R Z7289 u82 82),(R u65 Z30 65)⟩,⟨(R u24 Z983 24),(R Z5058 u87 87),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2039,Z6014,Z2039,Z2039⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6644 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4349 u87 87),(R Z7669 u28 28),(R u65 Z239 65)⟩,⟨(R u24 Z1205 24),Z5205,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨Z3321,Z6785,Z3321,Z3321⟩⟩,⟨⟨Z455,(R Z4748 u76 76),Z455,Z455⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5361 u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2572 113),Z6254,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3639,(R Z6981 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R Z718 u94 94),Z4846,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5639 u107 107) u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2840 127),Z6536,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3859,(R Z7155 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4170,(R Z7380 u116 116),(R u65 Z65 65)⟩,⟨Z1058,(R Z5084 u112 112),Z1058,Z1058⟩,⟨(R Z2105 u42 42),(R Z6036 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3165 127),(R Z6690 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4420,Z7742,(R Z298 u102 102)⟩,⟨Z1282,Z5232,Z1282,Z1282⟩,⟨Z2384,(R Z6160 u116 116),Z2384,Z2384⟩,⟨Z3413,(R Z6845 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u106 Z505 106),Z4770,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5416,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R Z2645 u116 116),Z6291,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3694,Z7018,Z3694,Z3694⟩⟩,⟨⟨(R u79 Z747 79),(R Z4900 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R Z5832 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6562,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3902,(R Z7193 u82 82),Z3902,Z3902⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4248 u124 124),Z7588,(R u65 Z126 65)⟩,⟨(R u30 (R u24 Z1087 24) 30),Z5112,(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,⟨(R u106 Z2172 106),Z6070,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3220,Z6711,Z3220,Z3220⟩⟩,⟨⟨(R u24 Z365 24),(R Z4628 u107 107),Z7768,(R u24 Z365 24)⟩,⟨Z1317,(R Z5310 u124 124),Z1317,Z1317⟩,⟨(R u49 Z2511 49),(R Z6195 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3493,Z6893,Z3493,Z3493⟩⟩,⟨⟨Z618,(R Z4795 u112 112),Z618,Z618⟩,⟨Z1659,(R (R Z5452 u87 87) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2743 113),Z6348,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3742,(R Z7052 u82 82),Z3742,Z3742⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4932 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1938 38),(R Z5887 u82 82),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2952 113),(R Z6590 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3998,(R (R Z7228 u28 28) u82 82),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4064 u76 76) u87 87),(R Z7268 u82 82),(R u1 Z18 1)⟩,⟨(R Z965 u87 87),(R Z5001 u76 76),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2016,Z5992,Z2016,Z2016⟩,⟨(R u106 Z3011 106),Z6624,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z200 1),Z4302,(R (R Z7649 u28 28) u116 116),(R u1 Z200 1)⟩,⟨(R u24 Z1185 24),(R (R Z5188 u112 112) u124 124),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2317,Z6100,Z2317,Z2317⟩,⟨(R u127 Z3256 127),(R (R Z6752 u28 28) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4730 u124 124),(R Z7827 u116 116),(R u1 Z421 1)⟩,⟨Z1382,Z5339,Z1382,Z1382⟩,⟨(R u113 Z2540 113),(R Z6226 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R Z6934 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u30 Z688 30),Z4825,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u100 Z1797 100),(R Z5574 u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2804 u102 102),(R Z6460 u28 28),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3799,(R Z7134 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4128,Z7331,(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5067 u107 107),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2046 38),(R Z6019 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3127 63),Z6651,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4358 u87 87),(R (R Z7682 u28 28) u116 116),(R u38 Z263 38)⟩,⟨Z1259,(R Z5209 u87 87),Z1259,Z1259⟩,⟨Z2351,Z6139,Z2351,Z2351⟩,⟨Z3327,(R Z6819 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z471,Z4752,Z471,Z471⟩,⟨(R Z1473 u31 31),(R Z5395 u124 124),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2594,Z6262,Z2594,Z2594⟩,⟨Z3647,Z6995,Z3647,Z3647⟩⟩,⟨⟨(R Z722 u94 94),Z4880,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u38 Z1873 38),Z5684,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,Z6542,Z2859,Z2859⟩,⟨Z3864,(R Z7170 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4180,(R Z7424 u28 28),(R Z87 u82 82)⟩,⟨Z1074,(R Z5088 u87 87),Z1074,Z1074⟩,⟨(R u106 Z2116 106),Z6043,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u30 Z3184 30),Z6695,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4464 u124 124),Z7747,(R u15 Z309 15)⟩,⟨Z1287,Z5244,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6166,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3432,Z6861,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z517 15),(R Z4778 u107 107),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u30 Z1510 30),(R Z5428 u87 87),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2670 u36 36),Z6310,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3701,(R Z7034 u116 116),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z751 79),(R Z4904 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1926 38),(R (R Z5857 u107 107) u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2917 49),Z6567,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3954,(R Z7198 u82 82),Z3954,Z3954⟩⟩⟩,⟨⟨⟨Z139,(R Z4256 u87 87),Z7593,Z139⟩,⟨(R u30 (R u24 Z1091 24) 30),Z5119,(R u30 (R u24 Z1091 24) 30),(R u30 (R u24 Z1091 24) 30)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6075,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3227 u94 94),(R Z6719 u28 28),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z380,Z4646,Z7778,Z380⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5315 u87 87),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2517 49),(R Z6200 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3500,(R Z6902 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z631 15),(R Z4799 u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5486 u87 87) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2761 38),Z6414,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3756,Z7098,Z3756,Z3756⟩⟩,⟨⟨Z887,(R (R Z4937 u76 76) u87 87),Z887,Z887⟩,⟨(R u38 Z1942 38),Z5955,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2958 113),Z6596,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4020,(R (R (R Z7235 u28 28) u82 82) u116 116),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4100 u76 76) u107 107),(R Z7272 u82 82),(R u65 Z22 65)⟩,⟨Z970,(R (R Z5044 u76 76) u107 107),Z970,Z970⟩,⟨Z2027,Z5998,Z2027,Z2027⟩,⟨(R u63 Z3024 63),Z6630,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4308 u124 124),(R Z7656 u28 28),(R u65 Z221 65)⟩,⟨(R u24 Z1192 24),(R Z5192 u124 124),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2329,Z6106,Z2329,Z2329⟩,⟨(R u127 Z3261 127),(R Z6760 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4735 u76 76),(R Z7831 u116 116),(R u65 Z437 65)⟩,⟨Z1390,Z5347,Z1390,Z1390⟩,⟨(R u49 Z2544 49),(R Z6231 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,Z6961,Z3589,Z3589⟩⟩,⟨⟨(R Z693 u16 16),Z4833,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u100 Z1845 100),(R Z5581 u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2811 63),(R Z6479 u28 28),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3823,Z7143,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R Z7339 u28 28),(R u1 Z40 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5072,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u100 Z2063 100),Z6024,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3140 63),Z6660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z281,(R Z4366 u87 87),(R Z7687 u28 28),Z281⟩,⟨Z1265,(R Z5219 u87 87),Z1265,Z1265⟩,⟨Z2358,Z6144,Z2358,Z2358⟩,⟨Z3353,(R Z6825 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z484 u42 42),Z4756,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1493,(R Z5408 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2598 49),Z6270,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3663,Z7000,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z735 15),(R Z4891 u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z5701,Z1885,Z1885⟩,⟨(R u24 Z2872 24),Z6547,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3875,(R Z7178 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4188,Z7446,(R u1 Z91 1)⟩,⟨(R u30 (R u24 Z1078 24) 30),(R (R Z5098 u87 87) u112 112),(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6054 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u30 Z3197 30),Z6700,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4492 u107 107),Z7752,(R u79 Z328 79)⟩,⟨(R u30 Z1295 30),(R Z5288 u112 112),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z6868,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z550 79),Z4783,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5435 u87 87),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u49 Z2707 49),Z6316,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,(R (R Z7041 u28 28) u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z757 79),(R Z4913 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1930 38),(R Z5863 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2927 49),Z6574,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3980,(R (R Z7215 u28 28) u82 82),Z3980,Z3980⟩⟩⟩,⟨⟨⟨Z158,Z4260,Z7606,Z158⟩,⟨Z1112,Z5135,Z1112,Z1112⟩,⟨(R u106 Z2180 106),Z6080,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3238 63),(R Z6728 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z394,(R (R Z4680 u107 107) u112 112),Z7792,Z394⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5323 u87 87) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2527 113),(R Z6206 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R Z6909 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4807 u87 87) u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5503 u87 87) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2773 38),Z6426,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3761,(R Z7108 u28 28),Z3761,Z3761⟩⟩,⟨⟨Z922,(R Z4947 u76 76),Z922,Z922⟩,⟨(R u38 Z1950 38),(R Z5962 u82 82),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2976,Z6602,Z2976,Z2976⟩,⟨(R Z4036 u112 112),(R Z7249 u82 82),(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4116 u76 76) u124 124),(R Z7277 u82 82),(R u65 Z26 65)⟩,⟨(R u24 Z976 24),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z2032 38),Z6004,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3062 127),Z6639,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4320 u87 87),(R Z7663 u28 28),(R u65 Z232 65)⟩,⟨(R u24 Z1198 24),Z5196,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2339,Z6118,Z2339,Z2339⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z6767 u28 28),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4743 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1441 u76 76) u96 96),Z5355,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u49 Z2548 49),Z6242,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3632,(R Z6975 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z708,Z4837,Z708,Z708⟩,⟨(R u100 Z1851 100),(R Z5592 u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2821 63),(R Z6488 u28 28),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3848,(R Z7149 u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4144,(R Z7359 u116 116),(R u1 Z44 1)⟩,⟨Z1045,Z5076,Z1045,Z1045⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u127 Z3154 127),Z6668,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z290,(R Z4400 u107 107),(R Z7738 u116 116),Z290⟩,⟨Z1273,Z5227,Z1273,Z1273⟩,⟨(R u38 Z2368 38),Z6155,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3375,Z6840,Z3375,Z3375⟩⟩,⟨⟨(R u106 Z495 106),(R Z4766 u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1497 u94 94),(R Z5412 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6282 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3684,Z7012,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z743 79),(R Z4896 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z5706,Z1911,Z1911⟩,⟨Z2899,Z6556,Z2899,Z2899⟩,⟨Z3883,(R Z7186 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,Z7472,(R u65 Z115 65)⟩,⟨Z1082,Z5103,Z1082,Z1082⟩,⟨(R u106 Z2168 106),Z6063,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3211,(R Z6706 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z344 79),Z4502,Z7764,(R u79 Z344 79)⟩,⟨(R u30 Z1305 30),Z5304,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6184 u82 82),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3467,Z6883,Z3467,Z3467⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4787,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u30 Z1520 30),(R (R Z5441 u87 87) u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2732 113),Z6335,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3724,(R Z7046 u82 82),Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1934 38),(R Z5870 u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),Z6579,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z3990 u87 87),(R Z7223 u82 82),(R Z3990 u87 87),(R Z3990 u87 87)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4268,Z7619,(R u100 Z174 100)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5169,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2204,(R Z6090 u116 116),Z2204,Z2204⟩,⟨(R u127 Z3248 127),(R Z6736 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4696 u112 112),Z7801,(R Z402 u88 88)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5327,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2531 113),(R Z6211 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3525,(R (R Z6914 u82 82) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z656 79),(R Z4812 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5507 u87 87),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2788,Z6442,Z2788,Z2788⟩,⟨Z3765,(R Z7114 u28 28),Z3765,Z3765⟩⟩,⟨⟨Z939,(R (R Z4952 u76 76) u87 87),Z939,Z939⟩,⟨Z1984,Z5968,Z1984,Z1984⟩,⟨(R Z2990 u42 42),Z6608,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨(R Z4044 u124 124),(R (R Z7254 u82 82) u116 116),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33150 ok33150)
