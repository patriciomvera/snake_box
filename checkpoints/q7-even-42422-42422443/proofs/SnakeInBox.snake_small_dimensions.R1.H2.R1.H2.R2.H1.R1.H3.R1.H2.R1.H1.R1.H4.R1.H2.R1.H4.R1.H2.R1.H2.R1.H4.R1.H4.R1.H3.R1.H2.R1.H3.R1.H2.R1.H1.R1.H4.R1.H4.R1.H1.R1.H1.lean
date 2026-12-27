import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s32677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522841) (lf 9002893890470824935436) (lf 90117)) (node (lf 1867908) (lf 9150548910053085855760) (lf 1867908) (lf 1867908)) (node (lf 12175328519691862294538) (lf 1008926169741606964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960523) (lf 990873288258060308) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 3539273) (lf 9002812842170206535722) (lf 13624500363)) (node (lf 12953444497) (lf 8855301932278463594524) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970954113218) (lf 8043681241621995257920) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 1062950674377728056) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 3342709) (lf 1062977062656868412) (lf 1220629)) (node (lf 4362543157) (lf 9298023798844391161900) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8265123242996786741326) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 120960775348316) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736230924) (lf 783705503489703952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 8855364992568851546158) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 122610311561308) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 990893082218823736) (lf 1007711) (lf 1007711)))) (node (node (node (lf 873778601320824964) (lf 3162411) (lf 801722101559345172) (lf 873778601320824964)) (node (lf 19864682534) (lf 7379472334386467536924) (lf 19864682534) (lf 19864682534)) (node (lf 1941701) (lf 8043645207327418089526) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314408036) (lf 1004411579695415334) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95118293049477) (lf 3391829) (lf 9002839868166017318962) (lf 95118293049477)) (node (lf 102816619585683) (lf 963856087936303132) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200348022960848916) (lf 1135012667535818816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329415253) (lf 134155384815676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10470203524) (lf 3408255) (lf 8707908145663846449220) (lf 10470203524)) (node (lf 33539064487979) (lf 1080958476085788716) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 1135043453861691476) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302006923448) (lf 1099008066416705644) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 778273) (lf 79170474770448) (lf 778273) (lf 778273)) (node (lf 11953868501719538221060) (lf 9298239972726016966702) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941733) (lf 1004396184787566604) (lf 1941733) (lf 1941733)) (node (lf 2023615) (lf 990899679288590404) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 891794094777925652) (lf 4765048839)) (node (lf 1417261) (lf 9150368772665060474908) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 1116992771199762486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 1004413778987139114) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3342685) (lf 990893079265771576) (lf 11745222795)) (node (lf 64325524299797) (lf 783720896652492844) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061472918) (lf 8043708267617806041160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908754148) (lf 909835982755938374) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1261038684136980500) (lf 981890277923356707) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 33539064504349) (lf 819750793317351470) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 14497079391) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 891794099207192596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564827) (lf 7600896307069098344464) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1080966172666970164) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 118760074739724) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 129756868706412) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 109960827576452) (lf 3440961) (lf 990910675210174484) (lf 109960827576452)) (node (lf 61026049810471) (lf 8264961085922410414108) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079625) (lf 9150485882748046737466) (lf 16175079625) (lf 16175079625)) (node (lf 13577380161132323242088) (lf 1004418177570586674) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1319057) (lf 3178861) (lf 8707854095871248138296) (lf 1319057)) (node (lf 135801968320663) (lf 1116987273641361452) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 8855419050058031251528) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 990902975072010314) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 702640712344371216) (lf 14698373275) (lf 14698373275)) (node (lf 95509714816837451367415836) (lf 9297996778346138517550) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9445746397716005191840) (lf 14966390844) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067245789) (lf 118758665420842) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346513) (lf 8265042144118633463824) (lf 4362346513) (lf 4362346513)) (node (lf 14564270277) (lf 1080973869248479284) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205487820872) (lf 1004403881905946644) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326211) (lf 6789167508031340363788) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 90119) (lf 3490077) (lf 1062968268711362572) (lf 90119)) (node (lf 3154436103) (lf 9298140877041540218896) (lf 3154436103) (lf 3154436103)) (node (lf 15772377291) (lf 1080987063388209204) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 1062930883168428052) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3260747) (lf 118758664798250) (lf 15944059559941)) (node (lf 105564794618000) (lf 900805693018800156) (lf 105564794618000) (lf 105564794618000)) (node (lf 8929206034056095482002) (lf 9298059838636526469184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 108864469516348) (lf 7718199347) (lf 7718199347))) (node (node (lf 3557007381) (lf 3449251) (lf 8707773037675025088580) (lf 3557007381)) (node (lf 8120639541) (lf 8265042159511796252716) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605909) (lf 9150666037728258162766) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283577) (lf 129756869156972) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682645) (lf 7600842263873569800208) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 981880382318870574) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 129755190984812) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 107761266884668) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 8560090972305744085012) (lf 4630683653)) (node (lf 32438747504683) (lf 8043555121041219354652) (lf 32438747504683) (lf 32438747504683)) (node (lf 1941645) (lf 9298023804341949300790) (lf 1941645) (lf 1941645)) (node (lf 13429788193594314358828) (lf 990883183862710310) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 3424599) (lf 1062947375842558002) (lf 1171471)) (node (lf 133053122240658) (lf 1116978477548601372) (lf 133053122240658) (lf 133053122240658)) (node (lf 12618104422856248672326) (lf 9298122889031309770816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329169461) (lf 945863680263340100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838659603) (lf 79168327147536) (lf 1044953874094161990) (lf 5838659603)) (node (lf 138001260109995) (lf 8855401020266358947884) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 8855446081551400173658) (lf 14832853149) (lf 14832853149)) (node (lf 8389615707) (lf 828739306377379852) (lf 8389615707) (lf 8389615707))) (node (node (lf 778267) (lf 1080943082922737680) (lf 778267) (lf 778267)) (node (lf 1026930679425286276) (lf 900819985864507444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 105012756185100) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 909835985507401798) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1062930883168141332) (lf 13355786375)) (node (lf 59927477723149) (lf 900805692213329948) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695889) (lf 9150666024534118629430) (lf 1695889) (lf 1695889)) (node (lf 16175194343) (lf 990885382885965866) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3440993) (lf 972885284000137272) (lf 1187857)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 9298086864632337252424) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 118760544919622) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1116998268757762112) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 95663149187118) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 105013293678612) (lf 1843297) (lf 1843297)) (node (lf 68727732019261) (lf 1044916486538067988) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1826967) (lf 8855274904083629555728) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 927847081589604404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1004423672578670604) (lf 1908841) (lf 1908841)) (node (lf 17249018081) (lf 1098999264485212252) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 8560280123490093989908) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 7379535384781250838556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 1008908577555513402) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200706664) (lf 1044940128856637490) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422740499) (lf 3342701) (lf 945863679390810172) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 9297978762848117375020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 9298167929425630068808) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393833) (lf 1062960569982378058) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143888187405) (lf 9150287701274697891856) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 942183) (lf 108864470057030) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 97865662169138) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12953329821) (lf 927820693713305616) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 981897974504865844) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899593) (lf 882810540257738772) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326221) (lf 9002776796880513089548) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 9003056020057410568204) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 9150666003643397701648) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810635) (lf 1135039055815114804) (lf 1810635) (lf 1810635)) (node (lf 16846250187) (lf 860285396503117862) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997286160605194) (lf 3440975) (lf 972888581595545642) (lf 9887652997286160605194)) (node (lf 131954281644176) (lf 9298059818845317169180) (lf 131954281644176) (lf 131954281644176)) (node (lf 64327135158341) (lf 8855365002464456196160) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 115455096930364) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 3187075) (lf 9002956971651933814852) (lf 5704687637)) (node (lf 991289) (lf 927836086876094508) (lf 991289) (lf 991289)) (node (lf 53332555767837) (lf 1008926169741606996) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956185305) (lf 134154915053663) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117288054694580748428) (lf 8264925050528321617936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 1135002771931168814) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 134149546344543) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 14496628796) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 7305739396888977145876) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 9297933718055750565916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322920488879339945998) (lf 9298059833138968330294) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980517101) (lf 1098983323579875366) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3391835) (lf 9002956961756329164850) (lf 5301739535)) (node (lf 31339638579221) (lf 8265123215508996046876) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 9298140903429819285568) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676543674628493180980) (lf 990899676537126980) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159239) (lf 1080958476085649452) (lf 9003002015344788996178) (lf 12282159239)) (node (lf 1126004372998078634) (lf 9150566939844758159404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218653) (lf 9150666047623862812768) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 909804099670196236) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614215221262) (lf 7600878292670588829712) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 1080963973643681844) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927719) (lf 882782499154460684) (lf 7449927719) (lf 7449927719)) (node (lf 8658067521) (lf 1098987169857306694) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 8117450179329202356244) (lf 13355901063)) (node (lf 11611234445) (lf 981870486713958428) (lf 11611234445) (lf 11611234445)) (node (lf 16175079631) (lf 864793388674187322) (lf 16175079631) (lf 16175079631)) (node (lf 16040943791) (lf 1099000916034355242) (lf 16040943791) (lf 16040943791))) (node (node (lf 149535729000462) (lf 3539297) (lf 972888582535069752) (lf 149535729000462)) (node (lf 93696104730989123407855638) (lf 864785690750517292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007638) (lf 1080973869248577608) (lf 136354476007638) (lf 136354476007638)) (node (lf 7986798647) (lf 1044943972181205062) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 6346382602065745772560) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 1135002771930906670) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695200) (lf 105014770073642) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 91268592402470) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1318945) (lf 864770298930003984) (lf 1318945) (lf 1318945)) (node (lf 180324806475844) (lf 1008911876090232884) (lf 180324806475844) (lf 180324806475844)) (node (lf 8121032807) (lf 1062972117002059788) (lf 8121032807) (lf 8121032807)) (node (lf 9482761497348356702400) (lf 6567707499954620760076) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 5033517067) (lf 3260741) (lf 9002812839971183280166) (lf 5033517067)) (node (lf 11745419407) (lf 8855274910680699322396) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 8855446063959214129210) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177961) (lf 882810542673657912) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 3441009) (lf 990907372917112892) (lf 10403094675)) (node (lf 3825655861) (lf 9150422824656682041388) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 963883575726997582) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515448) (lf 122610043732050) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237020685) (lf 7084324422609508073488) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 7600959373956556062766) (lf 1564855) (lf 1564855)) (node (lf 876611) (lf 115461539823698) (lf 876611) (lf 876611)) (node (lf 1139548161054703836) (lf 1044932979212484658) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15101075617) (lf 9150512881256066826256) (lf 15101075617) (lf 15101075617)) (node (lf 128107668906121) (lf 1135020364117164084) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 1004411578487455764) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457297) (lf 828739301277106188) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 6789167512429386874900) (lf 1597573)) (node (lf 126455515504774) (lf 774704901304713244) (lf 126455515504774) (lf 126455515504774)) (node (lf 15906611403) (lf 9297996782744185028662) (lf 15906611403) (lf 15906611403)) (node (lf 1941613) (lf 105014501015590) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3162451) (lf 8707908131370195288106) (lf 10537246859)) (node (lf 92484965266054652776169490) (lf 8265069172313467502620) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51132995510293) (lf 981890277923520576) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 120952655151164) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 3506557) (lf 1098997069488488516) (lf 85771907383428)) (node (lf 136352328261814) (lf 9298086849239174463532) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839366271999406669852) (lf 1117015860944044116) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445854497302812360920) (lf 1062972122370768988) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990879889489035404) (lf 819734300642934800) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728707) (lf 8855446057362144362542) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 747674510333100044) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 134149546344508) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1613957) (lf 3162419) (lf 8560117993903508357140) (lf 1613957)) (node (lf 1053944579064430763) (lf 7084333436405832597532) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714439) (lf 963870381587464246) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 882810541734133802) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3539291) (lf 9003074055346641010738) (lf 5301985295)) (node (lf 64324987412501) (lf 9298167905236374257692) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 9150666030031676768320) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 1062957277017636932) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3825393685) (lf 900825483422728227) (lf 1099008065946943596) (lf 3825393685)) (node (lf 35738222026797) (lf 9298167914032467279916) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 122605479125012) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 801722106659618836) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564833) (lf 8855256889685120040976) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 900822184887795764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 909804096918732812) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 1044950571398529106) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 900799099506311300) (lf 3326269) (lf 972892978165727252) (lf 900799099506311300)) (node (lf 1941677) (lf 1134992876326256668) (lf 1941677) (lf 1941677)) (node (lf 1646737) (lf 9298023806540972556346) (lf 1646737) (lf 1646737)) (node (lf 8855513644349823500462) (lf 1004410480989077554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 3309923) (lf 990910677626093624) (lf 9731940489)) (node (lf 135802102669491) (lf 963864884029063212) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 8265105225299742343240) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 6862891436130552741904) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 9297978763947629002798) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890961569) (lf 122607895642168) (lf 123709890961569) (lf 123709890961569)) (node (lf 114852675792889672658419772) (lf 828755799051796522) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509830173) (lf 8855301925681393827856) (lf 6509830173) (lf 6509830173)) (node (lf 15638012103) (lf 927851479636181044) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 747678908379611156) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227907) (lf 7748299120674179547148) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13624254603) (lf 3211591) (lf 972886382303821862) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7600923335263932383260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 9298276008120105762874) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974505) (lf 118760075100216) (lf 1974505) (lf 1974505))) (node (node (lf 14161207443) (lf 3539313) (lf 129756868476988) (lf 14161207443)) (node (lf 466999) (lf 864785692092792876) (lf 466999) (lf 466999)) (node (lf 8191345281055680184474) (lf 1117005965339295822) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 1062964968028889170) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127537679366701088780) (lf 8264916043329066860560) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 70922862567481) (lf 9150485876150976970798) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 14496628831) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 891813890416492600) (lf 1056879) (lf 1056879))) (node (node (lf 417827) (lf 1080943082922999824) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 136347495596084) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 1004418175557320724) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 118756651532300) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 9002956940865608237068) (lf 155653)) (node (lf 15302230148) (lf 8265123208911926280208) (lf 15302230148) (lf 15302230148)) (node (lf 14698537163) (lf 1080983764853276724) (lf 14698537163) (lf 14698537163)) (node (lf 8255266891) (lf 1004423673115541524) (lf 8255266891) (lf 8255266891))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 828755793951522858) (lf 7453250302387237781643)) (node (lf 16174817455) (lf 9150449837458353291292) (lf 16174817455) (lf 16174817455)) (node (lf 981902380672499858) (lf 8265042170506912530496) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896979) (lf 107764957872188) (lf 7986896979) (lf 7986896979))) (node (node (lf 3556941843) (lf 3252619) (lf 1099005860212703292) (lf 3556941843)) (node (lf 66524816023605) (lf 7600959372857044434988) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555817045) (lf 8855446074954330406990) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775325369) (lf 122610312216668) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86322065875085) (lf 6715398548333900709904) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 9150512897748741242926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 127556167729256) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 1044936277747367992) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3244331) (lf 7231925398996240449556) (lf 1089541)) (node (lf 162734700691494) (lf 7600833263271384809500) (lf 162734700691494) (lf 162734700691494)) (node (lf 1613965) (lf 8265006136212335362102) (lf 1613965) (lf 1613965)) (node (lf 13429734148749317144620) (lf 1004413778718703654) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537246853) (lf 3424597) (lf 882803388063383602) (lf 10537246853)) (node (lf 133603213598867) (lf 981870486714220572) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262509879316) (lf 8265105220901695832128) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867093) (lf 1004411581708681284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 3441023) (lf 9003056050843736145988) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1116987273641623596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 8265123247394833252438) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854496202495295672) (lf 666609719791747084) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 221207) (lf 963849490866274320) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 9298276001523035996206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 860285394758287372) (lf 16443547845) (lf 16443547845)) (node (lf 1958111) (lf 1044942874817134660) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 118757188403220) (lf 9597689991)) (node (lf 33538124898317) (lf 819740897712701468) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695945) (lf 1135007169977679926) (lf 1695945) (lf 1695945)) (node (lf 7449927727) (lf 1004418177033715754) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 3318163) (lf 1062950674377441336) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 7379481350381815316524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 8265069196502723313736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555110105316) (lf 1004413780866187334) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 153935386165268) (lf 981890277923381312) (lf 153935386165268) (lf 153935386165268)) (node (lf 68723570860085) (lf 864786790262145070) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 105012756807692) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 945837294735736852) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 837748701165731856) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 1116994970222805044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 118756651819020) (lf 16577781927) (lf 16577781927)) (node (lf 17249050849) (lf 134154915217524) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1138699) (lf 3473729) (lf 1044953870738718740) (lf 1138699)) (node (lf 11142112669538808283150) (lf 8855256896282189807644) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101141137) (lf 9298059835337991585850) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662171752) (lf 118760075051058) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 3244397) (lf 9003002001051137835064) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1135001672419278892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 9150566955237920948296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 1004423676739420234) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 8043483056850111528976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 107764958429252) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 990885385637429290) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830161) (lf 8855337954478412857360) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 1117002666804314164) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 81368088805396) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 7231889365801174908940) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 1098997065730392076) (lf 155655)) (node (lf 56628003266567) (lf 8855446040869469945872) (lf 56628003266567) (lf 56628003266567)) (node (lf 14698504331) (lf 1117015860944044084) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 1062972117538930708) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3293515) (lf 1098971775351881770) (lf 24740957921293)) (node (lf 131954281660588) (lf 8265042150715703230492) (lf 131954281660588) (lf 131954281660588)) (node (lf 51132995625029) (lf 927847081992372288) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 122608834625596) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 3473785) (lf 972892981386952772) (lf 5704491029)) (node (lf 532537) (lf 8855337969871575646252) (lf 532537) (lf 532537)) (node (lf 51133398294557) (lf 1008923970718318676) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641238745) (lf 129756868477023) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506840682637) (lf 783705505637187600) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 1008901980485746734) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 129751499767903) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 108860778528828) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 9002812830075578630164) (lf 10000343173)) (node (lf 58827831894059) (lf 8264916049926136627228) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970471896088716) (lf 900819986669961270) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091627) (lf 1004423674323501094) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973579) (lf 3490135) (lf 1098976173398392882) (lf 1140973579)) (node (lf 133053390676114) (lf 1134992876326518812) (lf 133053390676114) (lf 133053390676114)) (node (lf 12617996332616565440534) (lf 8265123235300205346880) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434676557187077582389332) (lf 1004418178778546244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 864770297587589136) (lf 1062968273408983122) (lf 5838921751)) (node (lf 138001260109979) (lf 9298122878036193493036) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 9150593986731289870426) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 76974941241356) (lf 8389615675) (lf 8389615675))) (node (node (lf 188431) (lf 1116971880478572560) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 927841584031383604) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 76972189777932) (lf 7986815079) (lf 7986815079)) (node (lf 8658067577) (lf 118760544469062) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 1098959680723976212) (lf 11208351879)) (node (lf 1351139265865949226) (lf 927827290380206108) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 15101190345) (lf 9298239977124063477814) (lf 15101190345) (lf 15101190345)) (node (lf 16175194319) (lf 1004423674591936554) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784716) (lf 3473761) (lf 8117450199120411656248) (lf 1224996691971784716)) (node (lf 65424767508519) (lf 9297942734051098345516) (lf 65424767508519) (lf 65424767508519)) (node (lf 136904298930377) (lf 963880277192114248) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147479) (lf 122610043633734) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 138546787287075) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 1008901980485484590) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313249) (lf 81372988039188) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889558125) (lf 1062930885047582740) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564815) (lf 9297996761853464100880) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 105558753935412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 1044912086343999500) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018049) (lf 1062977064535949416) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033271307) (lf 3178821) (lf 9003001981259928535060) (lf 5033271307)) (node (lf 11745452199) (lf 7600896313666168111132) (lf 11745452199) (lf 11745452199)) (node (lf 47834460741651) (lf 1080966172667183162) (lf 47834460741651) (lf 47834460741651)) (node (lf 132507192107241) (lf 1098983324385181746) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422773267) (lf 3285391) (lf 118760409694268) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 7084387488397454164012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 9150666034429723279432) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621122665) (lf 1062972121162809418) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 33537319477261) (lf 9297861653864642740240) (lf 33537319477261) (lf 33537319477261)) (node (lf 516143) (lf 8855301942174068244526) (lf 516143) (lf 516143)) (node (lf 843843) (lf 122608835166278) (lf 843843) (lf 843843)) (node (lf 1153060609606975724) (lf 882803392626851890) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100813469) (lf 8043708236831480463376) (lf 15100813469) (lf 15100813469)) (node (lf 15638143177) (lf 1008919572671742004) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803273) (lf 882786897200971796) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375377) (lf 801717703512834060) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 9003074034455920082956) (lf 1106053)) (node (lf 127005875298439) (lf 9298239956233342550032) (lf 127005875298439) (lf 127005875298439)) (node (lf 1941707) (lf 1135043453861691444) (lf 1941707) (lf 1941707)) (node (lf 16846250155) (lf 1004400584578973734) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3457359) (lf 1044953872215113770) (lf 9887652997285959254020)) (node (lf 1466419) (lf 927827290783072284) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 9150512907644345892928) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 122609640030268) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 3375485) (lf 990910678431400004) (lf 46732801187861)) (node (lf 136902151184567) (lf 8265069181109560524844) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 1080983764853276756) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 134155385634932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489084564) (lf 8855220860888101011472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 134155384979572) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 120955406614588) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1155205) (lf 3457327) (lf 7748461254658811691028) (lf 1155205)) (node (lf 102816082665643) (lf 783712100559470620) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322920488879339913230) (lf 8265069186607118663734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484325) (lf 1099000915765919782) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 3440987) (lf 1098997068280528946) (lf 3154239499)) (node (lf 64325255864371) (lf 9298140883638609985564) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 8855446067257749012544) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187076642734132) (lf 1004423676336767044) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642887) (lf 105557411659811) (lf 1062970472834891868) (lf 14429642887)) (node (lf 1126004372998078618) (lf 9298140892434703007788) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353181) (lf 9298240000213807661152) (lf 16980353181) (lf 16980353181)) (node (lf 16980599003) (lf 118756652154892) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319067) (lf 819734302656217104) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 1116992771199516724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 1004410478438940684) (lf 6912794663) (lf 6912794663)) (node (lf 8658034801) (lf 1044946173352017994) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 8560172037099036901396) (lf 13356032135)) (node (lf 11611234445) (lf 1008892084880834588) (lf 11611234445) (lf 11611234445)) (node (lf 15101190289) (lf 8265006138411358617658) (lf 15101190289) (lf 15101190289)) (node (lf 16040911055) (lf 1004403883919212594) (lf 16040911055) (lf 16040911055))) (node (node (lf 149535729000460) (lf 3162467) (lf 972892980581646392) (lf 149535729000460)) (node (lf 93696104730989123407757334) (lf 900814488306352172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221000) (lf 1117002666804412488) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986667575) (lf 1062958370959122502) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 6420169578360718196752) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 6863008546213539004462) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695200) (lf 122607492988978) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 118758396985382) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270365) (lf 7896071233846752313360) (lf 270365) (lf 270365)) (node (lf 180326886875206) (lf 1080969471201902644) (lf 180326886875206) (lf 180326886875206)) (node (lf 7047274569) (lf 1098983321835044876) (lf 7047274569) (lf 7047274569)) (node (lf 3162371) (lf 6789068428839538032652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3293509) (lf 891803990382575654) (lf 9597722763)) (node (lf 16040452263) (lf 9150422815860589019164) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 9298167921729048674362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177961) (lf 1004410481391730744) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013707411) (lf 3457393) (lf 1098993765584617532) (lf 12013707411)) (node (lf 4362543159) (lf 9297996777246626889772) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855771) (lf 981897974504915022) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872496543863466164280) (lf 990907373118521426) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51131384569877) (lf 7379472327789397770256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 900815588623450158) (lf 1564847) (lf 1564847)) (node (lf 876579) (lf 115457848500306) (lf 876579) (lf 876579)) (node (lf 1153060609204256988) (lf 1098976174741028914) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1008911880453062800) (lf 963849490866536464) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8560262138234951729288) (lf 119852807913524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129425608) (lf 909808494965243924) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490065) (lf 972878683977482252) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 765693304540315668) (lf 1138823)) (node (lf 126456052375686) (lf 6715389547731715719196) (lf 126456052375686) (lf 126456052375686)) (node (lf 14832722061) (lf 7379562420672666271798) (lf 14832722061) (lf 14832722061)) (node (lf 68727060930667) (lf 122606687060006) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293082253) (lf 3227987) (lf 9003056036550084984874) (lf 95118293082253)) (node (lf 92487031319406406334308386) (lf 8855364982673246896156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045589) (lf 1008911876090396736) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 122610311200828) (lf 16309182643) (lf 16309182643))) (node (node (lf 10470203538) (lf 3539325) (lf 8560280149878373056580) (lf 10470203538)) (node (lf 16644513974) (lf 963864884029325356) (lf 16644513974) (lf 16644513974)) (node (lf 12839492374438441861148) (lf 1135030259721961556) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360888) (lf 1099000919389798492) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270363) (lf 864770297587728400) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 9150593962542034059310) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1004393985764278284) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 909834885995774020) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3227955) (lf 8707691946493453205524) (lf 1105927)) (node (lf 1053937981860438154) (lf 7600842270470639566876) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893165199) (lf 981884780365381686) (lf 13893165199) (lf 13893165199)) (node (lf 7584211051) (lf 882798991828877354) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956871) (lf 3178845) (lf 882806686598266936) (lf 9731956871)) (node (lf 33538930286613) (lf 9150666010240467468316) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 9298239982621621616704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863588) (lf 1062957271447494724) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3825475605) (lf 900825483422752832) (lf 8707908158857985982556) (lf 3825475605)) (node (lf 35738222026781) (lf 9150666019036560490540) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 107764958093380) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 828743704423890964) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826977) (lf 9150404794865009737744) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 102260219002932) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 1004413776973873164) (lf 15638257831) (lf 15638257831)) (node (lf 8657969217) (lf 1098993766927073362) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 900799099506311300) (lf 3350935) (lf 8117513229723985657876) (lf 900799099506311300)) (node (lf 15906218125) (lf 7084369465202851627036) (lf 15906218125) (lf 15906218125)) (node (lf 1974497) (lf 900822185693216826) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 891817741525762098) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 3342691) (lf 1044953873154637880) (lf 9731940489)) (node (lf 101717107859607) (lf 981879282806980652) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 8855401035659521736776) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 118760813355082) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 7084252365015470014480) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 7084387489496965791790) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304993) (lf 9127321660) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658288700) (lf 93467615658026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 9150449830861283524624) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 109956800512052) (lf 13490512009) (lf 13490512009)) (node (lf 8121098345) (lf 1004393986301149204) (lf 8121098345) (lf 8121098345)) (node (lf 3252619) (lf 972858892767887372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476787339) (lf 3375433) (lf 1044953871946678310) (lf 11476787339)) (node (lf 12953444525) (lf 864776895999770652) (lf 12953444525) (lf 12953444525)) (node (lf 133605361377491) (lf 7600959383852160712768) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105585) (lf 122610043519032) (lf 2105585) (lf 2105585))) (node (node (lf 12013756563) (lf 3178869) (lf 134154915053628) (lf 12013756563)) (node (lf 8120639543) (lf 8265006130714777223212) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 1135020364117213262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554777) (lf 1062972121699680338) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 8855211853688846254096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 9298059828740921819182) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 14967046280) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 909828288926007352) (lf 1056863) (lf 1056863))) (node (node (lf 1409156) (lf 1116971880478834704) (lf 1409156) (lf 1409156)) (node (lf 12175328519692063694914) (lf 138546787287092) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 118760074805268) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 1098955282677465100) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 990910674673303564) (lf 286725)) (node (lf 1368103) (lf 8855419019271705673744) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1117012562409111604) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 1044940126843371540) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3195211) (lf 972878685990748202) (lf 1155085)) (node (lf 12953428113) (lf 9298023790048298139676) (lf 12953428113) (lf 12953428113)) (node (lf 1089988771729391762) (lf 8855337980866691924032) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 107758515421244) (lf 7986896947) (lf 7986896947))) (node (node (lf 5704425491) (lf 3375481) (lf 1099008059235991612) (lf 5704425491)) (node (lf 466997) (lf 900814489111822380) (lf 466997) (lf 466997)) (node (lf 68725987057755) (lf 9150593980134220103758) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 127557845901416) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 7084333429808762830864) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526433) (lf 9298086850338686091310) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 127552476479583) (lf 1990891) (lf 1990891)) (node (lf 974943) (lf 1062950676256882744) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 7748434233061047418900) (lf 1409392645)) (node (lf 19865075768) (lf 774704903452196892) (lf 19865075768) (lf 19865075768)) (node (lf 1941725) (lf 8855301946572114755638) (lf 1941725) (lf 1941725)) (node (lf 13429788193594314407980) (lf 1004418176765280294) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11611119757) (lf 3359063) (lf 118759201669170) (lf 11611119757)) (node (lf 102266796662930) (lf 1008892084881096732) (lf 102266796662930) (lf 102266796662930)) (node (lf 12544308438262509764628) (lf 8855401031261475225664) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867061) (lf 909834883244310596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 450583) (lf 3506559) (lf 9003074065242245660740) (lf 450583)) (node (lf 94905178124558541550600218) (lf 1135001672419541036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 9298167937122211463254) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 747674513084563468) (lf 2056315) (lf 2056315))) (node (node (lf 221199) (lf 981863889644191760) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 837769590141796404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007269) (lf 1004400582834143244) (lf 2007269) (lf 2007269)) (node (lf 1958079) (lf 1062957273326649412) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 990873288056471572) (lf 10134560903)) (node (lf 59927477723179) (lf 837755296490618908) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843407) (lf 8855419040162426601526) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 118760074985514) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3375457) (lf 1098979471933276216) (lf 13892968591)) (node (lf 11363716799950966136852) (lf 7600842279266732589100) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 123709622509769) (lf 8855365006862502707272) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 945864779774967878) (lf 2023543) (lf 2023543))) (node (node (lf 153935386247190) (lf 1080969471201902627) (lf 153935386247190) (lf 153935386247190)) (node (lf 33539064438813) (lf 900815587817979950) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 76974941528076) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 118757189025812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237135) (lf 8043618164838932889616) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 1135009369000722484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 122610043158540) (lf 15503777959) (lf 15503777959)) (node (lf 17249050817) (lf 1044956068956667996) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006739467) (lf 3506497) (lf 1062968269248233492) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 9297978754052024352796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1080987069697294480) (lf 927843783457488954) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657395039200723052) (lf 122610043469874) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422724115) (lf 3260781) (lf 8707908139066776682552) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7379517379178834346028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 8855446071655795523656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1044946177043005514) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 7600923345159537033262) (lf 532543) (lf 532543)) (node (lf 876645) (lf 107761267105860) (lf 876645) (lf 876645)) (node (lf 141304224719069) (lf 1044928581165973546) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092321) (lf 9150485859658302554128) (lf 6510092321) (lf 6510092321)) (node (lf 13490495625) (lf 1135017065582231604) (lf 13490495625) (lf 13490495625)) (node (lf 136904835915977) (lf 81370236289044) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244301) (lf 972870987395973132) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 8560280119092047478796) (lf 155659)) (node (lf 56628540137479) (lf 9150593946049359642640) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 1135030259721961524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1099000914557960212) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3342667) (lf 8707746001783609655338) (lf 9887580933094851559428)) (node (lf 131953073684624) (lf 8855337961075482624028) (lf 131953073684624) (lf 131953073684624)) (node (lf 64327672045651) (lf 8043708263219759530048) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 111057050353724) (lf 16846332147) (lf 16846332147))) (node (node (lf 3556941829) (lf 3506553) (lf 8117513256112264724548) (lf 3556941829)) (node (lf 8120705081) (lf 9150485875051465343020) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 1080981565829988436) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 129757339123820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572181645) (lf 7895990169053459496976) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 1080959575597416494) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 129757338468460) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 111059801817148) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122437) (lf 3359023) (lf 828743699323617300) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 8855211860285916020764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 8265042165009354391606) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 1044940128051331110) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973575) (lf 3539287) (lf 9002893911361545863218) (lf 1140973575)) (node (lf 1089973376620322962) (lf 8265105201110486532124) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12618104422856248672278) (lf 8855419045659984740416) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187077582389300) (lf 118760409915460) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159251) (lf 864770297789153296) (lf 1098997070428012626) (lf 12282159251)) (node (lf 138001260044443) (lf 8265123224305089069100) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980386013) (lf 9298167939321234718810) (lf 16980386013) (lf 16980386013)) (node (lf 8255135803) (lf 882782501905924108) (lf 8255135803) (lf 8255135803))) (node (node (lf 778263) (lf 1134986279256490000) (lf 778263) (lf 778263)) (node (lf 47834058006599) (lf 100061195714612) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 122604942229516) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 990900778800218182) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 7748515297854340235284) (lf 13355835527)) (node (lf 1351139265865949196) (lf 85767544537116) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 16174932169) (lf 7379562422871689527354) (lf 16174932169) (lf 16174932169)) (node (lf 16175194287) (lf 1044940128319766570) (lf 16175194287) (lf 16175194287))) (node (node (lf 149534722342924) (lf 3490145) (lf 9002893914660080746552) (lf 149534722342924)) (node (lf 65424767508503) (lf 819749693805723692) (lf 65424767508503) (lf 65424767508503)) (node (lf 1117015867454570696) (lf 981894675970031688) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147447) (lf 990900776048754758) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 1135024762163740707) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 1080959575597154350) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337444088922204) (lf 122605479723028) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889492573) (lf 1098959682066612244) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1826959) (lf 7379562399781945344016) (lf 1826959) (lf 1826959)) (node (lf 1646665) (lf 963875879145439284) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 1062954524816015372) (lf 62129454243913) (lf 62129454243913)) (node (lf 17248952513) (lf 1099005861554978920) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2885804043) (lf 3195205) (lf 8707908119275567382548) (lf 2885804043)) (node (lf 11745452175) (lf 837755298235498524) (lf 11745452175) (lf 11745452175)) (node (lf 63228026200147) (lf 1135009369000935482) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194345) (lf 1099000916571226162) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 3375473) (lf 990899676335603772) (lf 5570453523)) (node (lf 1515577) (lf 7379535393577343860780) (lf 1515577) (lf 1515577)) (node (lf 138003542139035) (lf 9298239987019668127816) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 1099000918181838922) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129505521677) (lf 774698304234946576) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581247) (lf 9150449847353957941294) (lf 1581247) (lf 1581247)) (node (lf 843811) (lf 111059801989194) (lf 843811) (lf 843811)) (node (lf 1153060609606975708) (lf 891810591881609266) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12953329809) (lf 8265069165716397735952) (lf 12953329809) (lf 12953329809)) (node (lf 14564270217) (lf 1080977167783411764) (lf 14564270217) (lf 14564270217)) (node (lf 9150666052579048063176) (lf 1004410478975811604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408145) (lf 8707664920497642422284) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 747678906030800916) (lf 1138821)) (node (lf 100067236438150) (lf 9298275985030361579536) (lf 100067236438150) (lf 100067236438150)) (node (lf 1663117) (lf 7084387493895012302902) (lf 1663117) (lf 1663117)) (node (lf 15772246187) (lf 860288695038050342) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3490127) (lf 1062968270724628522) (lf 9887652997286160605188)) (node (lf 32439284441139) (lf 7896134290838605381660) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 9298086860234290741312) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 14497079356) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 1044953873959944260) (lf 83418980840616371454885892)) (node (lf 12886417590) (lf 8855364991469339918380) (lf 12886417590) (lf 12886417590)) (node (lf 68725718556701) (lf 1135026961187029076) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956054201) (lf 1044956066809110620) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990879889489084556) (lf 9150368766067990708240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 8265123225404600696878) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 666609717040283660) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 127552476479548) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1220741) (lf 3506479) (lf 972878684514353172) (lf 1220741)) (node (lf 129205167038635) (lf 6715398554930970476572) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 9150512902146787754038) (lf 13893198023) (lf 13893198023)) (node (lf 16980484269) (lf 105014769451050) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301723147) (lf 3473755) (lf 8707908135768241799218) (lf 5301723147)) (node (lf 33538661834773) (lf 8855446047466539712540) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748119) (lf 9150593972437638709312) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 1044942878508122180) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 105557613084724) (lf 1098999269853921372) (lf 14429905047)) (node (lf 1126004372998013082) (lf 8855446056262632734764) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135030266232520860) (lf 9298276029010826690656) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980598971) (lf 990868892963012620) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319063) (lf 8043600150440423374864) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 1135007169977434164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 891789698409218060) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 118761349775442) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 9002893894868871446548) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 1080949679992504348) (lf 15906218155) (lf 15906218155)) (node (lf 1843401) (lf 8855301948771138011194) (lf 1843401) (lf 1843401)) (node (lf 16040911023) (lf 122607492366386) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187983) (lf 3228003) (lf 8117513249515194957880) (lf 1187983)) (node (lf 101717107957927) (lf 927836086473228332) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570696) (lf 1135017065582329928) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130803) (lf 1099000917913403462) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 702640710196887568) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 819750795330633774) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922144) (lf 105015709597752) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68726792364093) (lf 1044926382142717990) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830097) (lf 8043645186436697161744) (lf 2214830097) (lf 2214830097)) (node (lf 180326886875204) (lf 1116998268757737524) (lf 180326886875204) (lf 180326886875204)) (node (lf 7584161893) (lf 1099000914021089292) (lf 7584161893) (lf 7584161893)) (node (lf 3187075) (lf 666609714691473420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3342661) (lf 1098969576328626214) (lf 10403029131)) (node (lf 16040452239) (lf 9297996768450533867548) (lf 16040452239) (lf 16040452239)) (node (lf 102158438002440724053245970) (lf 9150666026733141884986) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974509) (lf 891813887665029176) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 3482023) (lf 120960775323708) (lf 14161191059)) (node (lf 4362543159) (lf 7379562415175108132908) (lf 4362543159) (lf 4362543159)) (node (lf 138003407790235) (lf 1008919572671791182) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710259417144) (lf 1004423677276291154) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569869) (lf 774698306382430224) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 8265042160611307880494) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 122609640472658) (lf 942147) (lf 942147)) (node (lf 1056891) (lf 101164197052472) (lf 1056891) (lf 1056891))) (node (node (lf 319523) (lf 981863889644453904) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 123151745450036) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 1004413777510744084) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522833) (lf 8117396131735627300876) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 972870987932844052) (lf 1204359)) (node (lf 1035927981531652230) (lf 6862963500321660567580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906463885) (lf 7600923349557583544374) (lf 15906463885) (lf 15906463885)) (node (lf 68727060930661) (lf 882810541465698342) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537279629) (lf 3277139) (lf 9003074050948594499626) (lf 10537279629)) (node (lf 92487031301390908245950482) (lf 9150512887853136592924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1080969471202066496) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 127556167467068) (lf 2007157) (lf 2007157))) (node (node (lf 10000416900) (lf 3359103) (lf 8707854102468317904964) (lf 10000416900)) (node (lf 16644571321) (lf 981879282807242796) (lf 16644571321) (lf 16644571321)) (node (lf 12839492372788973043740) (lf 1117024657037197396) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445854497302812229816) (lf 1062977062656868447) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270359) (lf 900799095143563280) (lf 270359) (lf 270359)) (node (lf 55531042054213) (lf 9298167915131978907694) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908965) (lf 860280996711710732) (lf 1908965) (lf 1908965)) (node (lf 2023663) (lf 945863683014803524) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 9002839851673342902292) (lf 2617368583)) (node (lf 1053944578930204810) (lf 783712102706954268) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040714383) (lf 1008906378532257846) (lf 16040714383) (lf 16040714383)) (node (lf 7584211047) (lf 1004410480452206634) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 3244381) (lf 945857082320977976) (lf 11745239183)) (node (lf 64325524332597) (lf 9298239962830412316700) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191327264458147414166) (lf 9298276011418640646208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555110105330) (lf 1062972120760156228) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1261038684136980500) (lf 927847081589604387) (lf 9003056064037875679324) (lf 1261038684136980500)) (node (lf 68723839311931) (lf 9298239971626505338924) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 122608834625599) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 81372987752468) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269911) (lf 9297978747454954586128) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 981886979388424244) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 945832893937762316) (lf 16040911047) (lf 16040911047)) (node (lf 8657838145) (lf 120960775684188) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 109960357789828) (lf 3375425) (lf 8560235087493820203028) (lf 109960357789828)) (node (lf 1433647) (lf 7379517370382741323804) (lf 1433647) (lf 1433647)) (node (lf 1843345) (lf 8265042167208377647162) (lf 1843345) (lf 1843345)) (node (lf 62129856946281) (lf 1004411580500721714) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187981) (lf 3211625) (lf 1062968271664152632) (lf 1187981)) (node (lf 135802102669479) (lf 1008900880973856812) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978123) (lf 9298122893429356281928) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880279) (lf 118760812568650) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 7379400270195359711248) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 837765193840148526) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821465) (lf 12818907196) (lf 17248821465) (lf 17248821465)) (node (lf 114852675792889672121417788) (lf 882798994580340778) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 532513) (lf 9298023783451228373008) (lf 532513) (lf 532513)) (node (lf 128107668906183) (lf 981894675969933364) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161865) (lf 1004396185324437524) (lf 7584161865) (lf 7584161865)) (node (lf 3285391) (lf 9002677717688710758412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476885643) (lf 3424585) (lf 801734196187250730) (lf 11476885643)) (node (lf 11745468561) (lf 8043645193033766928412) (lf 11745468561) (lf 11745468561)) (node (lf 120410953375891) (lf 900825484228100160) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 1044936275599810616) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3277173) (lf 1044956066809086012) (lf 14161240211)) (node (lf 8120639543) (lf 8855301941074556616748) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 8043744299713359953998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 1099000918718709842) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280076) (lf 9150359758868735950864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 927837186387722286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 120955406614591) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 945857085945036856) (lf 1007735) (lf 1007735))) (node (node (lf 1867948) (lf 1134986279256752144) (lf 1867948) (lf 1867948)) (node (lf 12175256455500754599946) (lf 1008923970718318644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 118757188689940) (lf 7315742795) (lf 7315742795)) (node (lf 3473689) (lf 7748515293456293724172) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 1044953870201847820) (lf 548869)) (node (lf 3691372583) (lf 9150566924451595370512) (lf 3691372583) (lf 3691372583)) (node (lf 13893197963) (lf 1135026961187029044) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1044916484390510612) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3244363) (lf 8707691958588081111082) (lf 15944059559947)) (node (lf 16174817453) (lf 7600959364060951412764) (lf 16174817453) (lf 16174817453)) (node (lf 1089990970752647314) (lf 9150485886046581620800) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332403) (lf 122608700391484) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190509587) (lf 3424633) (lf 972886384317087812) (lf 46731190509587)) (node (lf 8120639541) (lf 8043681230626878980140) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 9298167932724164952142) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283609) (lf 127558315868264) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88521223348365) (lf 7379481334988652527632) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 963865983540953134) (lf 17248559289) (lf 17248559289)) (node (lf 1089999768121016514) (lf 127558315212904) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 909407) (lf 1098979473275912248) (lf 909407) (lf 909407)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 972875385979420692) (lf 4630618117)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 1810573) (lf 9150449851752004452406) (lf 1810573) (lf 1810573)) (node (lf 13429788191944845590572) (lf 122610043371558) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6346382602072256233604) (lf 3408215) (lf 1044932977064640562) (lf 6346382602072256233604)) (node (lf 133053390700723) (lf 1080949679992766492) (lf 133053390700723) (lf 133053390700723)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 1004413780731969604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 712727) (lf 3539327) (lf 8117513257211776352326) (lf 712727)) (node (lf 102816351084699) (lf 8265105209906579554348) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 9150666042126304673878) (lf 16980353243) (lf 16980353243)) (node (lf 8389615731) (lf 765688911594078220) (lf 8389615731) (lf 8389615731))) (node (node (lf 516123) (lf 1008885487811067920) (lf 516123) (lf 516123)) (node (lf 11953940565910645915652) (lf 864791188308672564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876165) (lf 1004403881369075724) (lf 1876165) (lf 1876165)) (node (lf 1827007) (lf 1098986070345678916) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 1044916484390223892) (lf 11208302727)) (node (lf 59926403964941) (lf 864776894657495068) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974479) (lf 9298167919530025418806) (lf 1974479) (lf 1974479)) (node (lf 16175194347) (lf 122610043404330) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3408225) (lf 7748515317645549535288) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 783720898799976492) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930391) (lf 9150512912042392404040) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147507) (lf 1004418178912763974) (lf 8121147507) (lf 8121147507))) (node (node (lf 153935386247188) (lf 1116998268757737507) (lf 153935386247188) (lf 153935386247188)) (node (lf 68723570860077) (lf 927837185984856110) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 122604942852108) (lf 1827023) (lf 1827023)) (node (lf 68727732019293) (lf 990873291009523732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1564823) (lf 8264979093723850162192) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 900825483422728244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 990868890211549196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018097) (lf 1062970467466182748) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1812045835) (lf 3522881) (lf 1098997066267262996) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 8265069188806141919290) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 1004423675128807474) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570207763) (lf 3309933) (lf 9003074058645175894072) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 8855256905078282829868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 9150593976835685220424) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 1044946171204460618) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 8855139796094808195088) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 864786791604420654) (lf 516155) (lf 516155)) (node (lf 876647) (lf 122608700948548) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 828760197098307634) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813393) (lf 9298059812248247402512) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906181) (lf 113255335444532) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 122605479100436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293453) (lf 8560054939110678544396) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 8707854071681992327180) (lf 286739)) (node (lf 100617059360903) (lf 9298167898639304491024) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663173) (lf 1117024657037197364) (lf 1663173) (lf 1663173)) (node (lf 16040943787) (lf 860280998456541222) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 8707755008982864412714) (lf 9887652990688889487364)) (node (lf 131954281660560) (lf 9150485866255372320796) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 8265069192104676802624) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 122609103093820) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704425477) (lf 3539321) (lf 8560235113882099269700) (lf 5704425477)) (node (lf 8120705081) (lf 9298059827641410191404) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 1135024762163740756) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641107641) (lf 134154915668084) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 720662262378037388) (lf 8043564121643404345360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 614467) (lf 1116988373153251374) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 134153237495924) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 115457848393788) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 7231952420594004721684) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 9150359765465805717532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 8855337975369133785142) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 1062954526560845862) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3359067) (lf 9002902918560800620594) (lf 3154255887)) (node (lf 33538930286643) (lf 8855401011470265925660) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248573974) (lf 9150566950839874437184) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434528969722038816768052) (lf 122610043617348) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 1008892084880695324) (lf 8560280157574954451026) (lf 14429642899)) (node (lf 855786745484361882) (lf 8855419034664868462636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304989) (lf 9150666044325327929434) (lf 15101304989) (lf 15101304989)) (node (lf 16980599027) (lf 891789701160681484) (lf 16980599027) (lf 16980599027))) (node (node (lf 778255) (lf 7379517363785671557136) (lf 778255) (lf 778255)) (node (lf 56630687948871) (lf 1008906378532012084) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 882810539720867852) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 1062958372838277190) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 972885281584218132) (lf 11208417415)) (node (lf 1417387) (lf 963856087936040988) (lf 1417387) (lf 1417387)) (node (lf 13893181585) (lf 7600923351756606799930) (lf 13893181585) (lf 13893181585)) (node (lf 16040943823) (lf 1098983323848310826) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784716) (lf 3514795) (lf 972886383511781432) (lf 1224996691971784716)) (node (lf 93694038668630720082395158) (lf 837764092583641132) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687688) (lf 1008916274136907848) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986896983) (lf 1004423676470984774) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959644179) (lf 1135026961187029027) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311925) (lf 1116988373152989230) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401457348640) (lf 122606687682598) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329366109) (lf 765703205245239334) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627507527822) (lf 7600923328666862616592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 981890277923356724) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 1062926485121916940) (lf 7584161895) (lf 7584161895)) (node (lf 17248821441) (lf 1099008060578234476) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2885902347) (lf 3227973) (lf 9002776811174164250662) (lf 2885902347)) (node (lf 16040452267) (lf 8264979100320919928860) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 9298140900131284402234) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974511) (lf 122607895019576) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 3408241) (lf 1098986069003108412) (lf 10134659219)) (node (lf 3825655861) (lf 8855274919476792344620) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855819) (lf 9298276015816687157320) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 118761350226002) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537050976269) (lf 6715389541134645952528) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 9298023799943902789678) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 122609103601738) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 118759202291762) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15100813457) (lf 8855364976076177129488) (lf 15100813457) (lf 15100813457)) (node (lf 15638012041) (lf 1117005965339246644) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621465828) (lf 891794096455729172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440913) (lf 9002812825677532119052) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 972868788909555732) (lf 1204357)) (node (lf 126456052433063) (lf 6420241642551826022428) (lf 126456052433063) (lf 126456052433063)) (node (lf 14832722117) (lf 7600896327959819272246) (lf 14832722117) (lf 14832722117)) (node (lf 9224444023324234301610) (lf 1004403883113906214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 3539279) (lf 1098997067743658026) (lf 95118293049483)) (node (lf 63225878454323) (lf 8043708243428550230044) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045637) (lf 963875879145603136) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 14496292924) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 3416479) (lf 1062968272469459012) (lf 85771907383428)) (node (lf 136352328261814) (lf 9150512896649229615148) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839492374438441861204) (lf 1080987063388209236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136904835801273) (lf 1062970465587028060) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990878240020267148) (lf 9297942718657935556624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 9150566940944269787182) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1004384090159480844) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 129751499767868) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 8117396136133673811988) (lf 13221666949)) (node (lf 837765199746654346) (lf 6862972507520915324956) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 9298086854736732602422) (lf 16040714443) (lf 16040714443)) (node (lf 9298240007368016167084) (lf 122606955495466) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301723143) (lf 3490139) (lf 9003056040948131495986) (lf 5301723143)) (node (lf 64325524299827) (lf 9150593952646429409308) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441649815) (lf 9298167925027583557696) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028069) (lf 1044942872669577284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870385950048390) (lf 113254932701236) (lf 1099005866923688040) (lf 963870385950048390)) (node (lf 35738222026805) (lf 9150593961442522431532) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 9298276037806919712880) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 1044912088491556876) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319055) (lf 8264961079325340647440) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 864793387331960884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1004411577950584844) (lf 16577798375) (lf 16577798375)) (node (lf 8658034753) (lf 990907375869984850) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 79174032212100) (lf 3277117) (lf 972886381095862292) (lf 79174032212100)) (node (lf 1417357) (lf 1116978477548339228) (lf 1417357) (lf 1417357)) (node (lf 1974473) (lf 9150449853951027707962) (lf 1974473) (lf 1974473)) (node (lf 16040714415) (lf 882810542271004722) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 3260771) (lf 9002956965054864048184) (lf 88520417976457)) (node (lf 101717107957911) (lf 94563637559340) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007624) (lf 8043744296414825070664) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712130791) (lf 945866978798223434) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 6715317483540607893520) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 8264961095818015064110) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305049) (lf 101164197339192) (lf 15101305049) (lf 15101305049)) (node (lf 114852675792889672658419804) (lf 1062940780652232742) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362346525) (lf 8265006115321614434320) (lf 4362346525) (lf 4362346525)) (node (lf 14564270279) (lf 1135012667535654964) (lf 14564270279) (lf 14564270279)) (node (lf 7047258185) (lf 860278798225293332) (lf 7047258185) (lf 7047258185)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 3162439) (lf 9002893904764476096550) (lf 11476770955)) (node (lf 131403384971431) (lf 7379562406379015110684) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 9298239979323086733370) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 1004411580903374904) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013723795) (lf 3506545) (lf 127557845188668) (lf 12013723795)) (node (lf 66524816023607) (lf 7600923344060025405484) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 1080977167783460942) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 1044950569250971730) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85835946946058649289785356) (lf 8043555114444149587984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222010401) (lf 8855337970971087274030) (lf 35738222010401) (lf 35738222010401)) (node (lf 106994141370981130044981282) (lf 14497079432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 882806691161735224) (lf 1056887) (lf 1056887))) (node (node (lf 352291) (lf 1008885487811330064) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 131948912214068) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621449416) (lf 945837291984273428) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326229) (lf 8707691942095406694412) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3522857) (lf 6789203541226405904404) (lf 1204363)) (node (lf 7046897703) (lf 7084324429206577840156) (lf 7046897703) (lf 7046897703)) (node (lf 1810629) (lf 864791189650931766) (lf 1810629) (lf 1810629)) (node (lf 68727060930605) (lf 1004410480183771174) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611021453) (lf 3293523) (lf 828760191998033970) (lf 11611021453)) (node (lf 92487031319405306755432466) (lf 9298086840443081441308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879364) (lf 1116998268757901376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867123) (lf 129757338239036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85771907383428) (lf 3383707) (lf 9003002007648207601732) (lf 85771907383428)) (node (lf 1531963) (lf 1008900880974118956) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 1135039055815114836) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9187586568371679461560) (lf 1099005865245966440) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 270351) (lf 927820693310439440) (lf 270351) (lf 270351)) (node (lf 11953940565910847266882) (lf 9150666020136072118318) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443613413) (lf 765688908842614796) (lf 16443613413) (lf 16443613413)) (node (lf 2023647) (lf 118760410251332) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764917767) (lf 3326259) (lf 882786895388966932) (lf 4764917767)) (node (lf 1053944579064422538) (lf 8264925057125391384604) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 1080963973643927606) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 891817740988891178) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3277149) (lf 118759604322360) (lf 13892722831)) (node (lf 64325255864341) (lf 9298275991627431346204) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 927851480038883400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136355885498596) (lf 1099000917779185732) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 153933775552532) (lf 927847081589628992) (lf 9003074085033454960744) (lf 153933775552532)) (node (lf 33539064504365) (lf 9298276000423524368428) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 14967046207) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 882786899952435220) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 7084387473004291375120) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 1008908577555300404) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 1004418175020449804) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 127557845450856) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 109960827576454) (lf 3408193) (lf 9002956945263654748180) (lf 109960827576454)) (node (lf 25841409253391) (lf 819740899725983772) (lf 25841409253391) (lf 25841409253391)) (node (lf 1974417) (lf 8855337977568157040698) (lf 1974417) (lf 1974417)) (node (lf 70926084186217) (lf 909824987639660594) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187977) (lf 3309929) (lf 1098997068683182136) (lf 1187977)) (node (lf 100617327796375) (lf 1080958476085526572) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 8265123239698251857992) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 122610043666506) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 7600761199080276983824) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899919687724) (lf 8264979110216524578862) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101272225) (lf 9127583804) (lf 15101272225) (lf 15101272225)) (node (lf 139105067245805) (lf 891806193835098154) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 794657) (lf 900799095949033488) (lf 794657) (lf 794657)) (node (lf 119310502125705) (lf 1008916274136809524) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032777) (lf 1004400583371014164) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 9002758782482003574796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 3457353) (lf 8707664936990316838954) (lf 13624369291)) (node (lf 16174669997) (lf 8265006121918684200988) (lf 16174669997) (lf 16174669997)) (node (lf 133605092909203) (lf 7896107289032050409536) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 1062954527768805432) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3309941) (lf 1098999263142838332) (lf 14161436819)) (node (lf 4362543157) (lf 9150449846254446313516) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956382669815962) (lf 8265105228598277226574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 120960776134748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663780156267462668) (lf 9297933711458680799248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 8265069182209072152622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 120955406639196) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 118759604944952) (lf 1007727) (lf 1007727))) (node (node (lf 15302230148) (lf 8855401004873196158992) (lf 15302230148) (lf 15302230148)) (node (lf 12175328513094792527882) (lf 1080981565829988404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 122610043224084) (lf 7315742763) (lf 7315742763)) (node (lf 3490073) (lf 8707745985290935238668) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p32677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe22911c39909094886015805ca43f41dc0138fdea2eb16ec10b482da2ea20b290ec0af04d1486e0f38533242d0cd61b78334a4330dbc39a8334a42f055c0ca52158c2a020411e52138caa19442c343a187160e82908c1f700d208ba907c3f308720f2a900c2472401309e21b840c9767309c9078ba7061e2eca907c2f505fa2f52906c035022d482e3ca878b0e4148260139202a40f0dbc3468691066148160fb8071045d480e2c983a6a403164c2ff838b03ee01a4013822f10420e9a439c8c310e547fe2d38039040147f62d286ba8cef19dc33687a8a3f700cc0fd51f990ea1fde42d87f6a3ef00e40ff4fb79f6e3f242488fa0a3eb47d424d848f1f7547d67db84951f9147ce2c085830e8147c62bd857d0e8145462e29150a3df044c0bd51ed8f361e5c3ca821105d6071413c51eb86da1f3c0f88388a3d31f143b751e78c820dac057826691df245448b88eea3cb190430f8664a3c71ec41bf51e18a721ee42a9516f8b2245ba8efd1c70f7e1ea2389c3950a8e15141e547018e021c4c3d451dd80e208b241cc9111071476e01a8200a3b303fc24442d186d20b42869c36521a5475e02991d584e608628e9c2d522a1474648f882ca39f14e42a98179239b231c8e5c9171005434636690d0a393199c8ba888ea38f1cc43978586a38b183432c51c386da0e228e0c5990e1a17ba8dfc1a5019d46f6399852b0edd46ee0a684e4a373190433351b78c82081c13451af8a720794869855323532194466c8cf119946862ce919d84ae437e01981fea1b31f2c39786b50ed5434e0f28382a1a30da4103864104d206ac16950358e5a054419148e38c8e1ea2441c54306de1cfc3d448778d3603fc15441998d16161c36b86be832f065c0d981988fb715dc81a86268fab0ae424e80e5022901e68d480791efd1c8e39a87a88e3f1c8c3c6871e8aeb059408b4571914a247c3fc40d78e9e189a03cc8770b4a437c3ed867f21a615d42b780d700c6007c2c4857f0afa467486c84970ae20e7c43587d51106238c7f98079234243428ced19d082243428d1d17110d5467606b85a521be1f6c33f90d30aea15bc031801f0b1215fc2be8571233a21ac3ea88832343100426c848691c7169486f87db0aea15bc06b85710b42437401391b723451f6e8d780d700c6169486f85890b4e43241c58571233a21ac43787d50fb6234c47187e521a2020403c90851fe607dc2ff8027048e023c2bb80c90b5a46841ed90ce91c717f406b85a721920e2c031801b0b4a437c2c4888311a60ffc216919f219e16b41e7857711c607dc84290bf0ea201dc31382491fe5467e2bf857907b60f1a471c38b00c6007c2c4857f0afa238447187d50fb6220c4378401073e1364248919ea36b15dc81ac8e11222234a43bc5a721911f762fe86228d6717fc12386228c431d4431240d781ae00b428ec0df00ad035e06b80450086004c73c8e7b0b4e432401380291fe640d412b80d90837029c0c18187039d035e02280430026169486f85890af639e473d85a72192168486e91b5210a14747f98253047a42fc06b81cf02ae036403040d78ea2012486783cf071a004c06b80a7030e0e8c81a886f10e20b0424e87db0fba106c47188fd0c42176c359451d8b4e43242d090dd0092433c1e785ad071a00ec2c483a310d61f5443b83b5085a14748dbc249217d14762c485a121ba0e8c43787db117a169486f857f0af6468c2fe90d1081a136485f87510822436424b81750a39468e2c485a1234643728dac5a72192168486e85ff0092433c1e7838d0b4a437c2c490bf048a1d448d9c3a30c4e46b643791a59206238a410d1a5104115c61e691ac883717f4868849d0ae215bc20d919b21b221c43a787dd11fa1ac28d8c6e5026a0b9a8d7c5a121b946b600d80151efe46ae06f805aa353167486d51a791064696488886aa343006c00a91a0a3470e8c43787db11c6189c3a890bea343016c7bf519f890e434a8cec38b233640d400f8015073e0e8c24b802721b23fcc0c68118a3371654014849d074d466634c873f0555465e24a80e7022946563728135097d464e0ec81b10aa2203448f88c4a3231d6c0688915122e1fb28c7c88312221f8a8c6c6f90e0a1ea28c5c1270d9605148c4c6f5230f1ffc467890ca30b0fc402f51838e6613ea090c59d03f9046e09080170235018603b80a680bf0184009805e8dff1bfc38887a8a30316ec8bfc2db0c53013c10d46258c521594312517da2ee045a8bdc5fd0c4d45e639e8330a2ef03c407781ce8ee7151c32b84408ee31dc43c58772a2c7458c4105175923e23b28b9c911110545c63ea8876a2db03cc08e4003800a000c15b916c91bb2444410489d8fba22723ebc7d711b945be3a88626a2db0c84340829e907b1f7441e48798fae21e28b5c59d03fd45a61c983a8a2cf189c8b2c88322c72444470488b8f5a199a3efc7df111545861c983d7075120ee41d88239206208a8afc0f5023d4576069915b91961fc647a87f0a2b304bc0998020a2af04c40968020a2ab1ccc0ac84faa2a702bc068515180a6086a1c0c365070101ee03d826d047d1b0e07982a88d7b1b0c2be86bc984f0c2418082f1184d453e079914d8d220aa28a5c1b5037a06528a4c7930f2206140c481cea28f06dc0df8194a28b125c24590d69f570f3c7d551438062047a8a0c1e506fd) (ReplayFast.packedGroup 6 0xeb421952bd90ce23e295dc02d24fd4ae6185837aa56f4a8c1d452b58ffe2192959c3ad07a54ac60d28324a55f11a427152ad81a202c42228beea5572fbc954c5dd254f18fc33352a58aa24a8e46688f6a543478c068529f911e1faa94ec0df00bd4a6e2ee91b8a5331914134481f903e23e294bc0d123c6199a94ac0d325271fc44035291913a21c2947c72909c523be477875ca51b15443ae928b91fa231a944d27d250f456c068528590e62042941c82910254a0601a927f8b3a0802936c159180948f604580d29e47022c791521d808601140e751bfa37e05f28aed15d24f9480e0d888d8a3cb033c33291e38fea23e28eec01b00ad473e2ca9264a377143c5fc51b3877613028d7c0b101a1464e01681faa2831ebc2898550a1a321544684c2781fe1a6c15549278026007408f49258eb616443ae441b8062106a491c1f724790e5e1cb8c26924314e48c9491f871646ca48ec1d9239d245e17d90d0922b1eb48f240d78b22035a1b2c365235d24461b7926c91c71cc4471490986d64872481c36523c523d61c59202919f18148ee48c38a7646ea3eac0290fa90a660fc829887070d941c1426786d6099a117c1f7045d08c60fb8230845b07dc11648b783c2454a1d9c38d07650ede1c683b685a70da4169426986d609a2131c36b04c50ffe1c783fe859f0da4167426586d6099214fc1f9053d0a6e0fc829a90d30d948a0437f86ca0dfa1bec36506f90dee1b2837a87470e2c1d1439f87160e7a1d3c38b074d11d61c88474876b0e341da43b9871a0ee2238c39108e111e61c8847888e70e4423944e58a761392218c53f0861138629d84e0901b21a4406486790d2219a42ac86910a920de4348836903f21a440f480190d220023fac8690fe906c646781b09013233c4044895919e225242dc8cf116d1fce46787f28fff233c3ff401190b6004242cc85b10b11fa642d87e8907f216c41f47e791861f9a44fc8c3113d23ce47a88f2912723d4449487f91ea21fa419c8f51065206e47a881a91472424451484192122102454c909115121f6484887c91fb245c48a48b1922e22c2450c9171141213648b884c9057245c41548d5923e23523f0c91f0fc122be48f88ae914b247c452488f923e223a425c91f1095210e48f884291d723ac47e48bf91d622fa42bc8eb10ad22f648188bc910f240c44347e592061f9240ac91110291f4e48887d29133244444c4789924e1e2246dc9210f112366492878891af248c3c448d5923a1e222bbc8d70aed234e46a8576902b234c2bb481391b615da408c8d90aed06c640981b0901b20540d84803902206c23f0c80d036100463f080108fb31f6400847d38fa600422a9c1d90a72154c46389171006052c0bd89150e561d6c462891f10960ae4191c36706450c961b3832489c714ec27144a98a7a12a2256c53d095912ae29e84aa895f14f425744338a7e10ca1fec38f07f910061c7840087f70e3c1fd4477872211da2a8c5390aa1153629c854c8a9f14e42a7525f83ca497a2aac36f0aa900be1c9802ea307150c8c1438986da0e22913c36f244d486e04e921aa4770e6491d51d38b8a474a93ec1e323c1434e3de90d2a40b181490251d98d3647628cdc38b2335467e024919ea06b0d9c81a517986de45e28aac52b22a949ee01a81fa84f30dcc13c44418a8e110227bc54309ed10361cb840c85cb0dc417242e986e20ba2175c37105d512061cc848086630dbc198432f86de0cba244c3990911120e1cc848287930e541e444c38a8a130a260c545098112fe2a284be85c70dc417142e786e20b9a1e5c39507950f1e1ca83c687870e541e143c5872a0f12243c399090d12ee2a284ba897b151425e45618a82158227fc54309fd13ee2a184fa89f3150c27c44fd8a8613f2061c3950185096e2d0825aa4670e6491952798b4a476a8cac545232946c61b891b0a4ef042c5fc5275828249ce46487fb92121fea8ebc5c523ad203e40781b0a4e300a41d2526f822a47e41d2481992122062455c8cf115521164848844a4db08cc197526b82ae063a934c215042e499e00985790401499635783a511ff21cc47f52638c5618bc2c35261808e014c1f940c380a617141e540c18186030401043a587160e9292fc5390f7a1542885d10b092a1244827510ba0b212748854c1b86160be460d44858732121292ec14b02f5443624a910ca4b71ed4288924b24b30764468817b101721a4405525782f609240bc525583ca48b22aac73506610ea629c8554805f00bc1d452538a8a150426652518b7617ca927c6490c8e161a926c8c9120f2424483524b8a7207642888550a48f491c925817302ea3c8a925cf4702de3cd2924c5bb0bdd491e79e8f2b02e23e4a8fbc5a104b207fa898c5a723ed447e835911f092644c2922c78d0f2a1da2242c69b0909490e2a286e1077e1302920ce0d1dfa124c75f50f3a09643cc24990ee890b03fc242522d8a721ef42a891a907012bc69168aff06762bc212dc03304b607fa199c36f066548fe016804700ad48f62ff80690aee08b446d882990b620a291dc0f5090d48e600e8056a46f15142a084d0a46b011c10d52338a86151424052318b8616fc3d4429d83f20a72917c4931f3d48b61a2835118ad48ae1cc80f5090948a624990f0a44f1cd419952258bfe07dc12287da91c71f0447143898f8a)) (q (ReplayFast.packedGroup 6 0x1cb4283832526fa05f22fac5f50af217da9d0c1e30a1e4d528dfc1d50fe620248df539f83aa14449aa5141a2824e768ad80cea737078c98bd31701a14a5694a81769007200c3fd813ca73304240e9817aa72f07648a0539580560162218c4311127224c4655393814a485a9c8c0a5031d4e3e14a9034a71b0a54191538b83be4a2a9c4c0f305494e1e09a84c0a70b143c96c528b8aa24a2c3ad5383816202bc5c1528d8f5e4a329c0c6d305a1057e205815f09f94ca69948890a6ff4a7c068537d9012214a96cc61f25b14dee405875a8aa7144c2a947e186ce212c3f0832302460a4c17353799032088a9bbc20504454dd604793738fd221d29b8c5dd04494dbe3cd876ea6db4c4c1c1536b8e7a08d419a50eba1f6410c24e90eaa6d3487402b5367a51615429b2c7fb10c20e0a9b1c5c107914ba639992e8a6c3472c0be535f82b214940ca535d8af6161435f53478b4a07f299cc1fb03fa00542bd823aa66b22a4464530b8b321afa0bcc10b02f14b5e45888c6a557076c06851bb870205f44048864982702c406749ab914a23141d4436586ca117c1b2845d1355303e0a58c0e9817054c0aa80209357302c0ef89ab1815303e1a49334980b04940a249ab981e0d943dc92b725550d961b2845b13552fbe0ac819497c71fd44404bd58d1e48aa5a7c5dd0cc6478c06949ab9356076c1b28c0f169e1eec5ea91eb05da11144d58bef016211545f185dd01a22fe63f78bc3903208925a7c9ab03b626ac1b2844517de02c4607863f08aa2f8c570c5dd252d295e98d80d086cb0d944d58c0b03c6295c5a7828317aa1ef498b92d694af26ac1b2844717de02c45fc8ae10cea19ec60581e314ae301498087af182614cc3b78735178646ec96b530183c60ea28ddc7eb045247449a54c0581624a1a5fcc9ab06ca09fc5a7828717aa302c0f1844725ae2fbc3f787eb0fe2191440c91d110c62424869821f26010d961b28c0b180a46ec609829114ae07a43e2930b085246f45fc530b8a0206540ac8bf8a5ab0ea49398146980b2b846078291135649f446588f3118a22bc3dc81e314ae4b5430c861f18261f1429991bd0ede1dc460287250e5e1cd45e1815109ca0fd4985808522b94c2e21585a30d7d4b5633286630c7e177496a526d8c8202bc46288cb23a21fc447991e72672033a1b2cc0b181e49b4609934704f62f543dc89ab03c6295c299830b07060d94432889517f20564993873326154d6e3c687950edd4d6631393578fd223a29a3cb4f24da304c6058c0f1356078c52b934124fa1404973c0a50c6a065c93c8770a4db302c60787b91356078c52b80a524da09ec5ea9347032e4b9c19e8bc302ae244411980f3066a46641858c050a0a0d929a3c27b17aa14049a3526d981e26ac5a7828f03c607a49369355a68249f29a9c0f502394d46318876ea69f1b743d4534d8c8a10c234ac6950f514d2e3228266a69307a490b5339848e199297cc03504054b469688864a5d71f7c40852e5804e024a965c613047d49b6280850524da0652960c7330a461dba956c35525f149de43e83d28c870d243214a579356295c0ea92c1255a2f548f592e505da1fbc3fd9276a583295c4d581d518164b2c60992c10cf619d496b93390fe2232c2a752c19356302c9658c13181e1ee49608bd505220a3c975833b178608cc90c8161180a141c9a3c30b06c94d163ce8278a583303c4d592c10f7207542a89341169e09ec570808b22b94b5696a8be2a5970754289914111961fc496b8c0f25964d045ea8b4f04f62b841ae86d0a6871ebc2a8534191964cfe3f89152a55b116c60781d5255a4b6c1a8833b06aa2b845e18c13267b18d439a87c3267714b43b752cb86aa4b2a99cc5010a0e1dbc3998c04a5d726ac60581d525d54cde0a593358e560c92999c60b04714cc62d19168a65f1ec41c0875d11fa217a996c87f11954cae44a88d8a65322a425752ad90ca1fcc9564bf9980a140c5fc53278e664c960ac92e8a647048c080813ea6434adc332531f83c64c761d4927302894c6e3fd87eea633034c98bd15b07514c568e887eaa6274ad40a25311a2ae0ba2987c0b908654c3628986d0a597075c289922c924b1cfc27f46d183b2022c93e92cb119606943f880ce8c871cac0a583670a261ebc0ec8539118a231c42591cb11fa0c94191817b02fa1d743ad892500d217fc34080e50c46238446e8839102a08b414e86d10c862352985c4fd17de0fd4963c63f258d4c262be82a8a60f0e0496980ce9017202c48d530582a21cb4192529382fa4a4c067530382a21392980c30b04494bfe0238218a5fb16ec10c52fb824e051297cc7b1070149de93b8146a5ef16840fe52f582b213f2979c63f08614bc62e283c8a5df053428692ed8e521392975d2c124594ba620184fca597076496552e7a37648b296cc7ad25b249f2958c72b122a190411488ed23a2212c9588266a5cb11744d581d525594b8e20192e182c21cfc27e52df821605ea334c13f100222e2331c6690ef2198a96ec1d725b54b6646388cb11fa23cc96c52db8f760e0296cc75d0efe199296bc0d10162111c5f752d588862fba955c45908924aac5f152d38fe62192968c8cd07514b3e3de8380a59b00b410052cba4fa47340be52c98aa2233441a52c7816210c2962c7f101a14b0e4798666a58314445fc52bf8c7e) (ReplayFast.packedGroup 6 0x535e1f684cea9ab0f3426754d38c1618daa68c63529515336a4780850376070c2a18e031bea06446fc84db299a2a8c2458ded116637faa66d4cd1c05532e26d85410a86532c58e8a290a222cb2a65c4db2996382c2c585fd286e45cc470917b299f1d546f354cba99653360ba8de6a99715042a18aa31562143c31a8ab2a9931a44a63c0f30555531612794a8a8f338bc9b988f4a66f0f948b44f0785f20c2c60f4d879e0e4cdc1f68d86a66f15042a284cf1e0d22ce2a0854511651c4e2a28543090648cc00e85830e2522ce1f084ce90ab493437a40118d021fdc2ca838b05721f5407286b10d5e074c0a69479053e0a7428684e30692049445988b9108a215440693bd00224cdaa61d2750aa1221e2fe889b113a221c4388401000223d2a60c0490e2552fe3a78d148b47168c01b94bd87c245a2a1cc247287112262c28488a97715042a18aab1a2a141c68d54b98a86151ca5bc0810c2a1032a5ac691055502de3a18534816b02d405b87d2a1bf169486f54b38a8a150ca4354b18a8a150c2a383c3078a160400d840ca95f1e643c8876ea95b1a44360534b81724d2aa55c4290edd52a601a93fca94f0f7ca4054a583b2528ea4e8550a9431eec31f81e125874b0c1c1549f8f7249f4a4ed2a30ccd1f663f287d8a5874b0c431549b80561472a4cc5450a8619f433f8dbf01ea122246fc8df10e60e8aa4bc5450a865232a4ac0f32419524e2d0825925f152463739236a91f1a3c919548d81ea120aa45d2650dce1342a44c5a104b207f2a43c39923b1521601691f6a90736dc0618d9aa90301241e2547f8f8614c49e4547d8a0a2a8aa3dc73f02c20cd2a21c593288551e6343872b053d4bc602992f0a8ef1f1c39047238f821c8aa3ac0f9244550de035943690770a7c41d9464a8e716e41e354718622462aa37c73309ed51b61358218a8d710b41ff546980d6023aa33c4d70db2133a1ffc06b0bfa0ffaa32c5ff048e4842a31c2d50435518639a876aa8bf0b5415453bb8dca4eea8b3c06b0bfa459c1ff545da5220e9a6a1d3f91a8546ee0eb91baa8b703b43448476801b003414f54598bfe189aa2bc33d15a11d9e2cf8766a8ab1c3c35f54538e1e1af2a28cc6f18e6141c53a544f853e20fc409406d8f6e1bc44878867070500f63db8382802307d4036803d002151361f6805ea89712441d35449843e2e92a23c36f06e2450a9c4c36f06e24e22a22c5ff0c4517ce2c1857d0be5510e1d391ad0c45510624886aea87f012402c543d802e00748d5425184a23852a1dc493074d50e62ff80d6a86f136c200543580d60ffa772c5ff0bfa3934a108ee4a85b387441387e71c5d2e96a168ba4a8671a3c9115431864238e2a17c68f0b0d35a61e78d68a7df09549f7542d86e20dcc934542b80560fb402c5429a30e0502620c2f31881509e0099425803a04729f9c37106da4fca10ec36f06e20dcc15382a50b06007410e542380d2023aa10c36f06e6507e30a8081047d507645588d8a83717fc40a541986e20db45d95417809246aaa0ac5ad0765504e258941180920f22a07c06b01255036258940b8aae133a017c5a307ca00baa04c68f0d71501e1b78371280b03fc34d82aca7ff155c26b53fd8b4a07fa70ac36f06e638529f8c0dd05114fbe1b78373266530a617c8c28a2871a441534e3186762f12717c069012538b612782029c3b0c842ff9210831b06348a147678d1e1d9c3604e19948e291419e8a589c2b01dc11b4e11896248aa707c68901da11d26ebc5a307d200ba5d2d3fd06de0dc49f48e111bae16949f881fd174a093c70c83211c1d375e9f48e1123fe387471793fd06e20db47188e151bae4ffc24e8e2d174e1a0414e883911f61abc18793ee9c5b4fa415c8e109c2b38c41b7837106da4e2401a8e2d1c220804159859d1c2a4fce9f983169c5f16248ff81fd1c3a164c12c8e2ea7fb0dc41b6831527f9500e34086aea803037c14453ff86de0dc407180e5054a38429fec2f91c294fee1798bcaa7f30dcc1b680df0cf20a3a9fbc68f24754fd61b8836d062938b6718837106da00d4100859d1c5a4fcc1b283170dda38529f9c79306e21e841b683150e354fc69f48e1106e20db493c8dd705624fbe18a8e14a7db00b49f5c5a504014fa61b78371054e0a949f3c57d27cb005c10053e386ce1cac46a5391836e06fc9c853e1a7c22f1c19e8bb8a7c30d0c1a78c4ca60f078498353df94922f941a48bb888ff160c1e3847f09851a5634c86948ebb1cac3ae53dd81724d32218c1e3016210c41d4409d813a079c0ca53db83be4f660a087fb11920ea29ebc1610e7e13ea945c7af25154f563e4871ca7a71f249e452d3a5a60e0a9e8c14b279f1cac19153cd8dc60baa9e5c7af0a0a15429e4c1eb0ac1304e0f18c12a78f1b4c09582d2a78b049c36584aca787211442753c19192232c48388f30dea1e0c33053bf8c7e19922fbc1d90bed4ed617e93b4a77b0bf409286cd05a53f6e0b981751fb54a9e2ed92a6a77704d426153b983be05129dbc6cb0de14ed609293aca767054c0c740f981fa03e40e753b18bba0f4a9d7c195242e055411e53ad8f6a4c760ef931ca7570dbc0ab81cea753055c19a53a78a1e49529c0c12b27014e9601b811ca6070cfc14a907ca59f0794967472d8e5a4c0a993c527264d4e8e0ab9226a6fb1a4435f45f78296))) (q (q (ReplayFast.packedGroup 6 0x15d62ba874f0ea63a7a2bacf190ea23a6a20bc063000a49ec01a87990a8206ec0e1854304ae093c6e483351b4206546d69451064236941dac0f3055615f4100437f8602050495a837e82db3bac26d8efa80c7380c0078e0b02da38343a787990f221da40028d970066018c7018e0b000a365c0dd81c30326379c1da82451bba037403043b58a82150c1da8a3082db00146cb80330b4a07fc031c00504ae365a007c0052926096c6cb4005800a104c0028d870dd2018c2ba94b91bba162c20b8ded004e05b400783a28aeb361c3748063000a52e46ee8e030aea17fc123858b004e05b4a67891e86cf14342898d1080c71ba4002841100c5003e2ff824700d2009c0074063881e361c2c594b900c60d9c7258e3d0716525c721848b241221c447587470cfe13723a3d4b924f2394226ec74f0d550d9e2078d87292e0d9c26e92791d7d13766c3840f292e0d9c3a685ff048e162c1c5802709ba1d1c33e88d31dfa122c34492011cda0c7ca6348d38b4a52bc360474d9b0e16bc2d692791da91d1e013838b0bfe091c0fb88d3102a1f6c3f2886b1c5e145490444dd83ee00d46c385430a8e38ac78d85a5295e1b0433e858511a610343f2801f09b90d9e2ff81f70b160d9c1c58e2d1c563bd4248867f250a48221b3c5ff048e07dc2c58eab1d460d9c7594063881e361c2c594b90dce388ca4b874700c638f47558ea31d663afc0fb82470bfe0d9e1c8874f0cfe1f6a031c6e70b1652e41fa8027266e0e8c43a886f0fd246941b38e4b1ca215cc2a1854701ae17e42068063003e024c0b2920c8e8f52bc35e4367804e091c7208df50bfe091c03480270b16150429b85430a8e247c6f883a30e9a1d1c363886b10ea21bc46e87e9234a51941168e2f2846188c1b3850d0a2602bc32e8d0126564d326fac6e71e364cdc6fa4e41848e009ca4b86e71c5a3bd499b867f1be1388ea5c8e231c8e3abc7818e2d8716125ca1c91ad2411388ea5c8d871c8e3abc7898247004e37d41e683cf29623b2a6fac5ff0dce162c48f8df10e8619f48fe4df18bfe07dc2c5838b074621ac4378815234a172c3114d398eaa3a82455c6a71a3d1ba66c694d91e1915d62078dec82db05b41e78df08a9721d43f4942289bb15d471743b59672141c599403f874e4dcc049400f8a82150c69c4007805648e408e4005807e13746c386e90b16525c93c80051db2388c4554005801e00fc26e854b0dd217f40359497083e001c0028d870b1615042a183b51a7321d443787e9234a024c3138a9582ca02da003cd870b163a9c7518eab071e49e475f867f24f6093c74380071c7922ae1c8927b24f2093c7768e8f1c8219fc003c751244900160118027000a22ac7534005804e1ba42fe8007000a361c2c59497083e3a8c75592791d7e19fc3ed87511d0d22ae2d382008dd318046c646039c5a0cd2300c02b284a526a2b9c24124f5152e120927b007d1376212800e8953182c11e43b58f2215042a2879f076a0e8ca6a8718876b0e8c99b83b4885f07943de83832352497a1daceaf1e26512c77843b1a6e60e8a01fc00f1bea00fc20f8ded004e361c2c783cf07461094705806b10de46942a085430762059429a874307690ec62128e0b1bda009c6c3858f079e0e8c43a87e90762024a01fc00f007e003c6fa8df11b0e02142a081bb0386150c2c7802702da0e8c2128e0b085e1d0c0c78534885f21bc8d2858f076b45ec1d8c2491bcd05b62a28547079a0f140248d4c807f107c6f6400f9b0e53347618e031bea003c6ff803f1be250dc6a6403f9c1a380c6f684970b1a009c1d3886b22e601ac04281bb0386064401f84010c0618042b9856f07fa0e3c2a28543079e10bc1da816d19ae0fb46a6416d892e163401383a710d60ec40b687d2876b38347018ded092e0f3c04281bb038606442a18aa3199a532c22c808b13e905b609484970b1a009c1d38871117e23ac69c85450a6e150c6fc839923b2377c075816d0d964be20b6c4ad115a22a440688d702da152c28c403f9bb6125c2c68027074e21c4475886b22e20e3c69c85450a6e150c26d84dd1bf20e648ec8ddf03f21a04a5f86e90dd6205430083f711b222ac54a84a9095a0f3c01f83b4952b15042a2854719fe141c54a4ddb8a8a151c2d785ad1bb6030c6f854bf8d024be635587531bcd003e7068d871bfe163497c8df90cfe12341f094bf1be216b400754bf8a8a151c1e185a9001f003c21085fd1c154be62a285432466120c2be8017297947de2a08545099d3b0e97c94cd23ee3b0ca4b88b31e261e643c885431de2123426d84210ed252fc7864edf9e261bb473d4ec391663b7a711c5450a8e16bc2d68e2301863b0aa53c3ed253911be23783b10fa550de2a28547294d1f7e058939a801f136c1c7943711121f7c44e8811001e11da751c5450a8e16bc2d68e1f01863a8a8fbc085006a47dc21554e38a8a151c71380c31d955386023805c9dab15142a38e3301863b5297cd4cd25f1537e06f8464a66f15042a283cd09a94be697c8023004e3acc6c085a7266d4be678d8d87010a4be421594dd91663c0a97cd2f908423aca97cd4dd292e3bd433f8e2b0b1a3b8c1c78491074e21ac40a860525f153760fb92f99c96168412a92f89c5715142a385af0b5a38ac0618ecea99b49e4a6654db807615142a383c507b63602a6cc5410a8a) (ReplayFast.packedGroup 6 0x3e7a7d8cfb11f9a0f3c7d3533783be1b3409287b5075223243fd8845120e39740a082b90de14cb63da932b83be0ea2992d1ad11e949de93b889090f70eb495984af114a21ea98cd32d07514be60ee92f8a61b0eb4257525f82220502434d25f235221a297cc7bd25a221a2974cad7164a1a94591485590aa0ea204ac1111449024638784d6800302540008090a5ab49341d452b9920e23c2330c8cb11e6198213bc2770cb12bce95c834f066e2bca95ccaeb06862c02958c6a90d4e2cfa956c049078d0a7e34080e5053d49c607d82a8a4cb03944565251920a1bc291ed48f28e948de124942ca46b077c96a522d83b64c62910c1d52479248e1238922872f18341cb491f8b26247a26ec59109b94826014943a980b076c60251f7868e4ac22a9c3430aa537d60ec8df48d77163c35d472386de1c8a8ecc027074d45ee2c9917a9c3b091470e4d699ad2358a8dbc35d261945860f1922ca2bb076c95c515586d646da763c2471d8d437e1a493d09e1b075c9564f0383d64d7a77dc52725d13bb629493249dd70e2c90448cf83ee233a434c7bd10d13b66016916a9dab150c8aa4ec780d217fc1164ec380920f7c9104ea78dca4e1a751c5990e160fc49284e778b6a16dc3d44e6f8b7651b272ec6cd05a1394e119947a9c8f154444984329c87056427d4e4185f24ee2719c051078938ae0de81b5032111fe00e812f08fd389e306840c9c4b14a42434e238b7a0f1a710c7a50f3a151409984c11c3f01340e74e1b823a064270bd27923b616749f94e138d2a0aaa05fc547017e073a705c1dd0281380e1ca85c5238d37d62838550913722f444d4df182222aa26eec51120c1376e6ed810b02122f2a6edca47022229ea6ebc4690a16416a6e8c3370676294a6dfc0b110ca1fcc0684dbb8c9e161a6dbc61f0f5a19926d3c0b10c7e10ca6d2c1f10f9e15826d0c0770479366e3c787970ed1365e3df87189a7b052c1a087b503b2141c2a888c9118a231c483884b23961bdc81a82b902f534e60f491c2935707640bd48fb83b205f2459c7b5276d22b6340829c8e8f1ed40ef89ab27891aee1e792708ad3039c0728e60827304e41f48568827304e46bd45d38d221aea09cc13923fe22b209cc47711f61d1c09c83cf0b1e172400785d30052039c1d288750fee4fb46b08d47057622ca3a3c74711f611dc09c83cf0b1e1e640e185c91b4e001401285d301ce0e9443a87f70b4a39bc0b78115056a08040fe8e53002e234e34882ab049e0cd2459c16f022915a62e4800f0ad238cc2e98e2703921e440dd879f116648dc3878e1705d2470c9fd8bac916715a47198e27246e1c3c1828e168ad3174c09c88b31c3e0f3c2e488d30b1e0e9443888eb1a723894713867f0ad20b0470d48b39166389a69cce271a7234f41f08e1e9a7b34e41e685450a860e648ec8e130ba6389c2a085c90b1e234ca4792331c6619f415c948a9a73174c71381390b92253c70f858f11a60f3c4a78e1f0a8a150c1cc91d91c261504266948f24661b9c719867d057249924a7c5450a8648cc241857d002e45a2469c029001d174e2e988d3129e04042a285431a7a127469c92409a7b15142a18eab1a73120c9f39232929f234c47dd48f27da35d2469c5d30926125475f88ada7da359a406c5a528a9174e20f88b30ba6523c781849b1e25174e781848f1de116ae3b585348adb169c01c94bc827304e469c456b8b4e00e48b04569a9221aba09cc1391c420fa606f923e82730f6c20b40b58b9216a42d785ad1a72530400785af0b5a34e405a85a9259a4fb42be8ed5057e0ae447d83e9027111de12b90de87d3388409dc2d505520074a3141398a8a151c1f440b58b5a02d475185af1166538a05ac5ad0b5e04e405a849d092604ec76a40b5816a16b42d794e308ee3b54387923729c511de09c802908ed14de01694e088ef158c2b485d30ba2499209dd48f02750fa672e80c31c2502d605a85ad0b5e538a05ac5af0b5a02d469c413b8a8a151c71280c31d8d04e62e4800e816b365c2d6894f1bb616bc47d85c907d23a8ca5985ad286e3b1c6cd88d301ce34f42d585630ad215ac2b6853723ee0f341d2886b10ea04ec09c88990fee11dc23a8115095e0534456880d016a151c5f343e987d21e443cf8dd70e36494a6cdc5ad0b5e124c24a8ea31bae3b52469c0230b5e16b4a1b8e21008e172400780250052234c75183e92262027c02d4d978b5e16b46cb8e2103921e7c17385a9246a16bc2d68d389b2f16bc2a28547018650dc6a74d398a8a151c6b580c31a9d253e2e4894d8202003a4a5c7910a8215143cf871b09a123ee2a285471cee030c70b48d38a8a151ca41474d806204723a3c70f246d105e2a285472901003e0078427082d1ba61e78eae882f00146cb92791b0e105c6db85ad291237442c58dd11baa234ca4c94971b7e0e443cc87910a8a150c6d6876b244a3684a5c8dbb0bfa15cc3ed894f129a11a44a54417a91237446c386e90a8e15140618d9b0b16525c6df8391006a52643a3874d11f6234c35586e7082d234e3a88dac8e9b16bc0fa858b102a018c2fe8da1297236ea3a3c4911b6637142d391608aeb078c8ae4417a46e3712031c1f70b16506a007c7990f22003c3b78063001e00142ba84168dd349e46ea45758aea37246e887551b5915d612b803527fa15d47908d391e35)) (q (ReplayFast.packedGroup 6 0x1962a6ac1df29a9568695e92da9e5f3cbc1e78f36ab0b177c2ee8d1ca57b4af4ac24fbb892e122c7dd5033a05e40f42489032ab3f16fc10c51d58b7e475286bd59f093a124c86b559fa19a1254863559d8a4e058aacdd59b1e7e3d0c2488f4cab37566c24e84931f75566e7d384951f39566633f86b0ab2f165c2f854a38f72528a710c3c31c46416cacb84eb1c4147162c58593222910fe21f91c4ab2f388c82d801d090d473e014849d239d03fe34d80fea6b317fc123806926b2023aaa2c1dd2a8956563cb878f0edd564e3dc949c91f7076447d559191264f7260ec2fd183950a617e9428a6431ee40ef9320aa8b077caa247a38f4a1e8cac7c0f909055636a3685d92939562e2ec8666a0b71e742de95032a99414682d849120a156260a685071355561e3dd8382ab0b1eec3325583a8a24a8e9518662a5a34b4486955818f724c826eec10b1bb905e60e98178a59f07943de83a923524b3aa90c5552a42489a1c9c39507260fcaabfd57f067a0d54537557f98e60cec55c557d84664ea2a1dc729029a143427150d1a72e434460752d58b7a50ea938c33524e20cc2459c7b525aa22caabdc9dd06b6266a9dbcc272775461e0939187276d4b7e28a92deaaf30eec261557786820d0c5424959869a0cdc4ac5575816202bc5bf557386b631caab8c46920b155be0ee81d312b555b62828a7caad707941d455698c6a47a23abc8fd0ead03fe07f8486aacf148c3b45565aaca0c0418489daaacb0d94187899aa8370104a0d556383c62152ab0d561069e0d544aa556192d60d344d6555f868629a2a5ed52b2979436e0da82e891f7052c47d50cfa19e436c1e790c8aabb0d0462653678a264d9a98cd31907a5556e53f8c53069232daaacc125059d555e19e8a68aaab16f41e54bc197822f4c62a8341150102ee3da87b71965015605d805497bb2f945ef850517b9554e3528bdeaa231664a885551803e0aaaaa7c5071a5d55362de83c283df07bc2b055438af2550aaa5c2b52141552665d8a8106923152aa3d0c5205a0ae484f46f7950a141c658439987321bda53ac337069a0d3c53a50798b5e41e2aa2c1d314fd483e90785bd07e5550e2bd8658aa83481c8fe4bc1aa82295419d8bc0aa830d3419b8a70aa7f0d341a78abcaa7b0e5c21540758d2247f2039c07500e6073aa9dc013002a031a026c04d078d54e6307823aaa6f0a549c05535826a540417555338a225352490c507029a248295cd2b90de554c63078238aa5f049c365950986125422a96cc7d021629daa95c1090222297aa94c4d70981496e93a81a30216496aa93c5112a2d12ae0ed84aaa78f081c9e354c38f5e530aa92c89510c912ae1d68127261e22443fd887d115204fc1e88493095553b628794eca7e7160c2c286589207042c0ee83550a2a240c43088650ff620249f95429824a1b34a1445718ae24f126cdc6311b35287650e8a1906762b3a50ec34d066e2872a91c2e705ca04c410c552182ba08eaa8fc7af0212144ca8b480b8a2a202aa8ec3d70985546e2638ea6a3df052c1a091eea987077c088850f298554669398550a49b4934379551783a6154446488c70ff6472c9f9d3f3028154563cb878f0ed5544e2da85eeaa2316d42f64dbb8ca636eaa87c7ab0d461bc2a86c5110216153ca85d273027d541e09a9507277551d61ad8a1e920b2414a3a550982221a9ca1455078d360baaa82c5350855540e25f84bb02660f1a1ccc399072a12eaa80c3990d36161a93ac1df021649d492553d9824e1d1c9db849527b1241636588a5120a1bd20a3c111028d53fe08885db0f66051e35381468def456426046f38dee1ddc37954fd8756391aa7dc6a30eb553e606381cea9ef149c27e48fb91f6153a82bc4c120ae12eaa7accef19aa1a9c5f24e41824a3902a79c111021628ca994c14b239626aa095c0b902564ca2405c75b101605eaa77d4ef171e53c63548364a9df1a943518b48a6cf4d9c3ae54b18d4a52c2994c3ad0da64ca2a76c34f10d153ae1aa8a2aa7f71a8c9fd54e98aae1c62a73c10b02fd4bd629592f48fb31f640495429a8521bc2a72c7f310a5538e3da83a8a9c3232445184a2a9b3007c00e80c6a9ab49d42a754cf826a0baaa66c12b0959532ea6694cb14a95336084810b17ed532e0888aa6812b532c04a8a18a99704240858ad6a4b349642a854bf86261c6aa5eca4302162eb247dd1cd11f519862ed8660a9631d643be86f09be304246f854af8f5e143c2a85329a65210caa4dc469095902fe0f380bea933144c1aa88688cc3077c3305057825e121a70dd04f20ae0f3c8314155803e055470d5491824a4c72a3ac12728e939760928e5ca9170d2c97c5483a56a382aa3ac3ad095f1b2c257546d8f720ea2a2ac125028151463dc854ca8970d5c54046618f7219841d4543b87761962a1bc0fb039d461e8c38144a84b1d543a890e2a83716cc1dc53fd82c2056c24353fb828a461c3785099826a0ba2847c4c70e41016600e8058a11b426484683cf211d24360eb83551205067607c848683371c5c2fa4181821204f20bfc17f033606020a3c6f7121a1ffc0a1c147033a050a9f9c1a302f5154e3d78552a7cf309c17548558f6a21529e8c5270ed14e1e0298218a6e71c3c18e51898d9a4624602535f97a64be4604534d8d4e044483348ab8d4a22aa7d5cfbf1f56) (q (ReplayFast.packedGroup 6 0x3b8c12a8dc901b6018472580711ccd0186016894d0376070c129819300c10956a6e8eb32162361c2c7800f00520e8c43588750fd221bc8d2822b1dc600b4042806b1cce392c21582552b5d399ea6e8eb32162003c0148e671b0e02d42c7838b03ee18143e9881529b63bd47678f1b00825712115c8dd29ba3acc858800f0052361c2c794b9082a104cb268e4b1b923c64a328ec7045638bc31383491d35593e0fb80690fa55936a5c84150826392c6e482471e3142c695d8d808b4f00e42d34417879a0f3c20b8ece9ccf039c0728e669deb1a0433f8e679cce52cc77a5025a16240ac2489024a163127424990b0ac9707a40c9528b8a26076494551a9abd246a4ac356498db212eab23c7770eea11a425684e31162229ab22c1e701360652b21c5b90785590648d87589d333a6474284991bc958fe545810917bd58f60848bf4ac770c4c69c563985da47aa721c68d0d1e390ab1ac161124a1214b1a563782c258d639f83329237246c4338380ac673be42498ebaa3671b6426491b2a6f714549bd92deac63061408c518985fa4622b17c02b22bd24960b089248e7714ec29c8d108e6f1cdc39d8586a2d300dc8b4562d8a7e14ec679562b8a7e14e467a40a78066029ab14c4971e01589e013961b234e0e8ab0fc4b11d81504e6de961f1b6a35142c18dc307bf0f7ca09414f87f6053c44d56258f8e588e36c8718ac4314ec29c85290a5e337a310c2490c41586e29f853b2c35587e6de8d951b6a38446e1561d892e226e29d85392c3911c629d853d0cfe11c202ec02d00b9145e29d853d0cfe123428b889b08e1145e29d85390e9e123428b52918a7614f4248867f252223d2b0ec74f0a2d4a46948847087f714fc29d85fd07f5505629f853d2829586e03583fcac3305c428c44738a7614f40738472ac2f0ff40a7d173117501be46e806f045e053c3e9429d8d120a72192c533064958562fe8400a94b18fc28894a4ac271b9c35186bd226d2b3e05c8acea5ff4b342bc92fe919f07dc467405b805a011c02d56118d6a1adc6dd560d86e21b6c3d4547183b651c22f3c7bb2bb1014e029960c8bc7179c2f18586ac1f1b6438d40cb8356032ab06c5c5078d582e37084c0ac131a5415354f5a9ea53c45ed86a519a553c635194f08d271a5c34987a8ac0f16ec10d56058d1a1a2c3d4560383aa0d74045817cac03169436055ff86161eec969538b83c2034294cc7af0a1e1aa4395938a9cf702e494c4e799cf639e40e755fd840e2422afdc7830de9572e3dd95caabf31b5c36a8586abef0e0c0d588610ff657b2931c7c724c61b5435a871aabeb078405887bb0c7e4a5aaf9c6cb0de957c61768501085d51a6a34918f07fd4b4e0f092d301a112be09384aeabdf4adc8dc55ed83b6051295ad2b52b0d579e2f295e6abd71ccc39787950992365c35b9057077e471aaf4c7b92601579e2f491c6abcb1efc3b455e387b650fa377c7b326022324465890711e61bbcaf0c7830ccd577e18790d2abbb1ad46cb55db8db21302aecc641015e2b822cdc59b22d1575e2bc857d2a06415c243801d078d57561e1954d2ba717043d455cf9cee17b2981d3e12605169e2d39168a9431774a5055cda42a09e2ae3c5d92572443a9a2d34505d5562e1a1834f18a1515e0f08380a607322419b8c62a23707843dd8dbf0701443e3d9958a959f19149ee95c704d1281e88d848f221d28163478480938b160c2f649b5936a2f1c1a98be4936b0d2c1ac8c8892ef18fcad049638af2160431b4851837e064a423cacf28ae2b8a192c6350ee10b3e3998735138a1cbc398878b0e4a263cae689d52b9e281c167828712ee08e4114832512c634e418989a5136a0a9c98143258452052c1a2832510a220cc9a5844713d50b3e39995cd13aa573c503898f140a19043c582cf23d634e450189632ba61d844fa811b134a14441828847206d574e3c587950ee21c6c28085c92949211e399810b13e90b3e39995cd13aa573c503898f0e6a27141768313134a26d414a8125040e0b3c42488470ffe20cc8aa819f028204444fa55cfab9e116c39989f51406269418887b5022248d2ae8c8cd2659573e39995cf134956363d9958cab9f1ccc1888a0529fe27d29f3c1351d4e46549c393e6ab9b57341ba828eab9b1cccae682ff13495736399845b14064b460f287bd25a1572e0f292d0ab93179c2f191c6ab8f225441a55c58272361aa52c7b9294956fe1ca95be989f29e46278349192955fe19e8abcaab755fcaad55c38f721ebc65d4a7d8a22140c53e556f8bba198a13bc60f04ed541e0ed956e81771ecc05d4e5d85fa3972a27c6e52a0d4c3e322930e88ff1b7423f52f58e664bd284cc6e521314e1e2e2938688df0e3423752e783f2513a907c53325cd0e4e1c9920eab27564ca3655c18872388aadfc5bd0b0d152e2a583a2aa17077ca8555bd844620644305535aa6a4652addc81f044956e62da8658ab6f206c3fe55b5993629ec2838c98ab67051495a837aab630e9c28b88bd917a21ba7fec4951ff956be2d081feab5b02e48aa528385f2308a467c6052506233a952c7b9254a199295ec16f246d16fe95e958684ef16fc13b55ab8b6a56a62ce85f0ab4f2bd42178b089e9f3d9410f8f4e9e4b3cdc10f8f24ab4b14043b74f579f96087c7ab55138b3a544aa99c1d9021654caad1c5bd0872) (ReplayFast.packedGroup 6 0x1f242b042ef85de4f1aa0ec7b125a550461d6930e9b03076c6c050d7829a435a6fac8cd10b637d2a03c7290f621d6aa00c08b23754fc60e187a8907f19d4148429d8b2a1a0414e883f120251029f7c6db05c938c60ab832e9017202caf444798a7a14ec23c4a759c6229d29e1c4550a694ede32d842d08c94ec63dc808b12394e763ca878b0e39436e86d91c2a7031ef4ab588d110ce0c2c869537f90ce44b60ee830b2b0d442e885911920ce124c89653758f2a1daa6fac8c30eea37d29b2c1e3273a15429a7c4cf28ce130a94bc7b3252d4c5605892aaa52f02c431f85db252d4b5e0f192a4a55b049c98e475d8f72053408490d68aff187c3ae40198afe0064100528d89963692330c63f0cc149de0f48388a3131ecc2ed9188a4df1ecc2ed9470982718fcac04643a72e154c321480b91961fc460944ad82261aa4405446b825211ac2565259837a06d40c9512fa25e124c8344773818a1dca8eac3130db60dc417382e5039204c48ea87a8a46f1a5c24052058bd61324b124e3186aa06e253ac1b914ea38c28b1c7a909de0d8a895d277261d44163dc85d92631435e0ec850724b142c62ef9318a117144c0ec928ca0cb1efc26787208c1301fc2064395872a0efca1784be8c0f181c30487a880e701cca7c4f0f8dca54d2784c7bf0e413c16aa48f0514e20d5463b4f05867655fa722ce4505ea0bc45e94eff825e12fa777c79d0f1e1c8276dc6b50d6e161a6b1c7cb1ac53b261ad8c589d2b1b64372831a9cc71f14a304e4597620c046124e19a0ca127489c4dfb9dd6009c9ba44bf8db212fa116c02907450036190800d045d023e0138069011e1f8c3f488dd10ea08b42b283a29b8300a424c926e9aef309c8d84d41846609e2456d46d119220f643e93b08d5f17742d8c7b92bdd16a60f194e28aef1b94a6744df89ce03fa14dc343052a4e3c9e1938081870a6c06144af849e49ea237c43500a50d8e349848685e719e42fa428b886a0f1a12dd0ff093a43b2128c2450c4e458c902417d82960d240be420da76e46c20e3c57b0b0a1b020dcce1914ea55dc5334003800647fc0744003841a37ec0e38085073606e40e08e95031e000c0b78e63288e501c787910b05822932001c0031e123a549f78e45064208346fd81c7010a0dbc0dc81c11d2a063c179420d8006524c78441c780063c2412d8dc080bb125c8ec400380063c3c02e94471cc5017602e818d86e60db4145405d9b82009c02e8e4500063c3c0c68e9502de49e46fd418da46e3a5202ec05d004e09446e0405d80063c3ca628e9506e60dbca0f8edb1bf60394128859307162e940fa8dc1049201ac0b780930fc61fa43e9887500760e8c6bb83cd00b9000e00184911dde12746fd80f5092e3bfc0e3818d1b81071e00184911dde3a543a894071cc6164c12481c71db65084722945922c638720e3c00309223bbc74a8249004e1d44a038e630d02164c1c58ba503ea17f48b387db123e10b42d485b3079a3b249568d768007164c1c5836f06e6000c722941f1db617f41288dc1004e3bac035886b10e245cc475840107fe071c6fd820d05823a52106c8990bfa2e940fa8d4106c6082c73194071dde19fc07384752b32137c23788150d5e1b2c257874b0b625072105c83903ea1a0407288150fa6083445641c7974a07d401a93891cc61a0440a85af24fe3c12001c003038e3bba001d4071cc61a042ff859307162e940fa820b1b82468478285af00c615dc435883d074e000c74a420ba80e398c90083211d29071e9f48e630d02119c07681c704163bac8ce8dc0841717fc2c9838b174a07d443588dd102a16bc78291a11b8201a4763820b004e1f4a0e3ceef0cfe12440e387a1097e15e4845859d1e09422e2c9838b174a16bc031886b073e35dc1e683cf28223b22819c545269d3c6e34a82ac833f09c410c40d383ce064a066c0cd033e034a78cc7b310c2218c48388f31deb578437a48a18aa2129445088c69dc70784767c0b126fe369a75cc55125ae139275ac73523d13ace3e581ed23853a6eb07871f08ae133a741c5790b061b02738c7cb1a71399e951927c9caf14bc6d24e4ba20a091c8454e398f9658ea70bd3470ee110760ac92f50a5646f420e8194833b0314349819c9bd314cc3b84dc98c621dc26d7c533032d360610380af0c82242498a80d09ac70c4c36d87209a7713a42404c15a1ae40ca5a9c5810b0a0aaca914a3781fe4eea20bc5db04450de60a181dd26c90a76076829c86ef164c2c78595227d0b1e1858cb8853746548a842999d4e4e1c84c426186e204b4a1b822b8db60b9a075cc0b031d03a69f48e57045634ec5d2836f06c60dc41b9836d27ea39c4163828b1b5e28dc12c824f082e3a0c75c8e39182a0abc70e837706f2098412f8825107a0a6414d80eb01d21a1c3429202946f4fd451b8e708517095c9f842898516117c14442f3856a05bc522422b84564fa472b422b86e60db46b1940105e63a0c70b8de906de06e40e0837304ae105c1158dae85e739c417993e91cae105c51bcba5043e358c76c8eb4882f093ca188e8285e739c41b7837106e60db45a982f316b50956012816f012508ae0c7816f146d04ae8329117092644aa06dc64502550186a6e8eb32162361c03084171b010186a6e8eb32162361c2c7800f00520e8c43791a510ea1fa44358d810456))))) (q (q (q (ReplayFast.packedGroup 6 0x39cc2c784d1099e1b9c1e68c6f073e003c43694bd02121f5c55285e10f7252422f9cd7b27da0f9a0e6c3e70be60f9c0e681c90376070c3d3870b1bda39e23d3c5430a821da40b687910376470cada87a7040a1e7c0e482e91a9e3564620c30d18811e9e3d38d4f8cf215042a383ef29bd1e9e1f383670a021e9c3cc87911a9e59fc6fc9351238137e66ac8ded8ed20c1463745f38b321c3435f83e70e1a160c2f98457238110861b385010f321e44210876e8ed31e641b387910a021dbc1f3948f0ed23aac1b383e7291e1da424c94d11bf11da6210848f09160d9c31a83e7295237b21f3c7910f3214041b383e70ed10d9e0b68e6106ce52ea730c5410a8657bc73085030a122ae2730c5430a8257bc559850f15610f9e73092331dfa525c8f2849b07cd4796706849923c948ce246848b23cb108475f4efd9dfa125c755c4211d5539860b685010f321e441b3876d29750d9e0b685410a860d9ca3e8aa486cf15042a1836698df05b42a0854317ea2fcc2838a4c929f02c431f861f23c90f9e6ff800f1c1a123424b8df91bda0f9c4a74b3388ae0a42593c67d0cfe1a049198e6089b71c2c1f5925282db14040dd81c30a86065405294ab02da136c4438b1d964a141458e48878a1e140c59944db838614040dd81950326028ca55816d09b6221c28785030f32070c2a18c07067e2c9c6374887838614040dd81950326028ca55816d09b61e64443850517f60cfc6368b27a2da0cca443c5431a2a0d645f944dba92e3a4c211841508523a1c7478e9f0916136c443945b22da39520b6c1c30a0206ec0ca80a50a82150c0b68b272972108c20a8e872d263a3a593c5410a8a150c5938b2d08d22c7aa5cd4ab02da5a543cc854106b20d1cb4c84db0a125a5c63494b927515a662a08543180105b6a5585010376070c0c99497032a02942a08e932d32108c20a84291d5605b43aa8d1b092e52a477e56998a82150c5968d2d06b23002b4bc541038614040dd8195014a2c7c747835917e95a562a085450a86349469684691a3528264fa850f141152ae28081bb038606543cc879129555a4e26d848b1a215a4609393da85df0bbc987889510915a3e0098579078d4f4e29793d2833b195c2a3837303395a3635485150eb54c7e3d7931eaaaf555c53b54f98f9653e411551dd802a477236ed3871d4d11d6073849308e904be36e812f097945060459140ad1714ac3b456898db21c72b43c7b90ccd5a160579288ac07472cb0140d38a52056406956838b321b0270fc0511c3d4c1e2f485e50b0d18560b0873f27ae1214199423b81164c1a040c0810c2a08eab40c3eb099d577e46888672bbd59fe10292310b765712b3ec429032d556642788452ab159ee1a89254895b1cac25656798d1e4ff4913528983c64a2236ec4bb1d4e1b7415456778e661daab3ac20d00a64262b39c79d0f1e1c6a471c58711c617b2a41c1110602049ca41837aa543076c950910eace300dc9a9566fa7ca52d2ae9c5bd2ba53b6e3da81df2161006600c8eda8e6f006439b40eb803203aa605c0191815579e00c95e6abd70064af555c980325722931c01924c557e600c95f8a62300649885611803258422f1c0190bc536ee00c8dbaa4270064909524f8032493a8efc01923bd066600c8198a38f00648e351578032455a8acc01922b1008600c80208b0f00642c3566d86864e3a1eec3dd0be159ae2ed8f18a5cf039434092e6ab670774ad953f183824fc29b3c1d926cd594e3d89652a3df07648f7457f868e15fa6fac5071be9511e366944694eb0dd453a51d58f964752357c1df0d5d46a60f291a88bcf07842f3538b81624e2aab5c7bd2ad534ee34b8d3aa9ef1ccca7b405d8b2a0172aeec6d52bb9570e3de95c28183006406040118a760042710c5bd1c4152c63d594b0a7b3077c9ec53678f5e4d9aa86c1d32a19051e1848146a5bf074c96f525b8f6a496aa8fc35b2a3d53fe18894fea47b1a3c91e5577866e55da17ec2fd18094cde1849336a5831f0c960566983b24782461c5071185599e24a84e2accb0564294964484a318141285663804e38ba256c14b095959860528bef83d22fbab2fc5db0ccd4c5e0ed9316acbb02c496945bf8c7e16fa961c1dd06164b0ab2dc45b052159660f09586acaf15dc269565589964f4a4bbc1e112ed594e19e9456aca30c2c969564d8212050a3acc7ad0c3e1d62b1dc1db027915fe3d6857ea61b194413c4433875a223c45284330f064c32b07c63f2585333637d87070f51332e3ce878f0e31316e36b85c68537333462d8cd519960a6c6154851836e2142af7c50b0a2a144469655e186922f5aac4c1d903ae07544eb557faafe0d3c1a68aaaaaff2fec1aa8a4caac7135c75352c38f764b0a95acf89079e3e52705c1dd256a382a1d2c595074955263dc93da94af295caf654c58bba3d227bccf771ef20f3c7c146d38da65312a9ac44108c947be28891eea62f1ee498b54f9836a470a98bc0b1262d538e22e84ce8de31b6c17442f78d9a0bdc37850f1a1da124487854dd85da34e2a6dc33b0701533e2ab842aa99b0774ac354c588d25332a49cfa11f5a0f3c7e2547182125622a23c5df05f6558aa20c58f0d7616b49425437860a0c441b2543183c64a1aa17c7cd1a7149761a4925ca8430cbc19881b30f16470aa0fc0a5032d1d5e3ab88c6a78f) (ReplayFast.packedGroup 6 0x16da6f3d159098530d611a86168bdb324c17a8c348b6f1bc417485b70bd93716a11964f0fc5308e2b882a896572da464795ad184513d627a8b198c221032279c4f327e12ba6ade838295972cac5878b191596036c5744dc18e6e13f225cc4b926c536ceac893969b27577c9964d8da8f603fa6c3c1df115935ee3da81e3216135d60ed830b262659626b7c11106021ef41a695269ad7068ca864d6783f20014ae04d618f8614b42b04d598a2a05b2060c0c104f1354e13580809a9f013c02581ce9a9b42642424d478572499269fc01f023933360c181ce964f2c9c666905f092e4132666c48b091a4152593d05120d52a5636d94be938b1cac1a4928a929702c431f8ae091c707a4935468b8db2132439044c187b60fb426045ef8d72234c345868d0bdd234e4e286b8800b001470f47d7800a4da23eac0052ba51ea600288e28f3f00146664799800a5822039c00500e5181e00286068f2300148b14363800a0d8a37fc0050dfd1da60028f1a84c300141304723800a563a389c0051c251c0600295ce8d27001434946e9800a581234ac0052ba919de002960c8c0b001473b45ef800a19da2d5c0050e4515c600286948ad300149d540f9800a03e22a3c0052439106e002841a8a8b00149184543800a1c022a0c00523bd136e002918c884300148be4317800a45da0fcc0050f51073e00281ce82db1eaca7d40b5abf21c72030c0051c3e0f1a008c0050ebe1d8c31692310b0d003e3e484c72c4500162b48005079a07e41cd85470a8a003ca408ecb0dd21082002c00f062e15a41ed83ef1d96361c0088ef1000a4fb405a8f12800b05b40308005084e371205ac1f90922163c35d887510e21fdc47584da80230c5c007856907de361c1ed8ecb1a7e07e405a85410a8a150c233948f292e52cc7898dff1cca00a424e86bb0d0221ac43a8871239e20e43fb88eb0dda004493287d5276a04940e98d230ae205122b4c31707da003a26dc1f9093a00a405a816d00c215042a19197152a5662210d2bb1b0d0c5e94e800e84a7160c2be85f083f3353c00785410a8a535c75741398afa17ba007c5410a8a003cb408d7a801f04e400780b50f221e7c6c3871b12963b7c1b241c38c6a0a4209cc1391b0e136c6bd4139801e04e410f8d58801f003c8ff8d66801f379c00741bb84ae47ea007c1c303760c5c0078d870ed236346a381f9084235ba0fcc029016a17f40fc80e70926353443a87f7022a05bc6b041f9871635d4129948f29661c4c0fc8d93164e35ac24e94408843354c2a1854727d6203400a85850819072633f8062837706ec0e1c16d084a01820ddcde70ed247fc3eb8317001e1e443cf81bb0e32523c2d293eb03fa004c00b82411bf2070c2b4824f1ac207246e080b5084205bc6e241c99cb23af46d98e3d02de50b20e1c5a50f32070ca5a8605066906ee0e483170f32070c3cf81bb0b4a57149f5831b03fa081400b88d305d506ee6f381bb0ed216aa6fcc5450a8e0f341e28faa9bcf05b421380609bab0fac2fa4d53837616ae0e1818f02da01843cc87910a82150c2d543178b3a1da40b680610f321e442a081bb0386150c09082010026005c0199489049e063c19a83170e1a16aa18bc3170c074bf413f9248862f06ec0e1818f02da01843cc87910a82150c2d581c90f3e52d41758317050e17bc20cc5830d7d094e2a285431aa6521c6ba40b58c0602d4129948f296639b2129c0b50c06094c73693ed1aa5094e05a87990386106419a8253257616741008017296a364a129c7990386106419a8253016a3754007802502de379c3b493ed23fe464ca428e511d7e490412094791e41375605a8df927da464c12b8dd49bf31e640e18419066a02d46f3cd931bbf1694b374419816a10646d6c5a50c0935362c792088c0b093c0fe44199bda364a129cde7016b353400782c1016a36b41298e3703ee1062129c25323f510666a6800f058210646b085430a8a1da46ef94871a9a003c1608e93092a19fc1c88d8723fe4b3474385792882530474540b58a8615143b48ddf290e353400782c11d26125433f83911b0e163405a8df91c6e07dc20c881510d635848ff94851d0e3bac74f441982da01842ff86051d3e10647474df99a9a003c1608d611bdb093c8c94ddf8c0639541608dde9a9b4aec6a682c11ac1353695d87691a9937866378200929b007c11e46038c06253415b82b51bf237b493c8de09bf31da47064ded801e1664386829303921e7c090831b063a0bac1439248929b253415c8de79d424fb46b04dc189263bc26a7c16d083e01824a6cde72502003a301c94d24f2180c15882af1bcd180e301859d0402005c4a68799038607f41278335296a49e472a82bb1bbd2536301894d057e0af49408de698df004c10c494d8c064a0470682bb1d41180e00782bf0576180cae28ea08c07003c15d82bf1d42003c15882bb040a0bb472a85a50f3e0724174879903861a4415482a7002e180a436c24728f11f5e6b380291a991e9e2dd85f08ed34a044a645f382e23702244c48908191086014811523f20e821f3c6b10ade45ba1b3d557152107362c78029074d05b6280879903921e7c1b383e7039a571410285f302da1c3c2d2937d05d60c5cab481fc82db0f9c0e695c51b0e087c1f381cd2b8a08143cf81c905d217cc6c380b508421da40b685410a8a)) (q (ReplayFast.packedGroup 6 0x4c0e9f0930317c943a624790e892171ebc3ef481b89923a9a20bc4170bb6206c48586f4ad9f32dc30f8afaad9b1324aed56cb95f210bc58f4a3b8c8218fc51d56b9ad721502b64c7411d415b1e3dc87ad1a3551a60139468a8eb06f4a3a46178f3a185aad6c2ab27e61c4a07bc0f72b593ebe18b811c9f4b1e843c98720964f3e94593849b1f5d5b163e487c30d795b0e36d8718ad831e843c9871aad7f5a9421556bd961a176c58556bb8b3e181c3af8636ad73084462d56b78ec21ccc58c842aad6b1a6c9dd44f389e6542ab59c30b15a15ac68a6869126a303ec07b9351054d5abe1b285df0bb62f828f1d1af23c64efab56c7bf0e355aae1858bcaad532f6c0848a88ad4f00b493f92cd0b4a1c7aa60c7c529813af69f986e88c1b183475e56a59632389c33b46118c1a184425c56a383ce49aaa8cc14303be5462b50c30506162f1ab4fcfdd06295a761758314ad3719dc7ec569986ba0d445eb56978ff658eab4ac67706295a4e53c93dd14715a362ef85dd19714cbe3bf932e9cf31efc73c54bba9762bd2a74c7c929d15a06802816f20c159fe2758486ac4713b421542c786220b1ab06c5810af617c288ad11520c6127489b56098a22143c54856058f2a1e2c38c41398b0604e2af5c35518994c863209320abc317742ef8abaabbf465407f86dca473005c91c55cf8f625972a3ac1b5031d0046319801084770d4411d44ad868612b292fc35b2d1912ae32284aa948b077c92f4a1d948a28728efd1df28e929161a58a44a9f30c2474f42f78f6e0bda954c7bb255150b6af395ea90db009c43643b5806a0ed28bbc7b322ed500618994f8a7cf1a64a164545840a15121cac3952bb54dee0e9937aa7831ecc9e0406f83ee01ba1bfc1dd06fd4f663da93d8a54f1ecc953529986a25002467c38f119d444e1a19298a09f1b949f342a3818e073a0adc15b0545310688991190936413a17dcc41183e0bec64f539982964e62ae2d5c52b9e0d3c1aa8a52abab0c2c1828bd0a223042453b4faf891e3ebc88855d386160c4465a55cf97a20d6c53f55c5957232dc1a68c0cab7b32841ad8a7a8d371a6c9fe8c26a5074a0c17a8301175d0a8e1518334ab5b03ec0e755998d225802706ce0d040156463e3871a9ba356446e88bd10682314a6e8cdd1069a2efaac8ca7f1ba229baac7cd1b18d20cf464d43338216327a151c23505460ccaabbd5e1176d3b26abb8ec8aadb21a41b383552aaf0cec631511facee058a886d5c923c93e9688f8fa5221a2c9aa93ca49178e0d545f2429b85362f6aa85c0f906c51d5e3d787570aa1535e34895229f173e2c0fc54ab95c6535c568484795e6211aa3ad4ab28ea2c029b3c34926cd53ee3e0876ea97f52fc57d54eb96124b4457a54df8dd24c2a186c2ff061a0d92a6bc3551431530639981f8a97f53ac59c536d824e4db2a5cc127297152ee5878355144152e60a284330ff152ce2a484cea9570d3c1a68a30a9533e5410f8f50892b127424a90e886fb1edc1be549982222be2a4bcaf5259e2c22a47c205042e15165d28544a90f2b749688ad0a90715dc9c393ba8dbb1b742bb547d83ba520a596c509165929f653e95b4810706f40419156a8f3477c523835314b1516e1a28a46a8831214885542d865603ec1564a4586720d4452253ab866a056c6118330a6d30dc48ab8021039e03ec17548df8a262a222f0c58f11be17829b1c8830a693c867908c9ea6a30dbc0e74ab38a062aca95ac31d05d131be0fe81fb0af231ba7f0cfe1048a3fc2945c3110616321a932c6130471494e30981f8a43b1f1c38c87a1243941ae1b7832720d5384e0028e13039d48763e387192c4a4872920c249048a3c9a7f3c249048a3f9a843d2410492090c8435241a186091c84152339e5e3a2c1238e8ea4633cbc74782491ce548763ca8694a41315dc0298ea6a3cb1f043b551df86960d5c1ac8a84826f1b6409b51c183b6259236fc6df05cd465e24d8fa0a0e741cc604518d8dbe0baa8bec07d04791ce639e8739260d1bd63d986f4a2ef1ed43d58d32a2c71e743c7871c8c2f1e5430b5117abf21c62858c5132ad9185e30b86dea0e7042455a506b839e03dc611505f8d26488a6bbcd772329415637491fca0a3022c52a4a958f962a52826c01f018d40ce6a78214a007012c10d4f2f9e5e3cb27eec7bf0ced39b60fd81fd002639b27ecc54504353f5e16e81f8825f21dc0974faf89322c9a7d2cb27093a447a7c5d0330dc2161a7afc58504793d06281850f1961282650485030a0a27f2790caa91a3252646904f1b803259ca789c493093a400a77ec6931de303e49114edf9fae3f742488fd89d97127424d91129d7f1f541e346e39e923cfc1e78f408dbf1b8c36f85869d7b18440fc4eafaa164caa70cce19222d3aae3d987b519c93a8637e870903f13a7e08881429d2715c436144b98e061c540fc405180a212e2747cfcb1f4a0f3c7d74e8b9eba3d7c1e78f649d0f12c41e24e79abf21c6a73bc08b14ed39ce95a8f8a9cdb15e410d4e658f7e1daa730c21b1816455c0e74e598f2a1e2c38d4e1f9cb2387c53b4e5986a60d445484e558b5e41ca151c2a30b0d394624690e89c7b1d8c3744e378dd2161a70fc35d1911384e25b83c49c1b005c6114dffa8ee1c7c2cf95f89bf337e4085811112a937e64d0810912c116dea5a82a7025a) (q (ReplayFast.packedGroup 6 0x545e66885db19a5492608495169f67492410c4f6d879e3db27d4cfa91f660f3c7cd40a18142065a380c75f0ec61c02ba4cfc309223ed2ba3c01324fd5d163bf92a4ae27429487d9067056a42ca599d74513ed29ce5998abf068629caab9d713068255caba2ca0f0a12280a852d74505820ae48525745a04e0adc82157438f661992ba0c015040141364938421209a047ab9fc1eb0a5e4e4aaf5c11b21d5445e3e49116a6cf14bca0f40a1823a03c40ca4097a6ce3222010c0970142008275ecebd0d7d48a65dc8bc706762922876d22921d94d9e641936714ed37065e58c51068229ea6a7d22b291a160c6e042a39a9e0b6c1515577aafe06e434b8b26aabf125c81f504ba096126487753df837e06dc0c750ff88760fca764cd3f023a455c07982ea86570b5c16c832b27e2073a627d3df189e557c5484c4f86b60d04631436786ce43fcaf5831f06920d9a1aacc8519da0d545464a3b8c7e19046278a3b06aa2e1253accef06b62a3a0dcd577037229d4764557794ea55dc0dc48d98c8223628bbd1770f5e1ee469b53a9a75207e2b9ec33714d15cee142831c8ed303dc3b4573986da09ec75e5737968a2f844ce8d8117515b8e2cb96e2ae6b0dc413882db030b06240c281ceae670c4c26b57318aee5c548ca4d3f802a34fa9d4c5450cb14d9e9b38c4c8d331a649d4432b839e0cacaf7572fa2ae0baab96c4b12dfd48de3999236ae573c64a665729854a1e6415380f7087a4fcab93c4cb098e0f12b92d0f9051d555e349922aa1ff555c64450f1a1e243fa7ddcfbb1f3a12347d3572397f614145f9558bab16328419b8c6ca7c3140c2878c06a08b4114639d3e1069e0cdc63956ddadba326ab90cbcb085e2fd2822d5bd17a11a5ea3d80ff06620cbc34b93fc84b7096c822571f8bb6198ab8ec5db237154d60ac84f8a7cf104ca9a53c18bb64f0210ec21d27cd5c6e39a8798ae2b5c5407f54c7832e485ca63571987d6066ab8bd3412bd15c56a3d8c26a7cf085c81993e70a89306607f8e53184d2d865b0820718315c4e55c834314dd5c3e6068a5306922efa3d0c7950f3a1e847c55351a6a20aa2b82c28500bd5be687c91510ee536366c69404adc31f542c35335826a1b9484a93baa0035c3c3114ffd868a0d746314f13a66a1b4a4a6c613065225343b44edf9dbe3c4c7fe9000a97f4bbc65554bba97e52ec65b835d14fd52ee1a98351157145060f191409cef39dc92a96f8a84b0a243378278a043509415f82b32041509682582b121554c969928624a11f03cc3894f538db2423a23fc47f00c20f1c00d81629e4b1a449f74e1f9c3e52ea1dec45b07793c6e25987909d37007406380f6877b3d4c33c83bd0db64fbc3e3871b0de204b4a5a8c5b2b310ef61de8e9b050e2e9a74dc3bd0cf23d4c9a38ba723f63964b3982832dc24ce47924c5b9e3616aa1decf530cf23554a4497051d363c6ca1293470df61adc12b8201002a1e7c2a08c5b077a5ada74dc66f1aaa3d4c3e38e9b0dd2580278dc6470c923c6ab20c125263d509672c91e48783064c213818e877b0ef41e084ce9cef39dc4e642f585ea286a72ac5ad1ca9439e58092d116713a6e33c8f530f8e3a6a870d42521ce1d4c870557b8f6259023a0c3290e81549e510834915d935766ae8d8f0ea23622929cf45093a3f0a7a7d5612af6256a419c8332a4d385670a92531b413c9679294a904863d3a4bcc97125a225e2a21c02728855c462ff94429ea719e422b84d71ea55c3e8d683a281070714041570d89223e3ab85c7b50fbd5c2601a916cae0f15f4101501f856e0b0480f57059efe19e4b82862904fe5c249c382872e0e3eac94557098f8e3bbc9058677291d5c1eb8286790c520fcc13f9386ae0b19e47a957038142025c9885701a7de2e9ab7fc693090156be01a95ae83df107c0f75249803a4922b7ec5dd167530a61858c288e83184c3a045c180a61702b7dd01b1faa091c82455cd8cae1dcc06295cca12b13cc0e74e338c0a161a2e0d099078638cc2e082e89ea73dfc84a8f52a1f3195cb7d5095843e3efa844cf331f8209247c85009a012422484a824321f142261248247211140267f29009048a3fe2b7dc0c504f15be64f0808b1515492600d81631a9d421e2ce92489fef3534a024fe1a10e3f847fb459b806e166ab7bc61f19d15bd60ed9296ade749dc14856f18c72564aa9cc26f2a714a8e95195e8974f0c1418582f9174d5bbe909828cadaf4bf400e8b52ad071c1437c96828c5318a4a1b96e6ad670c14b6b4629a68e5aca2e1d19522a212ec25e85c30c515a0e2a086e92d055bb61b6837305115bae30f8662add30a6410a9387042e04ccb0556e780f207f2b72c6412b015b8e2dc85f0adc331e43e58677060a5b7e17c8accadaf0be45d456b382421c7aaf7c0f7055531e618296b296670d041ad8c7880af015c94e80df1665015e06f8056ab6b561c1c180bb1a612aceada8ab32bde29fa559d5ef0a1e2acaadecbbf067a3032abfd57f2b7a2f2a419d6d719120d6c53b4057863a00b402b8043247e093c9f6944d2576332c13c805f08ae0a3a131c0af040e098c41987fcad731b6cb5c56dd869e346ab64c7090dd25b22b6dc7f3235d5ae690996b8adb3321c2ed8c84adaf0d3c1a68a90adab32ec2828cacada73224641850519015b46667842f18f94f866298343196d) (ReplayFast.packedGroup 6 0x25440ed8651144610ce05891af08661faa328c66f0cae0a32255c1ef0b9219bc3238a2b095625440ed844512a228b431c8a232bea46bc50f87f31b4a23dc333852d0f5a28c2255c64708ba28aa0f7c78f0f3a12ac38c81ef0b0a15ec337864714561b0422e95dc895707bc3288a170c9e288c3238a2b293a12ac51041ef8f46194c5118655142e191c515949d144207bc255c4c7144e289425587d588ba25420f7c7a30f1e1e7438c87a50f2e1f542c185790cde191c515949d14421b0404a811b2bba07bc70d47a38c8e28ac3c7879d0f46229c38c8da500323ff404a811b2085229e3378a2d293a288404a811b294e53123d1c6471456155c3238a2b293a28843c7879d0e32025408d855b083e386c21c8e210d1e416a13ac2750f45069e365872908d24f1445388a91162235c0d3928eabbb577435b96eea93b11543238a2aa56f1ee46cdd2b7254d19264848a168c8f1524a4e8d9b12a21924516864b0c8e5dc2a4ec549293a28b422f864b0c8e2544bb8ca23121628c2a4ec64908b225426cdc45f145a1ee431c8a2126561774a4e464983be57a446587f1268246bc50b86571445191e51581df08be192c323864912a2288c0589771145e006406887f11196153c2808d9aaee3117cb858950aedf33942178c84aedb00d40f6836d1f5d51ce1ec94729583117c560576b85ca1a442c355e7abce3992117c5ff045d5da67ed8a4cae035c04a1b43b1804e0ec49724ac195a62b0456f86af15b94ee618293b8aecf0c046044de78db2379abb2cb31167e4bbc51748d38b32234a8add15b01995d8e2dc83d905155cf629293c8a49b1a8c92694aeae3748ac7db512993ca022c54745ef8e160fac2f74d8d8cf237526a6cd4d1b190a7e15c829ea0f309ac99c45b38b6641e48945707a42a10aaa8ec4d72a3a1342b7ecf971e56091c7ad56bd848e3caab40c4d71f7d34de2ee8d36ab8f330c9a58b74a1eb077c0ee8bd09ff31904ae34fdb9ff23f6cb404ff9a0863fe40b890f4ad771e0c42a56b58f7e5454b8d8e64a613005c984545b82da1df4a87443f8b7a10fa1bfc7bb06fd01f616b807c95ab15dc09a807d80fa073a06dc0db15a52876682934b1735122650e848915aa516a25ac4b51de11d062b8874103f141eea5b832e8b6716b42d9907a8407005c101413982724c2a784c71f1e121b02af0c4590b4d489e419922723590f263ea83c8a79b545caae81132d5d48a62bb93cd079546b691491ad069a5cf2aced2d11819561639a8e64a4cf0f1493383c2aabb578454785db1519549e2ff913eaa2f5614a8b4a37946e46c29f8c34d15ad4ac6a7892b115c5385600b9706865b4fc41968e14a9a7142c69750e9893243a285ed0bd218a124485d5369a8f6398c29a405580aa4da2a55c7710aaa5672a3cc41f0ee110662bc841889ff1cfc27f536f963e4b3c57c4fd79fae39ca88fd6b5236113fe9eb841109fd3f5e74582431e5d3d7e731911e864f09cc7eb407d80fa0c9c7af95eea3bf1e8426151258572440a890c377224a448c2c89120a24b162c2c691249e973f3c1608f4aa35b557453b519b8f264dba89fc5910c4e46b48cd4ffda3be3ff2880c34b06ae29da305c60b29a53ff6a3c94aa94d344047fe8a91068e29a2880d527161d41b6bb18ce695d75af42ef96fc95ab2bac1a08a1e94cf440483682c1227d03f63a88e8e80ff03f403f44f18f2a1e2cb5d448994ce516a06dcad515b22b3406d8ac080ff01fc2788488adb32f4c2178c088a87150c2fa4f198bb23c62b46d68d2db15d8e2ef85db19c9147e0b8851eaec31e6c3b5554faa9e2aeabafc1dd03b6275abaec88305b258daba5d0ef21460ae481f49bb9376081c4ca56998f5e0ea2858c9d513ae14144ee46f7a1621bdaadbc1db044a56dc0a2412f9d4e04baa3cd69928f15c662828f411931308eba58c22adc3181cb70563193a24b444fb553997ee5bd45f34cff8a7214f429f8cfea91b52341b253d58f92132c390529b89964f526ffc6731bfd3076a9c93e1181a142460045ed983a17b24a7c7ad129d03c6078963098b31ee494d4af398b22bca8bbc54922ed5a8e33c97189ea71f247a954c186da530204dc09b2d4513d603f84f4aadb0dd4ab645b78d2216da105c2b904154a4e0ea92929c1b4fa470645ef8b3217ba973c2b925cd0e562648394ac271d0cb09575b8c7618f440a5539ae462fd2254d5391299057e970873302be12a2599cb330afa48aa60ec30f18395d663da9518aeaf54840ba81731fa55d562128196aea70d5c1ad8b24aea30964148574f95ae29341ae8bfa9817302c0ca574d8116294a533c357143a0cfc5334c5986960cfc1ac8c58aa4340b486081711fe1512ea258357069a2beaa25ca2b069629fa34cd44b15f903ce07986988d87451486646998d861a6415253338a5e065a305c60b2a424cca4a6c94d03f1551e64f92d11a31486607f8481090e15dc13880f8854f0f5c3b940fb85520a9c07d9218a8b728745db945b15a11e863c687a09f770f642204fb79f763eda810d0212a8d5a5e154815b054d595e01a8420a91b0c3c52340f781ee0a926a7c7bb0706594443081ab2d2d2ccea4681591a9d28265048b32a8c7005ca2fd45f0b06518a18cd6570631557e24d955e80b3005c02c5095896a12cc84a48b383c622caba5c36f05490f6e02483db2b81)))) (q (q (ReplayFast.packedGroup 6 0x4314860874f2185221e4438b2d1671289eb1b81b9144b14a40cb4a2386de06cc0df81572cad00fe013803e8e0300a408a91f9074d0e462cf83910e012886a8885990d1e493a50fccef19d6187c5864a1b825e1212423cda122fa063a19ccaf3108e2f5c57183391789211e3a18847068e0d4c5db4a1993ee49544e840f382ae03cc1974a1784de56e2195c571065525462ff91b5288924568858cd291af19e43c6c59d0f4d0b663c682d9184522f60ee87bb0bba2ba2334c12703a6142c32a810b0cd120869058eef2d350f7e2ce83eb0f4d07fe0b781ee83170f5c02940a787ae11ba047c8211d8d001e00391931ee5001e00382571fdd001e8558f73000e032495d90b7005a0904a4291ff259a42e48568589004e22f405340478746024c43740079ee64aec85b802d0482001c850821f23fe41c485692ff008e093c12e91ab21020f3404740a7814e0e8a071c0e3023d0366ba392fc814f21bc049824f210101de06f9184800f52247b990b91cd600b485580070482091412481ff24f642047f7857b00ee368406c80a702ae0f7c0c587d687bf592c02b4007a1724aec85b858b215647fc85692cd232615e4127825721023fbc013809310de037c003902b039a08b481283cf21660f7c85748bd879a0f3ca1f90ae90470f3494e47e581be50aa049c06910461f948d2946501260d24a2c4857984e15da412cacd15c62b74b20896c86c33874190882510ae0d820ccc1f90f3e4d740cc48b7806a4d4a3a6d0210b47407caa5903c8a630f5c26b44b5976e1cb45e7441d8db65c0c8a586f088371dc40c291492ec10cb63c69374854709fc97e4193a2e20ee20c1c2a3206500c622d803082a710642d28e368063111422a803081830d940888c9e81471dc43b784190b4a471a018c183006251fc2af87c30a62065c0c9935b2b2a054c20d941f01460cb420e80c105191076018947f0abe14c40c981bf030656549ad919b24b21f0c029841d212a130a20ed47f0a62060c3b8841d0e1e134a20ec5310062507cb79441b806214c406e8196830714c4b3e80318062104c0c14237896a073a0cac445296d060e018947f0abe1f0c298841d0ede10543988195088a182204cc8bd074d00c6018947f0a62026405285a2813318d40184073847a08dc2c0860f06e61502018d2f528fe14c401895af0b45013603583b080631174222845528fe14c4214809923361dc49ad93f700e600c426391590986106c20c804c80e714c43e184290ede1cc4a3f8771233656549ad818308ba111422a855f09a60064385874d284e03bc18b8073078a09c42e345a38ee2168c21548b18e1e4df2453ce2f26ae5162295c52b0e661f143b645e38bc6581243dc1d501164a5240fc63f0c822e0a3c7c641122a5d0c69a432b86564d4209dc57d0af204ea335c1971fb607ba1c8c7c10b321d7c315866b1c7a38ca0e4c391039119560a692ae826f19dc09b446189d2542a111c45f00bd07be0f78a2d0446118451546498f5e1e3c98f41ef8446117c4a88a2b03de28c43d781df0752232c3f89381143e0a0c32444e5919606ac96241ef844628ac0f79381143d083609282f1148907be32a8223145628940f7881f145e21ec272820d1436049472082f90ff25244421877705a6081c1418a16841b1f1418986db0cee18a42d595c91cb2133c35b90991c060832272ca2112a2088c51581df145a1ee4af488ad2682252c2ee88c511960eac50b8a232b2622bc3f887730efe4aac1fa8403034a28a428184e490f719544a882231456077c22b8a2d2bd2232446587fb0fe24aac0d58095027d207e188865512a2088c51587d58f6a1e8e9d6878f83564e6a32ac2231456117c51684618f72286404a83052469105e3dc81df1b35088e3ea84612c72105c50b80af03b6088c513812714ad118620b8a170446289c0938a1f08c2254418595ed0ffa194e3f888b68c8b049caf644178c8a254420b8a1f0446289c093830b2bda35d43fe8a2d0fe24e2c3294645882e287c230c1dd0446289c22f8a2d0616533443087fb25f5105e20b84451445105e1418a2d082e0a044a844178446289c0ed80b101a21fac44792bf082d088e111841788aa288217ac3130531088e3ea8223145e116c0ed8445145a131c51182f5143e07c46b08a3105fb1eb44a542f59dc652841d5951b05e9088e1118a2105fa118451642fd84462884231895108965bd4511422384460bf44a88651143e07c420b8a2d0506285c322865388a2288a20bc36d12a21e0c8c486410c7e286c50b8a23018a0c4420b820515aa43e217ec45f145a17643208a1705fa0a0450f42fd861e5caa111c22312a2117c516910f11e2206422f8a2d0bb2114a111c1db0ca2287c1118a1b23120bf451687fd05061fc4324d153142d088e3288a1f0f9e07c40ed81ef06e2088c10290990aee15c450c832b015203443f787fb29f22892111c651143e0f343738649015e285c1418a2d15d6443c188881f044519263288a1f03b64a840688a2d0fd60a0c8e886488ca3076c3db830f0c8f57dc96941ef83de19bc51641ef83de28bc31c949d1442443c255c8f10bb22064229c311044907be3238a2b0ca207bc2298a2283df191c51584ab098e289c0f785c90cde28b4a4e8a210c72049c959887b10fa1ddc47886668ca3191c51584ab098e289c093949d1442) (ReplayFast.packedGroup 6 0xdbc1b8837306da0a3c32d862312a24004470867d079a0f3c46e8059287e0ab2001c0e9004e072c1bb824107162e940fa8d891b0635446c78d5d0b5e17fca93891f0fb635240018d690cfa19fc7088d70839703a45d282050f4a072c1b685d12dda096412780030cf24fe46c68ac10e16032435542ad855a3a2470e8e5a8d57009c6a88d891aba164c9ac45d1a342350a0e4c8e511d623842c6867f0392174435546b18b3e37fc927879e8bf712c4a19429f8566500a105c057070a1f5a0b3c24504923fa2032c49d00520e2c34080e50d623bac380874b0e8a21ac43881d302ce20e44758d47053e500c0928c0f0d9a213c429884d108a06c446d82d300ca17ec10542518b2609425a2c6792b510f9e12483e6960743f489e875122752b9601280291e59125624a90f2958b34ec8854ac1851e245c13c418f83d2063a50ec42b088652da48bc24f052124166d794aa91ff3104765849922690f9e3a8859107cd15be358856f227d23be2c9803e912300b4024851c8d63164435888ff1dd500363a885910bfe516447088dd10721a04006485587ca169a418c057103f036c02f478f81be4772362c1a3118e472c0bc466186b607ba20bc45901b508a6866821f20ed07b66db861f0f5a23ba06dc1ed1d660354bb6878f0d8a105c14081ed08920c4c06e80df050a198411480db001e2b023c7c28502411b1620b828103da117c224831305da037406f828525ee4ce493d881f106221543c78b0b0d8a2f8242acb030d8a2f62418cae50d8a2ea240fcac3168a1b163628f4b1f2d1e3e05c820722aa20c440c82208d8b31849208f5a845344c409092f704511986898812103f607f40098579078e12ae7398fb105821b8a20bc285268d08a699c81fb03fa5a3c91941ed88ba1124140845f0cc2105c0f68b9917022e7c3da81df0bbe0c4476d931d120a21541d5812317261b14a9441ed882e1984224845f0956342469881ed269620c441a87fb112a3904987941118920eacab18d2683db0bcc2248661082e12ac22f8d091a62077c1428b3b01aa037406f81ed044e08a463a947b22623f5c1d5930f1122223c3fd88c520ce553c2a744ab882e198417980dd01be0a1422f84ab166a177c79b891729123f2a255c6610bbe0c449968bc31191105e330844905e6037406f8281050a1e3c25584170bb21abc562932d06223cdc48b93c0895719843c785d90f660bcc22480df050212ac5bf91b9062223c47fc87fb02863e541608bea895719843c784ab254d1e3e33082f30892037406f8281050a17743c78b371e6e245c40f956e922f09247ca481f9a0a2e6c89583ab166e23c4476887d23a20f5450e839b044e4bdc919478f8bba207c836466185021e3c330891716f24c84673491788be3aac330878f05021124b8f88f111ee23b44228907112a47445b885db19862dd418895f3122e4c3c66c8c2d0756558a5b8c78f214219861428281210219843e2844901aa07b422f836d198a33945bb8ceb265a23148e8934b044e08a462f855507120cacaa181fc8f1f0a1414090810892037406f845f0f1e33146728b7719d64cb446291d119911e3e22480dd01be0a043c78b71198e077c5bc8c61269620d4466946c96e3176c20b85b116e141b60ef95928f1f112406e80df0502330c67392a711da474463095c68cc30a1422f86610f1e2c2450fd6f719c91e3e142845f0cc2287c22480dd01be0a0499688c5119642048e888f30f1e33145bb8cc9a696318612296bc8f1f187c9538cc88cc3112406e8281050a117c3308ceb16f2339c6778b0d103e47dc0ef8c61254a14042899349151d1986224845f0f1e3324676866119d11e3e142828120e21e3ca1b906ca1435c7cae888f6a0db117c850932c8f1f0a14140907108be41b46728b750f1e0c4447889072aa61bca850c8c9118e4f0448388fd19da2f841ac94b0a103117c5848b0b15862bac2d8c1df0b6141c622f8b0916164c84561506791c64c8c2b4505f89ae18a282dc64104d13a4e5df824114de042474991fb04824bdc0fd81fd24f600542bd823d2df53a4e5378357177d39ae3d9965e8c0f49146cb44f38b0e471c303876e838307042794a17a7123a4a307c60f142d38f62c987dc8cab142c32a415f8c6a057a666c7c31cd50b662878e3c833f1e7416c404b8096067a0c6c1df2ebd061e0c3818d199911fe2c1847ea087078c9a0503da1a656d2819c5992d0540aeb6b9174a03f0dc4b5c45b78b3216da801c37124313c6e78d905ea003164c8004ff586de4eaa279c1b309e53fbe3af96b682bf149c0af4f73860a59327a6c2872e713d0e9f0972289c31ca428284e09ddf14a4b304ee38b823a9a735c7332acd38f60ef9342826712fc09986d92c92540ca3995d71d06445a71bc4e52759366e6cd8ad29c6712347a14e21aeae54847fa816f206d386e6098bc88bef08a41a285f69c07380c3da87b71905380e67387bd190d366e4ce808b149118de2cf82590c6d34d683394a71e99308e127907880df018c037872724052ede1f185a6970710443b94b2d898e576a579c19703dd2b56048811b0062514a52bc1c505ce400a522d15923bd28c61de828c8d8728c436190e2946328c486a8491219528c68a2848d218d288e511832e945f0abc15e8006945b42ec85182b321dd234e38588d2945750941484a29a1c2)) (q (ReplayFast.packedGroup 6 0x2b1c75a8b491f220cfc5ae417388a237340b98b2d1716262c3248b9108a62d9c51e95e9171a4cac3bb81db099e519c5b98b55024a30143fc87fd10861fc416891af16fa192c2d58b5d052a2d225b9c31321324e1c33794c1146d28f60ed88c911961fec3f8814503564aaa228cb2d1716114c5b38b73147a110c22b8b7d171a2e1c28085130a0e2e445c487332ad211425c3cdcd131602c4596928917152dce5968b8b08a62d9c6e68b73170e115c1464b87a41e3bbc5c74b739b9a262c0ed8b2d1716384c2a888cb0fe223243fd817308a62d9c71c8b55024a381404292ad170e04f48d7810116e5384e3dc8e129c0b37344c58b2d171615d47094b7396fa51d48d94b2d9c6637344c580b103b605cc22a8b73255652e43f787eb170e1fec447845b171a369caf683ab02462cb2229cdcd1316076c702837b10ca1fcc22991af1c6711145be4e1388ae2e32702cb4906960d341a78ac7147a483c5c84453a5a22e2a0b9c45308ae05ca5c7cb910a0a2e22229cb8d171e0c442298b8b1b9a262caf488cb11e623244838b8f0deb176c73587830de9114e0b9845308962df2229cdcd13165bd45c744519b9a0a320b9cb8f16e637344c5817316fa02c495587ef1032177c229417382e62dcc5c78b8b1b9a262c6bd83ab288e2d542ef81e30f6a135c188918b1d4e2e1a0b9c17308a22e320b9cb730cb617d45c785d902e600c45c886bd29de44dca538fcc82e7373451e805f1f7e3e5408d85571e9205cc7e24dff87ea4b826f6ca37099d3796b1e8aa49b9b116422f8dcd08ba37949c08d169bcb37340ee830b1b9a11746f292d1199d37966e6958710c623cc43288cd08ba55ac954844919e9378e34d81ce91572fdc4558d1c9ba70d049cc4dcd88ba105c22f8c9d1936077c2248c8b0c7e564c22c85dd18f936a630f92a486ef04e43e083769b4711542d346279a3a534c55d45c78c4e51642fe909080074d6c2e380029b43052c1914d9da06a0c8c0a58aa29b1f47d469a8e331e8d13ce0cc845d2cb5000e00184f28d63000c358420b8006082a05fc003017d36260018fae8843000c210439180060e420a9c00302a5118600184608307000c0c14821800620822f7c0030bdd360e00196b48793000c1e4407d800601f2195c003065535c600196568e83000c3a0432780060c9a07bc00301ed35a600196e08a87000c2a144a9800612a24a6c0031299359e00190949abb000c7d94d558006555a6a8c0032751352600193349a8f000cb964185800606126a1c00320991da600187689a13000cb944cd980063c6a664c003211d318600196fe985b000c8194c0f800657ba308c0030c212ea60018ef0974b000cad6460d800618325c9c0032d352dfe0018f8a96e3000c7094b618006415246dc0031d7d23660018fd8909f000c75044b9800612e241cc0031acd20360018e6080c3000c030401180060042002c00300091f5e00187d68f53000c3d4479f80061e7a3ccc0030f311e46001879086c7000c1b146ff80061bfa391c0030e451c4e00187128d27000c34946e980061ba234ac0030d29181600186048ae3000c2b840f9800603e22a3c0030a8d1506001854089b7000c26d431780060c5a0fcc00303f1073e00181ce900f000c77e4237800608da3edc4030ee51f4e274842a82fb144c0ec9397239a05f21b9c49906e51e4e00193f30d2518ce00195ad003e3a6a305cda12e0d13c600a8fee88ff0d0403141998f9e07c46b087a50a5a06643b7868d101a470a0ccc00303e235843e791c308aa1e943c984450a5a00c422d84130c6618d427888b10d7e3af40cc860b0d1e481c139946f0fa611fcaa647d38f9e07c48e184d3289e0c6a3d2c52d29121dc23cdc3652a7226823c9c1f11ac214b43e7948923861c3c3b8455581f6155207ecfb101fa39ca063c003284e031c7d7474b8e8a001c1608f388e8b0ad415b8d348c1709bc30546cd83a65152355c4492d491896ac685d92d75174608d856f86ae0fc6084806287c7000c258923c876f100c220437185821d442b7436f8d1e203209dc24922dd04a609d820080df000cb6486bc80c701048ff903e80833cf41b8923f1e7a4aec79e802d06e2411c02083cd079e0dba020d0471e7a01047ea8257232501061b88f3d005a578c82094892092164c01383a310de469443a87e910d645c480a85af1e7a378c6f28041076e01bc123806280df37b480d406391ba009c2d78593071617fc3598ec72cc6508c031964f28b2197432f825f03aa1b3c094806e86ef000ca6f4373892e34d21b8c0df1e790dbea1f904086db09cc97e417f8512105c146416782ce42741219012819707540bf8805100e1fec3f880cb027d0ab61b588d8823319bcad140038232169c00141cb810e1f4a08cc00307c20f8c1f293f51f4a50646aa40e980560fc4074400380060964b764003adda072c0018d8300064fd4a248d5480074fb400140e980b20462001c00327d21e4c3cd876b174a0dbc1b8837304ae093c6d48da31b9a374c6ce875106422d82001c24f039603a41bb8003055a0db4b6094191cfd0db61b68056855b00b412082ad1c9a3b9478f8e9d22de1d44470952711ba381470e93891cd10ab6013824106e60db41568e351c9e1d4406f828f0cb61894473887307460f341e7943f1c7d0ab606f85ff174a16bc013838b03ea) (q (ReplayFast.packedGroup 6 0x734435889908e636f42589481088a342a020c041083e36c2020c0410076124c0148dbd1b861a3c2ab80f11b960fac2cc85ef0e161d843b284cd0c0a12cc3d440f18aae00ec2c784250822373c6dc83fb22e621ac1d183cd079e35146da83db096234ec3cf84cc80b70f3c5c386ba8083107c6d88029082236e421280d71b9d00ee02d8041007602662d383e11b85016e2118041808200eca448b5d00b636c475d8eb10132053c20a8ea48133016c6b280411d6200ec6d880f116ba126c2468ead1bd63aa4a15962f008a010c0c3405b83762d742ca80f1008200eca448dcf1b8e351424b85171136026445d88bf005245c4438839f079a016c6cc8547282503c606e803b172103a61eb800481332d742ca803b2912373c6e380991135035e1fd91a711e9010601d948916ba109c2088dcf1b6236e42c885fd07f622148b9887910d62384020839f1a8a36ac8b782411db2372c44883cf1b69010601d94891b9e2d742488dbd1b86155c6d5875122de159c12284b11b3e36d461185471b3100ee5ae803b0b220104074802725220e9c5c58871117e226c06b8ed708223bca06bc04101d22d7401d85911716035c29d853901e20ecc2088df31dba155c6888529171d0f9e29f8539199e111465f43b3804e16441d38871117e226c435917117163b841d98f0081e32d7401d80d7008203a40138591074e21c445f889b10d645c407884eb076700142088ecd0a8e35fc29b8e2881e3009c2c883a7171621bc8d2887111d603c41f38e8c81e30b0474640e981e203a47528041007652245ae853f07663ac43a7889b117e2394a1c8e3b087a0654666840319f510f639d84032c550ece1d980e980822d7401d853f07fe222445f889b01ae169c758853f0a7603a4290844519e503a629d85391a22149c68d87511d0901fe68b8ae113ed010606b8b5d00fe010407496290b4e3ac2074c041007603a45ae43b388223a92074c5910a7e03a42088edd22ce1d4474b40e984923a5a020cb5d0076164429f80f1076611c402084111d4a459c1248e848083035c1d984710aae2d7401d85910a7e009c948849d0ace16b40748411087a37cc8b38249008103a62ab84e71d8a37dc07485330a7e14ec29c84110892149c76b8a031562022c8b340e98aae139c29d853919d234b41e78529089235cc0748ef68b5b14fc20884b11dae459c1248e908acf14ec29e85391a4a149c69145478a7e14f4a0d443d96ba127406b83b308e2155c273940b096210f2273c53f0a7614e468385271a0110f62ab8411291210f42209515034206b40d7853908f61124507443d8aae135c0d081ad035e14e406a843d180a1efc23d8a0e88e301fca538d7e87672d741d9803a87fb280c1e2cae11a510ece3a894a71abd03c606b85a680ff2d7406b849700fe125c2d38eac80ff035c2d394a71ac900ee06b948916ba14fc29d853d00fe3aec78580f1083e3c5c246849b1df238248b4840f0b3615f47748f1d1c2201ac1fe8ed3110a16b443c83b900761f946c540f1a91201fc75d841f1e2e03c4a448b5d0a7e14ec29c806b03120ff47048889113a22fc23885191df20594b178d8a831301ac29f853b2c2e2e32078c40f1dd101fea4480f11e1500162588435078a33fc03f855f000903c60138b5d0b2a52240788ef90922517423840f1a912362c06f8b5d0b2a035c1d98f170aae139c24e8e092c5e4e5401580f10312151a273c53b0a722e2c68884e71dd10ecea448b5d0a7614e402e849710e222fc28c816502e258bc70440d7a912035c8ff8ebb1e160fac5c48f1c81af47fc06b43a582ca503a06bc0d707de0fac6bc40d796ba16446058241079a14fc29e8d851d6e009c1d28b552c4e3b44435886f1dce45c48d283b30ace035c6b64d85971235941f68eac9817302c6c283e107da35926c2cc0b22623ab2605cb89181535565c38b5497130e941e68b5d0b2a589c01394891aaa3ba47698b89092e104478b4d558b2a589c0138b5510d621c48b888bf282a3b04208961d1d99302e60583eb07da3612605c3cd16ba1654b138c0b0a7e14e422a844319e90e961e68b5d0b2a589c1eb8d55074935b62088f149aab2d74605d62908223b721d2cb5d0b2a589c0139489074a21c47858edd117e226c275c4111e0108de2758236980b1a4c6aa923b096613a40fc4b9181be35125c7d62f1ad92e3629d85392c312e2eb0d91a723b12e261e783a5170f468ca0a4b7d898e1f24b444b5d96ba36425b9c3ff22ca38f25b3c02716a92d76a538f1096ab164c1d14b53a4d209ec736447ba5564c6c09f441d974e08aca1b426181be098420b8ba684c3105c23d8259083a09f49c380dd08be50dc8ff80d508b21e3436d9665089209f40f382ed04c2116422e96a11f562cb49c9964508562d4c3044b49806a302a23dc41d01aa0bb4314844908b211740c581e7099e28dc9dd847b02b208da596c5291bd910761769099083a18a422c94e2883b1124176909901ba50dc22c85c12d42107420f940b1f560bb42ce94370de2476ca3a4ac7861632224c5c569181d0dde1bb86bc867b562c5e58bbb067a2fea228c45107861a540ab91f28b575964a928da688a747ac147406f838e01ba228c005078905ce0b98305169105ce5968b8b08a62d9c6e6898b03b611443248b91147a153caf48501171a017c0b982870cea) (ReplayFast.packedGroup 6 0x38246fe85ef1c0e0e946f788911a95006600c81ed008200a40b784931d2100660f6815f0a4e1094208801900520104013853f0a7a14e45568a9901e22a9455c802b088e2ad430f817b073e124c76b41ed82be00ec34785272c0105d60b78e9682bf01041cd815f003214fc29c8a992c560274008804107363a620afc403291210aa04ec011005205bc0ba8e0080330044baa8019088e110c0b28041073600ec29d853d0a72027420885290a6658846918d291a5a34440bd849302be17bc0f68f1d2c660f3c2588ed283db00a402080270c3e0e7c7738ed7074a587a0afc0290082009c785815f1db905ee00880290082009c6f98e0902bf187c1cf409d80321124223844300820e6c3c3853b034206bc3bd85390856100c1fe8cde81331b643838791098500ae0088041073600ec704963308fa3c2c2fd85ef1da60f3c78e40198a7614e429f8d01144a004601d80990d1e580401d80990d1e48ac04e802b00320404020839b0a7e14e497a873329ee149c0de93fd085653242cf87630c6a18b40af80110f42161c1758b7f1ad21814b058dbb2c5e30cc58983e71fae330a04cc019013a01041cd803b013213dc215868d074d026604e8019124a00ac0148041004e1e1c3c0853f0a72140421285270a5205ec55280f1125e2a6455c8a6f088e2ad404c839f068e07b204cc041073a00ec04e8019124a53241c58ed71dd2397c04c86890c363b7444f88110bde1734773417b813a149c280802b020200ec34e87870f0214fc0d481a1035e1dec29c834902f6202448c875b05850d2601587870a7e06840d7877b0a720d2463384430892111c62e89c715c231c21a4c02b013a14e429387870a7e06840d7877b06920b0e68384430892111c6748a0f15c234ca145c53f0886340204ec53b0a7200ac29f8d01020206840d681af076500ae22e8445020214fc29d81a1035a06bc015847b13d500ae781811a80330064222811b0076104400c8031038e34fc2068e432c0100662088101007614fc29d853905160f6c680809d186600ac00c83fb0db2509c08d83c71c46056474191830f7e03d43c840198a7e0f6c29c841108ae340c015828b077e0274619853b1a021024080803b07f600645f5811b1a0e0b0c5f78c8e858706b41a7837e805714e41ed853f013a30cc29d8d0108221024205828b020201041cd803b086e0f9c161868f07f61b64983839900560fca21bc53907b614fc04e8c330a763404209840b051610dc26b803b15aa1c2c17c8e811cea0e9473e443782020fec36c8399005635e21fdc5390a7e341401d869d03421deca1443e780761a7429f81a10ef614e426494291a0902761ed828b013a00ec8d883e71d4e0fec56a43e785160f6c04e857700a6115c1f38273087d0f9e29f853907b614ec680803b051602742bb818b09de46c45f58cf50f0a06840d6877b109e10da0c5d3bb031646521edc403020214ec0d081ad035e14e41d9c44908f6280a161c03b0d3a14ec0d0877b0a7212ecb2484bd0f2a06f427d94291a550a2e29d853d0a7233fc2018d22813b104401d914f2992027429d853d22da004c00a828b05864f5c1ed83b319ad0b0e01d914f0d221e1429f81a1035a1dec29c922b27ee13bc20183e719862f64b6288db2a365424663428b88aa00ec8a794c922da0054145869124564fdc22183fb1436004cbb1813524860a4c080869d0a7e1dec29c962b17d6116420489ed087a358c00c8c8f1a0e0d3ca2b886110820c04161443d8a7214fc5f58785034206b43bd8437aa1234121fdc7850a7e06840d6877b0a7213242628d052c5654245f5428b8a7614f429c93d707b610d422583fa813b027401d804107365324348914f22da004c015828b0db610f436087350f7e3f743068437249e56fc90995b908263a3a21ec03b0b3e362a145c3cd0d224df498584190b3e0a2c747409d80761044a64914f0a7614f429c809d27ae45b400a83db088a10d41fdd3bb1a450f6e01d853f0a7614f429c840d1a0233f49ae84c72329027601d84110c324fdc2778403013a451c08d409d823600ec8b6802b0d36453c348922b026a073c9fb83cd0a7e14e404e8bef03d611946478beb29f60c046bc94531aad0ece21a93ba874f5344b0043a58052010401383cf1aa9062669d83c8829f382478b81891dd101060a78041079a169a0a7cd651046010205fc48f08e5010605f8443074e00a4020814f017e0e9429f853b0a72289468043a788aa02fa1d2cdeb08aa14fc29c8443074a2a620c8c52502b207ac0c840bf8082053c6f58029017e0e9c758817101e10e9e29f853b074e11142908cc0874f02fc29c814f008237ac0148a8b074b05bc74240bfac42010429f853b017e07ac0c88159088a330205fc0411c5614fc29d81af0ef614e466f8cc302b202fc0c889e103d25944641414f8082107c0cb814e873f586c8c7940e829f053c01440f18a7e14e40788455030f110c54c414f8076053c0178d4a829f107c01d802f1afe05c407883e11af103c629f8539150e111454540ed84820e9204cc68901da11e2014c0291b2a010693c803a805300ec0208dc71b8602646e583eb0bde1c2c3a183911b9e00a46d88da309ad00a629d8539093200a42c995b0813301046e380f11b6a02646d8849900b503c66a28dc307ae01046e3803b0a7a14e40178db10932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86c170929b04f616ec027821b025a4bf41ef91810106011c16f81230842042c21e8021148d10f69688c091aea09f44d3442197ea2fdc3dc931c86db013cb03804f06da16641ef804f08421c143014021804251d2210c6e90b3216ec17081f9238e58021efc67907be46043144083809e16742dd821b006a39bc8ce8083038a06d42088b4908410dde3ed846485bf16ec027821b05be4bf48c0827306ee4a043a643778b7630b41bb4437898e4f4a219d4cb0817046c03141cba3e61812083c025020e072a204c5df1e910ff61c387d087f745dc1d443e7ad3e0c721f1c0251e550f764438b1d163d0f3e05780d1253e4f72023c3dd008e107c817404787ba011c2138fd2808f009c79d92bb20720f3c023919287bb06ec7e983e3205e009c1f3903b0b2640b412483dc87cf521479d43e390aa3cea1eec1bb1fa640dc8168e21032e1d540f788a7049e40621e7c3cf1e76224481843dbaa021b7a023c24104b2095c127903b205a3f4c80c8593008d0f1608d8d34877f1aa469a42d3840e24243c182d2877316e41ee43b38b7218141db91f2874f1be43068010874b1a0415c91ce80330e94b56801906590e96339910c8743049ca4d439fa91250dc1cec533073305d43b843938ec21d940fc43918776031432b8d48871b049c0ed84328033498c315862f0b06006473c437fab921bfa1b9c23305210d267a2922f1f69065608581111491047e01a85a52c02065408f432397061192175c5b508be56a2161cb35259e2bf2156cad317ca187c5f042a1a2b616a2145d6490d1e415a144c70f1f55092e38d8e590db6523a11fc66f03f108ee1c5838d220d08c635b86b524263f720f6c0ff2cf106c63da83110f45036e23180da825704241a6806280ab105c02a831c80e74fc457c40558d6e4f940f697150d221adc37e8073062a0b54387973105ae47fc12c87bf02ea06c402b82ed0e8652d439a833528f607e43b781b3037e05746dd850100aa17e4120811b0402004c01183932aaa3eac22e96d10256247c7cf40559b76389c28082410e8656fc02a80231f560fcc08d845d2da204ac8e285c711ce21cc1d18f9e83db1a4435b86fd049e01ca07dc01f054208fa039c7bf01f60b541449213017a19dc13c87352aa201ca07dc2a901f6007c25441b18e1a0c720d7c5990c0a17c20d6c545043106a62d2817526f9069e9078290834310e41e1419582ea1afa0aac01502a905ee137953082eb1adc0fe9279014a36ba0afd279032d001600282ac80cb0014032414f800a069a08ac005240503c6002880281d300149f140d7800a1f8205fc005101d027600281b0811b00143c4407f800a235202dc4831c2a1202005c00b0d790166aaf904a8093310447f837320c10106ac48e772cf632244e693972282231c0d293608077111c543402b99d227845458c8316121ec411d81a5253100a60148ce9151614546674029ac12237c66a40198ebe1ac2008c5990dd2161a005c03109ad00263858d8c800b00248ce80048013169401d40058056104400880051bfa00640028059002200a429f8445001206440208a92801300640048005005600a40ca800b008305c4780400b80b201040148eeb10e222fc29d85390a3221b47244009800a00ac2098f0a800b016401580290082009c29d853900b6002400581710a3222ec45f889910e202fc77583a1079a104c0158ed3000a3be2005c0111bde01246a54009805201040158011007602740048e070826382477580e910d500260148041004e1e1c3c0853f0a7606a40d081ad035e14f429c81710a3222ec46088bf11ba45c43fb87e910e2151c77591d90aca158c1dc800900164b94046811501a21fbc3f587ed0ff64744425882b2bda09a415882bb064608c4125405b80b200ac0088041005238046bf80491d9a016c78a80f122e2104c4358eeb1e2d01261f680190aba00ac01d8435009257048cf972711b61ba4b1687330d710166020807f09323c042498ef301ae3b3402c809d1e290166020807f09323c042498ef3007600642ae802b07d61c2c6bf8a2101be016466c40f18076151c6bf8ea31c5101fe0088041007638046fe848b1bee035c6f7809d1c0e01fc45d80e9a2e2151c6a58ea31bb1035e074802a813b01042c78029004e0f3c5c383a280ff00ec00880411c0237f41cd853b0a7217bc3a1851b013a3a62015c02b002200a40208027007614ec29c807f1dc237cc76e81710932146445f8871039a3bac1d08ee71dd20f340ba407f805600440148041004e00ecb0d888922e622fc435807f01e2035c1d0814f079a057c0bac70b0ce20e44469415f808200a45c5858f00223c545c68e0681e300642af80290056586c8b9886b0022010401d815f1c02122c6fb81751c0e163cb138d4b079a0f3c0788dee82eb00ac020839b02ea00ea0afc02b00820e6c01d849909263bcc0af8f1502eb17bc1f5870b072210aa0afc0190abe00ac020803b0b1e08b46bf83cd079e3b34078c4b1290210ec1f1407f802201040148f011bfa12645c6402b8032148401580190a7e14ec222852f152d00ae00c8557002237f40ba80288033006429d85390056337c29f8d010892280c0d081af0f0e1dec22383c4805714ec29c828b00331e1c29f81a1035e1dec29c801919ea110c224844700fe333a00cc15f0a4e1094008803b0032) (ReplayFast.packedGroup 6 0x50b40ba95e48057387c014802b2b4e01042178a7682cf17e40b38ffa8ca341fc1218fec8c630d6455c448d9b764f9a1e2c48d078917e60b38e4a8b3f3db47b84563870a0caa0dfc1bf036e1f5a295c1e90376485a277c631073908a611487988863144c2cf43ef8c6a4b02187cc9f254231f2170d4e501a10b0e31f87b9086108a615284ef01ed08368c9802d050a09ec02f851d008608a496686ff070a0834003832b0886550a106d193050a017c8ff820d049e095c120900b0586425c19090fa85870f3409490970bfe4844413887316ce4462114d193050a017c1f2820d00f2464c142805f079a0fa4127825702520fbc89082e1043e08a47ef921f20ea0b0c83742e1a022426c8819123004e0b0e5b3809310dd08368c98285289904a694e83ed2271036e22f8a8102122f4a064c1290026518a05ecb2101922cd406d87b503be02f4594952f15bd036e05e8b2901922cd40938b3b01b61f2c10681ef05862cf41708aef061e14042938b21165e0534b23924b1192231445488af07410c3e39a81ef017a2ca43b686b51642025408d86150902375c59742e195be2cec10681ef017a2ca40648b3503be049c08482e10ff60c140a042e1967608340f780c9166a20148f78b2085872cec10681ef01922cd456f83052a3d083606d8adf1ce2083459e85330ac5083617680c9166a02f4594812729862c8206dc0c9166a4e0457e40c98ec602f4594845d088a25ec1c68b14817b036c4bd80c9167602f40d88b3481b7036c20b8afc81b702f41ba80db05c1032617080bd0192105c06dcafd166a098496840c9817a2cd40648b0b03be0b844bd938115fa2b7c1408305167a28f40ba852b0a9e2cbc2818b208193048459080bd01921efc3e58b3d15fa0c3c16140c9817a2cd426486d903be0b84345871905da05d49688b3d15fa08349399698817b115417080bd006217e426380c901b625ea064cb21167a2cec3518b0b15d603222fcc2e11cae02f657e82e100622cf459080bd061f0d3c56f40bd85c200c459e87b103ba0e04430885f120e23f405e85f9061e2cec3e4973d165e501c3548ade8bf302f41708031167a1ec40ee838110be23f44308907098e2cec187c30f28b502f61708031167a1ec40ee838110ba4744430890703d624c42848b2f02b2111421b8b1516760c3c351950f0de60bdc3be86c70d922b9cabd81350b16073c2fc934b159202f4328897a8ec7115458542e183de0b8459e8adf0d9b0d6c21942e195be0c140f78763166a2c846b78afd02360424170876506262b9c09286cd24ea1fe4219877710860b449a387448ecb2c8459d86a7268e0f123b1c4330c96066457e420d95be083471c8ae68b47168c81040f981f213da334c7290cd11d368ff919318de0ef239dd4f302e51c2e0dd8bee8dff0e1c02b46c5882258d235dd50d03564a221d0c6550efa0e8235ccd3719dd11ce23994368d6309c49c3469fae923e7a34dc7450572018a15ac2b51a6a018c15b9028856b0ad485382c1000d0ad615a91248d131f148de4673966654d2338c1e503c6276a006c2b7001919b621a842a83ff09240ff464b869a0d2c0f7462fa5562f8c1ea462b8c1241ea2e6c30b0b9914de29b935c891f0d04247447d810a11f2307c73d186911863c584608b7b0c2c45e45a38436168a0e0c1bf038106862de81a08c0b19b430744ef88be13ba301d0e921d917e60fb89508beb1f147af414f8a12053a09bc13703f117be12388a68127091404944ff82c213fa2e6c1dd1a9d171e1ba903c8b7f41ac3b444618f2e11822dac2ed2e0116b66b388068b5316a48349053091641722d4ca07093244ba2d0d32f2b41167e8a09397034a580c463459584de08f439881f88b071444a9986c50a9d032635e83cd019217d402f8fcc8acf0d740ec85130c3e36a43bf908a8acb1eccb8e4563a912385a2a3c1eb0a5e485a2a2cb5b16de2d0c8898b688a7f0c04541453daa76350a29dc0df247114e67058afa8a6f046c0ba81c68a3715e42c186d71e11146608d81e71b1103ae00a801b1a7e03aa28bc4c9063913ee1e384c9079513de3c9848681f3536407c44ef8c9a192ca6c42a385462052275cfe109cf168412081fc85031ebc25d83052a3e07bc1408417097a077c273831312fa177c926897489cf1ebc25e807909ce4264102942f12f64cac2ee93791191139e1e694b2850312ec273845f050205fa273c3050f5e12f44b78125298625d225dc7af097631e425e44bb98f212ec0ef946d11921fecae59499028513362e08a36897712ec57e845f12e112eea7684ba897b28f498044bb92ea117c59043c5812a0f12259c7b11236501a254d33903765224b7e449b8b0615f410c918c891f052c9c6448da5624ba223ec1010a0205c4579447b8e0e1d94a04411f94ea0d9207ac0f50d1e047a23cc0a1023511ce3788ba688e3376c03144638236011c21fc1952d5110f626b807888432fac2df8c0887bf046c6ed804686db077cac48a7e85c3025408d804685bf1af4a788d3484370af415d8d3480f35b9c7bf92bb05c243747bf8079112246747f982df2192433c10d42e1a90a3dfa16fc8551efd086e2c9802716aa086c4378241012642fa151c6c70e4e1a7c3d5807f24a1086e127908481070f7c0419087009e0a8a041c3df009e0a8c3c6836d07be013c8c085bb25fa)) (q (ReplayFast.packedGroup 6 0x27dc07881010b990c0e5fa8041193627dc1818c691a36563c20480f12ca6217c47e885d109621943f9872b00c611fc15c93cf034a4aaa23fc7bb0eb21d6c58f8501283d102607889f70082326c5528bf502121732181c9f70606110c67a80b1008227dc64d95ff01e10c0e66780f10082326c3dd89f703c2179c4a5817319ea0dcc10285bc83db4aac0d5813e8083010408d81ed03020c0c5528bf50212155408482ed062630f4092963b00c61fe41ab91d110862c7c1698408860707b402080f10f7211fc1818a4c88ff11fc0b981ed01e2060402084292e2d1556182804688ff07b4020827b01e21ee423f8095011648b225ed48923d111fe07887b909c909962218be683db010413289fd023637e40f6806284cb09940208961023637e44d0806306ae25d418285f929120c4c86c824f0aa9099602089611386046c6fc847f1341010625e920f008206044fb80f103d212f413d81731c7226cc103864113420c140ef87b913fa3bbc0528a0913ea19144e1926b01e6089c96482648c8b0a54aac966c897b010407889a112ea52241ce864513f9010607881db097a1b340208e711c720bb4a4487990f421404295870b07322fec5928c4318da3454221833f271e33ecb6d88528f431ee43d0479981e212f43668041030239c417687b90f321e8694481ab26391e663a185010e160f743228f42808309ec12c8173015e39c41768e390f72076c6c09341255a4a2461c850100821c2c62193cb18751b360c080f10d9a09ec71c81731b0230f2366c6cd02ea1e1ea448de88d9b06045fa8b1f01e2346c322c61f06b252248c98f96897b03c40c081c32d8e017c32284bd0d9a09ec71c81731b0230aa366c0f1160a187ca4486cc897b070cb63864503b61f2caec85dd02e609ec3c394dd09791e1e5fa8b1f060a56ecb75464597f6346c181c30509790606078819903020c0c5fd89fd060a115466a85dd044a20743ff8645086e343a181c181060607c429780a50ef7507c01a80a086070604078830308aa10dc222877b19e232fc5f38127060a1774adb477b81e206041818455086e11143bd861f03b61eb48f1477b960a2c6c1c68b108d9b2f6c183c3591f2d0c0e0c0897501e2115421b89df13e611144f4863f075a36dc41e88f083030c1c0c084551511060618380f10332060418187ad1bf2076c222894b15250c1e078819903020c0c3d68df903b604241838ad708aa2f6caec840984f605ca183c08b0c3e253c5a78be708962f6a181caab02122fea0c0d1eb0236066407882ed0302018c092830315562fec4fe97532c7609ec3fc817323a21904afe430380c604940f6963b0ff2474442182d302e609ecba783f106b207ba0f6c96106b626820c0c31314be310c1f88bac81e31dec0f687cb01e22fdc6e689f906062a9c0ea83050f0a522418986cd187e347cb3b81250e66213c0c096110ffa1fc43c341ed81e21dec5fb83031a3a0c1c3cc94cb0e6652248f492c10a025d6468b40f197ee1f5c68e83070ef61e8c3e28303154e344c0a68dcd13f20754a65811b0f0a522418d87a108660d0463587351cc609ec9ae813903da05cc1b580af01e2049c6868e95277646540fc94a725aa102466847d786062a9c689814d0ef62fdc6e689f903aa532c1828785062630fc092836901e202bc0b9827b08660d5c05e46cd97ee0c0c3668aa68fa3046c1f847a9a7864a323d1c303154e2fdc3668d1e8f4302f41818aa717ee0d5c2194799860622ac35e811b299634d2181c3030ef51e26267807886072fdc3c48cd11b9a27e43cc8d1703b6111467b91af071a1fbc6868907086e347418483030f12347445595170de51e663cc8d1d0f960c0c68f8dcd13f2537432447998606347c6e689f906221922181c7891b9a27e401881c31a2e34743da8303193a49dc17684bc86073474968830317ed1e263c484551a2d1e263bd844319ee37344fc81db235e1fc4465932d1a3a2fdc3f787fb27721f7c0928789062630fa3c8c12505a51dee64e8dcd0ef513960f1932b09ca3aba3c4c7bd0f5e327493b8d1e8f0b046ca6580468ef70c2c3bd830b06ea1e4455387890f321e143f8886312191e464fc830b03c200c468f87b1070621943f987908f3327e43c8d38b088a33da3c4c30b13f207843c487f110c60dec1a68bf68f1303344fc478593f232741858d1f0f0a1dea3c3c9f9235e33da3c2c08b16424cf4635833b088a457467b88650fe64e2a187c30f0eef37344e8430f8cf21ddc33c8c9d0b9211542228c7d191618fc058830f071a4aac64b87eb0fe6131c44788f71b4e222c1d58ca12bb606d46b047758eea1dfc33347778eee1e0618296aa8eef17243bb877b225a2f0c430477ba5a2345a3bbcc9d19361ee425e4195832a53d469a43fd8e2a0ff23b6cfb10dc612747d891970dc51da65618b0912e62c3c3b2c0af03be4a1cb4c41f3870a07ca244c4890e6a3ff23b1c0491b990b7e3a182de8d8f0bb48f58e710f96470c0e8862d0d8e1b24289876324fa46dc9a096df04f60be45a0476385f22662364c2f9175d1b1e17c8a428c5b0be45d843f186b60fc2214c1d303be4702146d4891cca1dc4296939d064616741dc41c389de0e74146927703850a361ce84ef2ea20e141898635051a00c429984650852104c31693af2df117e608d8df9008d0dce1b990f88083) (ReplayFast.packedGroup 6 0x452c06e819701c203540e781590c1215ec8ed4321867203541568321030a018c0888dcc8643140422484590672038415695e101be048c0de84210a320c842b48dcd02221aa40238d3502723a0c03086e28ad3105c22e845f196e346c69981111c15146620b845f2b8621a428c8ca102224f6a28cd4c31b99108606a83db806a1462190c45d08be287c190433981c2035406e82ad082e117422f833924d615a4080812307b60d2c1ac8cb72a9232ea1edc41708ba0f6a156c0dd0242116422f8421055a1664a4495e101be16d491880e101aa112422c80df16e216822dac45f0842166420b845d0b6a4d7c30f959d17ad16d67fe8157067116867c882491e65108620b845d21ea117c22485a108422f422d0c449082e117487a845f25a2386c5e94599882e1174a434321882e117422f8c8319d233944da83208a371234267871f0a36535c784459196ce3ca226fc45d08be11242cc84df0c7e16442ee92c32d9d137e26f8b128b33112422e94bb2a8a16643dd83812b42218c31f88f32ade330a2ccc45d2976037c22f8c830bba16644b195971f29166622e94bb01be3e5a2cbc61f08ba551422485970b32159c6098c948b33304c57b4597982629e22c8d6f71611150660a8dcc88ff3e147bb847f1e5114fe7bc84eb29d50bae17596728a73117c2f68c911926189463d44df9a06187c683448d8b8204d488f81ce88e7465490481351bc5113eb728c1316c90a2e36c828a846f08dc24343db88be02f4aa48538877f1c54a448315274a5afa1b8c387070a25341b0c26d00f9087616a8385070e087217bc37d10c2241c17b432183ba1682071c751056e0c8434083611076059407142b9893a0dc2032c2b900c90ee6963889324f9020e04182e48767143c35494e105b10ba6a028eff054908ae31482590e3e17a42f29163221608ac1748876845701e4115968923621f2c5d3422b80f21c7c11583b3174d08ae024910b0e3e17949ce916323aa1b6c7ee822b27de295c0da8723084e14a451395ea86bf04441df42e98092442ca2081351aee0f6c26f860e816b02d413d8120816b1f2c1af91c3036a02d437885bb0432004c174828722d50ba61af87cb238606d405a86f107661e3205ac35f07664a7475991ff016a45d451840b587661f2c1af91c3036e3acc8f5828704a6119405a85972dc6123205ac01106be3acc1d9828723d6093c232960d0f96470c0db859d2b5256ac05a83b91c1a1104a10841105d10ece1f5835f1d6617ac3e58011250217a48ff91632d120e9c34993e524450d7e20b835f08860484a44927f002e0d7c94091ff06261c5c13d80110bd6579c17685c907660aa4b89844e800f5d2c3a28006889f14fc1128817103247444788473089e2ed46c08b5088e72d345f684731cf514fe4d689a9133226044cf844f040e20b473d4473969a081c5d8444f8f5a222c8dc863f168d0ece3e58793074f442c020435f8242105c1898717250200448ff835f10ee442c143804086bf090420b929d0e2e5224940801123fe1b9c1ba8287049e010470c90eb2e263dbc7e185910ea21a04356890110b20d7c1908f60800f001c160902285d31dc41d941b384de25320d7c30105e2296a06cd48d061214fa04fc459013d0046004813900f20044a1b409d813a20d482d409f85e6004633c80110812027c09c91eb01b20be41828bae80231024382809f02721914738828501b2002400881af05f20c140d987610082046c6ee8a428367191404f8285081203640d94011813e19141428011008106ce17c83050d8e2ed2008c4730bca1024382809f0272470c0db81b303a20e9c3228e71050a036437c869d0b92113c17496f100210ba62e4860d26d60ba417c854114ca255c9d08a348a83529461b89c5182d11ce2f284090e0a027c09c91c303a2036437c85990b92150431c9593089f0c1431642e98c9e3eea0e5d5732e1d056e085811114a5027e3228259074e0a3c22c85a7074e0a3c2cc864502b611642f884490e0a06bc004845d013e037c2e4844f08561d840e5966505d1113e382815b074e0a3c322809f0b3211640d7844908ba13d42089645089e5d047f7444f81be00242e482e98b6e3e420adc7050b32056c2f88473035d056e1d3828f01b219142cc85e50e72056c26d914d0662113c30240d9874e191437c8705027216d42f295230d224c1c2fc828f089e0ba49b581bd01b21bc2174cba5205604b417445f98df204e438285f921b5191609c80090c5117e637c8705027200248158629238606cc9b545b79e0a28ec836955a8b6b04e42cc87a70be24fbc38281af0b6e11ce39a8e82874f1be409c80090b3211cc2da83a70f4e18a49f782e9038a09e411985b68b6b484c1398f24874f11cc2f283a70272002431485b504b2166434893072426183cb3745b5827217942cc86f90bf21c1417282730dd258021d3c6f90e0a04e42cc83a70c1a09ccbb5447380124d1c127827b027219142da81c500f204e42394645ac0e004c2cc8200881304e420445b5827200242cc827924261a442da80788bf31ad4909854082731c34090831d050e04e22fbc08b0bed155631f85548bcf18fc8e492f28ab3112420645558f66199a23fc86d1eb11026004807886074b3c5e5428d84fa0a32173c55903e5020e04182e6834f10241818041034d0c0e18180411936))) (q (q (ReplayFast.packedGroup 6 0xa0638f943700f109de19e926b2afd0986af0910b1b9908c60dc806282ab046c20b845d00c604dc97c8dda812301540aa973b02aa02443df8417291208c4208876f0e660c549f580150d5508c6118809102ea046c22e841702aa0bb428082510e1e037c7a24251826e10bc6ed4231a912578406e842a82ab0554a1b8055241e105c0f3c45d035f050496883de82ab024435a86b702aa484c3ce8055241e105c22e80d501c2027c0d78ba72c22116428d415581221ad43df8055241e105c22e80d501c2027c0aa81f90e6a303c0d78ba72362116483241af855a4b440a041558db61bec06ccba700f102460488417174e5224196809105da117406c87bf2b0a5ab438e95e7099e1124b3a40d9a86e024602a83252912046c3b885012a2a024420b95e101be0354070842f07be376c18e83e700c6561423080bbab363702048c45d0122050420b845d0122522418e95851ba204dc2054091864a015602a80bb04c2105ca44845f01220e7ca1b8ba702fe4b3c24482311cc9024605d92d100ab02ec22e845f00aa077419c80bd18120d2c1bd88610ff63a7c07840558892116413084172bc2117402a80910f7e18a4267946701b20bac0fc87352cea4a0c0a081e70a6603546e685ad0d85050608d8137008d036622e845900aa18a4267841701221124130845f02ea046c06c8137008e4a0c2e09675213228dc13b947a826f056c6f240d988b20154314826108ba105c04881750236519c26787bf089207e439a848900c659d48a1809502b64a0c84f8e9317ea0a5461e4091aba610f202ac417063a112422c8261082e578422e80df01b21bf404880550272050409b8fab00a65a720a0c139012205d437e87bf037a06d409b8fab107212247c8413782ea046c5848bdf199e440421040d9882e522413082ed01761eec22e80d90a6655141c188651012399408d850104c2105c22e87350912018c04a815b1d262fd46e98aa481b352243b882608183135403c40bb882e117405d8afb04c25224af080c103ce0e7c06e84490a66486c0aa842b242a49ec27580d3072e2c641f340c1882e046c22e80bb17a2326c088944b00c502ee20b845f03be02ec5e98ad10f7203045238bcb0236376c99588c72396144422f841717a61ee4af080df08b211245e38bc90c7e529460985c924ae1b8c0d294fc8183098406a839f03ce117c20b80bb17a61ee40ef8bcb265623243fd80d90a062f3c0ac80d3039e040406040d988be105c05d8bd30f724cac46288af04c20374a4495e10a66486c21583f5096a49ec06940bb84c202ec29980d881b7092432840d9a912036405d40c18246050205dc0bb04c21efca4484170182140408d8ddb0ede122403140c1818202ec09b828103be09843a184172912478446488c51146474444780db09120cfc1ab8e651fba29ec34e96110462376c2528a79089e28e4b4982512695036e20b811b08e103060ef841708be030465680db0d322a04a3885072396231c2a740db84c202ec3df8281082e522422f839f02ea0354a308c55067e036c28080f102225354091841b00c5036ea4480d984c20e6405d40c184c202ec3df94890e6603040ba968a8183117c20b8699086502ee09b8261082e117c06082c719724cb446488a9017632b406c86991502496c07840d9882e117c0f38ed502b2035423381cf278a04d465240bb882e117c0608cb9265a232448382c7026e02ec65293d901e102ee130845d082e117c65c80bb01b2112420b845924360c74b3a40d9882e117c34c8a8101b6435a060c13703be098420b845d28da23243fd81af079a0304176839f061203642248109027e049c26b8ee3194d03060d781df0f72105c31280c1246906be0ef946d119623cc20b845f08b211246438c7b2d1a15520bdc4d71f5504de0ef841708be04dc0bd8459089214e431f968d2b2505ee65c9337184904de20b83150502098420b813700f20e7c17881af0642046c60f85271bb904de1408261082e037c09b839f05e206bc190811b1bb6307c28885271e8d04de13087bf082e5224af083df03ce05d4a3080dd01aa13ac0bd85ad0a8205d43df946102f60c5c20d8d3f284e0cb409b859525950c8620b845f073e0bc40d78e4518420d5c3ae42adad5a05d41ef4281882e31e420b845915ea117c05e81df28da232440c937084c30a04130841708ba0ab419083dd15a10c86156845d05020c841808adc855b105c22e8281055a575219cc45d08be5d9a156c2ad0643105c7fe92ce855b105c7fe948908ba037c22f82ad196e32cc30f8f96855b105c7fe845f08660ab420b82810ace0c145eb42ad882e117c2b44281882e117c15682810672140425d832109be14642b4ca810b2e2a1228cc41708be570c7fe924889bf105c22e8a7f0fa232da25dc3390a02116420b82811ffa0ab422e845f017a0f7443484de8673112422c841705023ff4156832106710f7657d84bb16010ce620b95e101be3dd418e927b024207ec9a381fd00c6004c3b18579222213ec739432188b20a04156832108be105c7fe845d24f6018ca4584df20e50c8620b82811ffa116422f80bd259e137a140c339055a105c22e83210502034c1ee96cb0843044403142818642116419c841708ba525c080845f064202f4156841708ba439c14087ad06f22bea190c44901ba5224af083210856) (ReplayFast.packedGroup 6 0x22c0ec82a10b06334a140c05512e61f54586426384fe2d8a089c05500da0db44e68113235e111c63d411380da29dc3f787fb1ee62f1a036c05506ea01b408982ed04c6541c22d89e1151605b43f8886306f60d345ef426382260bb4036837500aa116c4f08447198602c4b2e941d1c0613bc674411380da0dd408986e70f6e4a2c22d805513c206660ee864682db46bc2238cc2822701b402a811308b62782089c06d03c205b422d8ce709de0c2c674941d0f62044a0b6c06d02da116c5ef416d860a118a036d2d100da0dd4176928b09de19e436d8c5b235a4b3a036c30b00aa1ef40b6842f0a1e196c223806d2cba32fa0b6c9e703c20dd4563864682270e0c0d593128057117c22d802a817f046c140406d8016117c4ef400b817e05b4676806d0226002c0788be106b20664642830128fa1e1421b8cda83330664089419b80223d4a05fc0bd02da33b4005811323d632143d881dd01e20c2c1c1886510b6066c54683550546145405f85212181066e185816d19da1ec408980a5266604041bc416d822600c40058be1060a1e12089c16d0016044c3c2806d0f96002c69c411382da044c672416d860a2f82036c16d00da002c945878482db05b41888cea8333002c8f5416d801647ac005843c80db33ac1888ceb00160664676807909a6135c8f58c8500da0d3c5f0406d83d603c4351800b06fa077403682f710ba217c3be8c2f23a223f40b68135213214241028ce102b211140e78cc51cf609c45bb4199873e00c421e4113a5a23212005c26302262a340cc870f001506660cc8c8502262a340cd8be08333098c0898a8d17c2522417680f1082e278c08882f119da514c0dd81991c7202d46178125298658ec67287f91e06003c4528ce10da6336a0ccc113151a03c4a44826305e233b45f0945306be06ec26b8f03033249ea178c031073a135a131c113151a2f8413182f1190a066e1848ced0376066a184d48905da00c43b885012edd066e0ee80f10d520d3c9d3819b19c90bc613180f117c2044c5469489082e0bc4a1393951bd233b43548fc285e303c41af934d19da0e74675426385e2321420b805f01e22f840888f4502262a341788c8506122f8413181a92746317c19f920f0179098e20b89e301e22f840888113151a0bb467686bd06b20d0c71c80bd18be30bc13d80f3024a2ddc11382632c750c260788be102220a3a178cbe102262a3418481bb05e10c2619b834f18be33b40d493a285e3077434e8113151a0bb41bd8865119a066cab58ce4833703c4781803119c233b428484b282272f84178834d190a0d5c05e834118be52241ad8ced1cc6044c387819b09ad044e5f082f1069a32141ab80bd01e2044c0b2811b2e0a3d12178c0f117c2044c0b2840a817f2a34670943b08ce1ca466280f10caa336c05f835b17c102fe0e98729029a4b7c8e588091232356467584c708ba465425f89e3185e048c0588369017d0a8e0ee87b10e860dd41aa838110ca2a344669397088a3392122c65d05450036122800c8547186c15142eb8c321a743a7877115550b5e2fe82c988223e32156c4931f1e0dbc7c8428fa4f2018a070c59310ea22344748b67079a0382142d4cf08c909f61e6846f1ce509de7ca94a721ed0986a1b8ba7241619da115c23d1455079e1fa83ce82a74d740a9419b833606660f3819919d9079e6758ce1050a278c3a187ab04f647acb828b7705da076c0f38c2f17c21a948c38cdb01e21af4aef850927fe3f220f3c1db024a081c9de88490ffe05120cdcceb050a066467687ab0336317c0cc8ced13c607545f084ad01e1066e127947a832b1af40ca411583ae536a046c0af011a045441b82c91211031e69f80c682bb134403c41559352414405e40e180aa0ffc9db87dc81ab0154147400781aa1d14812800681bf115ca0540dda2160366a53959a81ab125403140d3870e0e142d6409fa4a63e7a04dc67903350246013854a80ab027c22e845909ae03541ed8055082e034c18a80d901aa038422c8449045609f406e809108ba037c22f804702aa026ca0f85011eea4114981827725a2151408886af2db1055620b80d3062a036406a80e108b2112411581e681a7027c06c841701aa038422c84490456037404894892bc2117422f8135091a073c1fe826101a605540dc816102ba5a94a8240d38122027c22f845d01c2035406c844908b212341fe805504fa037404d80d327662e9427b948284c3073c69f8317023606140ac83be84570bb42468ba681b31164a71809f813e0984b328054813f0ab402a841704fa027cb74909901b1027e22c822b013e578406f82d71f5608ac0488e8308920f0a16bc2ad082e5a8403c42ad845649e4224805504c208ac13e809108be026c74181c70cb201ba14cd7450ead0986130841701220a640dc816102ba08ac04f80dd2912578422e80df0b4a0804009845910663eac22483c70b0214d42ac842a8533037c7c84281887e018a130c0e101aa073c115809f00aa024420b80df049e1694130828103723e42140c32f066a174c16b920a84c3015407080d5049e08ac048841701be0c54b588ba7065e06e47ba422b81aa0f6c130805504fa038406a84172bc2117c6e682ad00f20a04a1b8ba704560a641298ba8855b57846e6826101c2035406e8091082e0c548758459089211cc3918485144d)) (q (ReplayFast.packedGroup 6 0x10440438f8c816f02dc0319279116e5c347cc40b7809a12741568f9880bb3e440dd8f2b009a52247cb8eeb10d62264176830904ee01747c980b7020200d493c811b2e1222dc7cc87711ed202847c7874f0dd6383c2af96911a3502de02e8f9303763cac02694891f2e3bac43888bf10d6226437382ed00aa018c0cb924705d625847cc85a50d7a0dbc35f87431f1e19f428f88b308e901760dd8f2b29123e5c775886f234a21d43f486e7004e10447c6808700c601747cc86bd268e1d0c120917a810f046c076927a80bb06ec795804d29123e5c775886b22e610447c6806b2c2a136443982ed061209dc2c78d5b010e3d6c032805d1ed219fc14b40879dd621ac013858f071607dc12397112a4e172c122405d809a52247cb82ed061209dc2c7838b03763cac6ad822700ca3da40648f5103ea16bc16b8810809b3e44190804d00ba155c04381cd01c9021e2ab830904ee163c1cd81bb1e56021c031849d09263e647c785a508f61d9c0c484111f2e08b47c6806b016d021e01a915f1f1e124493c8f9880bb01347ba8f9300ba3e6404384990916018c07a8f8e810f3dd4026805d1f3249e40dd8f2b061209dc2c791d910ea1fa40438321004e491c71782e080bb3e4c18482770b1e06ec79586ed092e017443888eb053e3da4b848063248e0afc52641cd859206ec795806b016e10947cb40e5861209dc2c781bb23b23caa026c04d00c65c247b480e5006a021c9078f7526a604747c780ef039a3e642d286bd0a6e1b7c7388f06839b0c2413b86ed05660be414e40e5809a018c01a80e51f3212449a98f8e81cb0a3c026c16506420c2413b858f073606ec7958101032e03942498f8f067210440268f8c81cb021c90781651eea0c2413b858f039a3e64acc8f6901ca0ac438041cd837604040cb85571eea0c2413b86ed057e0d945fa8e710605021e1908f7503763cac184827704fa018c23e8f931f22155c9a38f990dda127459180871ce24dba043c05512ea06ec795847d1f260c2413b81ef010e109420881cd1f2e02dc7c64189879a39cc2fd84b1003a062205bc5fd10d621bc8b991a5080245ec26c80b686730f34a068e7284fb56bc7cb8f75061209dc19081bb1e560e6ca548c2304fa023c7ad432183763cac1908f5b048e139c7cb43219eea0c2461194a8861319e419080b51f2200241f587170e223e64ad58f7506121e02190cdd51f210c5e12797248613169c7c4849d092e12440318f93180a3e3a170c24f1eb50a4602a8290852f03fc7c7408f8b1617fc0fb85dd0b9e023c15182f0811f197c32e85dd0b16091c04285ff1ab6023c34086850d0e3e6403f891324f2018c1f180e5052e0b84178d1ff1f110b8648f85f30eb50a5e3408f9924f2018c158829723fe3dd47c482ad2401023e7b485dd0b16091c03485ff011e47fc0648f891ea2009c5b3891f07620244435872703aa2374763946504be0b846d0408f8bba162c12380690bfe3dd410f91ff1f12009c0478b67123e0ec4417886b109a237486f946485470e2c9428b6684fb308c7ad827d050306ec795427d8bfe09dc7c4858f004e511480088e1079a09f473991731f1a51ac029408f8b16177432e8b67012224240474263a5e2088c1de41a385061d3206fc287268e037a0b6cad315da2c245868d3d160d037e33c828705061d3406f8281070a19d43b882630aae529ca8a87c12cee068c0b682870226117c151844708ae135c0fe81fb0af2004c00b84fb06c612ac06e8a89160a277c21f8f22854719d43b88557065a4794089947527be0bc423092052a39037e33a877101be098a140c2810cea398c14182870ee2098c2ab95150f8259dc0d1816d08be13bc151836301ba05cc56b8bf513422eec5f985f714990a8e143801703f50a0633a877104c6155c19695150f8259dc141845f0636134409a93ff2a3a11341b194d901a5098e0d1816d050e0a0c33a8e6302261f046e4951523ca1cbc39892650bc618a418d904f158a07ec00b87132e26402456b41a38cea51e20b6c28724f5044e213867508ee1dc2036c59f1ed5017ea7c81728077116c0b6806d00aa00ec4e68c8302260e7c140403b82da0bb4a1781a302da00ec1828ad28077017c02a8263151625743d787df0075098e0b6805504c60c144ce426380be05b4218830517bd017e0b682ed060a017ca1b8be50db619e462d405f82da0c145dc816d060a068c02a805f15a629246cd81bb068a3caa0d1c28700da01544e68c8302260634907826282db01b40b681a3050e01544e681db19060bdc64384ef04c7322413180d10fe2232c16c8c7c84c701544e680af04c5068e0b6806d00aa068c4e68c8303b60bdc64384ef050332243d784470fbe31ea0d1c1a302da0154a1782810546135c8ca87cd050619bc82786dd2eba03fa151c05f09aa0a8c7c8428185022c22151c6751f8209240dd8f32834705b4189942e82db044c143816d022601541518973034607ba151c313037613ac3e682830cde19dc93283292801068e089816d0626015402f86db03763ca4141866f0cf2022c3b4844720ca5304266416d82260a1c151805513c22a2c0ea816d0fde1fec584805513c22a2cb1f8bdf2c760d5c0d1887a85470a8c54780550faa2572151c113050e0a8a17bce3726590a8e02a82a313ca4cb446487fb00aa59344ce42a38502) (q (ReplayFast.packedGroup 6 0x19dc0fc8ff5046a57e208acbf508e2484c927817301e2020e8219668805f14e45e5847100061efc017948917ea56948b0402f8a72116c222825a800714e40ba87610e6a1d7c3998003149a11c45dd8bf317960cec0178bf508b6046c07880630f76045443287f310b6020c0b880cc81070cec0a591bb0e5a02141fa8da3085500be29c8003179605d4526873517760cec3998bf308e2141c8b040038e6a14e40ba8003066e3702001c53902ea020caa280031096217442988cd0e6600bc07881a725b61ddc53e927c805f14e40ba80030106214c399875f0ec2044c1088c9b193229ec6fa83f5005e0132108c53902ea000c425885d0106551417f837a8107000c425885d0e6a14e40ba845b09d60b94078833725b5000e35b91c70e621ccc39a87610e4a1e5429c81750f7e000c28c811b05ca0cdc0318213091e367414982b108b654ac10881390105084607883010e1e15840da821123190c0613b879527aa1774180453981be0102001c73502ea000c172c11b0a71000e0ba85490d6e471c39987350e4a1e543df833700060bb497c40038236018c1098d9d091e000ca5e4213821229b2001c293056246c417287890106084c00188208a33326c552811b02550cde19b834d14d9123e247938f1545045652681151775098e28c866f0cf20f3420f83930db21bec37e826304463eaa28cd4890ee257c400c41b7836e14621d9c111076516beb1b862a8b435224af3435986b2071a2cfc69d0d3504a60948fce8b33522434440998132576a2cbc2291a11126e2c2849a883b0bb420e458b958a0122166d7091445053e3d5814e8573092415c42cb8e96013211fc67b047d02761b582cb059a0272210c0bd14e2022c210458780822be2231c46903ed0c06180846284b703c42388be722362f2a02cc05904b5084610880d489ff50c4af444cd97f603c45268bf5236e11c225dc25909750cc628292d8846324740d29364835f133458640038df61c1c265811b000614040d783310b2e071c74185350462110c22b8659110506be001870f07ae0fac26584ff0d6e06ba27fc11b0a6a109c2d286c1295a1a3c51384ff0b0d000e383870f07ae0fac26585a50b1606bc0e386c10dd2193431b8273000506be35a901f174e06ba2c5c45701a90cc60c684a5026e376c39d854f0ca6232a001c5a508ae035422a870707ae0fac19887970d1a000c360433182361c1c3cf876f295a09bc198858a8b2f1bec35b86b508ae0e4c90980d48b2b1efc3b7458b8372161e1188137259e376a2c1d26923fe0ef22b4c68d0e7a161a2b3c529283d156622793b508b915563fc87fb115e23242a88cb7297e29fa017c02f0855152e41980be8a8b09cc06a4541ab2a000a29ec32711b114e66ed8dc100c514de8d680be86b305d49ae422b9a420d649378d0e80ab0154115431780aa0c5a142c0550509055602a8154818f015406343a780aa0e9a0dfc055037d060602a818080830154020442980aa10a20d3c055034d0dce02a837285cf015417341f380aa07ca28fc0552c61070e02a81c28a37015433840f980aa03e228cc0550a7913ee02a94d888a70154229432380aa0c8a1bbc05506ed13de02a879a89df015431944eb80aa541a273c055122d137e02a8ac08417015410544dd80aa28620c1c0550305135602a8824899b0154894418d80aa063225fc055216112ee02a883e897301544dd44b580aa5cda259c0551e9d12b602a8978894b01546fc449580aa5622167c055059d123602a895889130154ab0447d80aa559223dc0552a7511de02a892888cb0154232447580aa24b2239c055125511c602a89a088df01544d6446180aa266a22fc0551339117602a899888b301544d1444f80aa269a226c05512e9112602a897e887f01544b6443380aa25c2212c05512f9108602a89c8883701544df441780aa272a200c055131d0f9e02a895287c701544c143dd80aa26021edc055132d0f3e02a8984879701544c843bf80aa27021d2c05513610e7602a89f0873301544c4439780aa27ba1c0c055139d0df602a8a0c86f301544e6437580aa279a1b8c055135d0db602a898686d30154500436380aa25821acc05513f90d5602a89fa869701544ff434180aa282a19fc05513b10cf602a899e867301544d4432180aa26da181c05513c90bc602a898c85d701544ca42e180aa255216bc05513790b2602a8a14857f01544ad42b380aa259a156c05512ad0a7e02a8968853b01544b2429780aa2572147c055142109f602a89b8848b0154509423d80aa264a0fbc05513a507d602a89d6839b01544ed419b80aa257a0c4c05512d503d602a8a0e81db01544ee40e580aa269205bc05513a9023e36d8ec8810f5cc41e5407d83362df2032c60d088a103202ed0c310da3fc2026c2f101ca3e64043806303763cac02694891f2e02dc775886f234a0bb418482770b1e356c02e86b31eb6019412793391ed207ec0fe826f002a005c2bd823d033e0ca41b88f9109720c7202ec30904ee177432d804d01ca3e640438063016e01740dd8f2b29123e5c184827700aa0e947b4808f1eb6093c99c891704da09bc1c2838700fa16fa072c0b703763caca448f97004e0c2413b93470482093c7ad808f2e21021e93c8f9903763caca448f97016e3bac43888eb10ea1fa402e8027116e3e3c33f84dd1f26) (ReplayFast.packedGroup 6 0x8bc18f94c91ece3874026400d9eb2053c0068046829f3ca47bb82b900990036b848f67001a0132091c5a707c201e208ac01909ad03963f787eb108a47441694095812a2f2c23080b917a60394523811517a214440ea87b90aa2232c3f89314822b115405c8bd3178e03942308095148e07540918bc71796025452380e501722f4c00c83650bb20454a528bd0822b118408a8bc700320d9407280b917a61ecc2ec8085291202c46d1852d08560fd42f3411582b60454296814f012a376c08d929d1e8d056e5e38461012a291c0ea80b917a6048c072414f822a2f2c04a8a472912142c28a8bcf25822f5a091c2fd17ad04565e58095148e118405c8bd301ca02c45e887b90a224d92089c3ab1d9d02565e580e501722f4c23096f506ca025423080b917a6039405892ab0fe2232cb7a836502262f3416c843717a1044e0898bcf022a149405c8bd300622f5c3d6846103b603944a5926f178e59541b2411588c202e45e980e501620452089c46101722f4c07280b10226045627f8bd08227044c1b280e5085a136423484a7006207ac22a852f0f922f5c5e384510a120eb47d69127287a120a089c46901722f4c072863f0e8e053c5e8803117ad03965e480e508862f1c05c8bd30bba11845e380b917a600645eb87ad126624d4089887f11e65bac2228bd109ca48b427f866307aa376c01380ad015618740b287d9020a00fa089c46101722f4c00c8bd70f5a232c980844517a10396a1b836501ca2f440d8846081cb2f24225836501722f4c2308bc701b317643d980d311f2243cafd910e81a71fd440092ab035657b205cc4471792116c05c40bb80320d9205ccbd101721f7c23040b98f6a1ebc1b2809580322f5a041c0030f7e4f4201cd2cf034d00ce232840f0ee500660018019291216841968d9707c2000c3c380030032522419685a11b2e3994a1692370066037c020811b01b100ce00c845700060a4419280192912000c19685a11b2e132c7328e590236015ca16923705da1dc4280873507c209440318dd1085e02ea00cc00329123994397873100660064b0285e3016a0a443c6831708c9006600c8083016a0a4401c80d48107000ca448083152a360c0e187711cca3964173801902364a743df967700661cc439a951508ca107c02082cb253a0134acd80d31a8e067403d84b51d163a3c7d8800d00d9020e0e1800329121dc47328e5905ce0bb400c811b0f7e59dc01985010e5e1cd418a80d5099e400c9dd83ab0a6e09440318bc11b0e374200cc0032912545400c80df062a00ec176837f0ee2070c08d929d0f7e59dc01985011cca1cd420f825100c61b8c6e882631a8e03746e0403980061c5c14640338f4a000e00886b700060802017c4c709921192001d489005e00e401a8003002e1ad43df876f0e66121c2d48015006605d439a81632b2a1c4c35b808327da10ac7f784350886150404a804d178217749134095a8022d4a041c02f0f7e19d408984470ede47fc27893ea805f4fb4026802f02ea046c00181110d6e0c14023870f259a3d12039c463016d00be35a86b7005e493c909817500e6295451980830a5a294a041c17505c21404b4240738d6a1adc017924f242636ec31c879d0a02000c34e810b03a601cc19c833d07ba0dac05c852d089e153c3dc88c9118a391c45488a3115e0eac25184670a4e039449083a10246130c22c40738a5a074c35a86b7005e493c909850100e630245a693410a9d01ce01786b70d6a36ec001810b242618e428086bb00e617345e84073969655d46c092ab175e1fac18991d1071224240da82050de100be3b0884f0f3e01e42938761109e00bc1c481d10f7e05d408d80df23d61adc0fc86d90dae1e7c33b850100061ad450280730106025408a8c0102b655c45fe4115822a075c0a6846908b22ffc08593b083af0394601810b01161ee411841158236042c82c40959486293c5288a531e26153a039c175005e046c3df8761109e47ac0fc86d90dae136c3cf86770d6a1adc039808385760abc81382a92d2e080a039ca0502ea046c06f8501000601cc13d82170106056c25294f32d0a532a041d063043e405a039c11b15b60254ab88ad8805f1d843df84db0f3e213c130807880071adc0ba87bf0a72000c017808303ae045453d8dc106ae084403941d783ce14040eb80030f7e020c29c884f0cee05d478383df10d205020f3c539000612ec2ca41d78a72000c25d87bf2675045619b82110c95020ea4480030f7e569429c86b50d6e484c92780f102e605d4041811503ae55140d384dd268259a20ebc115010614e435a86b72426493c07881731b76075c3bb8c8b03aa02bc0f380cf25261fac0a5814d111e314464c92c70a4637fa0f3c6b50d6e14e40eb87771b76322c08a81d5242605cca4480850a5a368c0f3842a83af020c0ba81d70236129403141d7822a020c35a86b7249e03c496e8865101236ec01781d7237e022c588933d1ba631920ebd2dd03ae36fa08ac0830a721ad435b924f01e236ec0ba836314f6446c54940838d6a1adc92780f1242605cc017853902ea020c1b18a7b03c20cdc3259355267a2a92041c5390d6a1adc909924f01e205cc0178175069a0d5c6e087770b0e4cf404181a6805f000c29c86b50d6e05d43df8a4d179600bc1a8833b15ae2eec10894890ede140499e81148423))))) (q (q (q (ReplayFast.packedGroup 6 0x6c57542d980363542169c01b0b8d0b1e00d96d48577006cb5742538036094a15cc01b2a7d0ace00d95c28563006cad542af8036544a14dc01b17810a4e00d86588523006c232428f80362952146c01b18e90a2600d8b6a850f006c5a6428380362fb213fc01b192109f600d8b8084c7006c1cb426180362ad212dc01b0695095600d834084a3006c19f424b80360ce2122c01b056508fe00d8a80847b006c5ff4239803632e211ac01b181108a600d8cb28447006c62a421f803632b210bc01b173d085600d828e8427006c13e4211803609120f3c01b0479075e00d8c1083a7006c69341b980362e620d1c01b153505fe00d8a6282f7006c6974171803634c20b4c01b1889057e00d8c4882b7006c4a241238036329208bc01b155d03f600d8abc81f7006c55d40df803632ea06ec01b1a65035600d8c4a8183006c63b40b980362e8204cc01b01a901ee00d817e80d3006c1484061803656ac2a140558036048a029d15705c5013e00c852d0f86028a014c5a5005100ee00d82c68053481c35f401b88ae006a00fc31d213250dc060401b8cf247fc94e801f007600a40278013088e0f1c2bc81fd003e499c09a80530dc2006c14392b4809f07ec00f84470036116c027926700a6135c1279730809f007c01d91ff253a00a600d845b02f5007e00f801b06364a7413f8582803f006c18d929d226239b41de401b80aa006c2bc81fc8037015400d857b03f9006e027801b070a0c4c3e381bb0cde018400f8a1727be0caa00fd1ff0036013c00f828306260154223881f05da037c22d81bb268e4ce40fe81fb24f638c42be8013002e51d40cb83c70a5238949a780292216589414d406180360a0c02a844701be116c03486d9047e046c03d873f047202648ff801b009e0e143e383130e7e08a400f8447103e06ec33a802900c213d4b11409994d202fa03dc1bb0cea14d489881fb0856005458c406980360a0c0278313070a0154223881f05da037c22d81bb0cea0f0c03d806922624ce40fe81fb095215f423d8c4f26a216bc9a39369085501a622d801b01be013c1768313103e007c223828300aa01a403dc4d5159619840264069837619d4898923080ab0a1c00d404f80360a1c0d1801a803f02d400dc447253a007c2d383bd00a619e400d929d003e169c1de8c23038619d402a8069009e306c07e959924f200a2027c0550cf21f1c337929d003e169c1de8c2308b606ec29f827f0496523c027878880d330a400640558036007c33c845b03761b6ca3b9591165a057a00fc01b253a070c33c866f0f8e116c0dd86750cb60bb48ff831500760154739923100563a3c79781e70d3a18843a8801f049e12ac47082b71d1623740369465063e332202ac66f00360c543e381d30f2a47fc176929d0386111c22d81bb00a6499c2bb857100aa5804b84971501ba065c28080692e42147c02686492db901a6223866f0f8e006c18a805303a6070c3ca92670aee0154b8491ff2e2a116c2b8960101ba32849c08d1a809f085410b80130af24cc4027402b85123ec200fd59d0171006e33c801b18464a742238053037619d432d8019003e090413f91ff24d200ec7478e8b1ce63cbc2ff806903720c7ca32882711ba1f9c47082550c461b8c2c491da805306ec33a8e8f1d1639cc79786e300da2b9495e401fa2624a74223801b00a619e40ad8e6d1ce600ea00dc01b00764a748ff83150779006e94e80290cde1f1c22d91ff077a1c0c00c801b009a4d8c0dc401b8cea19e494e91ff00520ef438787c70cde00640b48703088e06ec215861123fe06ec33a842b253a0ef4176845b0cb60904127802b0372571444192d1081a2acc00a801b003e3f24a498fa11f8e3cd4743811702e100ae0dd86751f2e3e647c48f931e5638b47ad40298f8e19bc0fc80190cf21c7c3e387190daa47fc94e8447243a3eac17696c32c0a19d489080290dce116c0dd865b005620cc120827f049e49c413b948f1eb6075c7958e551f12024404485e08053088c33a86790a0201ec33784470f8e00a490e86e90cea580403dc0030c0d00a633c91ff1f56116c014404f8f8e1ba40dd8675042e08542c08013003600740278a4501321f4c24340558e820ca4309807b2332007c07d827f00a9080e30b839283f31ba40a980192c01079e1768313095a0064a4390e70c922beca0e834f035656ca0ebca772ada2a2a0e9d695063906862c0857b1bc102b605680d0833b14f413c417590ae46520b8c027009a566c3a8932482df022c06741699ffa01320adc0191ff9053e1488e5301a9048e05a80d481c34a740064093801a4a741f68078801b00340918f76801b0034a448f84801b06ec1cd800d095e0e6c0498f87037636b40064093809a011c7bb82b903763ca2006cf291eee3d640068f87081203840a78493093201e47be8f810aae024c2c883cd1ef212c40608d3b03421e7a049c0270b26024a0a7c0e11eee3ca47ac82470bfe00347c384091f0601a42c986191dd6510c900847f1bf621ac437865f02de05a40b888dd234a3b1ca2c80af0e564642070cf591e523ddc013859301c23bac049c86f01260132070cf771e523d641238593029e1f8c470966328b214540ad8f8100f220a4208855701c23dea0a7c047001a3e1c7948f5900d2091c46e814e82b7011c0068f871eb23ca41238069029f) (ReplayFast.packedGroup 6 0x1fb4415824c8143007c00c9436811b007caea80a1011a2fac00f8235089e50dc00c8c0d0f5a09ec5a595d908862f7a050c1db089d02360508181046a113c5df80b1003e0bb494b83651ce200645298c0d0396052c3d6872b011a2ebc36d80d70fd646ba050c235089e09ec94b8365014200643d68c0c8143113c11a801f252e0d94058863f05da2b840508bdf0f2a1e2c3cb873903f21c6a050c44f046a10b400f929706ca00643e580b50d922a5433b8e83038e0a4a00fc0a1003e05ac0f840a1846a113c0508add04ea09ec0f04275889e08d404a87bb003e59740f8c44317d507865a580af1b024aac5d787f3062623dc2b2836482d7113c0ed82350c7e5bd48d783650fe6006447b8db71819007e94e8bdf046a177422780a102d6025404c87bb03c259745748beb040a0dcc02695bd0032007c18d416b814209d45ef82350bba113ca44827b037e2d2c13b8fcb0c8202bc0f891ff049e08947d18f65103a20642c980270fe623c4068888b02d617ba0f8c23517be17740f8427597be08d42ee948915ba01a40df827710623f2c12481f183763cda050c0a10019060613d8b4a81430284016843c8143050473880a1012904ce016800c81430c2c049406586820b7c0eb4037a3d6013c0c081331b4a4a34a539453098e1c0c38b8445006e01943858615009e47fc933831f189e0162032c70b023500de222804f1b4a514ca4481f10f9e09d414581bb1a7e0194142803701410a2e0f8933310a2108c3918b2684eb3694a5381f10f9e046c6c78c6104ea03e2099c04f0a4214bc3d487cf05160aa422282e90db204cc05a94e882671b64aeb804f038e1b0434781328553013c290852f0f52131ca05428b809e148429787a9253a046c0c08557083e0832113c1bf1f5508361a4809f05162812105c27b0231075629793c8837f02d41794177805a4a720b7c4392aa9058613b83a700c5013e2798635009d057612586a70429033e0188cb5019e32f40ae8a8302c2315c2a9836482c305840678cbd039a00c465a815d150610c40df416184722db40e68031196a0574541939f193d05760ac80cf197a073411c8031196a52242948c9f0a1e49f446488cb114623cc0ae863f077236dc1fa8aff09f20294233842b07361284080941e82bb00c465a81cd0472033c65e8c9f0a1e49f446388fd0a52522464992e30806315c2bf8aff014a10ac22185a6819f00c465a81cd0472033c541932725ea324c1fa82c2819f00c465a81cd0472033c0188527029208e465a87b90a360734a4487710d3a327c288810b123a2284042839b08560fd420182c31925033ea7b8efb07ea324c1dc8511193d00c60188445192611540e681db047232f43d6863f01622b84643403187de057462b80311506052c0e681d5088a324c0588af115fe022c06787ed23960ccc0bb415d839a08e439f8161088a148464984fd01620fd496388970fea0574018933d15062bfc0ea816e82bb08e42228c93039a058439f852109fa0fd4963888f11da18fc65e8db715fe057419a41bf9ca62bfa0aec1cd0472089c1198b6d23ce20d444a92c7013b1114649408d8c8202bc1b5809d011900b69f6802c80a70be40af404588863d32016c02d2325010e1aa80f108aa110c68c931719f100b61f6802d008606fc10583e9008a01048b18300808b14ec3c7889107d218041f6802d008606fc105824f259a15f402282a9025e4c443ce830123d650dc0ae404581e2168c0298471175a0cb46c090f902e5010e105824f0c02095c42a802d07da5224966857d07d2015c448878f0a3a1bfc106838500820114021831b081a5cbc3ce8421086a065a210c04107da108421ac41108825c4c1964421a14a5da2206d489181e262c195947b1cc64f0ca9e420b8c02215401683ed0092442c20692cd0afa14ecb3f820a881b093c30083ed10aa442c34b802d291210341f4878f1fee014a206c85521d6024c10d92bb2d4e44541b28bb30dda0832204c0a500d10fee1fd81d687fb090403443fb88de30344058bf087bf091430f81888787065430f800a86eb5d342274351832a177c1a8431f8aae1db2174c3c30d2a590c7419604852b097404c4195832a2b1c0a78ce92c72065211dc36700990656070829518c606540dd814f0a8e33a20cac23b106201345f2837500162a44b2683570ff22c3c8e8827b16f602bc8aa8c310626046c0ca8cd4852b03844188cd517ca038411d800b0222050c3fc8843052a0c4ca7f8cee852b2f9418f814f19d230c414a95371cba337467784c705d23dba11dc375001632240ccc7bb0331053e005837503c651b427f88c903561fec09f8cd502222f92001c23b0b66000c2d286bf0cfa1d0c12792791f8247149129093074e407200dc01b029d0ef600d8420874f006c9e643a1803615121cbc01b099900e600d80388067006c019402f803600ba005c01b00150a1600d8284862f006c18b4155803605521c9c01b074d0dfe00d862c8303006c0c0437780360ff2020c01b008103c600d80f0834f006c0d3437380360dca1a8c01b0d7103e600d80f8841b006c10640bd803602f21a5c01b08a50d0600d94ca867f006c1fd432380360c8a19dc01b06ed0ce600d8626866f006c843432d803613da194c01b09dd0c9600d84e68603006c26f42ff8036557217ec01b2a2d0b9600d968c85c7)) (q (ReplayFast.packedGroup 6 0x25401b8365003e0214569943701b1019600280650a5e007c002806503b600cc04a8037009e075ca7883650f561af43e793c9294e3634a1b91871f9a08f426282ba80cb00140198095006e013c03240bb800a00cc04a803706ca007c5ed80f101430c4406c403386160014222801f0332007c002804f03ae573c141401f800a007c01b809500660c2c22a80e080670bb42388005009e11bc00f8037012a240c17081dd04961eb49b6843708b1007e019836504960014027846f003e176c2808da523d65a8c17682770eaa1d4c95c971e806700cc042c455000900ce1b2824b08be176400f8005037e5224027846f08e21af458185572c25007e002847d012a0d9412594cd1e32115422f4005800a11c4019800502e6007c0f1971701ad00ce0198085012900f69058011273900ce13d800500662b5a002c0d70066007c01e80a1087e49f44688867000a025463c9658800b00cc050801f087e04540028033014207bc00f80d70f7239c471c82ed29222b32050c03d003e035c050809503ca47849bf88d0814302ec00280a104f628ca072c1050fb1028613d803d0176035c00f83dd24fa232c3f8801f01ae1ee40d892ab06ca06ac73882ed2639020e05281e90ef500f6002801f0a02143c281813d007a052c0728a58807b04f400f85030a1e001406b9489012a00f41708a5914a246a43998083061900f600f80d7012a55ac468886703ca522401e846f183a029405083f508060b0c5f8403d812a00641b2839f007904f600f85030a1e001401981ef15c62b6c2cc806881770014019801f017614042818295027a052c0f7859915b5052e25e8733241e294209ec295003e02ec28780050066296457180e59dde307205dc25d0132035c05d8365003e514446588f30ac902ee06b8005003e1ee405d82e11ce238e4176949108b902ee06b9685003d001607283650032007c28880bb01ae19040ec91e1119623cc46391cb1192228c46681650f72052c23b846f02361294b4386650d5e018c2ea85cf0c361d243a880050946228434182a31ad605e205dc13d0176055400f81d901ae14448f088d110ce1aec04a8f0d08dd055613d8033087e052e00f80d70a221aea05dc0e5017504f606b801f0a221aec1ee40e581ca1b9ca1b40e5803e076406b851123c2232c47988c9120e1bd206bc01f01ca0d9406b824a81cb021404a824b006602f407280af04f60a1a072c01f0032075c3d7939b0495023609280e4810b4e0400f4033848201a4120807b011a007c12580330506021408ac36501af078ca1b82f6810b092c00c890b03ad00ce046824b003e00cc1b2801903ae10c41478e3906fe1922019c4430dce02341258241003e522400582bb05e635ec13b82a1075602140aa824904861dcc0198323211a07a420293ae811b023400c8365003e035c0ef932d0ab2232c479811502963a9c1d59105027a117a0a5c0d7011a00641b2801f265a23243fd81df08b2049c97d813f073e129208ac08d00320d9400f932d119623cc08a813d88864a9c19e40d7811a00641b280d7003e0a84124813d294e013209ec24902ee3e42046c0d7011a007c09e846f0f7248b4124929d009904f6046801f0f7204f43ef846e81af007c04680d708de078c0a58c130279035e0c0866311ee233447889072912035c28087710d3a00641b2816b003d060600c81c68297035c280801f2912052c00c87710d3a060415d845f0d3a0d94377801e830300641b285d90cc623c447b8907119a05ae379946d2ad60bb40e883890129052e046801f08de06540a583650bb24a8a0a5c14b011a0654120948900d2177473880b510623f2a0a5c08d029611ba06bc08d003e035c733816b030200642ee8194830305ac00f80d70576399a0b5c01f01ae49f446588f3011a4b5c31f813d00325c7c1b2413d88862fc206bc01f011a11bc00c83650bb6560a046c08d003e1d0c0b5845f0c3e1ee499588cb11e655ba046c01f0886023419e863f03be035c6d4408d8e8605ac30f801f011a02541a9938512ee0992046c16b0c3e052c00f8443011a5bac73388f7119a4cb41b280b503020d1c13b408d803e04f496c85010a561c2c046413d803e0d1c09e81c78bb60d9209ec61f03c639c471c82ed030249f46d4829911921e0c31f863d0c7616343fd8845126e2eac09282d125ce04f20c0c5010a0a1c2c2958bbc82d7187c0a5801f03c605ac0c08501084e4b646d4829906a60d1c3bf809503d2007c93e88c5115e1ee42b9926b031e2ef45dd84e50292599a0c0c14b003e1ee40c081970202139400f418182d6187c00f81e3010a15d45a78bdc82d70a440a5801f0f72522420180a1010a48b2050c52902b202840cb414b803e052c52c816b0a1e0e5a0b5ca590c3e078c6d48e670c7e292c2ee84431491052e00f808b236e052c60385070ae9052e0b5801f236e022c3dc840302962f1497085010462042c1cb414b803e46dc1a2814b0da105ae00f91b701161ee45f880b126ca052e2888bfa80cb046c03240d78a1e11c2050c4f92ce210aa046c01f011a2fc41988be8811b18fc05088f7011a36dc60340a1803e1ee40f188cd183a1542046c63f003e1ee442988f71b6e4efc5e29305048e0fea00fc08d00d2023456e801f05da08d422780a1181a052c7388a5306ea48841ae80d6829750dc00f40d78c3e) (q (ReplayFast.packedGroup 6 0x1eb40ed894b0139036e22a929d06220c74006406588aa169c07e80db00ca00bc22a813d1f4617741bc81db02aa4f1c63e84450a4231ec089820c82ab177479f81eb2a5904f606d80fd00ca004404f830e821f1a7c18740fd88aa03f42cd810e824701a46a08098821f019406d8f9e81fb03f40f5855b23fe036c0178455009e3e8c7d085dd00d202640ca8a770a1a3204729823a81fb036c03293c7083e3e7a06dc4552539019622a929d005e115407e810f00630de40ed804f032a31f42848515190229dc2228c7b235e5bd43f5803101b6223c2638af5258e02940324117809e0654290852f190219a453b410f88aa043a07ec45501fa043e2ab85a71f4103f601780fd0bba0f54222887d11e2043c1c0863f1115043e01785dd01fa0f5443e88f12dd6220440087f5088a140422a888b019a18fc49e893f03b618bc05681ab015604fc645800901cb043c07240fd805e177402780ed0c5e02c42228c94805f03c40178455253a03f410f8521009e037c7de8515047e4f4c17982e51f7d00be222827f08aa002c0178117098e0b9208bc455253a03f410f844504fe1484005804f01be03c4004823f03d6056401784c7047200ec17986a3001a3f3456a83c0805f09441c68122801314540858fc51e8e0bcc00482530b3600bcb8d40fd81e2115402780df0a124a7407e82f305ca3efc9ff8fc481fb1154005825101fa048c1c6844504fd03f6263807d05da03d4233804f01be094406988b927a650ec11f40f5898e465418a401b8036088a070c127021604fa065ce530835022e0ed81ec80b7090402d806881030e1c2b1405b82ce032c2a484d101160064065854902ce055402d86c50a69016e040808b008209040b381550c2a046c02d91ff164d020604580190f9606ec065854902ce055406b870f0df6470c0da86f1010214d4acc9421291209048988a1c81030904a3d96372c6a06cc040408b811600640b540c1836e35c2045c0cb0a92059c0aa824109a2077c020807b027a022ca57850f0f5e231c8e588fd0182038412287df03450386120835d01c1030630f857f18260efc8db8a6a8117077c04587b928da232c3f880c101ea0d149108416818306243ef8a9e811703f410880c10a22022c1a288fa81eb1ee4288924b0da2231c20b810b26510386a73810b24ba0ef2065c11708aa0604070817104aa010404580f50a2a0d7408580ca81c30fb407080f58302045c22a80f5011600141f68357050103d61be801901e90606373816b88aa059c268411782ce05541f6816b009e00dcb1c811701f62afc070c61f01c1045e01b8179009e045c1ef80e10311045e02781db0302045c07e86cb024e1eac9fd4181a9fe00120bccaa906c603c49378aa082d7055414e826102ce2ab41f6926f156e013400c86310009059e0aa84c9098a059c0b58261053a2adcb7a818682d7055426484c502ce110c214816b01f6068cb85824482d705ac54e81b1033505aea3688cb0fe24adc98a829e82cf05542e8800482ab06ec06cc00503d25224120934703fa49ec2bd857d022a4f7c4238c0f01b2059a062c241018a01ea09ec0c501ae090487c9215054d04161f0842a818b090403480c501b61b9c17985df020a05ac13b9489048206ec9a3927b000a3f9c5334105820a20c412091fb02a9041612091eb020a05ac31440c58016036c2ed80c50786013c14880d721f205ac06d86e705e609dc12480db0dce0bcc0dd9006818b036c37383fd05e6002ca4480d70bb605e48728387070a04f413b8195009e0a4432b80c5000a035ca44817921ca090419590b5268e49ec3a2417982ee3d5a0b5c0db0dce135c120929d00d209bc136824123d60e1c1c2934724f6001419582ca825319b414840db81b609040bb8129268e49ec034800503f607f454a930905950556a4490888297168c00240db8482036c034410581ae041206dd29d02960e1c1c2812901b65224120913124f647ec9a381fd03f601ec91880050af2004c16583c72b820314195414ba3d6090482f41158376238a06dc0db009e045209ec17701c104a612081bf00d1036e06d8019022b0904034881f032a0f0c070d48901c1041687c829081b752240bb80db07860654070c3070009036e0708ce701b60c0c00582410a6606bc2ba40e199ce036c1fe830303c6002c3dc927d24da2de412091310f8a522406b8eb5052243e430586130edd036e6698ce70a0614446718a8f0e663bb414840d7a912035c120806924f6308c0dd91eb268e03240b3800501b3167c06c80db2152091c83e40d98b3e3fac1608fd081af090493d824101c206eca44807b04e209cc03480d9226210ac002934703fa39b40fd8579041e005400b80d728be0e1c1c2819d22fe073c48284ed23e238c49b440e1848241e206cc415048205dc06c9347019249ec165800481b309042b98d530826001406bc17704824d1c7f080bb84360132050cb3f03622ce204ac6bd078901961fa8064810b013c35e4065832214943394033a32a14c49dd401f86b609da002c00500ca112c0198095006e007c19640658176007e03280050066025401b804f0d7a0d9400f80a123d60bb4042970505760bcc7e680d929e90286002845501ae00140198095006e013c35e9489014253d41e18128814301940028033012a00dc1b280a1003d035e00280650066) (ReplayFast.packedGroup 6 0xf5406688ef2add009e01181650036003c15983fd0a9a2324465887d11521fc44798067043e32c405b89411286177403581e3129602b4066959309fe22b41ea87830c7a02ac013803f25ca1f643f1846b0325019e00781df001e0acc2a688cb11e61fc4011816507fa019c06682510866316405283cf001209442ee800f115a0eac1918f35200a01dc8064067801e0acc2a688cb0fe2231445788c910fa0ff4033825101be1ca48d780d104fe02a40d280af01563ae4271828907ea195c22083ab07a60f442eb8b73007e12443ab4067801e0acc2a688cb11e6231445783fd0bba55bcac9863f00ce11d423980ed000201ac3f191732eb60ffc270846d0eed019e2ee95930c7618fc2a688cb11e61dd4464887d09fe0f540d280ab1d724b948c79434804700240b2801b001e0acc1fe83790016076c57a814f2da63204af4872926822d8c14880670112186c01183790aea002a011c42d2bd24d040458eb907ea50d43b9888d10521fa4763940f0046505c1278f63083e3d72045c1a509fd0226004800b06f2003caf488cb11e601ac148842d07fa2bd405281db2912560414c863b0c7a0224045911d0ada44ca045c93b1272104420f8c7d22121a84975943481133ffc20f900e80d7175430e866280cf0de400595e9119623cc033858f0b26198a033c37900161ca40ed81650aea0ec4033806b1d71006e00d807f801e0acc0f183a911961fc406881ab11921fec018d3b90009006e00d800f056603b415f809907fa10cc1288473001e00bc00494891ca6106c01883cd014a14a4221818d07020ea431f8c13118a564c074861d0c36173c03f83ed099204143bb81f70a1e1b3c79a82a3081e3e8203fc00f02ee3ef42878776806309441bc85dd06f2063404593188037003c1598009092a006c12880ed272e232c479803106f2177498c8c5907560cec1e74031801e006c0769397119623cc1fe843304a2002424a809908860e0431f8c132d0e1ddc12885cf01da187412e8475019643444e2807f02f9006e00782b30fbe002424a83a911961fc406880af0036037c64a8b6f0806110c3b981950756177498c401b801e006c15987df088609fc28986bb1915006e0048495001e0acc1d488cb0fe2034405781a5019a02b446391cb119221f41fe8031003602242ee83d10512022e1d5833a8113002c57a85d50b9e31f45b1893b02ca394c626809721a201fc4e2401b801e144c044816507fa0e2c2c7801b0bba24e457a8b63074631f443581071356394c1b3401b801e0ff40ad8643003500c600785130566002424a83a911961fc406880af0fbe00c414884950752232c3f880d101520edc1d5931918fa002c28986ba80ff1a8449140318c72527c13f86570511003e004802f0062003c1148c830bba07d424a8019196e1eb44a58c8f2bb22da40d381f51906006465b851504521eb424a816501160eac3b9833b07ea32ac2aa92ef116a1fc403f408b83ea0f4c44087f5100201fe085808a801f0024017807f001208a40178031088607d464780b1013e12541fe8afb25563b3c3f787eb0fda0eac3fd91d12396069c28a80e1021649746518c5310365b34b24800f165606f407f8910813f12540fa84c9034e328c955931b01c1027600c802e80ff006465b4065809a41140ab806480630024114802f003232dc3d681f503b600c464195d916d257542ee929d001a034c44088f907a60f54ab783ab07360c8c03f809b1f8a1d3c015407f9f7a3efc3a781391f8500c600483fd15f600bc53f80192baa04cc02b8315009a41140ab80310132019648882d506e500c60fa81db0452323c8d78ecf0fde0eac3fd881b25f6328a010c12d02620082017c00900fe32d4018802f0886019203fc0310f72077ca3688c91196241c479807f0bb60c4477a407f8062077ca3688cb0fe223243fd83fd019e251c4a481cd193e02b465792ab0a0603340d580ab0d76039409f407d888624fa032c1f52dea323a018c00904a208a40d88238805f002494e82e505e65a02007ce53013100260048455013a003c94e807d005e00c42ee8065073610dc222807f0932125c245809f1e923f345ea8fb8813f094c008971b1a69002604e800f08aa4a7403e802f0062177403280091f7e004418784971f850026222809d001e13ac22a929d005e00c42ee804f098e01fc06d809f01da002415f40db813a00c40078445098e01fc22a929d005e17740278c95001229e204fc94b1d9e0eb43d68ca880ff1ddc64b838d1915003e22a929d005e00c42ee800f0aae3efa007c455253a148404e80650736094c008800f0902155c087400f8022148404e806508aa003c187407d805e00c42ee809d00ca115494e8fc500d2094c12c8fc700fa131c7de407d80223f241cd804f00fa32847db849d24563d1a03ec751009900c604e8065005e115402783fd06f2065449c81db15ea1eb403e8a770a5e4f4c21b80a52e7e111494e803118fe3cd46268c7b1afa1cac31f91af1d9e478c3f583af0b26186c03f86cf054501f60278455032a01f428a8c7c80fb1154017809d07fa2bd463e809902ca013c0ca87ad00ca4a7408580db0a42045c6408c7f0e520534007869d26f60d9c119869701ea01f2007c4c70736027c007974904a648ea06dc39b1e8e49e401a915f1f6d027622a80db190e00bc0e6804f197a)))) (q (q (ReplayFast.packedGroup 6 0x9201ec157013255f448887950f161e5c01e873901921c640919279272101f613d802480bf483c034403184c20a746c08a60804714042838022804b02640128037003200c45ce80b90f7201cc049831329222d62018c073000a05cc08880310f5e143ca8c4031813200940188073012600140b98111062601ec00c803716ae017c0928eef2c762e543fc884b2cda01745af405f800a017c51f4073860a001202fc0730212102a02ec257049e03cc4714025804a01745cd8025003611545bc405d804a00c404c805f174601ec9078a4100ba140428384bd0e662e5a02ec02500ba085a02fc5490062009410b801b00fa017c94484432705017e03d80250132144c2828a411dde2e5a018c02501320bac01b83cb00f600641ed805f016a00c202fc5130a0a0f9c77784008063026401282eb006e0f2c0ef81e70f72154446487fb00be528c2ee836d004a0bac04c8037079601fc1788127006101fe0f3803707961ee43e584c90d16358c176949107c5017e04c802505d600dc1e581df00be079c3dc8551119221f403d82410cba18fc1cc8443253a0db47e28d8707aa107c208842707563ea4a348f3680bf079c04c802505d600dc1e587b90aa2232c47992a52ade18fc1b684430731009601287b30bb6017a012c02503ce06c40dc405f800a051c0b94025800a00940f381db00fe112c13e91af0fde1fec02f407f8dce006c0054025800a01fc352804f0dce176c22a929d05e6009203fc04f01720f6c37396f5170a112c00d8b7a80fb2de41b681b116e901de8ff80c121fe35c2039cb9d06b628fa036d1ff2215017635d817280a74a041f5801102962edc1ec812f090a51041c9878100f100ee1888052805f0ac412788d704f1009e013855700ba0f5c013811b00ba133c25b818508760a42013c06d00ba49ec0139489005e029408d402780ba0f5c02e80270236134c25884b7284e57042ae804f0d7a49eca44806d1d860294215973f088a020c0538cc924520c6401d406d8ad60172035c1c91f39019e18e808f0629017601a935300ba019c08e80ef0aae4d3a033c05d24f249ec12791ff250209640dd803502ee0904033806d241a5254077806b083a50dc54a96b280db47fc940817700da39cca1b96b31c725a82036d27923fe4a040dd8177000a28bc15e83b51f624d24b50406b9e5e3ec4747806d1d16038c7394067a4f609648ff81bb006a0174033806b088a4d4c21584071bce133a035c2910abe11e2033d27b04b249e43b8805d23b615f401a935300360654514831d070a0c6c13d80672906134a033c1bb298e525202ec0350236017404c81e90886031a02ec035023a03bc93d824f059a5c2408d935324f247fc12c81bb000a040413d8455083a00040c692d100ba0c7418a8019034e023c639973506f643c44308841058a125c728405d82ca483c6398a2d217a0174841403f8f96026201dc00d1f6e0bea017c3d70251009e26384cb03761f24027855f004e3c0c2228450804f249c222972680370f3494e801b009e0bcc00280270bbe009402682c1056e3d24b848f70804f0f3494e9437001a0c7400d804f018a009c59f8351059209ec5d180af17f24aaa013c3cd253a013418e800506b60d0c01385dd05fe0a34295808505fa1aa42ab8fc2804f0f340279489253a0bcc7e58751004b1af47e6401b8036177c0124023859e12f200dc01b013201ec01185dd004b0f34179929d2d01008ea448171042e085405781e301a21fc4465833f0a9e1f14280876f0e6605ec283920f01f5006e1e680c5003605c405e827b000200ec968401b879a031401180250036009c13d830b0001009e2ee83cd018a2cdc21287b92b2651b4456894b0efe232446288cb075613fc58b887d115e1fc447987730676069405583d5019a55bc1fa8b310b26230c75c8503007d00961e680c5004652241358291064a09ec59b946d115a23141d580248047008c13d81dd0001009645787730676573419183f5082a3ad49a4976480472cdc0f1842480371774011802f04f62cdc21287b928da252c464801b162d008e3dd838325a2583c4308d05003720649bb90f8801f02f45918b1b24de1132004c0a10891000604e807f001e0acc00480012a8a006c37b8551118e23f407680b7057e1ca43bb925f0009000601181650036003c159800907fa009c012847508e610cc07680b7097e153446488c51196228c44788af11e601ac052806708860e0431f83f72d0e173c04c825d00e601dc3bb807d1026233c3f48001064a3f8a03ec46d0d42127a03bc3e1083e0f947de4073804a0ff421980a5001200bc00782b302ca008c01380ed003602dc25f854d118a223c457806707361ddc1e6844307020fe446588f300d60ec431f96870b9e097403b928f08da01cc46784c9064a3f9203bc7770292054420d823312221a5cb8495991dbd019e97681a525e6110c1c04025804a009c0078023262e110c64a40258036003cb8c8027001e008c00d802509fe02c42218c8c804b009c011800f07fa078caf488cb0fe202b446288af02ca110c27f81a5035602ac058928f00fa24f4af488c90ff6078c09f8575004a039c3ec40278046006c007825101be087c0f193cb11961fc422191af04fd008e011800902ca006c00783fd004e0b1c25f8f412bd2177446488cb09fe21f43f888f30156) (ReplayFast.packedGroup 6 0x303c38982a502ea51042c28ccb023209ec0074017a3fe0e1c1c28b53270e49848eb85c50d62203471c82db05ba09ec0e78035038201b42e1800e802b1afc00c86c0800f001c2048008800f001400a802700120bb48ff832527be51d40cb85170002026418a8501085e115418e93730e2a069c0039345090a566a003c09923fe0e84064820f172634ec0034015801210240048015063a01a418a803d002e00d4033401781320c949ef947506024d146ef8cca802b47fc221800500120fcc03483a123a6030c18e805f007a22dc2b3806f2e25002600a803100124d1c38785a528a60dbc13d831b1162013ca4184d0801347fc0188005002a009c16580090626010443b959a801300140188015004e0b2c02d831b002e1344004807b049e5c540194017800a005401382cb23fe013c26284852b3603c40bc804d06b608aa004c27b03fa07ec0f7857d002e0aac73183f1001100c600a802705da000422a831d00324b4401895c500c500c609b84a5068246a46ed401da1fe13ea00ac01d070a00e400a402981ba0d6c1304015a3fe0fcc1d580050376007400a803706260064014934727d6169413d824f002e00948a68f91088600fcab9832f22f200c40de839506b6349462382ef1a0d00a61658877072500568ff83f3003a0e1c0148015063601249a393eb049e004c025973102dd012e2d28b610822080a024c005005200748ff8387070a0b2c024807b049e3e4402595151cc60cac87f83288097012ca3d93c2809702142258328809300741c2831b23fe0fcc00a827b03fa07ec1b08579002643e40434029803a0e140148039a4f609ec03b4029a3fe0fcc00281bb003a0e1c01483130032012413d824f1f2200e49f58017229a012c8bc811903f1012e6d2803f2ae501269a3803980920102014c005002a00741c391ff0636028c0dd8da5005209ec1278f91010a550402497311fb605e2014cda5268e0254024856f154a0d8c0d88aa8803b01a40008015000a0bb418e801923fe0c5c1f983ab1f220d3c1a682b9091216ac54f4015800a00a401c802705ce01641c38081003a0ad45a982db0626155c025806b1cc659dc6ae85790402005400b85f50886060a035c059004e00741738b5305b60c4c02581a105ba0e1c035853509d25472035c44305b1012e06b827104f6073c0fd80bd03de005400b85db0bea0fc459f401d81020e1c173870f0d7a10640278761009601ac19384d10432520c00e868f046d01ae387831a80b30b9c1d08099062a09c422a826b05b6083c0e7831d00320ddc29a84ed033900e608d800523fe03241f99387007209ec9a39712807347fc1f991d70192001418e97130e1207e2014c029070e2d4c189803927d64d1c009827b2b3e054a01cc029000a2d4c18982db05ba308c04180d70ee2025413d84552a3a1a5c042804c8053032461191ff000a020c013800108aa00a438780192aee016401c402988aa00048ff802705da022c1b7802900d612346e891a9053501ae22a800100d601c2045c771056a55dc02c8f210bb603c2042d573004629ca040c21d04e209cc040408381ae06ec8ff83f3270e020c13d927b0cd5020e8ff83f322a20b6c8eb86b10b8a032418e811b000a11540f981cf2e264fac2d2884f002a005c2b4873702c501fe1e681291f5501c6078954505a659acaa3406b8c06018a01fc03f00d6093c99c403f807e14040ef803b23c2232440c82ed044101ae0028177007e14040ef803b23c223148e888c90ff6009432094a30baa4a949aa86af05da082403d8241009a01c474f806b04ce3d740598dfa80d700140bb85ff012210447cd838f00fe3cfc93c80351f4e4d4c09d875100d501fe08681031b8901c67968f2708223cc4038822d028501c6038886b10de23748d2822f068645ea01fc0250076077cb8b9489004a10ac1fa803f159e00ec35782ed0c821ee40ef800528da23148e8826903564f6c0808109032e0a5c221819a807f00eca4480250132081c21583f50d5e00fc189837108860e9400c82d71b660ab4041807a807f0bb401d87b92912077c012802301324ab4102842b07ea1abc320830309720da42218e95026a15dc1ce84c127ba223c46288ed070a0e1c02691e10cca0ca43aa8eb5059100ee01d8023007e085412d801900e6049c108807f000900fe04c807b004a077c01f801900e6024c189808c807f50dc01d802303a6049c01281df028a4cfc3fe403b80764e04000403b811600ec03d802503be006417a803f000a0214046d1530fe2232c04680d527964e5c0b48eef02fd00fe3e586d905da00fc0df8720811700ec01281df01e24e0400080190116023c17c82130eca0352047c019004a024c3878005004e0d7c10880d5011a454a045c03b09921524b99808980e6024a01dc023004a52240ef821522a61fbc3f587f1108a4744465803b0dca0ea419f956b0a9e1de40008501121256543b88205298215dc0d483388077085401d879102bd02161088085042500fe36c8053007e1c82042c12500ff530c078402380fe077c3da83a911961fc4012831122a6008c956825a80474ed403f802503be1ed41d488cb0fe2454c1098d930002231444788c9114601ec3738085277603c4233800502ba04441d984a300460842042c3ab1db64c3c00583bb04c5008ea44920f0046091203fc5db0b62)) (q (ReplayFast.packedGroup 5 0x1f400f80290b4a005401187cb0089008ea1b80470282008c6f84029800e02ec099400784b2001a004c25900110096017802480470974011402184ba015200fc25d0695006e60c8024802f4c340124013a68a0092007c25d08f5002e8f68024801305dc000830b001a000e00388310006003c0058009070a00140dd804d00264d1c0fe927b0afa04549d982ab0e95004e004800300360134189803723fe06ec0058387070a001c002827b00ba004c34e92790056063c148843902b201ba009c3130026009c2cb874a80270c4c01b807f044e1c641488597087601440c282ca8017000c005800f8032006a005c0030012001c00282ed018a006c01b8313009a002c2ee8fcb044a06ec5a9881d10323cdc7aa87f311e2003c93d81ff1e91003e2ee827b049e00947b2820718b2097c9558320801700a405e827b0075000e00380c50006002c0278019241e0b8cb40400b8006001c0628009000a0654005927b022a01341a18aec801700140038009000606548ff81bb04f6002c189805d001e009c387835f0081003e01b81951f2200fc1a18c5c8017002413d800700060e1c18d800b0026135c0074013a7d649e48fe80750026008424d400fa9ea3f0a005c1d5004e4d9a001c007018a00241c382ed0016013c00c8003268e07bc1718e632cee05b2001c00b0032013c00384d70236093c004827b000a0e1c0058019063647fc0038017001e007c9f58761002606b4b9883c90005007e00c804f0ed6398c827858b2e26309c48a8023199d005e00c80a2801f00640b0400b800e002400282ed032a003c01b8313002e002c3d6835b14ba52445454017800e02fa007c007032a0014007824f009a002c627811f0d4a176caa08fcc801f03140f782e3003d002600380050012003c01381bb032e01a49b982cb0192155c18b8290801f002400382ed001e06ec8ff831d00020264034831500be4f4c03f82910a0210bc032400f8012001c002831d03860654000834f0099002600282ed063a0064000806900120134259834d069e0ae4a5085bd153e081418b4009863a00642a5800782ee0024003800f004e06ec4719475002e00c438785a506b2377c8c6831a80630024002800f004e001c0dd8385276651d49ef88e3070e0b2c6138c0f01ee067c2be8e3903fa09ec19495792666134200bc009001e009c00381bb031e05640cb93df070e0e145a980c90aae38e4268801704e60e442d6818a802f520c22180f8801f06ec0038387001200148ff83f3001e0d640fc820b268d003e1c291ff003a03641f980eb002e003a00ec03524f604746c4827b0039003e1f98387070a238c9ef93b30596) (q (ReplayFast.packedGroup 3 0x5104abf83088003001c00880012502001a000c0050002001c1278053066e052c5db83eb1a9a442c1888042800b000400383eb00f100060008007016a001c1f580070002001493f8387055e4a041c2807d0272110c007832b2e2500060039281000e04e45db85c90012095c2ce831d27be51d400083150e2e17941278295002a0c0400980170c723c3ca2092c301e10056002831d0e2e04e406497128013001c09c8001000a0c7438b80210012006c036812b08aa4e0455240098e2e04e4b89400782ee002400a81e9000e009c8ff801c802b046c003c177000e002400a8e7124ee1af40148004802b00b400280070012) (ReplayFast.packedGroup 1 0x52240448003024205dc000807300190006000948900062edc04d81bf05e6004414a80572502095c0308b45049e009400c83150b72002c0e293df2bb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32677 : (runProg 6 (evenMask 217) (s32677,get4 s32677 0) p32677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h20 h44 h76 h82 h84 h88 h90 h94 h102 h104 h106
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,Z7000,(R u1 Z4 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),Z4892,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R Z1896 u38 38),(R Z5577 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2712 49),Z6155,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3660,Z7422,(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),Z5145,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),Z5712,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),Z6487,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z3849,(R Z7730 u94 94),Z459⟩,⟨(R u12 Z1406 12),Z5372,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2348,Z5828,Z2348,Z2348⟩,⟨Z3106,(R Z6675 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z697,(R Z4799 u90 90),Z697,Z697⟩,⟨(R Z1630 u24 24),Z5485,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),(R Z6016 u4 4),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R Z6825 u4 4),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3517,(R Z7096 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u20 (R (R Z991 u4 4) u18 18) 20) u24 24),Z5078,(R (R u20 (R (R Z991 u4 4) u18 18) 20) u24 24),(R (R u20 (R (R Z991 u4 4) u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5603,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2774 u38 38),Z6260,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z290,Z3708,Z7577,Z290⟩,⟨Z1273,(R Z5172 u106 106),Z1273,Z1273⟩,⟨(R Z2158 u44 44),(R Z5737 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2971,(R Z6532 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z3882,Z7766,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1452,(R Z5400 u106 106),Z1452,Z1452⟩,⟨(R u102 Z2376 102),(R Z5852 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3122,Z6712,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4819 u90 90) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1734 u38 38),Z5507,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6044,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3259 127),(R Z6844 u4 4),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R Z7119 u94 94),(R u1 Z104 1)⟩,⟨Z1076,Z5100,Z1076,Z1076⟩,⟨Z2029,(R Z5636 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6320,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3749,(R Z7639 u94 94),(R u79 Z340 79)⟩,⟨Z1307,(R Z5313 u90 90),Z1307,Z1307⟩,⟨Z2240,Z5763,Z2240,Z2240⟩,⟨(R (R Z3016 u90 90) u106 106),Z6571,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z4533,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1506,(R Z5418 u90 90),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5935 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R Z6739 u4 4),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z749 79),Z4841,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5529 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6082 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),(R (R Z6876 u4 4) u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3616,(R Z7163 u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨Z1142,Z5123,Z1142,Z1142⟩,⟨(R u104 Z2073 104),Z5670,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2880 u40 40),Z6428,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3810,Z7683,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1387,(R Z5338 u90 90),Z1387,Z1387⟩,⟨Z2316,Z5780,Z2316,Z2316⟩,⟨(R u127 Z3061 127),Z6615,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4761 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1525,Z5453,Z1525,Z1525⟩,⟨Z2503,(R (R Z5988 u4 4) u94 94),Z2503,Z2503⟩,⟨Z3209,(R (R Z6788 u4 4) u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z766 15),Z4864,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1855 104),(R Z5548 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2668,Z6124,Z2668,Z2668⟩,⟨Z3327,Z6934,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z7029 u44 44),(R u1 Z8 1)⟩,⟨(R u20 Z923 20),Z4897,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u102 Z1905 102),(R Z5581 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),Z6163,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z258,Z3666,(R (R Z7439 u44 44) u94 94),Z258⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5150 u106 106),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2135,Z5716,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z6498 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3861,Z7746,(R u12 Z471 12)⟩,⟨(R u12 Z1410 12),Z5378,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2354,Z5835,Z2354,Z2354⟩,⟨Z3110,(R Z6682 u44 44),Z3110,Z3110⟩⟩,⟨⟨Z710,Z4805,Z710,Z710⟩,⟨(R Z1655 u94 94),(R Z5489 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2541,(R Z6022 u4 4),Z2541,Z2541⟩,⟨(R u63 Z3247 63),(R (R Z6829 u4 4) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z7104,(R u1 Z44 1)⟩,⟨Z1025,Z5083,Z1025,Z1025⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5607,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2779 u38 38),Z6279,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z300,Z3719,(R Z7586 u94 94),Z300⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5176 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2210 u44 44),Z5742,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2984,Z6547,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z525 15),(R Z3993 u90 90),(R Z7788 u44 44),(R u15 Z525 15)⟩,⟨Z1491,Z5405,Z1491,Z1491⟩,⟨(R u102 Z2383 102),Z5863,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3127 63),(R Z6719 u4 4),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4823 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1762 u106 106),(R Z5511 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,(R Z6058 u94 94),Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R Z6848 u4 4),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7126 u94 94),(R u65 Z118 65)⟩,⟨Z1096,(R Z5105 u90 90),Z1096,Z1096⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5650,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2837 127),Z6335,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3760,(R Z7647 u44 44),Z353⟩,⟨Z1349,Z5324,Z1349,Z1349⟩,⟨Z2276,Z5767,Z2276,Z2276⟩,⟨(R u63 Z3023 63),(R Z6582 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z618,Z4547,Z618,Z618⟩,⟨Z1510,(R (R Z5424 u90 90) u106 106),Z1510,Z1510⟩,⟨Z2454,(R Z5958 u4 4),Z2454,Z2454⟩,⟨Z3186,(R Z6745 u4 4),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z753 79),Z4846,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,(R Z5534 u90 90),Z1815,Z1815⟩,⟨Z2647,Z6088,Z2647,Z2647⟩,⟨(R u127 Z3296 127),(R Z6880 u4 4),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,Z7167,(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),Z5128,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R Z5689 u106 106),Z2084,Z2084⟩,⟨(R (R Z2885 u24 24) u40 40),Z6438,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3817,(R Z7691 u94 94),(R u1 Z420 1)⟩,⟨Z1392,Z5351,Z1392,Z1392⟩,⟨Z2327,Z5785,Z2327,Z2327⟩,⟨Z3073,Z6623,Z3073,Z3073⟩⟩,⟨⟨Z682,Z4766,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5460,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R Z5994 u4 4),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,(R (R Z6807 u4 4) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z787 79),(R Z4876 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1859,(R Z5561 u90 90),Z1859,Z1859⟩,⟨Z2687,Z6130,Z2687,Z2687⟩,⟨Z3380,Z6945,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z7035,(R u1 Z18 1)⟩,⟨Z961,Z4901,Z961,Z961⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5585 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2743 113),Z6242,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3683,(R Z7463 u44 44),(R Z271 u38 38)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5156,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2144,Z5729,Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R Z6511 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3866,Z7758,(R u12 Z475 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5390 u106 106),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2361,(R Z5843 u106 106),Z2361,Z2361⟩,⟨Z3114,(R Z6687 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z719,Z4809,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6027 u4 4),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z6834 u4 4) u44 44) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,Z7109,(R u65 Z66 65)⟩,⟨Z1049,Z5087,Z1049,Z1049⟩,⟨(R Z2001 u40 40),Z5616,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2793 102),Z6290,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z7622,(R u15 Z309 15)⟩,⟨Z1291,Z5183,Z1291,Z1291⟩,⟨Z2217,Z5746,Z2217,Z2217⟩,⟨Z2990,Z6555,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z555 79),Z4303,Z7839,(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),Z5410,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2390,Z5869,Z2390,Z2390⟩,⟨(R u127 Z3152 127),(R Z6723 u4 4),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4830,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,(R Z5518 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2607 49),Z6063,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3268 63),(R Z6855 u4 4),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7133,(R u65 Z129 65)⟩,⟨(R u88 Z1105 88),(R Z5110 u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 Z2064 104),(R Z5656 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2847 127),Z6348,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3764,(R Z7662 u44 44),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1364,(R Z5329 u90 90),Z1364,Z1364⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5771 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3036 63),Z6591,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4752,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z5430 u90 90),Z1514,Z1514⟩,⟨(R Z2477 u44 44),(R Z5970 u4 4),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,(R (R Z6768 u4 4) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z758,(R Z4852 u106 106),Z758,Z758⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R Z5538 u90 90),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R u20 Z2656 20),Z6096,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3316,Z6888,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3637,Z7331,(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z5135,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,Z5702,Z2104,Z2104⟩,⟨(R u104 Z2897 104),Z6454,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R Z7719 u94 94),(R u65 Z437 65)⟩,⟨(R u12 Z1397 12),Z5361,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2339,(R Z5817 u106 106),Z2339,Z2339⟩,⟨(R Z3094 u44 44),(R Z6656 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z689,Z4788,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5465,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2519 49),(R Z6006 u4 4),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R Z3228 u94 94),(R Z6815 u4 4),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z794 79),Z4881,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1864,(R Z5565 u90 90),Z1864,Z1864⟩,⟨(R Z2696 u84 84),Z6136,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3395,(R Z6971 u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z7070,(R u65 Z23 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5074 u90 90),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u102 Z1958 102),Z5597,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2753,(R Z6250 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3697,Z7486,(R u102 Z282 102)⟩,⟨Z1256,Z5168,Z1256,Z1256⟩,⟨Z2154,(R Z5733 u106 106),Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6519 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3878,(R Z7762 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5396,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2370 u38 38),(R Z5848 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3118,Z6696,Z3118,Z3118⟩⟩,⟨⟨(R Z723 u94 94),(R Z4813 u90 90),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5503,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6039,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),(R (R Z6838 u4 4) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3553,Z7115,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1071 u81 81),Z5091,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z2009 104),(R Z5632 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2806,Z6310,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3741,Z7632,(R u15 Z320 15)⟩,⟨Z1298,Z5189,Z1298,Z1298⟩,⟨Z2235,Z5750,Z2235,Z2235⟩,⟨(R Z3012 u106 106),Z6562,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4513,(R Z7848 u44 44),(R u12 Z568 12)⟩,⟨Z1502,Z5414,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5882,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),(R Z6735 u4 4),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4835,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R Z5522 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6071,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),(R Z6871 u4 4),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3604,(R Z7158 u44 44),(R Z189 u76 76)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z5114 u90 90),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5662,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2855,Z6412,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z391 88),Z3773,(R Z7678 u44 44),(R u88 Z391 88)⟩,⟨Z1371,(R Z5334 u90 90),Z1371,Z1371⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4756,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,Z5442,Z1518,Z1518⟩,⟨Z2493,(R Z5984 u4 4),Z2493,Z2493⟩,⟨Z3199,(R Z6781 u4 4),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z762 15),Z4856,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1850 104),(R Z5543 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2664,Z6107,Z2664,Z2664⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3644,(R Z7365 u44 44),(R u65 Z227 65)⟩,⟨Z1181,Z5140,Z1181,Z1181⟩,⟨Z2109,Z5707,Z2109,Z2109⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6474 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R (R Z7725 u44 44) u94 94),(R u65 Z447 65)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5366 u106 106),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2343,(R Z5821 u106 106),Z2343,Z2343⟩,⟨Z3099,Z6667,Z3099,Z3099⟩⟩,⟨⟨Z693,Z4795,Z693,Z693⟩,⟨Z1619,Z5471,Z1619,Z1619⟩,⟨(R u113 Z2525 113),(R (R Z6011 u4 4) u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R Z6820 u4 4),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4886 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,(R (R Z5570 u90 90) u106 106),Z1886,Z1886⟩,⟨Z2700,Z6148,Z2700,Z2700⟩,⟨Z3432,(R (R Z6987 u44 44) u94 94),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7026,(R u1 Z5 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4894,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u102 Z1899 102),(R Z5578 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2717 49),Z6156,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z244,Z3661,(R Z7423 u94 94),Z244⟩,⟨(R u88 Z1217 88),Z5146,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),Z5713,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2926 49),(R Z6494 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3854,(R Z7731 u94 94),(R u12 Z462 12)⟩,⟨Z1407,Z5374,Z1407,Z1407⟩,⟨Z2349,Z5832,Z2349,Z2349⟩,⟨Z3107,(R Z6676 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z702,Z4800,Z702,Z702⟩,⟨(R Z1631 u24 24),Z5486,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6018 u4 4),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z6826 u4 4),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z7097,Z35⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z5080,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5604,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2776 u38 38),Z6264,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3710,(R Z7578 u94 94),(R u102 Z291 102)⟩,⟨Z1280,(R Z5173 u106 106),Z1280,Z1280⟩,⟨(R Z2159 u44 44),Z5739,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2977,Z6536,Z2977,Z2977⟩⟩,⟨⟨Z512,Z3883,Z7767,Z512⟩,⟨Z1470,(R Z5401 u106 106),Z1470,Z1470⟩,⟨Z2377,Z5853,Z2377,Z2377⟩,⟨Z3123,(R Z6713 u4 4),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z731 15),(R Z4820 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1735 u38 38),Z5508,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2575 113),Z6050,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3260 127),(R Z6845 u4 4),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R (R Z7123 u44 44) u94 94),(R u65 Z115 65)⟩,⟨Z1084,(R Z5102 u90 90),Z1084,Z1084⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5637 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u63 Z2824 63),Z6328,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R Z7641 u94 94),(R u79 Z343 79)⟩,⟨Z1311,Z5317,Z1311,Z1311⟩,⟨Z2241,Z5764,Z2241,Z2241⟩,⟨(R (R Z3017 u90 90) u106 106),Z6572,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R u12 (R Z589 u4 4) 12) u44 44),Z4535,(R (R u12 (R Z589 u4 4) 12) u44 44),(R (R u12 (R Z589 u4 4) 12) u44 44)⟩,⟨Z1507,(R Z5420 u90 90),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5954 u4 4),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z6742 u4 4),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),(R Z4842 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R Z5530 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2635 113),(R Z6083 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3293 127),(R (R Z6877 u4 4) u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z194,Z3617,(R Z7164 u44 44),Z194⟩,⟨(R Z1150 u24 24),Z5124,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2074 104),Z5671,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6430 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3813,Z7684,Z406⟩,⟨Z1388,(R Z5339 u90 90),Z1388,Z1388⟩,⟨Z2318,Z5781,Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6616,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,Z4763,Z669,Z669⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R u49 Z2509 49),(R Z5990 u4 4),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,(R Z6789 u4 4),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z767 15),Z4865,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1856 104),(R Z5549 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2678,(R Z6125 u94 94),Z2678,Z2678⟩,⟨Z3372,Z6936,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R Z7030 u44 44),(R u1 Z9 1)⟩,⟨Z936,Z4898,Z936,Z936⟩,⟨(R u102 Z1906 102),(R Z5582 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),Z6164,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3668,(R Z7443 u94 94),Z261⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5153,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2141,(R Z5725 u106 106),Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6500 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3862,(R Z7754 u44 44),(R u12 Z472 12)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5379,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2355,(R Z5839 u106 106),Z2355,Z2355⟩,⟨Z3111,(R Z6683 u44 44),Z3111,Z3111⟩⟩,⟨⟨Z712,(R Z4806 u106 106),Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5490 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6023 u4 4),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),(R (R Z6830 u4 4) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7106,(R u65 Z63 65)⟩,⟨Z1038,Z5084,Z1038,Z1038⟩,⟨(R u102 Z1975 102),(R Z5610 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2781,Z6280,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z302 15),Z3722,(R Z7587 u94 94),(R u15 Z302 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5177 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2211 u44 44),Z5743,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2986,Z6548,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),Z4005,(R Z7835 u44 44),(R u15 Z531 15)⟩,⟨Z1492,Z5407,Z1492,Z1492⟩,⟨Z2384,Z5864,Z2384,Z2384⟩,⟨(R u63 Z3128 63),(R (R Z6720 u4 4) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4824 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5513 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2596 49),(R Z6059 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3265 63),(R (R Z6851 u4 4) u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7127 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5107 u90 90),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u104 Z2061 104),Z5651,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2840 127),Z6336,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z3761,Z7648,(R (R Z375 u4 4) u40 40)⟩,⟨Z1350,Z5326,Z1350,Z1350⟩,⟨Z2285,(R Z5768 u106 106),Z2285,Z2285⟩,⟨(R u63 Z3024 63),(R Z6584 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4669 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R Z5427 u90 90),Z1511,Z1511⟩,⟨Z2470,(R Z5959 u4 4),Z2470,Z2470⟩,⟨Z3188,(R Z6746 u4 4),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z754 79),Z4848,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R (R Z5535 u90 90) u106 106),Z1817,Z1817⟩,⟨Z2652,Z6091,Z2652,Z2652⟩,⟨(R u127 Z3297 127),(R Z6881 u4 4),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3632,Z7169,(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),Z5130,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2087,(R Z5690 u106 106),Z2087,Z2087⟩,⟨Z2886,Z6446,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z423 1),Z3823,(R (R Z7692 u44 44) u94 94),(R u1 Z423 1)⟩,⟨Z1393,Z5352,Z1393,Z1393⟩,⟨Z2328,Z5786,Z2328,Z2328⟩,⟨Z3082,Z6624,Z3082,Z3082⟩⟩,⟨⟨Z685,Z4767,Z685,Z685⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5461,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2516 49),(R Z5996 u4 4),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R Z3225 u94 94),(R Z6808 u4 4),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z788 79),Z4878,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1861 104),(R Z5562 u90 90),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2690,Z6131,Z2690,Z2690⟩,⟨Z3392,(R Z6960 u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z7036,(R u65 Z19 65)⟩,⟨Z963,Z4902,Z963,Z963⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5586 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2744 113),Z6244,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3684,(R Z7480 u44 44),(R Z272 u38 38)⟩,⟨Z1235,(R Z5165 u106 106),Z1235,Z1235⟩,⟨Z2145,Z5730,Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6512 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,Z3873,(R Z7759 u44 44),Z478⟩,⟨Z1427,Z5393,Z1427,Z1427⟩,⟨Z2364,(R Z5844 u106 106),Z2364,Z2364⟩,⟨Z3115,(R Z6688 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R Z720 u94 94),Z4810,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5496,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6028 u4 4),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),(R (R Z6835 u4 4) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3540,Z7112,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1051,(R Z5088 u90 90),Z1051,Z1051⟩,⟨(R Z2002 u40 40),Z5628,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2796 102),Z6292,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3737,(R Z7626 u44 44),(R u15 Z314 15)⟩,⟨Z1292,Z5186,Z1292,Z1292⟩,⟨Z2218,Z5747,Z2218,Z2218⟩,⟨Z2991,Z6556,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z556 79),(R Z4377 u90 90),(R Z7844 u44 44),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),Z5411,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2394 102),Z5870,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3153 127),(R (R Z6726 u4 4) u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4831 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,(R Z5519 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6064,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3269 63),(R Z6860 u4 4),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7134,(R u65 Z130 65)⟩,⟨(R u82 Z1108 82),(R Z5111 u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z2065 104),Z5659,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2849 127),Z6404,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3765,(R Z7673 u44 44),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1366,(R Z5330 u90 90),Z1366,Z1366⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5772 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3037 63),Z6595,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4753,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,Z5431,Z1515,Z1515⟩,⟨(R Z2478 u40 40),(R Z5980 u4 4),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3196,(R (R Z6774 u4 4) u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4853,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z5539 u90 90),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u20 Z2657 20),Z6098,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3639,(R Z7344 u94 94),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z5136,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2105,Z5704,Z2105,Z2105⟩,⟨(R u88 Z2898 88),Z6456,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R Z7722 u94 94),(R u65 Z440 65)⟩,⟨(R u20 Z1399 20),Z5362,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2340,(R Z5818 u106 106),Z2340,Z2340⟩,⟨(R Z3095 u44 44),Z6659,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z690,Z4789,Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5466 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2520 49),(R Z6007 u4 4),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R Z3229 u94 94),(R Z6817 u4 4),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4883 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1868,(R (R Z5567 u90 90) u106 106),Z1868,Z1868⟩,⟨(R Z2697 u84 84),Z6139,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3397,(R Z6977 u44 44),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R Z7071 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5075,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u102 Z1959 102),Z5598,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2755,(R Z6252 u94 94),Z2755,Z2755⟩⟩,⟨⟨Z287,Z3701,Z7487,Z287⟩,⟨Z1257,Z5169,Z1257,Z1257⟩,⟨Z2155,(R Z5734 u106 106),Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6520 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z3879,Z7763,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5397 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2372 u38 38),(R Z5849 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3119,Z6700,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z726 15),(R Z4815 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z6040,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),(R Z6840 u4 4),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3557,Z7116,Z88⟩,⟨(R Z1072 u81 81),Z5094,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z2010 104),(R Z5633 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2808 63),Z6311,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,(R Z7633 u94 94),(R u79 Z331 79)⟩,⟨Z1300,Z5190,Z1300,Z1300⟩,⟨Z2236,Z5751,Z2236,Z2236⟩,⟨(R Z3013 u90 90),Z6563,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u12 Z577 12),Z4515,Z7849,(R u12 Z577 12)⟩,⟨Z1503,Z5415,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5915,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6736 u4 4),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4836,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,(R (R Z5525 u90 90) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z6072,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3273 63),(R Z6873 u4 4),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3613,Z7159,(R Z190 u84 84)⟩,⟨(R u82 Z1121 82),Z5116,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5665 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2859,Z6414,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z392 104),Z3774,(R Z7679 u44 44),(R u104 Z392 104)⟩,⟨Z1375,(R Z5335 u90 90),Z1375,Z1375⟩,⟨Z2300,Z5776,Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R Z6610 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4757,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,Z5443,Z1519,Z1519⟩,⟨(R u104 Z2495 104),(R (R Z5985 u4 4) u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3200,(R (R Z6782 u4 4) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4857,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 Z1851 104),(R (R Z5544 u90 90) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u20 Z2665 20),Z6108,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3322,(R Z6896 u44 44),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3652,(R Z7389 u44 44),(R u65 Z232 65)⟩,⟨(R u88 Z1210 88),(R Z5141 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2121,Z5709,Z2121,Z2121⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6476 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3842,(R (R Z7726 u44 44) u94 94),(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),Z5369,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2344,(R Z5822 u106 106),Z2344,Z2344⟩,⟨Z3100,Z6668,Z3100,Z3100⟩⟩,⟨⟨Z694,Z4796,Z694,Z694⟩,⟨(R Z1627 u24 24),Z5472,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z6012 u4 4) u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R Z6821 u4 4),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R Z4887 u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨(R Z1892 u38 38),(R (R Z5571 u90 90) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),(R Z6150 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3434,(R Z6991 u94 94),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R Z7027 u44 44),(R u1 Z6 1)⟩,⟨Z917,Z4895,Z917,Z917⟩,⟨(R u102 Z1900 102),(R Z5579 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),Z6158,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3663,(R Z7429 u44 44),Z247⟩,⟨(R u88 Z1222 88),Z5147,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2133 u106 106),Z5714,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6495 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3858,(R Z7732 u94 94),(R u12 Z463 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5375 u106 106),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2351,Z5833,Z2351,Z2351⟩,⟨Z3108,(R Z6678 u44 44),Z3108,Z3108⟩⟩,⟨⟨Z704,Z4802,Z704,Z704⟩,⟨(R u88 Z1649 88),Z5487,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2534 113),(R Z6019 u4 4),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3242 63),(R Z6827 u4 4),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z7101,(R u1 Z40 1)⟩,⟨(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24),(R Z5081 u106 106),(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24),(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5605,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2777 u38 38),Z6272,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3716,(R (R Z7583 u44 44) u94 94),(R u102 Z293 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5174 u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2162 u44 44),Z5740,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2978,Z6539,Z2978,Z2978⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3885,Z7768,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1471,(R Z5402 u106 106),Z1471,Z1471⟩,⟨Z2378,Z5859,Z2378,Z2378⟩,⟨Z3124,(R Z6715 u4 4),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z732 15),(R Z4821 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,(R Z5509 u90 90),Z1736,Z1736⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6052,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3261 127),(R Z6846 u4 4),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z7124 u94 94),(R u65 Z116 65)⟩,⟨Z1085,(R Z5103 u90 90),Z1085,Z1085⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5644,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6330 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3758,(R Z7642 u94 94),(R u79 Z346 79)⟩,⟨(R Z1314 u18 18),Z5319,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2273,Z5765,Z2273,Z2273⟩,⟨Z3018,Z6579,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u44 44),Z4541,(R (R u12 (R Z590 u4 4) 12) u44 44),(R (R u12 (R Z590 u4 4) 12) u44 44)⟩,⟨Z1508,(R Z5421 u90 90),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5955 u4 4),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R (R Z6743 u4 4) u44 44),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z751 79),Z4844,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,(R Z5531 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2636 113),(R Z6084 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3294 127),(R Z6878 u4 4),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3618,(R Z7165 u44 44),(R u1 Z195 1)⟩,⟨(R Z1151 u24 24),Z5126,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2081 104),(R Z5680 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6432 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3814,Z7685,(R u1 Z414 1)⟩,⟨Z1389,Z5342,Z1389,Z1389⟩,⟨Z2319,Z5783,Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6618,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,Z4764,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5456,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),(R Z5991 u4 4),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3215,(R Z6790 u4 4),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z768 15),Z4866,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1857 104),(R Z5550 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2681,(R Z6127 u94 94),Z2681,Z2681⟩,⟨Z3375,(R Z6941 u44 44),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,Z7031,(R u1 Z12 1)⟩,⟨Z937,Z4899,Z937,Z937⟩,⟨Z1923,(R Z5583 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6168,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3670,Z7451,(R Z269 u38 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5154,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2142,Z5727,Z2142,Z2142⟩,⟨(R u113 Z2943 113),(R Z6503 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u12 Z473 12),Z3863,Z7755,(R u12 Z473 12)⟩,⟨(R u20 Z1412 20),Z5380,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2358,(R Z5840 u106 106),Z2358,Z2358⟩,⟨Z3112,(R Z6684 u44 44),Z3112,Z3112⟩⟩,⟨⟨Z715,Z4807,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6024 u4 4),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R (R Z6831 u4 4) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3536,(R Z7107 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1046,Z5085,Z1046,Z1046⟩,⟨Z1977,Z5613,Z1977,Z1977⟩,⟨(R u102 Z2787 102),Z6282,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3724,Z7596,(R u15 Z305 15)⟩,⟨(R Z1287 u81 81),Z5179,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2212 u44 44),Z5744,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2987,(R Z6551 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z550 79),Z4007,(R Z7836 u44 44),(R u79 Z550 79)⟩,⟨Z1493,Z5408,Z1493,Z1493⟩,⟨(R u102 Z2388 102),Z5865,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3140 63),(R Z6721 u4 4),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4825 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1770,(R (R Z5514 u90 90) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R Z6060 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),(R Z6852 u4 4),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7131,(R u65 Z127 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5108 u90 90) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 Z2062 104),Z5653,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2841 127),Z6338,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3762,Z7651,(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1351,(R Z5327 u90 90),Z1351,Z1351⟩,⟨(R Z2289 u106 106),(R Z5769 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3025 63),Z6587,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4689,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R Z5428 u90 90),Z1512,Z1512⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5960 u4 4),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3191,(R Z6747 u4 4),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z755 79),Z4849,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1818,(R Z5536 u90 90),Z1818,Z1818⟩,⟨Z2653,Z6094,Z2653,Z2653⟩,⟨(R u127 Z3299 127),(R Z6882 u4 4),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3633,Z7170,(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),(R Z5131 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2089,(R Z5692 u106 106),Z2089,Z2089⟩,⟨(R u88 Z2892 88),Z6448,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3826,(R Z7693 u94 94),(R u1 Z426 1)⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨Z2331,Z5787,Z2331,Z2331⟩,⟨Z3086,Z6628,Z3086,Z3086⟩⟩,⟨⟨Z686,(R Z4785 u90 90),Z686,Z686⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5462,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2517 49),(R Z5999 u4 4),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3226 u94 94),(R Z6809 u4 4),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z792 79),Z4879,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1862 104),(R Z5563 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2694,Z6132,Z2694,Z2694⟩,⟨Z3393,Z6969,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7057 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4903,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5587,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2745 113),Z6246,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3686,(R Z7481 u44 44),(R Z273 u38 38)⟩,⟨Z1236,Z5166,Z1236,Z1236⟩,⟨Z2146,Z5731,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R (R Z6514 u44 44) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z484,Z3874,(R Z7760 u44 44),Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5394,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2367,(R Z5846 u106 106),Z2367,Z2367⟩,⟨Z3116,Z6691,Z3116,Z3116⟩⟩,⟨⟨(R Z721 u94 94),Z4811,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6031,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),(R (R Z6836 u4 4) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3542,(R Z7113 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1058,Z5089,Z1058,Z1058⟩,⟨(R u104 Z2004 104),Z5630,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2799 102),(R Z6306 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3738,Z7630,(R u15 Z315 15)⟩,⟨Z1294,Z5187,Z1294,Z1294⟩,⟨Z2219,Z5748,Z2219,Z2219⟩,⟨Z2992,Z6558,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R Z4379 u90 90),(R Z7845 u44 44),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),Z5412,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2397 u106 106),Z5871,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3154 127),(R Z6727 u4 4),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4833,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R Z5520 u90 90),Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6067,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R (R Z6869 u4 4) u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z7136,Z139⟩,⟨(R u82 Z1109 82),(R Z5112 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5660,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6408 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3769,Z7674,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,(R Z5332 u90 90),Z1369,Z1369⟩,⟨(R Z2293 u76 76),(R Z5773 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3045 127),Z6600,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4754 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5436 u106 106),Z1516,Z1516⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5982 u4 4),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3197,(R Z6776 u4 4),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z760 15),Z4854,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),(R Z5540 u90 90),(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R u20 Z2660 20),Z6100,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3318,(R Z6890 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3641,(R Z7352 u94 94),(R u65 Z225 65)⟩,⟨(R u88 Z1165 88),Z5137,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2107,Z5705,Z2107,Z2107⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6459,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R (R Z7723 u44 44) u94 94),(R u65 Z441 65)⟩,⟨(R u12 Z1400 12),Z5363,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2341,(R Z5819 u106 106),Z2341,Z2341⟩,⟨(R Z3096 u44 44),Z6660,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z691,(R Z4792 u106 106),Z691,Z691⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R u49 Z2521 49),(R Z6008 u4 4),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3232 63),(R (R Z6818 u4 4) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R Z5568 u90 90) u106 106),Z1871,Z1871⟩,⟨(R Z2698 u84 84),Z6140,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3399,Z6978,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R Z7077 u44 44),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),Z5076,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1960 102),Z5600,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2764,Z6254,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z288 102),Z3703,Z7488,(R u102 Z288 102)⟩,⟨Z1259,Z5170,Z1259,Z1259⟩,⟨Z2156,(R Z5735 u106 106),Z2156,Z2156⟩,⟨Z2965,(R Z6522 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3880,Z7764,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5398 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2373 u38 38),(R Z5850 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3120,Z6703,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z727 15),(R Z4816 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1726,Z5505,Z1726,Z1726⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6042,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3257 127),(R Z6842 u4 4),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,Z7117,(R u1 Z100 1)⟩,⟨(R Z1074 u81 81),(R Z5095 u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 Z2013 104),(R Z5634 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2811 63),Z6312,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,(R Z7637 u94 94),(R u79 Z334 79)⟩,⟨Z1301,Z5191,Z1301,Z1301⟩,⟨Z2237,Z5752,Z2237,Z2237⟩,⟨(R (R Z3014 u90 90) u106 106),Z6564,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u12 (R Z586 u4 4) 12),Z4521,Z7850,(R u12 (R Z586 u4 4) 12)⟩,⟨Z1504,Z5416,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5918,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z6737 u4 4) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4837,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,(R Z5527 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2632 113),Z6079,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3274 63),(R (R Z6874 u4 4) u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3614,Z7160,(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,Z5117,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5668,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2860,Z6416,Z2860,Z2860⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3794,(R Z7680 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,(R Z5336 u90 90),Z1376,Z1376⟩,⟨Z2303,Z5778,Z2303,Z2303⟩,⟨(R u127 Z3056 127),(R Z6611 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4758,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R Z5447 u106 106),Z1520,Z1520⟩,⟨(R u104 Z2497 104),(R (R Z5986 u4 4) u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3201,(R Z6783 u4 4),Z3201,Z3201⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4858,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1852,(R Z5546 u90 90),Z1852,Z1852⟩,⟨(R u20 Z2666 20),Z6112,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3324,Z6900,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3654,(R Z7412 u94 94),(R u65 Z237 65)⟩,⟨(R u88 Z1211 88),Z5143,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2122,(R Z5710 u106 106),Z2122,Z2122⟩,⟨Z2912,Z6483,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R Z7727 u94 94),(R u65 Z450 65)⟩,⟨(R u12 Z1404 12),Z5370,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2345,Z5823,Z2345,Z2345⟩,⟨Z3101,Z6672,Z3101,Z3101⟩⟩,⟨⟨Z695,Z4797,Z695,Z695⟩,⟨(R Z1628 u24 24),(R Z5481 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),(R Z6013 u4 4),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z6823 u4 4),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R Z4888 u106 106),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R Z5573 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6151 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3436,Z6995,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,(R Z7028 u44 44),(R u1 Z7 1)⟩,⟨(R u20 Z922 20),Z4896,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1901 102),(R Z5580 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),Z6159,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3665,Z7432,Z249⟩,⟨(R u88 Z1223 88),Z5149,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2134 u106 106),Z5715,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2930 49),(R Z6496 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z466,Z3860,(R Z7736 u44 44),Z466⟩,⟨(R u20 Z1409 20),Z5377,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2352,Z5834,Z2352,Z2352⟩,⟨Z3109,(R Z6680 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z708,Z4803,Z708,Z708⟩,⟨(R u88 Z1650 88),(R Z5488 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6020 u4 4),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3244 63),(R Z6828 u4 4),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R Z7102 u44 44),(R u1 Z42 1)⟩,⟨Z1023,Z5082,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5606,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2778 u38 38),(R Z6276 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z294,Z3718,(R Z7585 u94 94),Z294⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5175 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨Z2981,Z6540,Z2981,Z2981⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3886,Z7783,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1490,Z5404,Z1490,Z1490⟩,⟨(R u102 Z2382 102),Z5860,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3125 63),(R Z6716 u4 4),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4822 u90 90),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1737 u38 38),(R Z5510 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6056,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3262 127),(R Z6847 u4 4),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R Z7125 u94 94),(R u65 Z117 65)⟩,⟨Z1086,(R Z5104 u90 90),Z1086,Z1086⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5649,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6332 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3759,Z7646,Z349⟩,⟨Z1343,(R Z5320 u106 106),Z1343,Z1343⟩,⟨Z2274,Z5766,Z2274,Z2274⟩,⟨(R u63 Z3019 63),Z6580,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u44 44),Z4545,(R (R u12 (R Z591 u4 4) 12) u44 44),(R (R u12 (R Z591 u4 4) 12) u44 44)⟩,⟨Z1509,(R Z5423 u90 90),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5956 u4 4),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3185,(R Z6744 u4 4),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z752 79),Z4845,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,(R Z5532 u90 90),Z1814,Z1814⟩,⟨Z2645,Z6087,Z2645,Z2645⟩,⟨(R u127 Z3295 127),(R Z6879 u4 4),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3619,(R Z7166 u44 44),(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),Z6436,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,Z7687,(R u1 Z415 1)⟩,⟨Z1390,Z5349,Z1390,Z1390⟩,⟨Z2326,Z5784,Z2326,Z2326⟩,⟨Z3071,Z6619,Z3071,Z3071⟩⟩,⟨⟨Z676,Z4765,Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),(R Z5992 u4 4),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3220,(R Z6806 u4 4),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z786 79),Z4867,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1858,(R (R Z5559 u90 90) u106 106),Z1858,Z1858⟩,⟨Z2684,(R Z6128 u94 94),Z2684,Z2684⟩,⟨Z3378,Z6943,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,Z7032,(R u1 Z15 1)⟩,⟨Z960,Z4900,Z960,Z960⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5584 u90 90),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2739 113),Z6234,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3680,Z7459,(R Z270 u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5155,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2143,Z5728,Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R Z6504 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u12 Z474 12),Z3864,Z7756,(R u12 Z474 12)⟩,⟨(R u12 Z1413 12),Z5381,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2360,(R Z5842 u106 106),Z2360,Z2360⟩,⟨Z3113,(R Z6686 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R Z718 u94 94),Z4808,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6026 u4 4),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),(R (R Z6833 u4 4) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,Z7108,(R u65 Z65 65)⟩,⟨Z1048,Z5086,Z1048,Z1048⟩,⟨Z1990,Z5614,Z1990,Z1990⟩,⟨Z2790,Z6286,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3733,Z7604,(R u15 Z308 15)⟩,⟨Z1289,Z5180,Z1289,Z1289⟩,⟨(R Z2214 u44 44),Z5745,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2989,(R Z6552 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z551 79),Z4173,Z7837,(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),Z5409,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u102 Z2389 102),Z5866,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3151 127),(R Z6722 u4 4),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4828,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1782,(R Z5517 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2598 49),Z6062,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),(R Z6854 u4 4),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R Z7132 u44 44),(R u65 Z128 65)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z5109 u90 90),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u104 Z2063 104),Z5655,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2846 127),Z6346,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3763,(R Z7655 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨Z1362,(R Z5328 u90 90),Z1362,Z1362⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5770 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3030 63),Z6588,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4705,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1513,(R Z5429 u90 90),Z1513,Z1513⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5968 u4 4),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3194,(R Z6764 u4 4),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z757 79),Z4851,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,(R Z5537 u90 90),Z1821,Z1821⟩,⟨(R u20 Z2654 20),Z6095,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u127 Z3300 127),(R Z6883 u4 4),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3635,Z7306,(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),Z5134,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,Z5701,Z2096,Z2096⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6452 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7696 u94 94),(R u65 Z434 65)⟩,⟨(R u20 Z1396 20),Z5360,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2338,Z5788,Z2338,Z2338⟩,⟨(R Z3092 u44 44),(R Z6654 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z688,Z4786,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5463,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6000 u4 4),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),(R (R Z6813 u4 4) u44 44),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z793 79),Z4880,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1863 104),(R Z5564 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2695 u84 84),Z6135,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3394,Z6970,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R Z7063 u44 44),(R u65 Z21 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5073,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u102 Z1955 102),Z5590,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2750,Z6248,Z2750,Z2750⟩⟩,⟨⟨Z281,Z3688,(R Z7482 u44 44),Z281⟩,⟨Z1242,Z5167,Z1242,Z1242⟩,⟨Z2153,(R Z5732 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R (R Z6515 u44 44) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3875,(R Z7761 u44 44),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5395,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2369 u38 38),(R Z5847 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3117,Z6695,Z3117,Z3117⟩⟩,⟨⟨(R Z722 u94 94),Z4812,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),Z6032,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R (R Z6837 u4 4) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,Z7114,(R u65 Z70 65)⟩,⟨(R Z1070 u81 81),Z5090,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2006 104),Z5631,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2801,(R Z6308 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z318 15),Z3739,Z7631,(R u15 Z318 15)⟩,⟨Z1295,Z5188,Z1295,Z1295⟩,⟨Z2224,Z5749,Z2224,Z2224⟩,⟨Z3002,Z6559,Z3002,Z3002⟩⟩,⟨⟨(R Z562 u76 76),(R Z4391 u90 90),(R Z7847 u44 44),(R Z562 u76 76)⟩,⟨Z1501,Z5413,Z1501,Z1501⟩,⟨Z2401,Z5872,Z2401,Z2401⟩,⟨(R u127 Z3162 127),(R Z6728 u4 4),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4834,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R Z5521 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6068,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3271 63),(R Z6870 u4 4),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3602,(R Z7140 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z5113 u90 90),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5661,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z2852 127),Z6410,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z3771,Z7677,Z390⟩,⟨Z1370,(R (R Z5333 u90 90) u106 106),Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u106 106),Z5774,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3049 127),Z6607,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4755,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,Z5439,Z1517,Z1517⟩,⟨(R u104 Z2491 104),(R Z5983 u4 4),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3198,(R Z6777 u4 4),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z761 15),Z4855,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1849 104),(R Z5541 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u20 Z2663 20),Z6106,(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3320,Z6891,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3642,Z7361,(R u65 Z226 65)⟩,⟨Z1168,Z5138,Z1168,Z1168⟩,⟨Z2108,Z5706,Z2108,Z2108⟩,⟨(R u88 Z2903 88),Z6460,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R (R Z7724 u44 44) u94 94),(R u65 Z446 65)⟩,⟨Z1401,Z5365,Z1401,Z1401⟩,⟨Z2342,(R Z5820 u106 106),Z2342,Z2342⟩,⟨(R Z3097 u44 44),Z6663,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z692,Z4794,Z692,Z692⟩,⟨Z1618,Z5470,Z1618,Z1618⟩,⟨(R u49 Z2524 49),(R (R Z6010 u4 4) u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),(R Z6819 u4 4),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,(R (R Z5569 u90 90) u106 106),Z1885,Z1885⟩,⟨(R Z2699 u84 84),Z6147,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3420,Z6980,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3515,Z7095,(R u65 Z28 65)⟩,⟨(R u20 Z979 20),Z5077,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5601 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2768,Z6256,Z2768,Z2768⟩⟩,⟨⟨(R u102 Z289 102),Z3704,(R Z7567 u94 94),(R u102 Z289 102)⟩,⟨Z1260,Z5171,Z1260,Z1260⟩,⟨(R Z2157 u44 44),(R Z5736 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2966,(R Z6528 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3881,Z7765,(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,(R Z5399 u106 106),Z1447,Z1447⟩,⟨(R Z2374 u38 38),(R Z5851 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3121,Z6706,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z728 15),(R Z4818 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u38 38),Z5506,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2572 113),Z6043,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3258 127),(R (R Z6843 u4 4) u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3561,(R Z7118 u94 94),(R u1 Z103 1)⟩,⟨(R Z1075 u81 81),Z5098,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2015,(R Z5635 u106 106),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6314,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3746,(R (R Z7638 u44 44) u94 94),(R u79 Z335 79)⟩,⟨Z1304,Z5192,Z1304,Z1304⟩,⟨Z2238,(R Z5761 u106 106),Z2238,Z2238⟩,⟨(R (R Z3015 u90 90) u106 106),Z6568,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u44 44),Z4523,Z7852,(R (R u12 (R Z587 u4 4) 12) u44 44)⟩,⟨Z1505,Z5417,Z1505,Z1505⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5934 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6738 u4 4),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4838,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,(R Z5528 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2633 113),Z6080,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),(R (R Z6875 u4 4) u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3615,Z7162,(R (R Z192 u76 76) u84 84)⟩,⟨Z1141,(R Z5120 u106 106),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5669,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2870,Z6419,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3799,(R Z7681 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1381,(R Z5337 u90 90),Z1381,Z1381⟩,⟨Z2312,Z5779,Z2312,Z2312⟩,⟨(R u127 Z3057 127),(R Z6612 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4760,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1522,Z5450,Z1522,Z1522⟩,⟨(R u104 Z2498 104),(R (R Z5987 u4 4) u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3208,(R Z6784 u4 4),Z3208,Z3208⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4861 u106 106),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1853,(R Z5547 u90 90),Z1853,Z1853⟩,⟨(R u20 Z2667 20),Z6120,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3326,Z6931,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3656,Z7421,(R u65 Z238 65)⟩,⟨(R u88 Z1212 88),Z5144,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2125,Z5711,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6486,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R Z7729 u94 94),(R u65 Z452 65)⟩,⟨(R u20 Z1405 20),Z5371,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨Z3105,(R Z6674 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z696,Z4798,Z696,Z696⟩,⟨Z1629,Z5484,Z1629,Z1629⟩,⟨(R u113 Z2528 113),(R Z6015 u4 4),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R (R Z6824 u4 4) u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4891,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R Z1894 u38 38),(R Z5574 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6152 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3437,Z6999,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32677 ok32677)
