import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s16251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136355548954668) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 7305712370893166362636) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8120901719) (lf 3162407)) (node (node (lf 85771571798148) (lf 860268902083624972) (lf 85771571798148) (lf 85771571798148)) (node (lf 1098981675118133396) (lf 81370840498196) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 15369543845) (lf 89620399390744)) (node (node (lf 84628054252200188107210772) (lf 129755190755416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 990889780731117618) (lf 12685107357) (lf 12685107357)) (lf 16980582645) (lf 1135012667535679552)) (node (node (lf 1269903) (lf 891813885987192840) (lf 1269903) (lf 1269903)) (node (lf 7047159817) (lf 1099008059235991656) (lf 7047159817) (lf 7047159817)) (lf 139104664527069) (lf 9297978751853001097240))) (node (node (node (lf 872488965) (lf 123159128260666) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 846753702739410956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 8389369885) (lf 3506491)) (node (node (lf 3422724115) (lf 860278799299035172) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 8707691955289546227748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7181262891) (lf 878301993096364056)) (node (node (lf 10537361555) (lf 990868890009567240) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 1062950674377801784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16577880247) (lf 136355549569144)) (node (node (lf 10805780625) (lf 1062957271447273480) (lf 10805780625) (lf 10805780625)) (lf 565261) (lf 2105567) (lf 9150566928849641881624))) (node (node (node (lf 4764852231) (lf 1117015867520909402) (lf 4764852231) (lf 4764852231)) (node (lf 32439284424723) (lf 909804097522712588) (lf 32439284424723) (lf 32439284424723)) (lf 123709958095008) (lf 3539291)) (node (node (lf 10268876947) (lf 1098983323579875366) (lf 10268876947) (lf 10268876947)) (node (lf 2039993) (lf 1062939679261524004) (lf 2039993) (lf 2039993)) (lf 138554573168874) (lf 123158389817372)) (node (node (lf 85835946946058649289785356) (lf 1098959680723648520) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 8707854098070271393852) (lf 1613893) (lf 1613893)) (lf 140754200477940) (lf 864791193677463606)) (node (node (lf 1351717) (lf 1098999263142838280) (lf 1351717) (lf 1351717)) (lf 12470512451469747699730) (lf 17249050849) (lf 9150404801462079504412))) (node (node (node (lf 13624254603) (lf 107764957872136) (lf 13624254603) (lf 13624254603)) (node (lf 16443138213) (lf 8707601874500905631764) (lf 16443138213) (lf 16443138213)) (lf 1990891) (lf 3449251)) (node (node (lf 5838659591) (lf 107764958167108) (lf 5838659591) (lf 5838659591)) (node (lf 9224227823600260169882) (lf 8117414162626811232298) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852679251) (lf 131953073610798)) (node (node (lf 6936696433977169445004) (lf 846770192460890120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4765294601) (lf 1098986069003403332) (lf 4765294601) (lf 4765294601)) (lf 16846250203) (lf 1008892088638734360)) (node (node (lf 15503646887) (lf 8117306059743079727116) (lf 15503646887) (lf 15503646887)) (lf 120960373522580) (lf 3293461) (lf 837769590141796396)))) (node (node (node (node (lf 1106053) (lf 9298023799943902789678) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 7231952416195958210572) (lf 59926403964965) (lf 59926403964965)) (lf 1794139) (lf 3391789)) (node (node (lf 9731956875) (lf 909832137485139980) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796951) (lf 1098959680724336660) (lf 31339772796951) (lf 31339772796951)) (lf 7047274567) (lf 100066498052150)) (node (node (lf 828750302635278484) (lf 129755190755432) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980091037) (lf 846777890921480248) (lf 16980091037) (lf 16980091037)) (lf 16980549861) (lf 123159665205334)) (node (node (lf 1564823) (lf 101162049536008) (lf 1564823) (lf 1564823)) (lf 1053962173196812426) (lf 9445872513900345131196) (lf 9150422813661565763608))) (node (node (node (lf 1409392645) (lf 9150548936441364922432) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 7748515293456293724172) (lf 16040452263) (lf 16040452263)) (lf 16980386013) (lf 3408193)) (node (node (lf 10134659219) (lf 860280998456541222) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 846766895805202468) (lf 35737953558553) (lf 35737953558553)) (lf 15906726059) (lf 963877532842246168)) (node (node (lf 14698111123) (lf 738671705165299720) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 882808886963765308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9150697582724241866934) (lf 864774701003046936)) (node (node (lf 15100813457) (lf 990900775847247880) (lf 15100813457) (lf 15100813457)) (lf 7315628101) (lf 2056383) (lf 1135039057694261272))) (node (node (node (lf 13355835527) (lf 1135043460572610680) (lf 13355835527) (lf 13355835527)) (node (lf 12550856883) (lf 990868890010189836) (lf 12550856883) (lf 12550856883)) (lf 942181) (lf 3228003)) (node (node (lf 10537345173) (lf 105014769811498) (lf 10537345173) (lf 10537345173)) (node (lf 33539064487979) (lf 6936741474914936373286) (lf 33539064487979) (lf 33539064487979)) (lf 16175194347) (lf 102265520603180)) (node (node (lf 85837127663780156267462668) (lf 828752495148040200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687883271) (lf 891820484265033796) (lf 56630687883271) (lf 56630687883271)) (lf 140754200477880) (lf 1116998270368809024)) (node (node (lf 1315106069256880132) (lf 6051198665889813790732) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 16309248211) (lf 17248952545) (lf 9150422815860589019164))) (node (node (node (lf 13624369291) (lf 115461539381256) (lf 13624369291) (lf 13624369291)) (node (lf 16443220153) (lf 8707628896098669903892) (lf 16443220153) (lf 16443220153)) (lf 8929278100447367282850) (lf 3375485)) (node (node (lf 12282159251) (lf 108864469794886) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 8707746001783609655338) (lf 68723839311931) (lf 68723839311931)) (lf 16577896691) (lf 963877535123947578)) (node (node (lf 8117414155484147122316) (lf 93464394285064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047159879) (lf 1062958370959196230) (lf 7047159879) (lf 7047159879)) (lf 70926889558125) (lf 819738698689380376)) (node (node (lf 1515685) (lf 747674509863337996) (lf 1515685) (lf 1515685)) (lf 1761367) (lf 3490073) (lf 864793387331960876)))) (node (node (node (node (lf 1597573) (lf 1008911881861595190) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 828739304229896204) (lf 33538124849165) (lf 33538124849165)) (lf 8191345281055680184474) (lf 3227955)) (node (node (lf 13892706443) (lf 105012756545548) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 765702102512386084) (lf 65424633258023) (lf 65424633258023)) (lf 16040911015) (lf 13825761424)) (node (node (lf 101165808427158) (lf 738667307118723080) (lf 101165808427158) (lf 101165808427158)) (node (lf 516155) (lf 9002857885863061717048) (lf 516155) (lf 516155)) (lf 8121147447) (lf 123159933378650)) (node (node (lf 1318945) (lf 990895278289027080) (lf 1318945) (lf 1318945)) (lf 614413) (lf 1056891) (lf 9150449835259330035736))) (node (node (node (lf 4630814725) (lf 1135039060378615872) (lf 4630814725) (lf 4630814725)) (node (lf 1433745) (lf 8707745985290935238668) (lf 1433745) (lf 1433745)) (lf 1135030266232520860) (lf 3547567)) (node (node (lf 12013756563) (lf 860290894061338662) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 882795693897973796) (lf 12953526455) (lf 12953526455)) (lf 15772246187) (lf 1116999920173121560)) (node (node (lf 1286173) (lf 846758097832804360) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545760) (lf 7748542341442337062972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66528306077785) (lf 1116976280136253464)) (node (node (lf 303139) (lf 111057654333448) (lf 303139) (lf 303139)) (lf 113813078204559) (lf 1958111) (lf 864776894657429532))) (node (node (node (lf 891803995751956615) (lf 105012755791880) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12685090995) (lf 990868890815528972) (lf 12685090995) (lf 12685090995)) (lf 1925349) (lf 3285391)) (node (node (lf 1253525) (lf 105015709204536) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550600218) (lf 6789203553321033809962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040943791) (lf 119857706909740)) (node (node (lf 103914386186381) (lf 909817289648668680) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575865442498) (lf 909834883848290372) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8389615675) (lf 1117010364996714582)) (node (node (lf 1368103) (lf 666609716570521612) (lf 1368103) (lf 1368103)) (lf 14832787605) (lf 3260675) (lf 1008926173768138780))) (node (node (node (lf 3020136461) (lf 122610311200776) (lf 3020136461) (lf 3020136461)) (node (lf 12684927125) (lf 8117396136133673811988) (lf 12684927125) (lf 12684927125)) (lf 7852630117) (lf 3506557)) (node (node (lf 14429905047) (lf 122609103339594) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 1062942977796407338) (lf 35738221912093) (lf 35738221912093)) (lf 16577880243) (lf 1135009371618508858)) (node (node (lf 188431) (lf 846774590507466760) (lf 188431) (lf 188431)) (node (lf 860229) (lf 1062960569982320714) (lf 860229) (lf 860229)) (lf 68726792364093) (lf 123155503218712)) (node (node (lf 32438613270539) (lf 6936741460621285212172) (lf 32438613270539) (lf 32438613270539)) (lf 103367511432038939215052822) (lf 3522845) (lf 1116998268757737516)))) (node (node (node (node (lf 1335435) (lf 1008911882130030650) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 7305757406889440149516) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1810525) (lf 3424567)) (node (node (lf 9731956877) (lf 860278798225293332) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 7231925407792333471780) (lf 135801968418983) (lf 135801968418983)) (lf 1108016365720617126) (lf 16107462800)) (node (node (lf 6107144219) (lf 846753699786227720) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 891813888269008952) (lf 1564859) (lf 1564859)) (lf 16712130791) (lf 136354475565176)) (node (node (lf 10805813401) (lf 891820483057057800) (lf 10805813401) (lf 10805813401)) (lf 6241738765) (lf 115457138689183988937637950) (lf 8043744270026546003992))) (node (node (node (lf 13221666949) (lf 131956429471830) (lf 13221666949) (lf 13221666949)) (node (lf 1974417) (lf 8707754992490189996044) (lf 1974417) (lf 1974417)) (lf 1827035) (lf 3342675)) (node (node (lf 1243008891927830546) (lf 105014501244966) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1581241) (lf 990882084149723172) (lf 1581241) (lf 1581241)) (lf 139104396091621) (lf 864780749122306076)) (node (node (lf 33537050976269) (lf 81369766199304) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 103361073053756) (lf 1614019) (lf 1614019)) (lf 113643749955258445950812216) (lf 15033565228)) (node (node (lf 1351843) (lf 129749620555784) (lf 1351843) (lf 1351843)) (lf 1071978770998018190) (lf 8658067521) (lf 1134992876326191132))) (node (node (node (lf 5033517067) (lf 105014366601224) (lf 5033517067) (lf 5033517067)) (node (lf 12685041829) (lf 6272631656766815633428) (lf 12685041829) (lf 12685041829)) (lf 1925351) (lf 3309941)) (node (node (lf 1237015) (lf 105015977639996) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 828755796904312874) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16175194349) (lf 136352529055788)) (node (node (lf 103914386137229) (lf 1062939679260966920) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 1062957271447437380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980599019) (lf 138553498665084)) (node (node (lf 12282355879) (lf 6789140486433576091660) (lf 12282355879) (lf 12282355879)) (lf 14832672917) (lf 3408135) (lf 1135039057962696732))) (node (node (node (lf 702640716170477700) (lf 134148203733000) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 846777896962130068) (lf 8707709960891962720276) (lf 846777896962130068) (lf 846777896962130068)) (lf 16443613413) (lf 3408255)) (node (node (lf 31337759285257) (lf 120959097602136) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900734477227884572) (lf 7748515314347014651954) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 2007157) (lf 131954281570368)) (node (node (lf 1319055) (lf 97863514603528) (lf 1319055) (lf 1319055)) (node (lf 7046995977) (lf 1062970465587003480) (lf 7046995977) (lf 7046995977)) (lf 139105067180253) (lf 7084333434206809341976)) (node (node (lf 129204361715851) (lf 765688909446594572) (lf 129204361715851) (lf 129204361715851)) (lf 999917328870719638) (lf 3178789) (lf 131956025802796))))) (node (node (node (node (node (lf 155653) (lf 138554572242988) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 801717705391882252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5973401625) (lf 3162411)) (node (node (lf 1171471) (lf 860278797688422412) (lf 1171471) (lf 1171471)) (node (lf 1098981675520786580) (lf 1062930883168370708) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1099008066820014244) (lf 89620667826204)) (node (node (lf 84628054252196339615170568) (lf 134153237332056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980091067) (lf 1062947375842918450) (lf 16980091067) (lf 16980091067)) (lf 16980582645) (lf 1135014321366990912)) (node (node (lf 1564827) (lf 909828284765110280) (lf 1564827) (lf 1564827)) (lf 1053962173398212802) (lf 139104664527037) (lf 7084387477402337886232))) (node (node (node (lf 1409359877) (lf 131956429242426) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 8707709956493916209164) (lf 11745452199) (lf 11745452199)) (lf 15101305051) (lf 3277117)) (node (node (lf 5570207763) (lf 891817740586237988) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 9002839860469435924516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040960235) (lf 878307490654584856)) (node (node (lf 10537361547) (lf 76972793364488) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 9003074058645175894072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16577781975) (lf 138554572562556)) (node (node (lf 12953329817) (lf 1098986069003108360) (lf 12953329817) (lf 12953329817)) (lf 893021) (lf 2105535) (lf 131956428963864))) (node (node (node (lf 4765048839) (lf 1135030266030424154) (lf 4765048839) (lf 4765048839)) (node (lf 63225878470707) (lf 8707773006888699510796) (lf 63225878470707) (lf 63225878470707)) (lf 1153045214564941984) (lf 3318163)) (node (node (lf 10537312403) (lf 801734198536060970) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 1098968476817358884) (lf 16711622809) (lf 16711622809)) (lf 138554371817700) (lf 131952335355932)) (node (node (lf 85837127537679366701088780) (lf 747687700647411720) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369543813) (lf 1062952873401057340) (lf 15369543813) (lf 15369543813)) (lf 1153058410315284664) (lf 123157517303862)) (node (node (lf 1315075282931302404) (lf 129749620686856) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 12470512453668770955282) (lf 17249050817) (lf 9297978754052024352796))) (node (node (node (lf 11476787339) (lf 122608700391432) (lf 11476787339) (lf 11476787339)) (node (lf 16443138197) (lf 7231871355800711905300) (lf 16443138197) (lf 16443138197)) (lf 1925315) (lf 3506553)) (node (node (lf 5838921751) (lf 122608700686404) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 846770195413827626) (lf 1548349) (lf 1548349)) (lf 7852679219) (lf 878307492667850806)) (node (node (lf 8117288054694580748428) (lf 882798990016725000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 729159) (lf 8707773038774536716358) (lf 729159) (lf 729159)) (lf 16846250171) (lf 1080949682676662296)) (node (node (lf 8486322024707295297670) (lf 738667311682322444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 134155184259220) (lf 3326229) (lf 864791188308672556)))) (node (node (node (node (lf 1138821) (lf 7084387493895012302902) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 7453313345080875483148) (lf 33538124898317) (lf 33538124898317)) (lf 104576584825608357357961242) (lf 3359023)) (node (node (lf 9731956871) (lf 1004413776973873164) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508531) (lf 6789167521225479897124) (lf 65424767508531) (lf 65424767508531)) (lf 7047274535) (lf 102265521307706)) (node (node (lf 87971199107220) (lf 129757338239080) (lf 87971199107220) (lf 87971199107220)) (node (lf 1135012671898730652) (lf 8117414170323392626744) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 2072821) (lf 131955758227542)) (node (node (lf 1826967) (lf 1062950674377408520) (lf 1826967) (lf 1826967)) (lf 614469) (lf 9445872513900345000124) (lf 9297996766251510611992))) (node (node (node (lf 2483134469) (lf 131956429291584) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 882782498684698636) (lf 96218744414351) (lf 96218744414351)) (lf 15101304989) (lf 3440961)) (node (node (lf 10403094675) (lf 765703202493775910) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 8117414159328276348964) (lf 66524816023607) (lf 66524816023607)) (lf 16040943819) (lf 123156242300952)) (node (node (lf 12550627467) (lf 765693303332175880) (lf 12550627467) (lf 12550627467)) (node (lf 12953559225) (lf 882808888037507132) (lf 12953559225) (lf 12953559225)) (lf 2039929) (lf 963853892805378072)) (node (node (lf 15101075617) (lf 108858631045128) (lf 15101075617) (lf 15101075617)) (lf 7315431437) (lf 2023663) (lf 9298275989428408090648))) (node (node (node (lf 11208417415) (lf 1135043461646352504) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 76972793987084) (lf 12282388627) (lf 12282388627)) (lf 942187) (lf 3260771)) (node (node (lf 10537345173) (lf 891817741525762098) (lf 10537345173) (lf 10537345173)) (node (lf 32439015923739) (lf 8707709970787567370278) (lf 32439015923739) (lf 32439015923739)) (lf 16175194343) (lf 102259078152236)) (node (node (lf 85837127663781805736230924) (lf 846766893925957640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 891820485338775620) (lf 127008023109831) (lf 127008023109831)) (lf 140754200461496) (lf 15034073232)) (node (node (lf 10773348923200854310916) (lf 6272559594774731063308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8929206034056095482002) (lf 17248821441) (lf 1008911880116764700))) (node (node (node (lf 13624500363) (lf 5906096136) (lf 13624500363) (lf 13624500363)) (node (lf 12416491669) (lf 7231925398996240449556) (lf 12416491669) (lf 12416491669)) (lf 1876069) (lf 3391869)) (node (node (lf 14429642899) (lf 1098987173548294214) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 990885382684606506) (lf 33539064438813) (lf 33539064438813)) (lf 16846332147) (lf 981886984287633466)) (node (node (lf 8117414157133615890572) (lf 93465468026888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5973270537) (lf 945866979402203210) (lf 5973270537) (lf 5973270537)) (lf 68727329366109) (lf 837753097467297816)) (node (node (lf 12349391012) (lf 8707610877302113878028) (lf 12349391012) (lf 12349391012)) (lf 48934106587207) (lf 3162395) (lf 1116994970222805036)))) (node (node (node (node (lf 1138823) (lf 9298023804341949300790) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 8707691942095406694412) (lf 59927477723173) (lf 59927477723173)) (lf 9224371956933029675162) (lf 3309875)) (node (node (lf 11745222791) (lf 122604942589964) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 8117333094534983532580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577781959) (lf 117658684096598)) (node (node (lf 101165808427156) (lf 765688905285599240) (lf 101165808427156) (lf 101165808427156)) (node (lf 516151) (lf 7453367412465659838520) (lf 516151) (lf 516151)) (lf 7986798679) (lf 131956026400858)) (node (node (lf 2214830105) (lf 103361072824328) (lf 2214830105) (lf 2214830105)) (lf 6241738821) (lf 1007735) (lf 9298023787849274884120))) (node (node (node (lf 10000375941) (lf 9298276011418640646208) (lf 10000375941) (lf 10000375941)) (node (lf 1974447) (lf 7453376395475658784780) (lf 1974447) (lf 1974447)) (lf 778331) (lf 3162451)) (node (node (lf 14161436819) (lf 882810541465698342) (lf 14161436819) (lf 14161436819)) (node (lf 1515703) (lf 8707745998485074772004) (lf 1515703) (lf 1515703)) (lf 1941613) (lf 1135014318682636312)) (node (node (lf 15944730714125) (lf 882786895388639240) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 909830485801779260) (lf 581699) (lf 581699)) (lf 66528306077753) (lf 85771571003420)) (node (node (lf 319523) (lf 1098989367538040840) (lf 319523) (lf 319523)) (lf 1071978770998051014) (lf 1958079) (lf 123155771654172))) (node (node (node (lf 2885787659) (lf 81368088477704) (lf 2885787659) (lf 2885787659)) (node (lf 12416606373) (lf 8707854071681992327180) (lf 12416606373) (lf 12416606373)) (lf 1990885) (lf 3482023)) (node (node (lf 10537312389) (lf 122607895248952) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 6936777505910978658346) (lf 103916399648939) (lf 103916399648939)) (lf 16040911055) (lf 15033720876)) (node (node (lf 121506572230797) (lf 90165859352584) (lf 121506572230797) (lf 121506572230797)) (node (lf 963883583311200390) (lf 8707773037675025088580) (lf 963883583311200390) (lf 963883583311200390)) (lf 8255266907) (lf 123159933223002)) (node (node (lf 30239724199943) (lf 666609717644263436) (lf 30239724199943) (lf 30239724199943)) (lf 16443400389) (lf 3285391) (lf 131956428996636))) (node (node (node (lf 86321394720907) (lf 12818645000) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220133) (lf 828743702276407316) (lf 16443220133) (lf 16443220133)) (lf 7315693605) (lf 3539325)) (node (node (lf 7896026202252887867526) (lf 1062972121162809418) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311917) (lf 7231952437086679138354) (lf 68723839311917) (lf 68723839311917)) (lf 16846315731) (lf 113262583898176)) (node (node (lf 86441664369572614215221262) (lf 882803388063301640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565257) (lf 990902975675990090) (lf 565257) (lf 565257)) (lf 114852675792889672658288700) (lf 131951596240920)) (node (node (lf 58827831877675) (lf 7231889365801174908940) (lf 58827831877675) (lf 58827831877675)) (lf 135804116164807) (lf 3359007) (lf 123159664312364)))) (node (node (node (node (lf 1597579) (lf 1080969476167958586) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 7748479264659274694668) (lf 1433647) (lf 1433647)) (lf 8389369947) (lf 3506487)) (node (node (lf 10805715085) (lf 105013293285396) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 6936804524210208047140) (lf 135801968320663) (lf 135801968320663)) (lf 1925227) (lf 138549405024380)) (node (node (lf 3959644179) (lf 882782497342062600) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 8707773031077955321912) (lf 1564855) (lf 1564855)) (lf 16712130775) (lf 136354475827320)) (node (node (lf 10805813393) (lf 107758045659144) (lf 10805813393) (lf 10805813393)) (lf 7315480589) (lf 2105595) (lf 1008923974476415000))) (node (node (node (lf 13221798021) (lf 1117015867252473942) (lf 13221798021) (lf 13221798021)) (node (lf 16174817425) (lf 7748542315054057996300) (lf 16174817425) (lf 16174817425)) (lf 1827031) (lf 3359063)) (node (node (lf 1243006692703223812) (lf 990896932522786854) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526425) (lf 90166933520420) (lf 12953526425) (lf 12953526425)) (lf 1135039063399416036) (lf 878307490923020316)) (node (node (lf 51129237020685) (lf 990873288056143880) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 1062952873400926268) (lf 1630403) (lf 1630403)) (lf 113643749955258445145505848) (lf 16107307052)) (node (node (lf 1368227) (lf 134148203937800) (lf 1368227) (lf 1368227)) (lf 8781650092016033906830) (lf 8658034753) (lf 6863008536317934354460))) (node (node (node (lf 9597722763) (lf 105014500835336) (lf 9597722763) (lf 9597722763)) (node (lf 12685041813) (lf 6789140490831622602772) (lf 12685041813) (lf 12685041813)) (lf 1990887) (lf 3342709)) (node (node (lf 3691192343) (lf 990896933999181884) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 8707691958588081111082) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 17248952557) (lf 138549404860460)) (node (node (lf 121506572181645) (lf 1098968476816801800) (lf 121506572181645) (lf 121506572181645)) (node (lf 581701) (lf 990899677141106756) (lf 581701) (lf 581701)) (lf 16980598971) (lf 136355549151352)) (node (node (lf 11745419399) (lf 6936714439023520940044) (lf 11745419399) (lf 11745419399)) (lf 16443482261) (lf 3457287) (lf 9298275991627431346204))) (node (node (node (lf 79174300680324) (lf 134153237331976) (lf 79174300680324) (lf 79174300680324)) (node (lf 1098981675520901284) (lf 882786897804951572) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 15906676933) (lf 3473791)) (node (node (lf 48929945329673) (lf 122610311200856) (lf 48929945329673) (lf 48929945329673)) (node (lf 11658900736126696652828) (lf 882803390479368242) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 13724936103172250681444) (lf 131954483134528)) (node (node (lf 1564833) (lf 1062947375842476040) (lf 1564833) (lf 1564833)) (node (lf 860249) (lf 129749620686936) (lf 860249) (lf 860249)) (lf 139105067180221) (lf 9150368770466037219352)) (node (node (lf 837765199679471754) (lf 8707628891700623392780) (lf 837765199679471754) (lf 837765199679471754)) (lf 1108007568553951382) (lf 3260709) (lf 16107962412))))) (node (node (node (node (node (lf 155659) (lf 1135043453861691436) (lf 155659) (lf 155659)) (node (lf 33538124898341) (lf 801717706465624076) (lf 33538124898341) (lf 33538124898341)) (lf 66526426882073) (lf 3244331)) (node (node (lf 3154239499) (lf 860280996711710732) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 8707854076080038838292) (lf 1499191) (lf 1499191)) (lf 7449944167) (lf 10939924524)) (node (node (lf 84628054252200188107210760) (lf 120959097700444) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559197) (lf 7231970454783723536440) (lf 12953559197) (lf 12953559197)) (lf 16712114405) (lf 15034073283)) (node (node (lf 1826971) (lf 101160975794184) (lf 1826971) (lf 1826971)) (lf 981897982089117834) (lf 139104127525053) (lf 8043618169236979400728))) (node (node (node (lf 2483101701) (lf 1135030263882940474) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 7305793435686459179020) (lf 16040452267) (lf 16040452267)) (lf 123709890977949) (lf 3350935)) (node (node (lf 5570256915) (lf 105014367027236) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 7231970443788607258660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16846266603) (lf 113262785134616)) (node (node (lf 12550643867) (lf 1062926485121237000) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 7305793462074738245692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577781943) (lf 1135043458626453624)) (node (node (lf 15100813465) (lf 909835981346619400) (lf 15100813465) (lf 15100813465)) (lf 761869) (lf 2056439) (lf 1117015863091724312))) (node (node (node (lf 79187223900077411688054791) (lf 136355549806712) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11289920813158002606098) (lf 945832894541742092) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1153045214564941984) (lf 3514795)) (node (node (lf 10537312403) (lf 828755796300333098) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 6567806593440074252326) (lf 16711688377) (lf 16711688377)) (lf 138554573168868) (lf 1134996726765027356)) (node (node (lf 85837127663781805736280084) (lf 765702099425329160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 1098981670956892220) (lf 125357547602052) (lf 125357547602052)) (lf 1153058410315284664) (lf 1116992772810670134)) (node (node (lf 1315106069726666786) (lf 134148204068872) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 14698602707) (lf 17249018097) (lf 1008908581581832220))) (node (node (node (lf 13624270987) (lf 108864469516296) (lf 13624270987) (lf 13624270987)) (node (lf 12685090981) (lf 6789167512429386874900) (lf 12685090981) (lf 12685090981)) (lf 1925283) (lf 3539321)) (node (node (lf 12282175639) (lf 909835989198389318) (lf 12282175639) (lf 12282175639)) (node (lf 35738222026797) (lf 8707709972986590625834) (lf 35738222026797) (lf 35738222026797)) (lf 8255332435) (lf 1116999922186387510)) (node (node (lf 8117414157133615939732) (lf 891806189405683720) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 860231) (lf 108858631192646) (lf 860231) (lf 860231)) (lf 16846119099) (lf 9150287705672744402968)) (node (node (lf 1368229) (lf 8707601870102859120652) (lf 1368229) (lf 1368229)) (lf 134154513055892) (lf 3375385) (lf 1116992771199516716)))) (node (node (node (node (lf 1204357) (lf 9150422830154240180278) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 828739303156154380) (lf 59927477723179) (lf 59927477723179)) (lf 104576584825608357357895706) (lf 3506479)) (node (node (lf 13892722831) (lf 945860934504169484) (lf 13892722831) (lf 13892722831)) (node (lf 31339772698647) (lf 6936741473815424745508) (lf 31339772698647) (lf 31339772698647)) (lf 7449927719) (lf 105564056191040)) (node (node (lf 828750302635278484) (lf 134153237332072) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564735) (lf 846777891995222072) (lf 1564735) (lf 1564735)) (lf 8121147495) (lf 1117010368419266646)) (node (node (lf 1564815) (lf 1098979471933243400) (lf 1564815) (lf 1564815)) (lf 761931) (lf 9335178535360133824700) (lf 7896071238244798824472))) (node (node (node (lf 2483200005) (lf 1117015865776078912) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 8117450174931155845132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 139103322218653) (lf 3506497)) (node (node (lf 12013707411) (lf 860285396503117862) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 846766896878944292) (lf 66524279136281) (lf 66524279136281)) (lf 16040943787) (lf 123158389784600)) (node (node (lf 14698111115) (lf 801722100888010760) (lf 14698111115) (lf 14698111115)) (node (lf 12953559201) (lf 8707746011679214305340) (lf 12953559201) (lf 12953559201)) (lf 70926621122665) (lf 123155504037912)) (node (node (lf 8265006124671490523280) (lf 1062958370958917640) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7315628045) (lf 2023647) (lf 819740897712635932))) (node (node (node (lf 13355901063) (lf 105014501302310) (lf 13355901063) (lf 13355901063)) (node (lf 16308986035) (lf 1062926485121859596) (lf 16308986035) (lf 16308986035)) (lf 106994141370981130044981282) (lf 3309923)) (node (node (lf 10268876933) (lf 105015306551346) (lf 10268876933) (lf 10268876933)) (node (lf 67623924949035) (lf 882796792335859750) (lf 67623924949035) (lf 67623924949035)) (lf 16175194319) (lf 105564055535660)) (node (node (lf 86322065875085) (lf 882795691481792520) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 8707755023276515573828) (lf 118211393151111) (lf 118211393151111)) (lf 2056315) (lf 16107815056)) (node (node (lf 1351813) (lf 6789068428839538032652) (lf 1351813) (lf 1351813)) (lf 14832787653) (lf 9482761497348356702400) (lf 1080969474154692636))) (node (node (node (lf 1155085) (lf 12818513928) (lf 1155085) (lf 1155085)) (node (lf 16443187365) (lf 6936804515414115024916) (lf 16443187365) (lf 16443187365)) (lf 7852597349) (lf 3416479)) (node (node (lf 12282159239) (lf 111063492919370) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 93465468403754) (lf 68723570860077) (lf 68723570860077)) (lf 16443662515) (lf 123157785894970)) (node (node (lf 270363) (lf 1062942977795899400) (lf 270363) (lf 270363)) (node (lf 7047012361) (lf 8707809069770579001418) (lf 7047012361) (lf 7047012361)) (lf 68727329366077) (lf 864774695634173976)) (node (node (lf 1400875) (lf 6567806579146423091212) (lf 1400875) (lf 1400875)) (lf 48934106587159) (lf 3375389) (lf 123158187737132)))) (node (node (node (node (lf 1204359) (lf 1117015865104990262) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 9002839847275296391180) (lf 59926403915789) (lf 59926403915789)) (lf 9224371956933029609626) (lf 3326259)) (node (node (lf 13892706439) (lf 1062972117002059788) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 765702103586127908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577781927) (lf 117660831580246)) (node (node (lf 1269787) (lf 801717702841434120) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 8117450199120411656248) (lf 516143) (lf 516143)) (lf 7986667575) (lf 16107962531)) (node (node (lf 4362346525) (lf 1062952873400696840) (lf 4362346525) (lf 4362346525)) (lf 7315480645) (lf 1007727) (lf 123159127982104))) (node (node (node (lf 11074117765) (lf 16107962574) (lf 11074117765) (lf 11074117765)) (node (lf 1581201) (lf 891789697939456012) (lf 1581201) (lf 1581201)) (lf 778327) (lf 3277139)) (node (node (lf 1220629) (lf 909832139229970470) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 891802892078989348) (lf 12953526455) (lf 12953526455)) (lf 8389500973) (lf 89620667007004)) (node (node (lf 33537051025429) (lf 891794094777597960) (lf 33537051025429) (lf 33537051025429)) (node (lf 614467) (lf 945859282820808764) (lf 614467) (lf 614467)) (lf 66528305946681) (lf 105562780467244)) (node (node (lf 352291) (lf 115455700910088) (lf 352291) (lf 352291)) (lf 999912930287337614) (lf 9445859000902036996286) (lf 131951864676380))) (node (node (node (lf 5033271307) (lf 105013292728328) (lf 5033271307) (lf 5033271307)) (node (lf 12416606357) (lf 1062926485121990668) (lf 12416606357) (lf 12416606357)) (lf 1876163) (lf 3178869)) (node (node (lf 1286293) (lf 105015709335608) (lf 1286293) (lf 1286293)) (node (lf 103916399583387) (lf 6936804527508742930474) (lf 103916399583387) (lf 103916399583387)) (lf 16040714415) (lf 16107462700)) (node (node (lf 121506840682645) (lf 990882084149297160) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 8707809066472044118084) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8255135803) (lf 16107962512)) (node (node (lf 56628003266567) (lf 8707529812508821061644) (lf 56628003266567) (lf 56628003266567)) (lf 14161584277) (lf 3293443) (lf 1117015863360159772))) (node (node (node (lf 86321394720901) (lf 14966128648) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443220117) (lf 846758099712180244) (lf 16443220117) (lf 16443220117)) (lf 7852564517) (lf 3359103)) (node (node (lf 48929945346069) (lf 115461539430482) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723839311901) (lf 7305793456577180106802) (lf 68723839311901) (lf 68723839311901)) (lf 16846315699) (lf 113262785462336)) (node (node (lf 1319067) (lf 909824986230177800) (lf 1319067) (lf 1319067)) (node (lf 7047159877) (lf 1098989367538286666) (lf 7047159877) (lf 7047159877)) (lf 114852675792889672121417788) (lf 1116976278525018136)) (node (node (lf 90068884478223274941366282) (lf 765688908372852748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 118211661586583) (lf 3490079) (lf 131955757334572)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150449853951027707962) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 846753701665669132) (lf 25841409253391) (lf 25841409253391)) (lf 6241869853) (lf 3359035)) (node (node (lf 87970662170764) (lf 105013293416468) (lf 87970662170764) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 828752497295687716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315742795) (lf 878287699444989976)) (node (node (lf 6107389979) (lf 891789696731021320) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 101162049798200) (lf 1564847) (lf 1564847)) (lf 16712130743) (lf 138553498820732)) (node (node (lf 12953329821) (lf 990899676335603720) (lf 12953329821) (lf 12953329821)) (lf 761925) (lf 2105591) (lf 9298122867041077215256))) (node (node (node (lf 1006706695) (lf 9298276023513268551766) (lf 1006706695) (lf 1006706695)) (node (lf 131954281660560) (lf 909804096448970764) (lf 131954281660560) (lf 131954281660560)) (lf 1827023) (lf 3424599)) (node (node (lf 1243008891726479364) (lf 105014501376038) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711688377) (lf 1062939679261392932) (lf 16711688377) (lf 16711688377)) (lf 1135039063399416036) (lf 963877533110681628)) (node (node (lf 51131384569877) (lf 81370839941128) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 1098981670956761148) (lf 1663171) (lf 1663171)) (lf 136905775554745) (lf 138548129792044)) (node (node (lf 1400995) (lf 120953259130888) (lf 1400995) (lf 1400995)) (lf 1728595) (lf 17249050873) (lf 1008906382558543900))) (node (node (node (lf 10403029131) (lf 105014769303560) (lf 10403029131) (lf 10403029131)) (node (lf 16443220147) (lf 7231862348601457147924) (lf 16443220147) (lf 16443220147)) (lf 1892547) (lf 3252619)) (node (node (lf 5838675991) (lf 891820491177246788) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 7231970447087142141994) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140753663541484) (lf 864786790463569966)) (node (node (lf 121508719730837) (lf 801734195516096520) (lf 121508719730837) (lf 121508719730837)) (node (lf 5973270597) (lf 8707854102468317904964) (lf 5973270597) (lf 5973270597)) (lf 16846315739) (lf 6715317487938654404632)) (node (node (lf 15503581351) (lf 7231862344203410636812) (lf 15503581351) (lf 15503581351)) (lf 16443285653) (lf 3178773) (lf 837765192095219756))) (node (node (node (lf 85771571798154) (lf 134148203995144) (lf 85771571798154) (lf 85771571798154)) (node (lf 1098981675520901268) (lf 909808495569223700) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 15906676901) (lf 3506559)) (node (node (lf 48932092846101) (lf 12818645080) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559227) (lf 7453376416366379712562) (lf 12953559227) (lf 12953559227)) (lf 1675405039932162148) (lf 1116999922857476160)) (node (node (lf 1826977) (lf 1098976173398310920) (lf 1826977) (lf 1826977)) (node (lf 729097) (lf 1099008059235991640) (lf 729097) (lf 729097)) (lf 141304224653533) (lf 6863008534118911098904)) (node (node (lf 1053944579064422562) (lf 9002776796880513089548) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1108007568553853078) (lf 3309861) (lf 136354475212844))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150449847353957941294) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 6936804511016068513804) (lf 24741897609229) (lf 24741897609229)) (lf 8120901657) (lf 3309867)) (node (node (lf 3154239495) (lf 860285394758287372) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796967) (lf 1062930883168501780) (lf 31339772796967) (lf 31339772796967)) (lf 7986815079) (lf 95668451541038)) (node (node (lf 84628054252200188107194376) (lf 122610311299164) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980123837) (lf 7453331383668640809016) (lf 16980123837) (lf 16980123837)) (lf 2040053) (lf 981902379597906006)) (node (node (lf 1237135) (lf 990893079265738760) (lf 1237135) (lf 1237135)) (lf 1053955576127045770) (lf 9445872513900345131228) (lf 1008908581313396760))) (node (node (node (lf 4630585349) (lf 1135039059975962682) (lf 4630585349) (lf 4630585349)) (node (lf 11745419407) (lf 7453367388276404027404) (lf 11745419407) (lf 11745419407)) (lf 16980353243) (lf 3375425)) (node (node (lf 5570453523) (lf 105014367158308) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 7453331372673524531236) (lf 1515577) (lf 1515577)) (lf 15906726091) (lf 963859940656201752)) (node (node (lf 14698127515) (lf 1098955282677071880) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 7748515319844572790844) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577650871) (lf 819738704729260056)) (node (node (lf 12953329809) (lf 108857557303304) (lf 12953329809) (lf 12953329809)) (lf 892941) (lf 2056431) (lf 1135030261601239064))) (node (node (node (lf 11208351879) (lf 138554573062268) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357025861650) (lf 8707809035685718540300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 140752589668512) (lf 3162467)) (node (node (lf 1220755) (lf 105014769680426) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 6789167522324991524902) (lf 1531963) (lf 1531963)) (lf 7449927727) (lf 100066497314860)) (node (node (lf 85837127663781805736280076) (lf 801730896981164040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 7453376426261984362564) (lf 1630279) (lf 1630279)) (lf 136905708437688) (lf 123158188392512)) (node (node (lf 10773348923200854310916) (lf 1099008059235991560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16309215443) (lf 17249018081) (lf 1080966175619760156))) (node (node (node (lf 11476885643) (lf 111063492804616) (lf 11476885643) (lf 11476885643)) (node (lf 12685090965) (lf 765693306419363860) (lf 12685090965) (lf 12685090965)) (lf 1990851) (lf 3187075)) (node (node (lf 14429659287) (lf 108864469663814) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 882798992432857130) (lf 35738222026781) (lf 35738222026781)) (lf 7718199347) (lf 864793393975787578)) (node (node (lf 8117414157133615939724) (lf 909820588183601160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581641) (lf 1062958370959065158) (lf 581641) (lf 581641)) (lf 2072701) (lf 9297861658262689251352)) (node (node (lf 1515687) (lf 6936723446222775697420) (lf 1515687) (lf 1515687)) (lf 134155184144532) (lf 3424537) (lf 1135007169977434156)))) (node (node (node (node (lf 1335429) (lf 9297996782744185028662) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 8117396131735627300876) (lf 59926403964941) (lf 59926403964941)) (lf 9224371956933029675210) (lf 3162419)) (node (node (lf 11745222795) (lf 105012756414476) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 7231889378995314442276) (lf 30239992635415) (lf 30239992635415)) (lf 16040911047) (lf 107215269789760)) (node (node (lf 101165338640532) (lf 666609712007053320) (lf 101165338640532) (lf 101165338640532)) (node (lf 532543) (lf 8707709980683172020280) (lf 532543) (lf 532543)) (lf 8121147479) (lf 1135024766928781398)) (node (node (lf 8191210140627507527822) (lf 103359999082504) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 893003) (lf 9445872510601273245884) (lf 1008911879848329240))) (node (node (node (lf 4630683653) (lf 1135030264285593664) (lf 4630683653) (lf 4630683653)) (node (lf 1581231) (lf 882782499758440460) (lf 1581231) (lf 1581231)) (lf 16980353181) (lf 3522881)) (node (node (lf 12013723795) (lf 860288695038050342) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 8707709969688055742500) (lf 66524816023577) (lf 66524816023577)) (lf 16846250155) (lf 131954482806808)) (node (node (lf 14698373275) (lf 828743699054886920) (lf 14698373275) (lf 14698373275)) (node (lf 17248559293) (lf 7453376421863937851452) (lf 17248559293) (lf 17248559293)) (lf 70926621122617) (lf 131951597060120)) (node (node (lf 1335331) (lf 111056580591624) (lf 1335331) (lf 1335331)) (lf 131405532717255) (lf 2023615) (lf 837755296490553372))) (node (node (node (lf 13356032135) (lf 12818571352) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 1098955282677694476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892581) (lf 3342691)) (node (node (lf 10268876933) (lf 105015306682418) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 1062940778773020710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943823) (lf 105557613084716)) (node (node (lf 121506572230805) (lf 891802890870751240) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486173319) (lf 7748542345840383574084) (lf 127007486173319) (lf 127007486173319)) (lf 8389615707) (lf 131955757809750)) (node (node (lf 1876133) (lf 7231790286609372577804) (lf 1876133) (lf 1876133)) (lf 16443482323) (lf 3162371) (lf 9150449837458353291292))) (node (node (node (lf 1946263563) (lf 14965997576) (lf 1946263563) (lf 1946263563)) (node (lf 16443187349) (lf 828743701202665492) (lf 16443187349) (lf 16443187349)) (lf 7047258149) (lf 3441021)) (node (node (lf 14429642887) (lf 111063493050442) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1062942977796276266) (lf 68723570860061) (lf 68723570860061)) (lf 16577880275) (lf 123158390063162)) (node (node (lf 270359) (lf 1098971775351734280) (lf 270359) (lf 270359)) (node (lf 729157) (lf 111057654448202) (lf 729157) (lf 729157)) (lf 68727329235005) (lf 963853888912719896)) (node (node (lf 32438747504683) (lf 6789167508031340363788) (lf 32438747504683) (lf 32438747504683)) (lf 103367511432038939215151174) (lf 3490077) (lf 131954280759340)))) (node (node (node (node (lf 1204363) (lf 9298276005921082507318) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 7231970430594467725324) (lf 59927477723149) (lf 59927477723149)) (lf 9224371956382669815962) (lf 3359031)) (node (node (lf 13892968591) (lf 1098983321835044876) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 8707628904894762926116) (lf 100617327796375) (lf 100617327796375)) (lf 15503777959) (lf 15033720976)) (node (node (lf 3959660571) (lf 828739301008310280) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 8707746009480191049784) (lf 1581247) (lf 1581247)) (lf 16712130803) (lf 16107962563)) (node (node (lf 4362346521) (lf 1098981670956531720) (lf 4362346521) (lf 4362346521)) (lf 5033730061) (lf 909407) (lf 131955221004312))) (node (node (node (lf 13221601413) (lf 9150566962934502342742) (lf 13221601413) (lf 13221601413)) (node (lf 1974465) (lf 891789699013197836) (lf 1974465) (lf 1974465)) (lf 1843423) (lf 3293523)) (node (node (lf 10182728842672787832836) (lf 945860936248999974) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719513) (lf 891802893152731172) (lf 106115288719513) (lf 106115288719513)) (lf 139104396091627) (lf 837759151358033948)) (node (node (lf 18143888187405) (lf 909808493555515400) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 990895278289256508) (lf 680003) (lf 680003)) (lf 66527500640313) (lf 13825605676)) (node (node (lf 417827) (lf 6980042760) (lf 417827) (lf 417827)) (lf 1071978770998050958) (lf 8658067577) (lf 1116978477548273692))) (node (node (node (lf 2885902347) (lf 81370235961352) (lf 2885902347) (lf 2885902347)) (node (lf 16443187379) (lf 1098955282677825548) (lf 16443187379) (lf 16443187379)) (lf 1876131) (lf 3277173)) (node (node (lf 1220741) (lf 1098983324787834936) (lf 1220741) (lf 1220741)) (node (lf 138001394393259) (lf 828755795830571050) (lf 138001394393259) (lf 138001394393259)) (lf 8855513644349823500462) (lf 136350381572140)) (node (node (lf 103914654638221) (lf 90166933094408) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575395639430) (lf 107759119564868) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980599027) (lf 136354475409528)) (node (node (lf 10847144907794593103878) (lf 6272631652368769122316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16443482309) (lf 3326211) (lf 1135030261869674524))) (node (node (node (lf 702640716170477700) (lf 129755190755336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443023509) (lf 846758100785922068) (lf 16443023509) (lf 16443023509)) (lf 6778560549) (lf 3383707)) (node (node (lf 18143619751945) (lf 115461539561554) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570745373) (lf 7453367409167124955186) (lf 68723570745373) (lf 68723570745373)) (lf 16309182643) (lf 123158390112320)) (node (node (lf 1319063) (lf 97862440861704) (lf 1319063) (lf 1319063)) (node (lf 5973254153) (lf 990907372917162066) (lf 5973254153) (lf 5973254153)) (lf 139105067245805) (lf 1134990677302935576)) (node (node (lf 90068884532266470469812234) (lf 8117333081340843999244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1108007568553951430) (lf 3522847) (lf 1117010363385823276)))) (node (node (node (node (lf 1089541) (lf 9298023806540972556346) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 8117414146134136815628) (lf 61026049810471) (lf 61026049810471)) (lf 68725718605853) (lf 3391803)) (node (node (lf 1812111379) (lf 122605479460884) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 828752498369429540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315742763) (lf 89620398571544)) (node (node (lf 85232590957988797898440714) (lf 76971719622664) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1581121) (lf 990893080071340088) (lf 1581121) (lf 1581121)) (lf 16577880279) (lf 138553499082876)) (node (node (lf 15100813469) (lf 107759119400968) (lf 15100813469) (lf 15100813469)) (lf 892997) (lf 2105583) (lf 1008926173499703320))) (node (node (node (lf 2617319431) (lf 131956429504602) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 8117477196528920117260) (lf 1466419) (lf 1466419)) (lf 140752589668572) (lf 3490139)) (node (node (lf 1243008891927830532) (lf 1062954526560845862) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1515673) (lf 1098968476817227812) (lf 1515673) (lf 1515673)) (lf 131957302051044) (lf 123156242333724)) (node (node (lf 51131384569869) (lf 1062930883167813640) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 990895279094595644) (lf 1728707) (lf 1728707)) (lf 141303956283577) (lf 123156980432942)) (node (node (lf 1466531) (lf 1062970465587003400) (lf 1466531) (lf 1466531)) (lf 12470404365078690807826) (lf 17249050865) (lf 1080963976596471836))) (node (node (node (lf 11476770955) (lf 105015306240008) (lf 11476770955) (lf 11476770955)) (node (lf 12013838485) (lf 738671708655091732) (lf 12013838485) (lf 12013838485)) (lf 1892515) (lf 3424633)) (node (node (lf 3691175943) (lf 1004413780731969604) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150619963546) (lf 846770194340085802) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990771) (lf 123156980588590)) (node (node (lf 121508719730829) (lf 828755793682972680) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047012421) (lf 1062957271447568452) (lf 7047012421) (lf 7047012421)) (lf 16846315707) (lf 7084252369413516525592)) (node (node (lf 12282290311) (lf 738667310608580620) (lf 12282290311) (lf 12282290311)) (lf 134155184259268) (lf 3277077) (lf 864786790262095916))) (node (node (node (lf 85771370446980) (lf 134155384815624) (lf 85771370446980) (lf 85771370446980)) (node (lf 1098979476094877844) (lf 990873288056700948) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 16443547845) (lf 10939924547)) (node (node (lf 48932092846089) (lf 14966128728) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115557187741) (lf 7748524321546269409330) (lf 106115557187741) (lf 106115557187741)) (lf 1675407238955417700) (lf 1135012670153392192)) (node (node (lf 1269911) (lf 882806686598234120) (lf 1269911) (lf 1269911)) (node (lf 860169) (lf 1062970465587101788) (lf 860169) (lf 860169)) (lf 141304224653501) (lf 1008906382290108440)) (node (node (lf 1053937981793255562) (lf 7231925394598193938444) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9076798001593970114710) (lf 3326245) (lf 138553498501164))))))
set_option maxRecDepth 524288 in
private def p16251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153c0b983ed08152f7e0d4844297bb08e42604bdb864e051c5cec5ef0c5918c62aa8630824701d45ce41218242048c00e40c5824203140b24bd98a3e16d25ebc55f05ba13c627885b497ab158c16f4bd38b9e2f462fc81c6888717042214bcf822e0b9c0a34ba785ea2e9a5e6c1170aa20b425e5c5c908892f2625481fc978f172458e4bc58b722f0e19385750c9e18a25d7c1ef05a110b62e0842c9757061c08446738aca105a2f8c5f10ce52ea64fa821515dd2e9e2dc8326974b125c1ab4b9b830202725cac119083e153c2064b8b833e10ac220467d8332032c0b1467b825e159420a466d83520e1a216c42d0cd919e6030807e8b23164419346778352111233ac1a9088519b60cf84448ba319342e845eb8baa17aa324c1730c910f461e88b888cd7133426e46678a9e18c229dc4050a7519860118ba48caf11c45ca465388ea2e42221c4370885194621b8baa8c8b0c3c5d4464383622eba31fc215174d18c62198b9a865300b45c541c9836207220e1c1b103850c4e187832884430c5411041f7836a07da0fac1b503e90a56189829483af06cc0eb41c583620712123c1b7048d0c96187832486470c3c1914321861e0c821e0c33707810efe19b83be881b10cc20645db8c62176a317c6310c5d05ce32281728bdf19142f746258c8a18fa003c625000d17fe31285fe8c2b189430a45d58c86175231bc6430c6d175e32985d68c7b198431e464f8cda19aa30fc66d0c3d182633686088c8f19dc32345d98cee176231dc6770c75187633b861c8c2f19dc30b464d8ca2195a311c6510c4517d633385f4823f199c08f45cf8cce173a319c6670c65166633d85988c9719e42cc46498cfa1662323c6750b311136325844c8bef192422645f58c8e11322f9c64f089917ae326844c82e717d40b945db8bee05ca2ecc5f302e5047e2f5811e808b176402245d78bb60112003c5d7000d17562ea80068ba3174400345cf8b9e001a167c311059d0b4618882d0881710cc20543ef886a0fba1f8c43507e10f0e19b83c293230c644c84447886e111a5d9c31717652ed618c8bb483470aec0d14b9f867a2e7a1e4c33d0791072e23981ca963b067c58e411d862204720b5c33902d517a619c85e8856f10e415b422d863a08b21ddc43d077507ee0de81fa83ff06f40ff41fd837a07f21a2c3390689103e21c840e870b0cf41c24383867a0e0a1dac43d07690ece21e83b2877310f41dc429f86360a7a151c31b05450a9618d82a485c30c6417042db86320b6a16cc31905b1078e0dd81e2840306f4100422b80c608aa1e5c33f07950d5e19d835687ff10ec1ff43fd88760ff21fdc43b07f50a7618d829c85430c6c150424f837e093a101c1bd04050d6619d835886ab0cec1aa435186760d421a9c33b06a50e2619e838887ef10ec1fb43f988760fe2198c3170661105e21c8416882710e420944118872104220ac4390829110621b8440887f10dc21f4445886e111256bc1bd15ad2e2621d8b88971f0c6c5c745e78cc2179a30cc6610c31011e023818e9783178432c4bbf896e12e42344bbd837e156c2ab824e8127024c047801c888710a42214bb7832a0b9c08b81448be318c42f849918ab60b6a49dc4cb099211a232fc6610cbd243e4c8893b027a04fc487493b927604e449049919262246409d89908f9f0cfc19c83e48f932edc3e787c905ca1eda5ddc7910f120b943ba4bb7976e1fc417387ea977300cc2c742dd86320b725c9c17f021112565c9819902fe0592248c495092216d2122c1b704892ede17582f110392ed62ad82dc9767170c19841a3862e068c183833085bf0c6416f4bb18632156c16f4ad7896201ac1004a65836a014c0fb44478b92111a395c4010e55257e4af8a6501f62b5a5d7c0a3005a2e2c5d6c6630175178632185e08bc718942f145cb862e172c0d583309757172c2224ba98b720c925d3c473093e06d402981cb03ea180c2fc4ba38b962e8a5d2c0fb0175183e333860e974710dc0d5844697430684089c08d0139043e087817702250a4e1898292973f01841c24b9d887603ac00e8121031d182e33b860a8ab305ec0c6809c810315642ab846880fb01f400580809737046420643b7887a025c1db43c980c20e2215bc55d0792104a088c0e503460adc088411d8aaa04741674b998632158c26485b4963b10dc2158442930b10e418c85650b6905ae01c834482d305a40ba816a839311bc0e4454b930a2c722a3c54b0b3a151a5cbc1b1039126161bf8984972b15ac27f41cb836200ac10a81ca972706640864b918ada13fa2e9c5d30cae13fa5c7c52701e20a825c6c0a301792e2e23a81ca9713149c07883fa970f0cdc27080a307852e1605e86638bf6177e32885de8bd300dc1a2453b81ba143c082853b0bd21914331458f80be01da1c3c437088d02ae19e84b100d60e1a054c0ab0152063a1dbc4d5076d16362c6859b0b1d197621e83b68c07199c30146358ba618d2308c1e91421180633386008c0b1844262c65d0c0903ae07580ef00391306262845109812c6e07680e9003919a630e86770cd10c9e1878326845706ec11581fa96272e1458d83ab16252e161cd8397162d2ca65c28b2906f62caa5c2c37306e2264a0e3c1b1038d2e0e023804b031d00865c18b85004200944e44b85970624a4015890e9707008c014802d1221) (ReplayFast.packedGroup 6 0x7ce056839d117503de2ff8b96815b02b4459803d11320e841c58883116a00cc0ad8678815b00f41ec8898807b14bc07b85f90c1e17ec326877b114200b42fe85e1017a02ec0f9803d015a230201ec03d032a0a2c27f84fd05ea16e415788b1064a22bc31582510c3222b45fc8244815b1dec450802d0a5e02b445d80f70bfa178405d80bd0bf2183c01e88b901fa22bc1348257116222b4173824709ce0f3c45b41f38ef6228405688bb08ee11d445983d7118102b63bd88a1005a02b44608475172e02b4460828b0ef6228423a852f005a17f42fd85e10c9a0b32056c52f0ef62284016885b01ee17f42f080bd017604f407c80ac81ef1dec450802d01ee1dec450846f117903de3bd8b97114102b64588269115d00f63bd88a1117a11bc01e80ad005a14bc0e385fd0bc203dc45881f3118209a445785ed01750b3605e84ff0ace186a165c53109f907ce145877b114222f4237803d015a00b40e385fb0c9a13f429888b883e304c424e40f7807a0c6418b87e90ef6228445e846f007a02b401681c70bfa178429780bd01ee23043bd88a1117a11bc01e80ad005a071c2fe82ef0c0903de171877b114222f4237803d015a00b40e385fb0c9a17f42f080b506320c5c27c828b050213dc45b8b8d09fe0bbc3f440df8bf6193427d403d917a0c642d185af063a0c5c3d68701116222a401e889904ce09d445788c10a8614cc40e81ef100d00f6297877b114200b438088a90f5a22c445e846f03622134186831d062e216c5cb85f90c1e1df41348251118222b41458247048a0b2c16681f103de07cc36e82bf058217d42e78779100e1214243803d01be03dc29686488efb1dec0f547018ef622843d78c211821186e0988319062e04f418588b08c0b17843bd88a1005a14bc05e80bb032606c44268319061a0c6c18e83170a0e142c4198701103e204c4048bf9022e036c30d8173010e02142ea45ed81fa22e2145c4e3051622b2297c0a3014222dc45684f786320c6c059c0b309ee093a26fc4a7097512762b3830a85170c6418d84df09c2093c05988b6815b226430288bf015a1e2444140ad9132181445f849d015a096c45682751182138c3bd88a104ce22bc171884d0b520c642d1830d063616bc18e831700da05643d7830b1152161c10484190fbe1b3c3f487e30f620b34165828b029217b429785450fe114be23a81b10a5e191c0e284c717fd1816056825b115a09d446084e30ef6228423a8319062e1ee43028c211152081c44181590616159c2e9c5d3172d18163dc80ad04ea23043bd88a108ea071c2fd864d04b622b42718319062e13fc2b380d5061502b63bd88a106320c6c45887ad0c0a22b412a8263015a22bc460824f08ea137c3dc81c70bf619343be84fc8f731dec450802510b51df629a88b88ba7174c2fd460591621eb43be449d893e127445440018002000c0fb8605048d1eb63bd88a104260814611477d91621df418c831711061fa445882c911521e2461088be8f130eb460d88ba8efb0c6418b87e90f5e303a3bdc7ad0f5e22a40f488af0632168c18d85af062e22f43bd889904ee097c13888c10a8622b445885330f920b2440680c9103a0aa45dd477b8f5a1ebc45481e9115e062418c817b06360c5c05a87b90ef6098413988ad11620b2442d810901f21df43b582ab05e62eec281878a8ef702d445e87ad0f5e22a40f488af03120c642d1817b0b5e0c7446085430a66216c08480f90ef61dd40f787888f7302d43d687af115207a44578189063205ec18e831710b6042407c87830ef207bc3b647af86320c7460c47ad83d222bc0c485a302f616bc18b87ad04e209cc44c88c10f5e22f42a1853310b6042407c87908f5f22f444187ad04e2226401482731182096445681e9115e11b460f47ad910607a4457831902f6060c18d83171162309c61282771132058409c87ad0f5e1ec415582e90f92140c3dc4c25910622c461381e9115e0c642d1817b03060c6c2d78317184a22640b081390f5a1ec415585430f9130964608883184e07a445785a30b5e22f42a1853306320c5c3e48c2501921dd2613c2170416308a612c31b062e1f963f882a90fc9308e45f88a918430c6418e8bc8983f138c0508c1f048a184c30785e10caa02ec15784fc983f0aac1548c1d81762f0427e4c1b87560f64459449d86320c7424d849d040601ac45a4c1980be07ea331c02d0176198c5cb4c1781fa02ea60ac5a30b5e1512609c64d0bf5304645f82151105303e16488a889eb185c31344f189ea13c2606c5510ae9302e01681c2981311fc2f44c078b3a0ff2602c12f0aca104a601c5bd0a021512328c089011600720d5c1ab0ca114562e38386852b1454071829498030bdc0f78bcc97ff17fc2f94bfd847e13e41404b2396461fea3c2c1190f092fee30e8bcc97f30ab406d851105292c8e25a8846907720ec5908535170120ee298853716451e6e3fe87a508021e6a3fec403080e20ea3b8c7fd080e1dc25fbc13d027e27421ffc0f107fd2fd62dc854f08362f0a5f9c319024a063a26ac12505bd025e26a80970771033e25481fe81830304067801c97e30f141fd4bef8a9e15d25f6c12502c917ae01f848b0bd52fae0cd811297d3067c5e54be7833e11025ebc31917ad2f960d4844097c7179c315831297c306a4223440b8b9210fa1f6c6250232)) (q (ReplayFast.packedGroup 6 0xa545e683f1043a123402181d6814b03d423a800709c20d0c01c801f001602940e385fb0c9a13f449c85311279029610a8207127e24ac25f806f846607fa022c00701ea002c01c80a3014e24b4037847509c20d0c00f8045038d01be108820712622134495404588ea17ec32684ff09fa011429a8938808b159c496892f008a130c49f40458ca60944498400781ea00e4003804501460e4449b404581ea001c270803b0072007c0048045125224dc0d8847500aa02942fc806e814b116424d83370c6617d42e783c107d20d24432406f8396071c49f8207095224aa022c0f5000e00ec022839112a1011607a8045036e126c270801f066e11d4403806f039621dc3be85f90bf604dc30786330bea1934123824507860f0427f84fd0aaa038c15684330ad2101408284e517f61792037c0f508ea01140db849b09c2007c19b806f0652190c2fc85fd0bf6183c31985f50bc2193412283c1171a13fc27e82ad01ee04dc2db84890a7501be00f80f508ea0114103806f1372181424e89c280df03d400384a90722259a022c0e1014a11d401d804500de126c270801f066e18e432d85f3078213f407b8349090a2e5a07bc00908b20fa41ab89ad0952259410389a7080a190a070c01f014a11d407b40a580761164270801f128e038431c85e3103e0292070c03b00120f041df895280df06c40da895909522512022c007007601140d8839b12a10116238849b09c20cdc03780450be901be00f84710f5a00ec2ee85f900de251c052c94b04a202ec070894880df08541944045803e001c22c84e10076002419b863307820fa41ab806f008a173a037c05512a201bc43b404586920e6c4d240078936138401d8039003e002419b84a70962001c11f80a5125225644a280a308e2083c0da80530f5a112c4a58a6503ea09444a4811d008a17d208ec03b007224a400f85dd0176038607e8952808b0cdc31985cf07860f04070808703aa0d2408e861f00890296003823f003e00e425884a70936138419b81b108ea131422680a3014a17e42fd885710a624fc49586030bea193410a86530c7e299427f84fd098e15442db850d0c96187c16740078072001c26280a7014624b2262c4750012007c27084a7096211342fd864d09fa13fc2db81b109360cdc2fc85f50c6611641e183c108660fa42a78357098a13944b283eb12d1139628981b100a618fc2e78315098e038404381d50692175c2cc44c592da26b402983490b9d11360e581c7050b081c4b640078012007c01c803b0962129c22c849b09c20cdc4948959128a251c0518471041e06d4029844b03ea086c4a983bf078218e431a8615000e113412281d5050a078c4a143bf87d20fac1df444b88b2126c19b8607098a18dc2ea85f707820fa41a483bf86ae253a07ac03b003e256c1df89c7042a11cc5e886330c06007c01c8941014600ec4ad83bf138e11cc4038997072226cc0d8887910fa002c19b88770efa04dc099813b137603d407e898d08960e24258896f00a61e2431f85cf010e05cc2ed86210c82139431883c288971024380825112f90efe1c889b30076256c0d880391282028c43c887d0686007c0058337077a129c1c484090fe2180c31983c30e020efc225844912fa201c4cb885b110625bc0298a6503ea173c04380e1138a20242fe85e1017a04dc09981730c4213923f8c03b12b600e44a080a30686007c2fc85dd017a04ec4e087f10385139627284e7059d220e10a8207138e25bc254884c900f08444034877970a072a432c3571269218610881c690b712a440e8c05040121361698200903b161440e481f82722e3240ec4a90985203625484be8fe3081c3f884a912dd202623781c6900f04e45c281c68fe308442618585132d1ee625883888f63122c01f81d68f5b156409c86590bc22e323c4c49f041e29923becbad03951dee07d89b087ff149c1ff4729814e091c39481c68ef3101c3ea47298c1e17e2393c19517b507c62fe85fb0bc2193405e81f109fd1c0605384e70785001600282468ccb129c261462f8b7614e4332862f0625005e006801700f51b76006801700f11926006801700fd186e2c284c28ab313845c8435f86be1564470460581ee196a2f6c45308c2130a2acc37310e50f3e29984fc86bf0dc41bf886086670c7418b823c80030b2400042cd855a0abc3f140ad88b2130a01ec1fd015a07ea00ac015007a0ccc47082cd06be23a21b0c44f08b212fa199c03d002a0b34199435f86c221ca199c33311ba0db44304333859a0d7c1bc8864840712c40358202802b00f416683cf08d6120423f847b063a0c6c22781e306321144009820308a6005412783330ab223f41b688e6866721ec43b886510e6216442e885f093e0ccc24481b10412138c2fa85f903891566166855910ca0da44394559859a0dac47488a3119623ac01284e30a6213f460981c8879f0f3c01e452f814212745e08660893b11b424e452d8e4e0aac394449d89c60b2a243c475121912162fc85fd0b9e178403780bc88ef17542fe43cf831a16cc16683b90b4605ec1a280370ab20e1c3a542cd86360c74145c497009e078a0f9c1f30516240c29988fc851714dc29a890c83e7234446a853111ad02b622c801303c500f62d48183007a226405688bb03e622cc1d183a5071a22fc44188b500c2129c1c483d50825) (ReplayFast.packedGroup 6 0x162c20c82390266050e31685ef052e1fec03887d2826716ec3e083130c56186411c809d02ea2ec45da81ed047e1efc31486090ff60bc40388218808f128c11c84bf039e011c15382ab055e026c33a823109ae023423d850908a61dfc0a1858507ce16cc2d385b104b600cc0548b8f00fe17641ef8061082a0f2a023c09b094608c414a86750f8208e425f84d7011a11ec28482a5039e114c22781330b0a011c159854b0f3613d41f34047813608c402383e68787143c1f7404784ce00cc0f585d9008d0a5e3e983c3104504ce0998143856618540f5827b00660a5c3be807e8267169c2cf858b083216ec189862d0bde18ac30c85e700da04cc3098991050202d4019807f0efa03643de87630786050c20387848ec7186c3b147bd82021e8a309c5a7047e184c16f81150f7a1fec17881468f7b1d8426287bc8ceb167c33a47bf8ec613143df47c1832e06543b047b38f660ba417a87c48f67209417387d685531f0415487648c27184c1274749849e0a023a2cbf108611b961df88148d631b9435847418f560aa440b473181aa05a2025c63f0f35011e2d985b10096011c0f140e581ca012a394c2490e520b72296c7310a5a0abc15687408e631d2439882a90e8901461a680508f5b28d41b68a4a8ebb05dc15146fd8ebe0aac3ae46a18d460aac35046e58dfa0aa437246138b6616c4057861285df1f2c40c82ef105d04ce2d3859f084e04ca3d3c8450f46101441c4359891e0d621dac08d076912562dd882a8097012c24a47a58f4a0dfc1b289a68f4b26dc1b38b6489af113c26b479f90621f34177881a8c7f190c31f479d8f1e064c3e547958e361e26200870889af114426b44958b66169c2d8859f09291df62d985b10ed3017402d818e809301241aa44ad895a07fa033c067031d125624881e28193032415f8494829b053403f404584920114394c17f05410b2e00482ca8e030de448f46e3895a07f2354c4010f391a8e35182ad0dc51a9e06882bf021d19c60bb84448cdf142c30b412b825607fa329c4a3097d112e269844a849b093416e464b8f6a0bd440146458022006c03f4643867e0cec1fb42cd859a1f92320c15300fd18fe07583fc8c770694223463780e20f0a31ac06303fd18c620388408be3153c08c85730be20512282c2f50f650a96160850481e303c4152461f82ea104a30dc4071089185e217858a8c2b0acc14144c581b61312309c0b1031d181e20187f68c0b2c4c5098a09072a282a2fbc37f15c505be07882a2829705dc1c34149832a0bd43224107829205b40a54103820e05bc08145f5814219822f2c30100fd178e590898b06f22c5a2edc12f05c10c962dd81970649176602e815100fd13d612d8b8e864b2fe427a83248baf0aac3b445058b3e16ac28285428bab008c4a645b782be01f22ccc42f00f915a62998b7c8aab017c03d453b85be1354095807e8a27139c394450d80561df21e7c46d079d13f623887ac89cb00a440f448581da1212267c195174d0ca60d883288347170c0d144c7806e19e2262c5110525126e093841286b70d6c1b9836716910d6e4d3835b13351236024818e890b077c1514481890a12342408365133d1236246848586e61212246c481133112261b38ab6890b0dfc1b38b4a89030dc41ad89aa889b1a9c35484688897133c234440d8b7a15021f8c19d06610fa62838546878706545e743bf85560aa43d2424589c609121a4c05f044607ea1a1c5010a810cde0168806865700b45cb43118146305a165c01300fd0a5602f81fe848f11ec2f441f589020d120ebc05f00fd075606a807c839708e425e41b789c213f209bc0f711f60e0443840f7826e238c07b838b11e104de09b889307220e9c0db4137887210f45cf88f1071a241c43a813707b223fc07d889e836f23c4071890a815b113c05641b586560c2a09bc137036a034444f41b5816a04dc0c5817d021504de21b843d0f2904ce285858a823b10743cf41058ec21e7c20f87a681ef10e421e8b9f01c6224c1d5890a81eb23fc1bf886e81c710e421e80e1894e0e0a06ec5b90a9e2f0a052c04f174901161818bb4808717142a4404182ea2e6a003c04101ea001c01d8043074e2562021c0430cb200ec270895312ae11b41654043807600e44948343003e178440f8b8d129604ec30d89548083001c07a8045014a010423a84e1003e002c0e585f90bfa17ec319864d078613f420480bb07120e6c4d74041803e011407a8475014a201c0d884e1066e010c19486430bf217f42fd86330bc219341e183c1171a13fc27e843301ba04dc099813b0b6e153c05d850f0aea19bc338863d0c4a0fc420680550baa010443581728087010c00f804501ea11d40528807000e13841a1800b01c611d42fe865909fe159c261844d109a2652053c1a90a29010e00f804501ea11d4052800709c20d0c01c800b0086085410380a701c213f432c80e38bc201c45c640e188ea201c27083bd07c602ec2fe86130cb213fc2b380e10986091c22682c7040103864b8897b103a257205dc5e10c6e02ec20283c0814f25dc4b48201058e091c307865509fe159c26189b88087007c23a88070362138419486430bf217f42fd86010c1e18cc2f0864d07860f045c684ff09fa10cc06e81370266153c2db850f080a25dc123824506220ab408285e50c2e187431d85d90c8e))) (q (q (ReplayFast.packedGroup 6 0x168c13b8545120607c446c85a906320c6c18b88f90b1615bc40b8813101e0abc173878101921f0a09ac057114a07c446c831902f6060c18e889b026a23e40b2813d03a6231c10187af11da0e6444741d3802a062418c818d02f6060c18d82c90f760a1c0f48518826b015c45281f1047e027c08fc1e904f9046e1eb8280813f0f5c1af405786320c7402b88c71842080c3d7890111da0e6c447405783e2236412280150366213c0c48319031a0c340bd818306360c7418b82c90d961fa43ee87e1043a087c1478291050e074c28c82bf058221b43b588fd0fd600940cb81c90b7617e4189862b0c5a189c2f381730c8e040402b811b026a027c2a9811e848b084c1028861120107c60c4818d02f6060c12288a503e209d41338519079e240413282150412223c3d788c6879f0914452817b030606240c681f104ce146413a82651842231c1af8207048e223a132c5af0b46151418d831701a20aa20f8c35f03e2223c132890108f60f3c19a88ed094e130c2c283a511f10f3e0f8888f048a229413289011842231c103805311360284016801508ee21b2132c1f1074e223a0f8c89b01420914452802d06320c5c13283cf04d2240c271832908ea07c21e7c23f031206340bd818306360c5c28c810d04fe141c1544265848a22941af87af118e08241238900848b00540c4818d02f6060c139827104ca240c44d851909c6028414382450c1e19541e788fc90cb03e443648619842231a42dc43b17b1215e278824e8e4f01c4393485389c2028c60e484d88ea21822c9c17f05b90b3e2dc8119083e1c9a126c593059d019e2af824c80c707ec03180668207040c0cb8be29063092c1c54825874a0e8c518482388de071240fc3a1074e2d7a40ec4a70711206e2328457098520564f2820513f50b361cf881485530aa41664819874e0e7c51546138c2629341c88b708fbf200425a884a8497118c22a84ba83eb092c14e403b807607d2367c01503660c7418b86cf0fbe074c2e742a9863e0aa240ac3a1073a294a396c1970e59137e23d84de825b11040ba83d3025910962128be6825b104c2cd843e825304b409443b187660ec432e4809981600b40508bac900f04bc2b282dc882f05ec2224129825200721d8c1810762105a3bfc5c10efd19ce09786728abb15742b084688fef133432e44f588ea15bc27a47f1811a0ee23f2c4d90b691f6621383888f9b2f7c26047c582be131a3e0c061006601ea3dfc06100f5016e02d80610cb91ef62e4866a8237180c02b81f70236173a3dcc6e3040619723c3c06b0f71013e02787868f67146c2a1479d9706078a3c3c49706a913ce27984ef0b691e1623d83448cd319a416844e989d613a42da451991a623440c745178a32145c234477f885210fa26ac30109a91df624985b48ec713b412746fd841a2ab2206c2b90b950696285858c817f140420640b9834a1452001c0bf000602e223bc1b1007e11dc0e146e58146028457c455b85d21f62177c7b305dd1566238855889fb00a427e42a58ab60a92262c2ad098905be293816e87db10cc1f640bb814602ea2c1c2790b0609fa30bc5850b020a0a1c5c38b073e185a358c215151507b625581ec8c2f0e3c1d38a2689571ac430b438389560e0a20acac1082a29521c5c38b07220e845a9438b94620e2c52146b1842e083410989d68c2f185c4ed820913e1185e10a86168d4705fc20945d78bae081410889f28d43152c30ac36f06fa25fa1fec3fd0c2919d60d481128cdf2a7c1048ad88c632a84509820715b5185e10782171519135e30b84d687fb0ff4548820f13bd185e1078215128918565778a4d040e2af2309c3a7071e28f22ebca8f041627722d8ca1d1552081c56f4587954a0e5c553450989c613fa27ac4e109fd0426084896306e225aa084c37f0211135e4898209122110561038af0850b2494142895887fb08245d443ef94be03e454e43d195662ba41028b2c8797081459d43bf805a24ca1a1c473172d0c9e3e0879c859b0b343b640458b3e16ac1a186a7008907360dc81cd00390aa616685d70ee90a9618182de8287050c15442979442085455641ed94462b941038aae82870abc37e411d801e006403f4045808a169c2cf811d0a16161a08ec675047208d408e882b008a08e433a84190b4e167c285858905c60c0c0f68239028507b63e088450b760c9a0d0c3bf0dca0abc3bf412b82561ac2099c3fd0f3504ae35082af0d45047618485a70b3e19ba084c37315cd01160228239046a19d441540458472011418484a3097e14242d3859f0c2d03964c8812b17690336525837f123d011e0bb81870139011611c8231094612fc0e784d7008a06845d082bf03d60394084877d019a01fa022c4a3047212fc1528675108a011c33a82310472128c25f84d7011a11ec28484b30b5601142c2811d054e0abc155877f02660a840bb809c8267096c1f3411d808a1424152823903da04cc3cd83e707be099c1e28297023a10743184297962a0dd458f41338a1204cc02241ed854a1d8c099c3e704ce152a022c5bb0f8214240e785a70b3e16ac2c5841902660a9c15782ab05061dfc05a80450ec20a5c19381ed0c590a5e17882e70ed507b62f78787176e1d82099c5a70b3e14242c582310472135c04682a5039e04cc15986150a960f443cd41338b761f0418985a70b3e) (ReplayFast.packedGroup 6 0x1a9c384842908560aec387402b8056039c08682bd0e1100ae073810d0e1200ac19c833f047e16041f280d10d5a101413585470e3504361ae80e7885208ec09580e7021a1a52095c23b025609f4161412b885208ec015833f067205141f2826b04e6172c136813108561154231833b067a0aec1ff812b09861812136c45508c60ce419d833d067e1c3c1ff83f904fa04ac0bb8605088e12ea0a2c4290056141c13681450e4a101c359414584e6172c098823b085210ac22a846306720cec19e833f05760ffc0958605028a12ea15dc46708aa118c22e844d0d7a0cac386427384e600ae19f8339072e0f9401582bb01a20fb21cbc02b047e160415ec46308aa130c11fc33906760cfc15e823f07760e6c1e08a28857b0cec19f82bd09460e5c52383eb14710aee015823b857608ea1e0c3eb14490eee19c833b067a0cfc258423f87560e5411f42bd86720cec19f8b5507d62d3215dc63b04b908ee214823a84bb097418984030d49097620186ae847f0cec19e833f14660fac51d423b86720cf4418402b867600ac321833f07f205dc2ce83870056052613e8149080e1c6a0a4c0e70d59051619d833f07f205dc223410d86720cf41e0402b8056043422a846306720cf412e410d86720cf42c2838a805700ac11d81308057043435e82bb0e1a0af4387832b005610640a2870708461c220a2c2f5032a16ec11f814502920a9c29a85f1016a09e20a2c11905ea065419c833d0c5a18a42f7864f028a051c5f780a10a1a161a195c2f5032a16ec20c82af0e120524211862d0c521c1c2f786250c9e04640a3866707362fba15ec2bb08521e5215dc10d0d7a00ac20c823b02620af415d870e857b08fc17a8339067e141c1f2827b016a0a9c0a28b9d02910aee214870880570cac15e802b0d7a04362158708805700ac15e844907761b04272810d0e3605fe06a85070f9d043620286ad0e3e032c0cc816102fe049408686ef05760ba409844e5857a112421786c089470cec19e833f0945112621584290892100c34e44a396da0fac5b1444986720cf431d8830857b0af420082bd06561e2422484290e1d112619c833d0ace1a541e0cbe110610af61958449057a1c34161c5c70cda1a5215ec3c1089200ac21482c30262172c25182f7057a1b62251c2bd0e490b0e20182c2878300ac1ddc3bb09460f02258cb4f07d62d1a251c39706720cec19f8b2707d62c92224c70506261c5a1f6c4030d590f0619d833f14320fac50d430f861e0fb41e0423b8e1608ec34a42c385ea1c94359850701a20b0c14143c18c5a133a1ddc33b067a0cfc59783eb16610cae195835d8c860cec19f83f9030e0cf42d583bb0e090cae321859d06760cfc0a583f8828b0cf419f8bb7028a1ba43398706828b065408c81448623153c2dc857284bb130c1c5425b974604c2015c02b04b60d8c12e833b067212c212ec33906760cf457b835d15f900ae3e783db04d2097419c833f094613941f584f5153227fc5358af300561b9418885dd0bbe18cc2fd83c108920caa27ac35d09cb0ce419d833d15fa12c657a83971401128e19c833b067e2be41ae8afe830b06142da4477842a2aa20d8c12505b101560d8802b00aa2f4a1e7c58109850d6e19c833b06b50e66124829f053a16942c9427386720cfc139827107c90d662a1824b8b4a1622098c6f702621c0c5ef868e82631bdc09886bb085604c435d8be90df504c62b3813104960c4c37a413182620ce419e864507150c4e19d833d04c90c360ba833085530ce419f80d507c10a4619c833f0a0e0f7a13ec51b0c85039e19d833f01ce0fe2132c4cd0765098e23c84be84bf15f42bc85b484a715ec056424585d2303210ec4a3094a16d20ffc79f03fe1f1c17a882683ff0b9c2ad41f7957614cc55f41f18ad22dea0e9c81f03a629520a1c39f0285074e40f839f145d050e1c78b50826b2a7c2988aa2800b0b2400281f681e313341ac40c9811a1fda05ec52701e1027e03584b103fd015e0fd80910f71014e1eb81648053015c46684f711ea00a447c805311b2027c44d825f04c6229448184f508ea196c2ff82450389027e0148057119a13dc05a809f114a09841f1409f80ae233427b88f5005223e402988d9027a028c01680bd0bbe17ec1228c0a80a7015c46684f70052097412d83e28053015c46684f711ea06240c6817b0306027c481802911b2096412d8251114a226c28c8475014621943314029813e240c02b88cd09ee23d41af8189031a168c0bd8183063616bc18b802900a624042b683d91136032445282530f5e14642a2810d118e083415440c989c204d2029c09f0052074c1af847b00ae233418c831b09861304230824f0472005a014c0c905c6027c4818057119a13dc47a835f031206342d1817b03060c6c2d78317111e07c448083d9113605840518029027213942ee85df0bf621344528253184214642a2810d118e050c10580530d9d07c604f890300ae233427b88f506be13f41ec889a81930d7c1eb80c903a7240c02b88cd09ee23d41af85a307b2226c2708567063216bc18b842f026a2294129854503e61f2209ac475005a174a064c0c906320c6c18b813510160bb43f1413586320c6c17482f30fc1032618c831b062e204c40782e50fcd015e1af813507b200540bd81830312063402b88a5026a09ac28c82870b5e)) (q (ReplayFast.packedGroup 6 0x45c00786210c5a16445d7400f850a02f4042808700da066434d83090d0606ac34581170d0a07bc183868d032a006400780770cfe0b8c0df81b9035e06f42f780db01b2275c4f68141016a00b405085830b9e27ec2fc834281b70a1405e8085010e05c403681990d360c1c34283090d0606ac345811703de1a340ca8019001e01dc33f82e3037206bc0de82a704d20acc19086890c5204043048241048603644eb8147028227f410c802d0ba2195a06cc1990d3601b4342830900e21a0a05ec06d03321a6c183868506121a0c0d5868b022e0a140f7868d032a0b8c18a823b017a0a9c15f82b306421a04344862701b6182c0b98597044102f603681990d360c2434181ab0d16045c183868504760a140f7868d032a0c540df81bb037a02f434480d9158a230c568828d02e503661428315037606f406c8173051e0a2456340d9837606f44558287118902f603681990d360c2434181ab0d16045c183868504761a340ca8285062a06fc0dd80bd053a1a4c06c843502e508ee14281ef00da0b8c3068621044216545d741998d32159c34881990d2d087e16083e88333206c3de40cb833219f40658b9283eb0f141fc41cd809a12320e5c0950039053602e814c8363108c222817717e1067e247877c802300442ae4129802204a2091c011024504860088120830b004428b4165802207320adc01108950516008865081830044060412f80222efa093c0111275020600880808237004458d40eb802203aa00ec011003904560088468820318ac31386190c3a0512074c48912ad03460c18184819303a40fa40938022086c142809280db0344064806d085a08e434b40d1819201b42168714811b023432e40c98202032406881b908ae11940de86b5023a0452080c0d10d0503260df81bd00da264406880c905261ae2068c1bf037a01b44c882850032003c06881010d0a0af4345807703de01c44f84101820208e436a410180da047406881bf037a26440dc845708ca04043738293022b09f40f640d1863e08d40df81bd00da264414286850d1607bc06840c9881a1b4c06481bf037a01b44c8828503de1bb2064c6d3037e06f403689910dda1afc064811d020306f417582390372115c23284bf03d9032606486bf01a306fc0dd81bd05d62b24569868d056a1a24143823a8193003c00c8077037e06f40368991052627c403886be80db01b40b28101037206f408e82c280db0a14080806d03de05940de881b01a22b92036c0c900da049c20d86eb084a1bb2064c127020212d408080c902ca06fc0dc81bd103607b45a0815b132a0dcc08d8b2c81a3040425a8126819301b40b28127020208fc14281b9003206f400780c90d721adc0f786c301a2097425540d18aa216e412280d11789032611f81150d1a1be406486f2822b04041428127099e189c30e8c0100da1a2c0b281010372115c23281bd047212f413640c982ca04040dc81bd001e032433c82c280db06fc0de82d9024a067c0368115036204bc0b282390551067e0cf8115820206c409385b9037e06f416c817505b6166c2a68125025e05940dc8019001e01dc08a84ab0c52193c2ba8419088a1afc2ba841f0e2106c611f868d033e06fc0de82d9024a04720cfc165020206e422b8465037a072c0f64165824e040411f81bf037a0bcc17b829103621ae2093c101047e06fc0de86ff024e0b9417886f103621b12093c69b020206e422b8465037a1c745f084bd171609b208ac4cf0d05040611f81bf03721b3436d82bb022a1ad4267862d0c5217bc327810104f209ec05a84f9049a1b4409786c908422eda080c4cf0c5606542dc82a703720acc15f82c10d8e1a7c36b84070201045611f86db05761b3408a86d3033e03542158164822b0b9c36481bf0372045409386d10866096c2a885b9054e0c8c313861d05a20a9c142831505660afc16086c70d3e1b5c2888325043e191a173c1bf037a06c215dc6cd037e06f415d82f505b2049435a42bb85761b32000c4e70002144a15ac1bf03760ad416ec29f053a1674167c17706610b0e40d81ec857b1a3434582e70d050aee17486c885531b0c39182cf0e250a4e14986b505ce1b22149c2e505e21ada148c6cd0dfe0bb43734285850a08cc1188698850b1b8436f8be10d0d09f611c84be84e7115c23284be84db04740f6425d847201da12dc0d504f1093620f8310847f06e40dd82b903d508ee0df81b908ae11940de82b904f608dc54d8ad50a16082425e8b0e828b0934149412f825e05120d5c1bf037a0c0c4c8417f8b4a167417e830d05b9040628880db0bce186432f8101098a14e405a8bfc82db0b7416c84af052905261be8363135105160df81bd0aca0b82098c4d70509046617f83f0821b16942c540e782321074178872681a305b4334402b8b8219da00dc30117d900461ad833b067e004400d864307f216740bb84450291006e00d833f00220ce406883e080370044154801104ba1c240d5813108c6117422a8467089a0ce419e833f0d7a0f7c1f082910e1a142c1378275055e1c3c17a8b05160e0e4c585401180360044189870480371c5c008c02b01ce2f8400d801102fd039e08680e7028a1004390417f885601e20a2c42b0056006c00880a700f104ae17a82ce821b0cec19f83f902ee190c2ce83870291039e384825b01ce05fc322802a81cf) (ReplayFast.packedGroup 6 0x1036179876687db10341f6405181de025402842ed85da0f2a21bc07b00b61d2a1f0c66f1641019603280f48537107c420422b84560a6c21b42ed87d208dc30a879b02de06820cfc19f0f260bb43c1422d87b211120fcc1f904590f2e1e589b706e2266a1e5c37f06e62d5a105c3cb07c22bbc1058b3a87c3085c1078ade879727d4526820d14390cbe19783cb0426082456f432f89762af2196c95306da2ad218ac315123d0b965ea811485af08e40ea419f85e60b943c54137826e067c294429f85ce0a7a14dc20d04262a2a115c3e1154100f6197832d05ae00f4371822b026e0a6c03144ad815e093a188c3111429089602f8225095912ee548820d155112c60ad808c895f056c1d94477842229521e0ca4b07822dea14bc2971685090e5de858a8483090423b8242859b0b344128b5d074e28b223bc21708ed12ae23a8b8083db12ac0f6443d887a2882078c0f109b907d60fa879a82a316bc2d185408163055c0a880f4815f02bc05844a38a3a150224cc4990c0e1dd224cc401080e1dba248c3a7071e28fa04bc097013d10ae2158730867b0c6c19e41af949204e453f40ab808a06ba04bc09701550926141824904fd123e2d38045072512362d2859b0a81080e3c388070405119e2de8466859f0114167430f897212dc11c800f02290b2620f830e80970b240254055866a0152244c81916b20e845264469874a0e7450b42c98e32101c35542ab855e0aac3c041a183420b22058c0b101e90c8e0368144820f2e7408340818b7e074400a81bb01010ba61918136830b0ba43b640bf830a02fa22ec45d0fd9119e0c283970aee04da232c07300ea0072231c7b705ea2012174c77705d21daa22ec5050ffd115e4c7837f1671104601b805c813b06a404e41298252104222ac9e104162a4a226c211040a27da225c4b9096e136c0c282bb0aee0212224cae1143e081c55544478b62111c4fa820513bd111e1058211152110f61c88b3286b701041ad443b8a4612621ffc3ff04260ffc1048ae287db25641f6896c887310e41bf83fe8873082410985f6886f2b5454d8209161d10d61e08a4a88670e3c5204425841208544fc440d881a2514106894a881b0824109896087ff1bf454a41ed83da20541058211152d090e4ef824314390fbe1f78b6906fe26b21f7c36506ce270a00cc02300310fb6102899487970f2c57743eb861609441b143e195b6081458743cf929e08244b242419676090455e43c1842a2aea192c9e3041e2a52129c953042a247a0fec9b916f60db45b341e18c62078410786b083c3276410489ee831707f40fd8451064902060f0808082fb062c0be8280810312dc25c80810679078e0e8801503c6094c0a343bb81fa03fc495439387260c2a0a6c03302990c9600583448493092418542d180be179460c4141863204dc0a0832480c70b440314397830a1502097c5bf025e04da1c9c25105c104ce2d78189026600a2091c07302450e3604f808c85af12bc16b43798c361e8a1b1c5650bb506660cc807e825f067c1ab851f025d0b5e16b81fc86bb292c2998a4e86b7066c0b1433f81f6262a19ec2e7026d0cee22780e285d7002417542d385a62e3a19cc9b916b20de45bd432b894a0c962af81148647216c291811485230a44419431f8f5a247a18ac36d14690c4e01a855485932044164882c851f0a3c49f80fd137107c641d81f0862328342988a10861b12d43d442eb833e0d52173c5250a42045216dc53d0a7e04da16cc38106d2247216ac4a902290b4616a80f4859f15ec2bf813685930ab43c742c385ee1e4a154c2a905862d1429a8b38858714cc29b8b3c857b130c2ab8114857706142a142b594961c0451542b18cba013c24042a996222c342988b08837306e40d784c2854314a40d74287850e1694601429380be05b40fd429190260ab43c9428f81fe03e4541428d92d203e4533428983a200540be82990372045202ec05d0c810a1e28185bd0b110a164ac837f158109b62d2859b0a85097e12f894d06fe2ac212fc37106e6255a12ec479079d096e01b807a828f051c0f140438086151c23c8184849b026c04c80f4848b02bc0794243842609061088a4c80d301a41c4423f888210fc0bb8c06847705e45d5408784920bf40434093812608b2110c223013d087628d8548843316ac249808d06a907be0f7821901fe03ec52d4219929203f449441ef87de254a0e6c473038902f605e81cc833f02f40cf4085817a02120dcc0bd043906be05e825e80c702f403141ab817a215a0ccc0bd0ed1063e05e84f2831702f4274417f817a1e720bec0bd09e105ce05e8bf282e302f45eb4147817a12420a0c0bd173102a605e80a8826f02f42da40f5817a063a071c0bd039a0d5205ec0f506fa050427c80bd026e062c2d08437087605f42d680e310c60f6408585410f35038e1a080e2828302f409b887f07ae038a08bc0a10cc503de07d885281c703dc1ba80e280030b24000410188ea1422071c37f10c5036e11c874a8183118422984be817b02f41c680c0817b038c05e40c181820e7446f40c18182091c1d2888a81b311ec25f40c187460e3447940bd887210f45cf83a3074a2252043c2b102fe1ca4150859b059d021626d87e480ef024404a80c0803303e4429400f80da0b8c14281990d360c1c0d583090d1a1a2c3418685032a)))) (q (q (q (ReplayFast.packedGroup 6 0x106a02fc2390f99000600d80d5003600cc03f82b30d4e026c04c80a9029a093416580f300c608c405782b9047200041b0805b1069000612a826b00be0fd40a786a7029a05b4149806d00660f642f4812908d60b54000877105de0222057c01b17ca022e1ec814e80c7099c00d404b80962fdc0d7404b94ea287409d8b36803b2ed44038430803708e4159804b04a20074031819b085e031400d858d0182093a031c01d00960b0415981e9011602bc5ef8041008a08e407583e700c602aa075c47b068a003415240af84a22f7c1188045012d027e35382390f4d025e16086a70472025c3b881ed071a20d204bc239012d022e00e8bdf008a053c11c84c70115022621c83ec803b012c12882c10566022400e80af013e053a057c19b0239027e0cd81bf0d4e02642f480af08a61194127817301de01343cd87a4803b07a40258251056608c4044814f003a0146160805f03ce08e426086a7008e03ac3cd877103da20d404f818b00a208643a2831481d708e4260809784821fea02fc23909821a9c3d284490ee100760df82390596192401b84c70bd20074229805f049e14ec2d3808b811a20d2044cb8b03d20acc160804b04a203ac5f28423013a022433a83850116011c336859d047213040a783cd07f6025c1a98449048103ae336859f17ca06a4075814f098e17a4208808d06750476020816081d70b2c0d486a7090200dc0cc823f0489039e24e89a281c704c41bf8324817b0dfc4ce404b8096053a031c41b0fe20fcc1f2405d88c20f22025c04b046207a414082e305720b0415982a700ba16141848303008a2f7c03180bd01c6039c02b843481cf1a9c1938419047220ac190862d0bde1f4c31b882081c71a9c3b840bd817a0ff404f8612817b2f7c0714063847202643e2865d10690176140805d05020f3403180bd0336044a071c2390ff502f6185821d0861018e1e68041008e08e426081a90cda2e2c33a809d084616742cd830b01120fec170838500c611640718097089207f204bc6a70932184a02ec6a70132026c01b805d02be04741658649012e0b4407980eb05da166c3364097806e0174126404b87ce025c05e81e905020c0c025823105720b04159818b008e1a9c184802b064e0d1c17182a704720f8c1de83f3059e20ac190862b0c7a1a9c11c80e7086a1dc2073c3fd01ce20045f883c30fe502f60f482810572025c1ad830b00960b041598be5047220d42e684c107c60fcc18a83af130a0b541ab80bd16fd0d5e11c8b22862b19ec16a840f059202f61bf89be812f07a4140804b07ce026c01b85e90bb2113c12680bd062a0d5a025c1e905720b041408239009601041ad8be5106a1fc41da8097091d012e24082390d4e00dc5f288350fe20ed42d5806100961e9221ac325070204c218ac3f507c507f60fe8435065a085418a444984720fbc18684070fbd0c363538239061903ae09180eb00be0e4a21dc64b0fdd0416082840705350fce1f9849309de14a2191c47d0ca503d60ae832301e90d862cf85a70b110a860608361054110e621c837f16850cae036832a884b085c4a5441d96be0dfc4d0433781420cda089c113083708e441a4415814a07aa179c46305e60bc43ed4129898e0b2c094400195d62cdc5808b7915722ddc24f8000881f10545284201980a2b5c1008561081d10565bf839b16e50da610b89e2854b1304060880d05490c9620a841b06490cb6196838106d2253a20dc42508290fae5cb83430955039e422882b0ff620fc3e9849501cd0dbe3968746831f082456e4137831e04da176c3eb08610b561b787d708361f42000c20500010b261d1849083f3134c176408f811e07e20dec1bd05a90a260df8288832b065416441f1854e07c214dc29b0fa90fde1fb84550891105e206813f027a2732206ca6d161604ec50340e5895203945e443f983a207aa034c1d904790196034806510390fde2268448859b167416642a5854a093a195c32b05bd0dbe210836e82b7056c22b43cb801a00e43a4438b831a16cc32e415b86f60df44c940918122056c32e43518e9e10143ad423f82960f3411f414b87ee0fe42ce814a838b013c1db835081bf037c0e241cb83960dc41b989c486df1074421429b85362122013c027005e24a21b1c53109f50d460528b890515053e0a783ca867b101c39541cb93460dfc5b040918122072a17bc3b901222072086c59d02190bb61a5843a82ab0b341fd414f86fa0dbc1bd899e81eb05540a780f485cb16742d285ab05d10b362d285ab0b5e0ba2034c4a700d1097612e845c857720ec10b82a8854714d429b8a5684bb097441782f70f95097617982f10fad08ee25a84fe80ef01dc11d417182e20b9204ac6a70129018e31a8062843b0d8c04f8672812b0b3415182ed012a172411c800f096e12e415d844b04ba105a04ac2ed0b920a8c10e8239059a136404a847d03d502562f680ad001e130c253809485870b0c206875e85870bc416142a3867a0b3426c81eb08fa0bb411b86a10b9208e400784b7054614b219ec2cd09b207ac23e8239001e02b42f684c3094e0cf404ac09506a2120219ec2370d4208e40b7852c85470cf417385790ce20a8a15ac2b50716248c1ba891a87170ddc1c1c381145d0b3617684bb0b92137433582cd0716108c1c144bb85da08e45e3807c812b1974257809506ad) (ReplayFast.packedGroup 6 0x30840c687f7000d002644e837f10a9001e006801f002a06cc003800901422e5c2ff803f09160dfc43d886710ba138c19a84a10be500fe1af8037002a224443988ef119200fc1038054801b11bc243400990be0dfc4674007801a002418c831b09ee093c02c845b000e0d541c888ef06da2392094cbf10052042c0a8879a824f047409340a3817623da02cc35f007200dc00f80150366214444b889111022224442888d08da028c25084e100b1049e1af803702f6044c3aa41238ef21d82003c35f000e21a2051c0a10146221c27b888c81030044040411d8b4605ec1c3410d87f2005207bc0f70426081453440f794c2083452c40e981d20f4207ac0f514f2275409f8a8480b30cd402c85ea806b00d40eb40f581ea04f409c8a5281eb288c09d8b4081e7138c5c840ef82d2243c03340058c06183c271800481d303a4109818e81d32a3c1068aa481b324442128958819b0e9c011c0cd13c603a452280d907b20f5c4e98a57149611c4491802301ee14d430840e9879a03661d18a50819b0e8c52880cd0746294406c80f313a6070403c84b301d210243c3832501de0ca2079c3a307b22942078c7fb04721ce2077c4730176292a06cc3d714ad03361e68a4480f30e3c0a183a316e601e41ec8a7c80f303345b7807901b103a623884e1170e18e431985ff0caa08ec19440d9871e050c1d18b7307ae2dd41e68b6b01b2028c2ac86590bc219844d840d98b6e2cca05dc5fb0c9a17f401684e1017606da03cc38f02860e8c5b983d914fa2dbc03c89b101f6033e18686a704721dca03cc38f07462dcc0a1807904721a9c1ec8a7d08522dbc3bd87a280f30e3c0a183a316e60f5c25980790b6e0d8203cc03700f210b421b4079806e01e402d84290e9503361d38432811f134404740c38336048a05fc46d06c502b619680e8815302a458c8367131102a61b2837f1301023620b840d141e04e453840838b961d52040c47b0cc9011e269808301020ecc1a5834f011a0edc0548047058a08f2054c4d30716020c227845f08b2119c261408389a619740bc81870216134c1d9834b029e113c046865d010605e405480ad0bd20332056c0ad06fe0e444d740ad87222dba054c79b0882110c211879b17162e8c054840108061d943d08791032a1eaa054c33d0ea1020626983b3092e07aa023c5c501e10106544837f128100760a784d9046611ec1a2800d001600241eb83d9079a00ec16082b9056608e415f80110966003c26180ad0152033c25284db00820d541c5865d076206040bc801d070e0b8c3ac87470ea60dbc5fa404188f602b41eb83cd015217b41d98041037214a40a5874a808305ec1c38132802308e400785bf096e12e40a7816b068a00ec00484d9046e00441e68579085210bc21380bf01b2185c15f81ad0f3600a409780470e95004625c814f068a08cc26c800d001200ec0b585bf002207ac0e88081002a051c0f18577008100460f384b9029e0d1400584d9001a00ec0b585bf0472142c15f82b3058201042bd840b0e9603bc00880c3005204dc3d24011897212dc2df8239001e0b3417481f907160c3c008838881df12e43cd80c303f20f1c18740d1830205e40b140118022034415b40ed971e0a240b740eb81da0a72072c19f030903861af85a302f608b407080e5005206242d783d507f60afc3cd40e181c20542072c0e1182a0b5c070801503a216a418c85a303060c5c0f5833307b209c433b858b07aa03540f9841305de0a6c46d40e187ba0d7a06fc22303d5035e2e180d681b305540c482e881af069c19840c7818e085410989e6818f2b2c10889ea818b129c06c409f8b9208e400780c5013e12e42c084b7072d027e06285c917462c741c3817502f6027c06985470946123405685ed037a0e4c195814f00760f2c1a2409f815a17b411c800f08f2027c09382db07d1031606280c701a602b42e4838702f605e411c800f0986027c25387f7029e0d14175823e81a711ec0a740c7818a17241c3817b0472003c25c84b70af20b9404240c58b920e1c0c88b1d0c762e8c20c84b30efe108c24c80c50586101c20182f31051031606280c701a6037435487aa81a71e342008790818f1e6420087a0818b101c201883710522fd441e40c387be05ac1f140af85ee0382054c4a702d60d14261800b0fb20f8a04fc4a50579000e09e8002808b07a4022409d8b7e137204dc59d0495025e0ed823c812308f411381ea811304d429b85351585012e0b4804b00cd01fe0cb84050a1e0abc31740678e6608e43da4065894e098a031c9cb13aa08244e4405f88ea037a028c423078a06c422285a50c3d011e1d983b9030e0192022c1e5012901061218280803b0a040be824f02e22ec4056401b8f62266a000c2c10036000413380470082011400e808b018e099c03680d7028a0274118825517ba0394023826b021a017c1fb805108d20e742eb405187aa0fec04f8446803b000400d806304ce09ac0f68231008201b412a80c701ae051404e8051003a1b8c04b4051818e099c03680d7028a0274118825504d607b4101804104720144241883500da015c033809080c7000400d805f84ce01b411c80c701ae051404e87fa80a3099c2c680c700da035c0a2809d046209ac02840458336059c06180d301e9000600d80d5003600cc000805f04721304022807f00b6)) (q (ReplayFast.packedGroup 6 0x8e4353802b0f4602240008beb00e601d438a807f080620e404c851b069a18fa000c239005608d441587fb0d4e01ac03f87d30f460bc403884031072000403b8b23108e03f4037406b805608d4027c54b07d203fa015c02b0076053a015c1eb037608c411a802b009e0a2c0a78be517be036c1ec83d70491013e5f280f517be06a428a83ef019e1e92015c02b03d619d402780e1020a007c1f7404b8d4e0f5c025826900ee0342025c04b07ae0f7403581690022005404687d280d70f5c1ee816900960f4c06881e900d6184c060812280d701ac0f680f080970f5c1ee8be5171604b405780d1015a184c3c38269009502b621f859d07a611040bb83fb0b3e166c0bc817517ca04b42058ba3026e19743c3826905be07fc0ad40a5814a24941d089a0814b0e7c1d3891a813b02f45ad401f842a02b200cc019014a007c08d8b42803f034c04e801f00f1034e1d38a20814b00545a1809d003200545a180cd005201e204ec39f1655007e014801981a6264c04e824716860e8c59f83cd07ae2cd45a28471014a007c0068b0d05520062052c0d3013a091c5a183a30149027606982391442033421e83a51686137c59f80110139034e0698011165608e4260809d073a2cfa069cb2b073e2d0a057c015023502961ec8b3e813f03545dc4077802a1302021c16504b203aa00ac0110472003c04f80af0086136400a8089014a1e941dc818700ee07d2057c0150472003c06c8088813f102c00a809f0f49029600a84cd015e099200ac015014a0044069801101ae005600a8011012b0254069c03b03d5005606984970022136426d82330029046e260877f0ea9041611c805081ff08e441586a70472211415787a281ef09a4006402b847200ac2604005893e001207ac09d17b9012e105804a81a304a450983a3141d033e11c87df080e033a002c2050009030616480f481530eec146408182620ff407f81e080db0df42a54065865e30641204055929a084c4d0404780da00dc02a402d81ee007a00ec02d14b900460a78065047202a415f80d101820204008847b09b2136c0f4800f02b606d4133826905820acc00e83e30cf604141f98141008e1d2a082c7a5020a0522068c065003a102a060c065002202a411b801d08160972054c06509b62c741238081003a0354068813a80cb046c3aa811b001a11e413980c100ca02a206ec5bd06b101de03b83b881b3114423084a7095d029e0fd82d3051501fe353823906f1014639d87fb00a201fc053880080ff1a9c3b982af01b901463fd873b043e200402887f50d4e1dcc20280d90d4e1dcc02887f509f201fc5d187ee80a3014409e40dd846a1fba028c7fb1716019c0c98143100605143f7843b0ff60144267862d0c4a04ac20f80dd07362e52028c0510ff105165d187fa82871dfc3fd413d8d4e1dca02fc53100bd04ee3fb8088827320ec0f8854a8047008c52a412982522c7c1d68b2082530dfc4c583ad130d049e1c0854a808b00ec02240c383d20fa201ec223007900c601880c281c304a418f40d9801a152a06bc0a50129018e09881e101f2018a062c12701b2085410889948057027401540ab873a261a045c75504ca1d2a042c297010a11dc560408584260da2041c08b013a1614042823701050216008802f013a02142be858101561ecc29640ab810a16042a385850b0203841918282810b16140368579015612e425b8084815702742148754813b16042a38429013a129c23084510b0a01b4054c4b101110276017858501ae160413e847d17be02ac04e827b053207aa04ec6a7034100be214802f0d420f3401d80c503d60714054402f8112133404e40278062009a016c02f005a1752028c42300a1042e2dd85b91095018e085806314c2081c534406b80d608043c3413786a21e5a049c6dd0b1e024a08dc77f0981041e4978a73070229ba037c421020e133a009c01300dd036e0a9807500e6046c06d40eb83be03aa09ac309085e0694285873101aa091c1f3409d80220272099c3d7029d04be097837706ea270a097cb5f07022682094c2d9146e0dac4914127924a24441098918823f03ec40440fd81fa0cfa061c025077d02de13f8301016d026604c80c281430b04143405180a216742cd80a081030204062400381f6000a05dc475017504062b58100823b262c1d38916810b0b9c042410d845208f2085c063041e085452c40ed83920faa003c007095900f6003803c81c3001c15040c3800e030a058c007016102ae00380aa81b7001c1264085800e021205bc0070355028e003817e81432fc41e286a28113036c41a405984a626e2000c5bd0a02001c28d80010a8901560908052807f028409c80b68073047c1404029806e1efa00fc93106fe29da00ac0ed051500360038000801702240fb8a9c801314cc0204007800e043401d835e800f07a4003835f07ba06242d1817b0b5e0f5c1e9844507f600a408582c10f35001e003887b06fe2432003c009001a001c00a8873004a002c4848039003e071a01cc319063a085410488911832232200fc5fb0c9a003400f89050ad60eb40808891119e038427b83e2803f0d7c1ec83cd113a028c014401586f600a2005c78506bd001e003800990b20dfc4534007824e0d7c01c800b031216cc2d1817b0b5e1374003881d023a04a2003c35f007200242d185b309ba) (ReplayFast.packedGroup 6 0x8407685fd0bc217e43008007001a00c40f382b9002200ba006c0cd04d2004413381c1004203b42fc8601074e09a40168267003e079c15c800c80632dec58185f5150d00be1c0801b159d00b61c08a4e801b0034297801b13d1007e00383811405006e03687b0802f01b400d400d87022742003c02f029e00b4018800704aa0afc0068b8b01e1003612380370382013405e801e800f07040a7802f005a00c4003805b03d6037c0ee81d901aa00dc03780ad002e0032003c2b9012e034c1f8819d05061674029804709da06042428006806301f4016400d8506003423f803105bd00b601781c1005a004412a825703ce0ae4010805b01da086c2fc8601006a00cc21580f0806700bc016801103ce0ae402d821b04ae070412a802101da17e43008033006b070404280c50f62031a019c02f005a0ae403380f100ea1dfc06d82f502b500be128802d838200ae0f580270025006e566801b16ad00a65d9809b0eb9003e117800e803f0cbc1f680fb00590056353804c801f016c5d180708013002402d400d85061d8c13c400b80d6020c0074009801607a4017800b00120964117800b03d20024015852b004e09c40e7810f001a0362005c00b002a02bc02c837f07810056005837b06fa00ca005c14f004e07ac0148009013200dc11783b701121dfc5f380928013053c0048c09015e015c005803b0109002e057803b00290026057800903d2002c00a80848017056c057800b009200dc005800903d202bc1428205017a007c578400b801207a4109825f006e02f4057801f07fd0026017802b055202bc09c82170162084c00580d3001208bc0e780350bd2072a01ac0d3021e083429580270a6a15b42998aed136e00d407c8135007a0392006c0c90086023c006402b804e0184020802a80c3030c015405d896a003a02bc0af056a2ca410b8049825e0ce2020c2c103d500f61cc8040806702bc05589c2804f00cc3bf8077007a009c0f280e2807b00cc11180488067015c019822300b60bf401e403380ba00cc04483b700b60a2c08881e503ce009c039806080af01cc013806301120174111828b00b6021c02b406383ca07b202ec0330115009e0f281e700ba01e4046802700660ac202ec0cf03ce017404e834900ba07942e5807301a600b411583ed01f2028a02ec05b00660edc03f40279812079c0f2802701a60a0a013c1e703ca033c02d822300fa0564057810f009a07bc0548209051e009c1f040499746016a019c1e5006602bc110804900fa01740f38275014d012602e81e503ce0884024802902b202bc087804d03de02a4104828f0bc5012602481e503ce02bc11080cb00c30204026404980ba07940f38033015e08840af815d00c60124026405d83ca02bc11083ed03da00a40748377065d00ce0f281e70182018403d803300fa005c11082830132055c068808d00d201e405b859b09aa09fc059800709360172068c0c100c201ec0198283019f0c1403e40c1844202bc07140a780c6028e087804c813b027417f807c813b0ae404bc07d024a04642cd82df0182021c03e81250232166c16f822f052a11640ce80a303d5008e01182b480830a4415587408013041c02080090a6a2a02049c1e700b617640eb83930b4e024a04ac5710ade271a036c21b00b50146159816e805f01b4017401380260142048c0130215023600980d680ff004c0704069802601a203cc013012101be009809680b7004c046404d802601fa015c013005501261ed810e808b0f5c01c4027824e00ba00fc3ed07020cba00ac0c507020902009c045003e004c068807906fe0dec00a805901e1007e00984cd003e016c068807906fe0dc400a823301e2033c02a825f16521074104809d021202540538414803f016c06784808027004c2e48088802703dc03784cb00f20d941bf8015002608941f6801f06aa01240268026803f0f3c1f74013899201e41b2837f002a004c1f7801f1239004e265801506aa004c09840b987b22a1a055c957042a248a03cc0ab00f2053c05c80150052008a055c015015502e600a83a70157270c1be8b7a8143152c07d802f805e25fc057898b071e04740148982805f02844c580ab005e01da050c341073e25fa041c08300220282041c5010b7a037413680730b1602e404140a98152257a041c011010503de00a84dc81a300543de402f802200ba05bc0b7050502c618882a306b901ce00a80d0806313ac2b1807280130024083402781620b2a00ec0270062007207ac09d01a201f40af81570881027603e815f02ae2f2c0088089099a016c06780f5013a0e8c20e40f580220dc41b989bd0752270a000c0010b3103ae00087c0815f0004057409f8002027a070c0010e99022e000808a8053000401440938002024a06dc0010e790366000852c81af00040864069800201a2069c00103a902460008090812f000404b400d801a0a7a068c0010ea9033e000825a8183000418940bd80021552056c00d0241005e0008016813300042db407b800201ea03ec00100f90236000823c80ff0004397407580021cd2039c00d022901c6000873e80df000439b406b80021d5a027c0010e8500ae000875a801f00043ac400d801e00060158b8b0056066c089814f00023024006402b846a0004006802b01ee142c12e815a80572f940008133001900060158235009e))) (q (q (ReplayFast.packedGroup 4 0xe0408f8afa803f0e0453d401980060044244400d873e0e9c4e74005800e26cc4ba800512cd000e00180d3000e003401c8c090007003400880070382000c0ad80c5003225e44e18473039a17ec326802104de03cc4e24019838200440068003018a0afc16082b9054e001c41185fb0c9a188c00c892512f6007c05a826f07b2271c271815b137e163409f809505f60be405f8091058e040c072401f800e000c008801912f62494006846f02b60cdc49f4019874e0704008800d000603140ad8007123e245400c801f04de00bc4934019800e24540e08011018a208c2fd864d12420404493826f0382004406280ee800700340088007038200941bf80850032070c2fe85e100062c0c52a8b7b006200b405c403194aa0e945bf400380060f64006801f00070094008800d03820dfc04281c30bf619342fe85e100320e9c0038a4b14a228140808a5704de000c4e9402f8ada138c02f402d81f600fa010c007001a00e416082a70a16012a00fc0070089003607a801104d2099c0e0802101da17ec326800d003e001c4e389c312f612744dc401f801a09a4008826703820084076801f127a248c4db89c5075a02ec4de83cd1369007e00682690022099c0e0802101da17ec326801f042a004a00fc007124e245424e891e801b09a400882670382) (ReplayFast.packedGroup 3 0x5c00180110149001e0068267002e056c109800304de268c003897309c615b44cf805f1335005e00680d3000600441bf81d2801b0e7c00b800d04d2004400181c102b60154009400d800e003407a8038802f0e7c00c800308e6001c00b80fb0036045c57d401b8702005e0e08003003a0d0c2fc86010572079c00b40198006070453d801d068617e430082b903ce006c531400d8006004400f8019001a056c01083ab06ea008a010c473000e24cc4b983371235003600c82bf001a03ec026400d8006003200fc01904d2000c00f83ab0569007e0e0801d068617ec3268007003e267c0738972803f001c00f8383042a)) (q (ReplayFast.packedGroup 2 0x1ac09c8015000e1ff4028804f055a000c13b8004800f152c003813904ee0a3a006c009001a027412040118052098416e40098012004a006c21b00c9000e0018aa0800f000c55e40058142041a001c1c10056001400180110091001600c8007001a099c00b815b042607342fc826f013e0e5407580048033) (q (ReplayFast.packedGroup 1 0x3c400480730006159c183800b000a142c0d282bb000202c2002c0090346013418385670016009c039854b001a0ab4008804e8007009c039805d043e) (ReplayFast.packedGroup 0 0x9057200245d18009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16251 : (runProg 6 (evenMask 217) (s16251,get4 s16251 0) p16251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h68 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u39 := (R u40 (R u38 (R u36 Z2031 36) 38) 40)
  have u48 := (R u40 (R u38 (R u36 Z2041 36) 38) 40)
  have u56 := (R u40 (R u38 (R u36 Z2042 36) 38) 40)
  have u8 := (R u40 (R u38 (R u36 Z2043 36) 38) 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5415 u56 56) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),Z6962,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u36 Z2250 36),Z3498⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6030,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1339 90),(R (R Z7164 u108 108) u116 116),(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u113 Z2577 113),(R Z3974 u8 8)⟩,⟨⟨Z588,(R Z6682 u108 108),Z588,Z588⟩,⟨(R u90 Z1532 90),(R Z7623 u108 108),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u106 Z3003 106),Z4551⟩,⟨⟨(R u79 Z748 79),(R Z6820 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1838 36),(R Z7852 u116 116),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3220,Z4990⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5683 u39 39) u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R Z6989 u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u38 Z2368 38),Z3595⟩,⟨⟨(R u1 Z414 1),Z6170,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,Z7236,Z1390,Z1390⟩,(R u49 Z2719 49),Z4072⟩,⟨⟨(R u79 Z645 79),(R Z6727 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R Z7685 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z3057 127),(R Z4724 u56 56)⟩,⟨⟨(R u79 Z789 79),(R Z6846 u68 68),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u40 (R u38 Z1937 38) 40),(R u127 Z3251 127),Z5049⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5864 u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1247,(R Z7013 u116 116),Z1247,Z1247⟩,(R (R Z2502 u104 104) u108 108),Z3741⟩,⟨⟨(R u106 Z489 106),Z6290,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z7290 u116 116),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,(R (R Z2803 u86 86) u102 102),(R Z4176 u48 48)⟩,⟨⟨Z692,(R Z6747 u68 68),Z692,Z692⟩,⟨Z1712,Z7728,Z1712,Z1712⟩,(R (R Z3118 u108 108) u116 116),(R Z4827 u8 8)⟩,⟨⟨Z864,(R Z6880 u68 68),Z864,Z864⟩,(R Z2107 u42 42),(R u127 Z3293 127),Z5125⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5990 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1323 90),Z7051,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u113 Z2534 113),Z3861⟩,⟨⟨(R u15 Z530 15),(R Z6558 u116 116),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1499,Z7440,Z1499,Z1499⟩,(R u49 Z2920 49),(R Z4358 u56 56)⟩,⟨⟨Z718,(R Z6782 u68 68),Z718,Z718⟩,⟨(R u36 Z1822 36),(R Z7767 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z3164 127),(R Z4917 u48 48)⟩,⟨⟨(R u84 Z952 84),Z6913,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R u106 Z2184 106) u108 108),Z3418,(R Z5340 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,Z6972,Z1083,Z1083⟩,Z2295,Z3528⟩,⟨⟨(R u79 Z328 79),Z6070,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,(R Z7171 u116 116),Z1344,Z1344⟩,(R u49 Z2597 49),(R Z3998 u8 8)⟩,⟨⟨(R Z612 u68 68),(R Z6702 u116 116),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u90 Z1545 90),(R Z7638 u108 108),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u90 Z3009 90),(R Z4680 u48 48)⟩,⟨⟨(R u79 Z752 79),(R (R Z6826 u68 68) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z1922 u102 102),Z3225,Z5000⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1162 88),Z6995,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u106 Z2386 106),Z3615⟩,⟨⟨(R u65 Z434 65),Z6234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R Z7243 u108 108),Z1400,Z1400⟩,(R u113 Z2733 113),Z4100⟩,⟨⟨(R u79 Z657 79),(R Z6731 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R Z7692 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3068,(R Z4740 u8 8)⟩,⟨⟨(R u79 Z793 79),(R Z6852 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u38 Z1941 38),(R u127 Z3256 127),(R Z5055 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5871 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1262 90),(R Z7027 u108 108),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2511 49),Z3769⟩,⟨⟨(R u90 Z497 90),(R Z6338 u116 116),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1452,Z7296,Z1452,Z1452⟩,(R u127 Z2834 127),(R Z4266 u86 86)⟩,⟨⟨Z696,(R Z6752 u68 68),Z696,Z696⟩,⟨Z1785,(R Z7736 u108 108),Z1785,Z1785⟩,(R (R Z3122 u108 108) u116 116),(R Z4857 u8 8)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6884,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u106 Z2115 106),(R u127 Z3298 127),Z5136⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6006 u68 68),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1327 90),Z7080,(R u90 Z1327 90),(R u90 Z1327 90)⟩,(R u113 Z2540 113),Z3873⟩,⟨⟨(R u79 Z550 79),(R Z6590 u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z7451,Z1504,Z1504⟩,(R u113 Z2940 113),Z4492⟩,⟨⟨Z722,(R (R Z6788 u68 68) u108 108),Z722,Z722⟩,⟨(R u36 Z1826 36),(R Z7794 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z3188,(R Z4939 u86 86)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z6927 u108 108),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,Z2189,Z3437,(R Z5352 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5604 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z6979 u116 116),Z1093,Z1093⟩,Z2343,Z3557⟩,⟨⟨(R u79 Z341 79),(R Z6090 u116 116),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R Z7197 u108 108),Z1356,Z1356⟩,(R u113 Z2633 113),(R (R Z4018 u8 8) u39 39)⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z6714 u68 68),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7642,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3025 63),(R Z4694 u48 48)⟩,⟨⟨Z758,(R Z6835 u68 68),Z758,Z758⟩,(R u40 (R u38 Z1928 38) 40),(R u63 Z3232 63),Z5010⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5751 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6999,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R Z2398 u102 102),Z3620⟩,⟨⟨(R u65 Z449 65),Z6250,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1421 90),(R Z7254 u116 116),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u113 Z2745 113),Z4116⟩,⟨⟨Z671,(R Z6737 u68 68),Z671,Z671⟩,⟨Z1655,Z7706,Z1655,Z1655⟩,Z3085,(R Z4749 u8 8)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6860 u68 68) u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2016,(R u127 Z3260 127),(R Z5077 u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5954 u68 68),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u90 Z1315 90),(R Z7031 u116 116),(R u90 Z1315 90),(R u90 Z1315 90)⟩,(R u113 Z2526 113),Z3823⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z6474 u108 108),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1471,Z7411,Z1471,Z1471⟩,(R u127 Z2847 127),(R Z4294 u86 86)⟩,⟨⟨Z705,(R Z6756 u68 68),Z705,Z705⟩,⟨(R Z1812 u100 100),(R Z7745 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3128 63),(R Z4892 u8 8)⟩,⟨⟨Z917,(R Z6896 u108 108),Z917,Z917⟩,(R u106 Z2169 106),Z3323,(R Z5183 u48 48)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6016 u68 68),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1331 90),Z7114,(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u49 Z2546 49),Z3878⟩,⟨⟨(R u79 Z557 79),(R Z6620 u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,(R Z7486 u116 116),Z1514,Z1514⟩,(R u113 Z2953 113),Z4510⟩,⟨⟨(R u15 Z735 15),(R Z6807 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z7810 u108 108),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,Z3197,(R (R Z4948 u48 48) u86 86)⟩,⟨⟨Z1031,Z6935,Z1031,Z1031⟩,Z2214,Z3458,(R Z5371 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5659 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u24 24),Z6983,(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2348,Z3575⟩,⟨⟨(R u88 Z382 88),Z6106,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1382,Z7217,Z1382,Z1382⟩,(R Z2645 u116 116),(R (R Z4038 u8 8) u56 56)⟩,⟨⟨(R u15 Z622 15),(R Z6720 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7657 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3049 127),(R Z4714 u48 48)⟩,⟨⟨(R u79 Z785 79),(R Z6839 u68 68),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u38 Z1933 38),(R u63 Z3247 63),Z5042⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5857 u48 48) u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z7007,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3706⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z6274 u108 108),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z7283 u108 108),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,Z2790,Z4146⟩,⟨⟨Z688,(R (R Z6743 u68 68) u108 108),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7724 u108 108) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3094,(R (R (R Z4795 u8 8) u48 48) u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6876 u68 68) u108 108),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R Z2028 u104 104),(R u63 Z3268 63),(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5962 u68 68),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1319 90),Z7038,(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u113 Z2530 113),Z3848⟩,⟨⟨Z512,(R Z6514 u108 108),Z512,Z512⟩,⟨Z1494,(R Z7431 u116 116),Z1494,Z1494⟩,(R u88 Z2889 88),(R Z4308 u86 86)⟩,⟨⟨Z714,(R Z6762 u68 68),Z714,Z714⟩,⟨Z1817,(R Z7761 u108 108),Z1817,Z1817⟩,(R u127 Z3152 127),(R (R Z4900 u8 8) u48 48)⟩,⟨⟨(R u84 Z948 84),Z6905,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u106 Z2180 106),Z3342,(R Z5191 u56 56)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z6025 u68 68),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1335 90),Z7126,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u113 Z2572 113),Z3882⟩,⟨⟨Z579,(R Z6674 u108 108),Z579,Z579⟩,⟨(R Z1525 u26 26),Z7591,(R Z1525 u26 26),(R Z1525 u26 26)⟩,Z2965,(R Z4542 u56 56)⟩,⟨⟨(R u79 Z744 79),(R (R Z6815 u68 68) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1834 36),(R Z7844 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3211,Z4955⟩,⟨⟨Z1065,(R Z6943 u116 116),Z1065,Z1065⟩,(R Z2237 u108 108),Z3488,(R (R Z5409 u56 56) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5416 u56 56) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R Z6966 u108 108),Z1075,Z1075⟩,(R u36 Z2251 36),Z3517⟩,⟨⟨Z300,Z6038,Z300,Z300⟩,⟨(R u90 Z1340 90),(R Z7165 u108 108),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R Z2593 u116 116),(R Z3978 u8 8)⟩,⟨⟨Z589,(R Z6686 u108 108),Z589,Z589⟩,⟨(R u90 Z1533 90),(R Z7630 u116 116),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u90 Z3004 90),Z4552⟩,⟨⟨(R u79 Z749 79),(R Z6821 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z1918 u102 102),Z3221,Z4991⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5702 u48 48) u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1156 88),Z6990,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u106 Z2375 106),Z3602⟩,⟨⟨(R u1 Z415 1),Z6198,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z7237,Z1392,Z1392⟩,(R u113 Z2727 113),Z4080⟩,⟨⟨(R u79 Z646 79),(R (R Z6728 u68 68) u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),Z7687,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3061 127),(R Z4726 u56 56)⟩,⟨⟨(R u79 Z790 79),(R Z6847 u68 68),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u40 (R u38 Z1938 38) 40),(R u127 Z3252 127),(R (R Z5051 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5865 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1248,Z7014,Z1248,Z1248⟩,(R Z2503 u108 108),Z3756⟩,⟨⟨(R u90 Z491 90),Z6299,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1436 90),(R Z7291 u116 116),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R (R Z2804 u86 86) u102 102),(R Z4178 u56 56)⟩,⟨⟨Z693,(R Z6748 u68 68),Z693,Z693⟩,⟨(R u106 Z1758 106),(R Z7730 u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R Z3119 u116 116),(R (R Z4834 u8 8) u48 48)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z6881 u68 68) u116 116),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R Z2108 u42 42),(R u127 Z3294 127),Z5126⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5992 u68 68),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1324 90),Z7058,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2535 113),Z3863⟩,⟨⟨(R u15 Z531 15),(R Z6560 u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z7441 u116 116),Z1500,Z1500⟩,(R u49 Z2921 49),Z4428⟩,⟨⟨Z719,(R Z6783 u68 68),Z719,Z719⟩,⟨(R u40 (R u36 Z1823 36) 40),Z7774,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,(R u127 Z3165 127),(R Z4918 u56 56)⟩,⟨⟨Z969,(R Z6914 u116 116),Z969,Z969⟩,(R (R u106 Z2185 106) u108 108),Z3420,(R Z5341 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5587,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1084,Z6974,Z1084,Z1084⟩,Z2318,Z3536⟩,⟨⟨(R u79 Z331 79),Z6072,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1345,Z7190,Z1345,Z1345⟩,(R u49 Z2598 49),(R Z4002 u8 8)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z6704 u116 116),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1550 u86 86),Z7639,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u106 (R u90 Z3010 90) 106),(R Z4684 u56 56)⟩,⟨⟨(R u79 Z753 79),(R Z6827 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u40 (R u38 Z1925 38) 40),Z3226,Z5001⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5747 u48 48) u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R Z6996 u108 108),Z1167,Z1167⟩,(R u106 Z2387 106),Z3616⟩,⟨⟨(R u65 Z437 65),Z6235,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,Z7244,Z1401,Z1401⟩,(R u113 Z2738 113),(R Z4106 u48 48)⟩,⟨⟨(R u79 Z658 79),(R Z6733 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1643 88),(R Z7694 u116 116),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z3071,(R Z4745 u8 8)⟩,⟨⟨(R u79 Z794 79),(R (R Z6853 u68 68) u116 116),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u38 Z1943 38),(R u127 Z3257 127),Z5056⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5872 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1264 90),(R (R Z7028 u108 108) u116 116),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2518 49),Z3771⟩,⟨⟨(R u106 Z498 106),Z6414,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1464,Z7351,Z1464,Z1464⟩,(R u127 Z2837 127),(R Z4267 u86 86)⟩,⟨⟨Z697,(R Z6753 u68 68),Z697,Z697⟩,⟨Z1808,(R Z7738 u116 116),Z1808,Z1808⟩,(R (R Z3123 u108 108) u116 116),(R (R (R Z4879 u8 8) u39 39) u48 48)⟩,⟨⟨(R Z889 u26 26),Z6886,(R Z889 u26 26),(R Z889 u26 26)⟩,Z2135,(R u127 Z3300 127),(R Z5144 u48 48)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6009 u68 68) u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1328 90),Z7097,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2541,Z3874⟩,⟨⟨(R u79 Z551 79),Z6598,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z7479 u108 108),Z1508,Z1508⟩,(R u113 Z2943 113),Z4494⟩,⟨⟨Z723,(R (R Z6790 u68 68) u116 116),Z723,Z723⟩,⟨(R u36 Z1827 36),(R Z7805 u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z3194,(R Z4940 u86 86)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z6930,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,Z2191,Z3441,(R Z5361 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5607,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1094,Z6980,Z1094,Z1094⟩,Z2344,Z3560⟩,⟨⟨(R u79 Z343 79),(R Z6092 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z7198,Z1364,Z1364⟩,(R u113 Z2634 113),(R Z4026 u8 8)⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z6716 u68 68),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7644,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3035 63),(R Z4698 u56 56)⟩,⟨⟨(R u15 Z759 15),(R (R Z6836 u68 68) u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u38 Z1929 38),(R u63 Z3237 63),Z5011⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5752,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z7001,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3697⟩,⟨⟨(R u65 Z452 65),Z6254,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z7255,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,Z2753,Z4120⟩,⟨⟨Z676,(R Z6738 u68 68),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7709 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3086,(R (R Z4752 u8 8) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6862 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2024 u104 104),(R u127 Z3261 127),(R (R Z5084 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5957 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1316 90),Z7032,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u113 Z2527 113),Z3830⟩,⟨⟨(R u90 Z502 90),(R Z6476 u108 108),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1478,Z7412,Z1478,Z1478⟩,(R u127 Z2849 127),(R (R Z4298 u48 48) u86 86)⟩,⟨⟨Z706,(R (R Z6759 u68 68) u108 108),Z706,Z706⟩,⟨(R Z1813 u100 100),Z7746,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3138 63),(R (R Z4894 u8 8) u48 48)⟩,⟨⟨Z934,(R Z6898 u116 116),Z934,Z934⟩,(R u106 Z2170 106),Z3324,(R (R Z5187 u48 48) u56 56)⟩⟩,⟨⟨⟨Z275,(R (R Z6018 u68 68) u116 116),Z275,Z275⟩,⟨(R u90 Z1332 90),(R Z7115 u116 116),(R u90 Z1332 90),(R u90 Z1332 90)⟩,(R u49 Z2548 49),Z3879⟩,⟨⟨Z562,Z6624,Z562,Z562⟩,⟨Z1515,Z7568,Z1515,Z1515⟩,(R u113 Z2955 113),(R Z4522 u39 39)⟩,⟨⟨(R u15 Z741 15),(R Z6808 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z7812 u116 116),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,Z3200,(R (R Z4949 u56 56) u86 86)⟩,⟨⟨Z1032,Z6936,Z1032,Z1032⟩,Z2229,Z3460,(R (R Z5404 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5660 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z6986,Z1129,Z1129⟩,(R u38 Z2356 38),Z3578⟩,⟨⟨(R u88 Z393 88),(R Z6150 u108 108),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1387,Z7227,Z1387,Z1387⟩,Z2700,(R Z4046 u8 8)⟩,⟨⟨(R u15 Z630 15),(R Z6721 u68 68),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7665,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3050 127),(R Z4716 u48 48)⟩,⟨⟨(R u79 Z786 79),(R (R Z6843 u68 68) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u38 Z1934 38),(R u127 Z3248 127),(R Z5043 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5858 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1228 88),Z7010,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3716⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z6278,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1432 90),(R (R Z7284 u108 108) u116 116),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R Z2800 u102 102),Z4148⟩,⟨⟨Z689,(R Z6744 u68 68),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7725 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3096,(R (R (R Z4796 u8 8) u56 56) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6877 u68 68) u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2029,(R u63 Z3271 63),Z5115⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5966 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1320 90),Z7041,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2531 113),Z3849⟩,⟨⟨(R u15 Z518 15),Z6518,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,Z7432,Z1495,Z1495⟩,(R u88 Z2900 88),(R Z4310 u86 86)⟩,⟨⟨Z715,(R Z6763 u68 68),Z715,Z715⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z7763 u116 116),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u127 Z3154 127),(R (R Z4901 u8 8) u56 56)⟩,⟨⟨(R u84 Z949 84),Z6906,(R u84 Z949 84),(R u84 Z949 84)⟩,(R u106 Z2181 106),Z3345,Z5192⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z6026 u68 68),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1336 90),(R Z7134 u116 116),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u113 Z2573 113),Z3884⟩,⟨⟨Z580,(R Z6676 u108 108),Z580,Z580⟩,⟨(R Z1526 u26 26),(R Z7594 u116 116),(R Z1526 u26 26),(R Z1526 u26 26)⟩,(R Z2987 u26 26),(R Z4544 u56 56)⟩,⟨⟨(R u79 Z745 79),(R Z6816 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R Z7846 u108 108) u116 116),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,Z3212,Z4964⟩,⟨⟨(R Z1070 u86 86),Z6944,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2238 u108 108),Z3493,(R (R (R Z5412 u48 48) u56 56) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5417 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1081,(R Z6968 u116 116),Z1081,Z1081⟩,Z2252,Z3521⟩,⟨⟨(R u15 Z314 15),Z6042,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1341,Z7168,Z1341,Z1341⟩,(R u49 Z2595 49),(R (R Z3986 u8 8) u86 86)⟩,⟨⟨Z590,(R Z6690 u116 116),Z590,Z590⟩,⟨(R u90 Z1538 90),Z7633,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u90 Z3006 90),(R (R Z4636 u39 39) u48 48)⟩,⟨⟨(R u79 Z750 79),(R (R Z6824 u68 68) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z1919 u102 102),Z3223,Z4997⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5704 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1159 88),Z6992,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2378,Z3613⟩,⟨⟨(R u1 Z424 1),(R Z6214 u108 108),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,Z7238,Z1393,Z1393⟩,(R u113 Z2731 113),(R Z4092 u39 39)⟩,⟨⟨(R u79 Z647 79),(R Z6729 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,Z7688,Z1629,Z1629⟩,(R u127 Z3062 127),Z4732⟩,⟨⟨(R u79 Z791 79),(R Z6848 u68 68),(R u79 Z791 79),(R u79 Z791 79)⟩,(R u40 (R u38 Z1939 38) 40),(R u127 Z3253 127),(R Z5052 u48 48)⟩⟩,⟨⟨⟨Z113,(R (R Z5869 u48 48) u56 56),Z113,Z113⟩,⟨(R Z1259 u26 26),(R Z7024 u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R Z2504 u104 104),Z3763⟩,⟨⟨(R u106 Z492 106),Z6303,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1438 84),Z7294,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2805 u86 86) u102 102),Z4186⟩,⟨⟨Z694,(R Z6749 u68 68),Z694,Z694⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7731 u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z3120 u108 108),(R Z4836 u8 8)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z6882 u68 68) u116 116),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,(R u106 Z2110 106),(R u127 Z3295 127),(R Z5134 u48 48)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5994 u68 68),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1325 90),Z7070,(R u90 Z1325 90),(R u90 Z1325 90)⟩,(R u113 Z2536 113),Z3864⟩,⟨⟨(R u79 Z544 79),Z6570,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1502,Z7442,Z1502,Z1502⟩,(R u49 Z2929 49),Z4464⟩,⟨⟨Z720,(R Z6784 u68 68),Z720,Z720⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z7788 u108 108) u116 116),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u127 Z3166 127),Z4919⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z6915,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R (R u106 Z2186 106) u108 108),Z3432,(R Z5350 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1085,(R Z6977 u108 108),Z1085,Z1085⟩,Z2319,Z3542⟩,⟨⟨(R u79 Z335 79),Z6078,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1349,Z7191,Z1349,Z1349⟩,(R u49 Z2607 49),(R Z4006 u8 8)⟩,⟨⟨(R Z614 u108 108),(R Z6706 u116 116),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1553,(R Z7640 u116 116),Z1553,Z1553⟩,(R u63 Z3023 63),Z4688⟩,⟨⟨(R u79 Z754 79),(R Z6828 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u40 (R u38 Z1926 38) 40),Z3228,Z5006⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5748 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z6997,Z1181,Z1181⟩,Z2390,Z3618⟩,⟨⟨(R u65 Z440 65),Z6242,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R Z7245 u116 116),Z1404,Z1404⟩,(R u113 Z2739 113),(R Z4108 u48 48)⟩,⟨⟨(R u79 Z659 79),(R Z6735 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1646 88),Z7695,(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z3082,(R (R Z4747 u8 8) u48 48)⟩,⟨⟨Z810,(R Z6854 u68 68),Z810,Z810⟩,(R u38 Z1944 38),(R u127 Z3258 127),(R Z5075 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5891,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1268 90),(R Z7029 u108 108),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2524 49),Z3773⟩,⟨⟨(R u90 Z499 90),(R Z6430 u108 108),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1465,(R Z7357 u108 108),Z1465,Z1465⟩,(R u127 Z2840 127),(R Z4270 u86 86)⟩,⟨⟨Z702,(R Z6754 u68 68),Z702,Z702⟩,⟨Z1809,Z7739,Z1809,Z1809⟩,Z3124,(R (R (R Z4880 u8 8) u39 39) u56 56)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z6889,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,(R u106 Z2167 106),Z3316,(R Z5145 u56 56)⟩⟩,⟨⟨⟨Z247,(R (R Z6010 u68 68) u108 108),Z247,Z247⟩,⟨(R u90 Z1329 90),Z7107,(R u90 Z1329 90),(R u90 Z1329 90)⟩,(R u49 Z2543 49),Z3875⟩,⟨⟨(R u79 Z555 79),(R Z6610 u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R (R Z7480 u108 108) u116 116),Z1509,Z1509⟩,(R u113 Z2947 113),(R Z4498 u48 48)⟩,⟨⟨(R u15 Z726 15),(R Z6791 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1828 36),Z7806,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3195,(R Z4941 u86 86)⟩,⟨⟨Z1023,Z6933,Z1023,Z1023⟩,Z2193,Z3451,(R (R Z5369 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5648 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z6981,Z1095,Z1095⟩,Z2345,Z3561⟩,⟨⟨(R u79 Z344 79),Z6096,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R Z7199 u116 116),Z1366,Z1366⟩,(R u113 Z2635 113),(R Z4028 u8 8)⟩,⟨⟨Z618,(R Z6718 u68 68),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7648,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3037 63),(R (R Z4710 u48 48) u56 56)⟩,⟨⟨(R u15 Z761 15),(R Z6837 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u38 Z1930 38),(R u63 Z3238 63),(R (R Z5032 u39 39) u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5832 u39 39) u48 48) u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z7004 u108 108),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3703⟩,⟨⟨Z459,Z6262,Z459,Z459⟩,⟨(R u84 Z1425 84),(R Z7260 u108 108),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u38 Z2773 38),(R Z4126 u86 86)⟩,⟨⟨Z677,(R Z6739 u68 68),Z677,Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7720 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3087,(R (R Z4788 u8 8) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6871 u68 68) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2025 u104 104),(R u127 Z3263 127),(R (R Z5085 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5958 u68 68),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1317 90),(R Z7034 u116 116),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2528 113),Z3842⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z6482 u116 116),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1481,Z7423,Z1481,Z1481⟩,(R u127 Z2852 127),(R (R Z4302 u56 56) u86 86)⟩,⟨⟨Z710,(R Z6760 u68 68),Z710,Z710⟩,⟨(R Z1814 u100 100),Z7757,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3140 63),(R (R (R Z4898 u8 8) u48 48) u56 56)⟩,⟨⟨Z936,Z6899,Z936,Z936⟩,(R u106 Z2171 106),Z3325,(R Z5188 u48 48)⟩⟩,⟨⟨⟨Z284,(R (R Z6020 u68 68) u116 116),Z284,Z284⟩,⟨(R u90 Z1333 90),(R Z7123 u108 108),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u49 Z2550 49),Z3880⟩,⟨⟨Z569,(R Z6654 u108 108),Z569,Z569⟩,⟨Z1516,Z7588,Z1516,Z1516⟩,(R u113 Z2956 113),(R Z4524 u39 39)⟩,⟨⟨(R u79 Z742 79),(R Z6810 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1832 36),(R Z7816 u116 116),(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z3201,(R Z4950 u86 86)⟩,⟨⟨Z1046,(R Z6941 u108 108),Z1046,Z1046⟩,Z2230,Z3465,(R (R Z5405 u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R Z6987 u108 108),Z1141,Z1141⟩,(R u38 Z2357 38),Z3589⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z6158 u116 116),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1388,(R Z7233 u108 108),Z1388,Z1388⟩,(R u49 Z2706 49),Z4052⟩,⟨⟨(R u15 Z634 15),(R Z6722 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7679 u108 108) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3051 127),(R Z4718 u48 48)⟩,⟨⟨(R u79 Z787 79),(R Z6844 u68 68),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u40 (R u38 Z1935 38) 40),(R u127 Z3249 127),Z5046⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z7011 u108 108),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3719⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z6282 u116 116),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1433 90),(R Z7285 u108 108),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2801 u86 86),Z4168⟩,⟨⟨Z690,(R (R Z6745 u68 68) u116 116),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7726 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3101,(R (R Z4798 u8 8) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6878 u68 68) u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2083,(R u127 Z3291 127),(R Z5123 u48 48)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5970 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1321 90),Z7043,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2532 113),Z3854⟩,⟨⟨(R u15 Z519 15),Z6534,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,Z7434,Z1496,Z1496⟩,(R (R Z2906 u104 104) u116 116),Z4327⟩,⟨⟨Z716,(R Z6780 u68 68),Z716,Z716⟩,⟨(R u36 Z1820 36),Z7764,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u127 Z3162 127),Z4908⟩,⟨⟨(R u84 Z950 84),Z6907,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u106 Z2182 106),Z3412,(R Z5315 u86 86)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),(R Z6027 u68 68),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1337 90),(R Z7149 u116 116),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u113 Z2574 113),Z3885⟩,⟨⟨Z581,(R (R Z6678 u108 108) u116 116),Z581,Z581⟩,⟨(R u90 Z1527 90),Z7597,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R (R Z2989 u26 26) u42 42),Z4548⟩,⟨⟨(R u79 Z746 79),(R Z6817 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z7848 u108 108),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,Z3217,Z4979⟩,⟨⟨(R Z1071 u86 86),Z6945,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R Z2240 u108 108),Z3495,(R (R Z5413 u48 48) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z6971,Z1082,Z1082⟩,(R u36 Z2262 36),Z3524⟩,⟨⟨(R u15 Z317 15),Z6050,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1343,(R Z7170 u116 116),Z1343,Z1343⟩,(R u49 Z2596 49),(R Z3990 u8 8)⟩,⟨⟨Z591,(R Z6692 u116 116),Z591,Z591⟩,⟨(R u90 Z1539 90),Z7635,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u106 (R u90 Z3007 90) 106),Z4676⟩,⟨⟨(R u79 Z751 79),(R Z6825 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z1920 u102 102),Z3224,(R Z4998 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5706 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1161 88),Z6993,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u106 Z2380 106),Z3614⟩,⟨⟨(R u1 Z426 1),(R Z6222 u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z7240,Z1394,Z1394⟩,(R u113 Z2732 113),Z4098⟩,⟨⟨(R u79 Z648 79),(R Z6730 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),Z7691,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3063 127),(R Z4738 u8 8)⟩,⟨⟨(R u79 Z792 79),(R (R Z6851 u68 68) u108 108),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u40 (R u38 Z1940 38) 40),(R u127 Z3254 127),(R Z5053 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5870 u48 48) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1260 u26 26),Z7025,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R (R Z2505 u104 104) u108 108),Z3765⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z6330 u108 108),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1447,Z7295,Z1447,Z1447⟩,(R u63 Z2824 63),(R Z4262 u86 86)⟩,⟨⟨Z695,(R Z6751 u68 68),Z695,Z695⟩,⟨Z1765,Z7733,Z1765,Z1765⟩,(R (R Z3121 u108 108) u116 116),(R (R Z4855 u8 8) u48 48)⟩,⟨⟨(R Z887 u20 20),(R Z6883 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u106 Z2112 106),(R u127 Z3296 127),(R Z5135 u56 56)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5998 u68 68),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1326 90),(R Z7077 u108 108),(R u90 Z1326 90),(R u90 Z1326 90)⟩,(R u113 Z2537 113),Z3866⟩,⟨⟨(R u79 Z545 79),(R Z6582 u108 108),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1503,(R Z7450 u116 116),Z1503,Z1503⟩,(R u49 Z2932 49),Z4470⟩,⟨⟨Z721,(R Z6785 u68 68),Z721,Z721⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z7789 u108 108),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,Z3177,Z4920⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6921,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R (R u106 Z2188 106) u108 108),Z3434,(R Z5351 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5597,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1086,Z6978,Z1086,Z1086⟩,Z2342,Z3553⟩,⟨⟨(R u79 Z340 79),(R Z6082 u108 108),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,Z7192,Z1355,Z1355⟩,(R u113 Z2632 113),(R Z4008 u8 8)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z6713 u68 68),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7641,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3024 63),Z4692⟩,⟨⟨(R u79 Z757 79),(R (R Z6834 u68 68) u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u40 (R u38 Z1927 38) 40),Z3229,(R Z5008 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5749 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6998 u116 116),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u106 Z2393 106),Z3619⟩,⟨⟨(R u65 Z446 65),Z6246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z7246,Z1413,Z1413⟩,(R u113 Z2744 113),(R Z4112 u56 56)⟩,⟨⟨(R u79 Z660 79),(R Z6736 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1647 88),Z7697,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z3084,(R (R Z4748 u8 8) u56 56)⟩,⟨⟨Z811,(R (R Z6858 u68 68) u108 108),Z811,Z811⟩,Z2015,(R u127 Z3259 127),(R Z5076 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5935 u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,(R Z7030 u108 108),Z1287,Z1287⟩,(R u113 Z2525 113),Z3774⟩,⟨⟨(R u106 Z500 106),(R Z6438 u116 116),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1470,(R Z7390 u108 108),Z1470,Z1470⟩,(R u127 Z2846 127),(R Z4271 u86 86)⟩,⟨⟨Z704,(R Z6755 u68 68),Z704,Z704⟩,⟨Z1810,Z7742,Z1810,Z1810⟩,(R u63 Z3127 63),(R (R Z4891 u8 8) u56 56)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z6891,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,(R u106 Z2168 106),Z3317,Z5146⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R Z6012 u68 68) u108 108),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1330 90),(R Z7113 u108 108),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 Z2545 49),Z3876⟩,⟨⟨(R u79 Z556 79),(R Z6618 u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z7481 u108 108),Z1510,Z1510⟩,(R u113 Z2952 113),(R Z4500 u48 48)⟩,⟨⟨(R u15 Z727 15),(R Z6792 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R (R Z7809 u108 108) u116 116),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,Z3196,(R Z4946 u86 86)⟩,⟨⟨Z1025,Z6934,Z1025,Z1025⟩,Z2210,Z3456,(R (R Z5370 u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z6982,Z1096,Z1096⟩,Z2347,Z3572⟩,⟨⟨(R u79 Z346 79),Z6098,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z7200,Z1381,Z1381⟩,(R u113 Z2636 113),(R (R Z4034 u8 8) u48 48)⟩,⟨⟨(R u15 Z621 15),(R Z6719 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7650,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3045 127),(R (R Z4712 u48 48) u56 56)⟩,⟨⟨(R u15 Z764 15),(R Z6838 u68 68),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u38 Z1931 38),(R u63 Z3244 63),(R (R Z5033 u39 39) u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z7006 u116 116),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3704⟩,⟨⟨(R Z480 u26 26),Z6270,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1426,(R Z7262 u116 116),Z1426,Z1426⟩,Z2781,Z4142⟩,⟨⟨Z682,(R Z6740 u68 68),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7723 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3091,(R (R (R Z4791 u8 8) u39 39) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2027 u104 104),(R u63 Z3265 63),(R Z5086 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5959 u68 68),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1318 90),(R Z7035 u116 116),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2529 113),Z3847⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z6490,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1482,(R Z7429 u108 108),Z1482,Z1482⟩,Z2855,(R Z4306 u86 86)⟩,⟨⟨Z711,(R (R Z6761 u68 68) u116 116),Z711,Z711⟩,⟨(R Z1815 u100 100),(R (R Z7760 u108 108) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3151 127),(R (R Z4899 u8 8) u48 48)⟩,⟨⟨(R Z940 u20 20),Z6902,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u106 Z2179 106),Z3327,(R Z5189 u48 48)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z6022 u68 68),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1334 90),(R Z7125 u116 116),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u49 Z2551 49),Z3881⟩,⟨⟨Z576,(R Z6662 u116 116),Z576,Z576⟩,⟨Z1520,Z7589,Z1520,Z1520⟩,(R u113 Z2958 113),(R Z4540 u48 48)⟩,⟨⟨(R u79 Z743 79),(R (R Z6813 u68 68) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1833 36),(R Z7833 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z3208,(R Z4951 u86 86)⟩,⟨⟨Z1048,Z6942,Z1048,Z1048⟩,(R Z2236 u108 108),Z3467,(R Z5406 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5662,Z35,Z35⟩,⟨Z1142,Z6988,Z1142,Z1142⟩,Z2358,Z3591⟩,⟨⟨(R u1 Z411 1),(R Z6160 u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1389,(R Z7235 u116 116),Z1389,Z1389⟩,(R u49 Z2707 49),(R Z4058 u86 86)⟩,⟨⟨Z643,(R (R Z6726 u68 68) u108 108),Z643,Z643⟩,⟨Z1606,(R Z7682 u116 116),Z1606,Z1606⟩,(R u127 Z3056 127),(R Z4720 u48 48)⟩,⟨⟨(R u79 Z788 79),(R (R Z6845 u68 68) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u40 (R u38 Z1936 38) 40),(R u127 Z3250 127),(R Z5047 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5863 u48 48) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,Z7012,Z1235,Z1235⟩,(R (R Z2501 u104 104) u108 108),Z3739⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z6286,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z7286 u108 108),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,(R (R Z2802 u86 86) u102 102),(R Z4174 u48 48)⟩,⟨⟨Z691,(R Z6746 u68 68),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7727 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3110,(R (R Z4809 u8 8) u48 48)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6879 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2105 u42 42),(R u127 Z3292 127),(R Z5124 u56 56)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5978 u68 68),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1322 90),(R Z7048 u108 108),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u113 Z2533 113),Z3860⟩,⟨⟨(R u15 Z529 15),Z6540,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1497,(R Z7439 u108 108),Z1497,Z1497⟩,Z2912,(R Z4354 u48 48)⟩,⟨⟨Z717,(R Z6781 u68 68),Z717,Z717⟩,⟨(R u36 Z1821 36),(R Z7766 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3163 127),Z4910⟩,⟨⟨(R u84 Z951 84),(R Z6912 u108 108),(R u84 Z951 84),(R u84 Z951 84)⟩,(R (R u106 Z2183 106) u108 108),Z3417,(R Z5316 u86 86)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z6028 u68 68),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1338 90),(R Z7163 u108 108),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u113 Z2575 113),(R Z3895 u8 8)⟩,⟨⟨Z585,(R (R Z6680 u108 108) u116 116),Z585,Z585⟩,⟨Z1529,Z7599,Z1529,Z1529⟩,(R (R Z2990 u26 26) u42 42),Z4550⟩,⟨⟨(R u79 Z747 79),(R Z6819 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z7849 u116 116),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,Z3218,(R Z4987 u48 48)⟩,⟨⟨(R Z1072 u86 86),Z6961,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2241,Z3496,(R (R Z5414 u48 48) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16251 ok16251)
