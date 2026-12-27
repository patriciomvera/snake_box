import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s35180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 990900780679086116) (lf 57349)) (node (lf 86322065875085) (lf 6862873421732043227152) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477220814650114056) (lf 9298122883533751631926) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15772246187) (lf 738665108900970504) (lf 15772246187) (lf 15772246187))) (node (node (lf 13745036271621) (lf 3383707) (lf 8707908131370195288106) (lf 13745036271621)) (node (lf 94569074278532) (lf 6420241640352802766872) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916741) (lf 1004403881369075724) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982748884) (lf 666609713886167052) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11745239183) (lf 981891931620196380) (lf 7748515317645549535288) (lf 11745239183)) (node (lf 130853629149350) (lf 8043600157037493141532) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003407790235) (lf 1004403883113906214) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 990907376138338316) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 107214598111286) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 123159664394326) (lf 12550824107) (lf 12550824107)) (node (lf 1876069) (lf 909835982755938374) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 9002893894868871446548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335435) (lf 3424599) (lf 9003074047650059616292) (lf 1335435)) (node (lf 8117288054694580748428) (lf 113259361976336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033730061) (lf 8265105228598277226574) (lf 5033730061) (lf 5033730061)) (node (lf 1958123) (lf 8707628889501600137224) (lf 1958123) (lf 1958123))) (node (node (lf 83572548509830) (lf 878297594512916496) (lf 909834881834975280) (lf 83572548509830)) (node (lf 32438747504683) (lf 6863008534118911098904) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704470204565) (lf 738671709124853780) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 7231862344203410636812) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 12483584058) (lf 9003056044246666379320) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 11543314476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008927827197329564) (lf 1044928579018416170) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 7748371182666264117268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143619751945) (lf 981891933633462330) (lf 18143619751945) (lf 18143619751945)) (node (lf 1417373) (lf 9297978762848117375020) (lf 1417373) (lf 1417373)) (node (lf 15906676933) (lf 1062960569982378058) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 8707908119275567382548) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9002902911963730853926) (lf 9463472261)) (node (lf 1237135) (lf 9150359758868735950864) (lf 1237135) (lf 1237135)) (node (lf 15101190289) (lf 738665112055087112) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 7748434226463977652232) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 129757136912432) (lf 13624500363)) (node (lf 24741897609229) (lf 8265105198911463276568) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711868629) (lf 120956211945492) (lf 16711868629) (lf 16711868629)) (node (lf 16712130745) (lf 9002776796880513089548) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 16912769148) (lf 8707908145663846449220) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 138550143057966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 193520556818464) (lf 882803389875388466) (lf 193520556818464) (lf 193520556818464)) (node (lf 3285391) (lf 9002776801278559600660) (lf 3285391) (lf 3285391))) (node (node (lf 10805780629) (lf 981897981551394894) (lf 10805780629) (lf 10805780629)) (node (lf 1663171) (lf 9298113870836938735660) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1062977062656868447) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 8707628904894762926116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 990889785965297706) (lf 2617434119)) (node (lf 1319065) (lf 6346382606463792283672) (lf 1319065) (lf 1319065)) (node (lf 133605361377491) (lf 1044909887320743944) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131093) (lf 7453376393276635529224) (lf 8121131093) (lf 8121131093))) (node (node (lf 86321394720901) (lf 1135014318682636312) (lf 990900781618610226) (lf 86321394720901)) (node (lf 130303739076749) (lf 6420241642551826022428) (lf 130303739076749) (lf 130303739076749)) (node (lf 67626072694859) (lf 1004411579561197604) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 990893082486964236) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980732527781374738436) (lf 1008913530458210348) (lf 9003074068540780544074) (lf 83418980732527781374738436)) (node (lf 1107986125593821334) (lf 13825065032) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892581) (lf 1062972119954849848) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 990889784488902676) (lf 3326229) (lf 3326229))) (node (node (lf 12550643867) (lf 1135024766928781398) (lf 12550643867) (lf 12550643867)) (node (lf 43435608825863) (lf 1008901980485648430) (lf 43435608825863) (lf 43435608825863)) (node (lf 16712016103) (lf 8559919828922833928200) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 8560090981101837107236) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 7748542328248197529636) (lf 155659)) (node (lf 121506572230797) (lf 85771570872336) (lf 121506572230797) (lf 121506572230797)) (node (lf 5302214667) (lf 1008908577555415098) (lf 5302214667) (lf 5302214667)) (node (lf 8389501029) (lf 7305649318299359805448) (lf 8389501029) (lf 8389501029))) (node (node (lf 9739988966106397196292) (lf 3539327) (lf 882803388063301680) (lf 9739988966106397196292)) (node (lf 1368103) (lf 7600833261072361553944) (lf 1368103) (lf 1368103)) (node (lf 134705007206611) (lf 1004411577950584844) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 1134996726765027356) (lf 9002893914660080746552) (lf 11745222791)) (node (lf 167129056133164) (lf 7822347314543632957468) (lf 167129056133164) (lf 167129056133164)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549869) (lf 1098999264753647628) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268893331) (lf 981891933365026870) (lf 10268893331) (lf 10268893331)) (node (lf 16845856939) (lf 136354072559706) (lf 16845856939) (lf 16845856939)) (node (lf 7047258149) (lf 120959567388742) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 8707754996888236507156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 891803990382477350) (lf 7158066364012550996100)) (node (lf 221207) (lf 123154966773776) (lf 221207) (lf 221207)) (node (lf 182526178574348) (lf 8265123246295321624660) (lf 182526178574348) (lf 182526178574348)) (node (lf 16040943823) (lf 882780298319101960) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 878304191582781456) (lf 1062957271447273520) (lf 2885787659)) (node (lf 102816082665643) (lf 8264961083723387158552) (lf 102816082665643) (lf 102816082665643)) (node (lf 12617996332616565440534) (lf 81370236190740) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621122665) (lf 990882087370522636) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805715081) (lf 589891) (lf 990900782826569796) (lf 10805715081)) (node (lf 3422855189) (lf 119858310889516) (lf 3422855189) (lf 3422855189)) (node (lf 1135030266232471708) (lf 122607894986800) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023647) (lf 9002749779680795328532) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345598996) (lf 1135009371618508858) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 954857684640268332) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 122610312167506) (lf 15369543845) (lf 15369543845)) (node (lf 3408175) (lf 747687701318516772) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 9003056034351061729318) (lf 10000375941)) (node (lf 1318945) (lf 9150422809263519252496) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 74773166424072) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7231952413996934955016) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957195) (lf 774708756306296856) (lf 1099008059235991600) (lf 1140957195)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711868569) (lf 1062930883168428052) (lf 16711868569) (lf 16711868569)) (node (lf 16712016057) (lf 909804095509233676) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161240211) (lf 878301994438541356) (lf 9002920943954426413126) (lf 14161240211)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843421) (lf 122610311905330) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 891794094777827348) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 1135020366734786638) (lf 101715631349897) (lf 101715631349897)) (node (lf 6778691653) (lf 8265123224305089069100) (lf 6778691653) (lf 6778691653)) (node (lf 16577781927) (lf 1099008059235991647) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 882795691481890852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 7305793452179133595690) (lf 11208302727)) (node (lf 1335331) (lf 94568200896536) (lf 1335331) (lf 1335331)) (node (lf 8043744303020015894674) (lf 666609717040283660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028083) (lf 990902977823326216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6346382602072256233604) (lf 878296495806578716) (lf 990902980641898546) (lf 6346382602072256233604)) (node (lf 26941189349415) (lf 7600833263271384809500) (lf 26941189349415) (lf 26941189349415)) (node (lf 12765696389844703002650) (lf 1004418176631062564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846119099) (lf 7305793435686459179020) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321931657349) (lf 1135014320024813612) (lf 9003074072938827055186) (lf 86321931657349)) (node (lf 66524279136281) (lf 15033172040) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 7231952420594004721684) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 9298113871936450363438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 6124985639985762959368) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 990893084097576996) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 990907377748951076) (lf 1204357)) (node (lf 121506840682645) (lf 7600761199080276983824) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 1008922871206674504) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 8707601867903835865096) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205143287027277830) (lf 123156241842243) (lf 891813885987192880) (lf 9740205143287027277830)) (node (lf 100617059360903) (lf 9150359763266782461976) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443482325) (lf 120955675074572) (lf 16443482325) (lf 16443482325)) (node (lf 16712130803) (lf 8559955859918876213260) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 11543273516) (lf 9002902921859335503928) (lf 1187857)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 1044926379995160614) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 6125057704176870785044) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 138555109113976) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 1062972120894373958) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 8707773011286746021908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 9002812839971183280166) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 6715389541134645952528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 9150593986731289870426) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 120955406254088) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 954870333050617872) (lf 1062958370958917680) (lf 9597722763)) (node (lf 8633913991695816810658) (lf 7896044216647034552344) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16577650899) (lf 1004410478975811604) (lf 16577650899) (lf 16577650899)) (node (lf 13872496543863466164280) (lf 9002758782482003574796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111379) (lf 14228676692) (lf 990902981849858116) (lf 1812111379)) (node (lf 7852204069) (lf 100067235512366) (lf 7852204069) (lf 7852204069)) (node (lf 778327) (lf 122608834625584) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 7748380189865518874644) (lf 8658067553) (lf 8658067553))) (node (node (lf 84122774184073) (lf 117660831105096) (lf 84122774184073) (lf 84122774184073)) (node (lf 1507488) (lf 7822347323339725979692) (lf 1507488) (lf 1507488)) (node (lf 7986815079) (lf 1098993765584724050) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 9002758795676143108132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 882798990016774186) (lf 13221666949)) (node (lf 2214797329) (lf 8265069165716397735952) (lf 2214797329) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 1004410478170505224) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 990893082218528776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946296333) (lf 878304192119652376) (lf 7305793456577180106802) (lf 1946296333)) (node (lf 11611234469) (lf 10469572636) (lf 11611234469) (lf 11611234469)) (node (lf 16711950489) (lf 765702102982148132) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 1098955282677366796) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677893651) (lf 107213927022636) (lf 9003056051943247773766) (lf 1677893651)) (node (lf 135802102669463) (lf 12482838586) (lf 135802102669463) (lf 135802102669463)) (node (lf 876645) (lf 1004410481391730744) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 1044916484390125588) (lf 3178765) (lf 3178765))) (node (node (lf 6789122479188201341064) (lf 1008922871206674467) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125358554259650) (lf 9298276000423524368428) (lf 125358554259650) (lf 125358554259650)) (node (lf 66527500755017) (lf 6272523563778688778248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506491) (lf 1044925280483147812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 8707746001783609655338) (lf 11208417415)) (node (lf 417827) (lf 10201137176) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 747674510333100044) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 9002956938666584981512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 774704907278172292) (lf 878304192388087836) (lf 8560235103986494619698) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 8264916049926136627228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003542139091) (lf 1044957720103157796) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619436) (lf 9002893890470824935436) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 702645114753925252) (lf 927848737299611694) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136901614297241) (lf 117661569302606) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 120959433171012) (lf 1892515) (lf 1892515)) (node (lf 3277083) (lf 990893083023835156) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 1117015865977405536) (lf 1286173) (lf 1286173)) (node (lf 963883583311200390) (lf 9298276001523035996206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 6789068426640514777096) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 7305793448880598712356) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1062970469345230884) (lf 1204359)) (node (lf 10537312397) (lf 95667175669776) (lf 10537312397) (lf 10537312397)) (node (lf 1053955576127045770) (lf 1008926169741606984) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484269) (lf 765686706665242632) (lf 16980484269) (lf 16980484269))) (node (node (lf 684626317392527492) (lf 10939924496) (lf 1044936275599491120) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 7600842268271616311320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443416725) (lf 1062926485121916940) (lf 16443416725) (lf 16443416725)) (node (lf 16577880279) (lf 6272631652368769122316) (lf 16577880279) (lf 16577880279))) (node (node (lf 26940249612297) (lf 12214255651) (lf 9002956965054864048184) (lf 26940249612297)) (node (lf 837769598262853778) (lf 9298167905236374257692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218709) (lf 882798991828877354) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 6789140490831622602772) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 954865386523361338) (lf 14429905047) (lf 14429905047)) (node (lf 2072763) (lf 9297942734051098345516) (lf 2072763) (lf 2072763)) (node (lf 16443580645) (lf 120959835824202) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 9002956945263654748180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 8560172046994641551398) (lf 4630618117)) (node (lf 1826977) (lf 7822194185559232315408) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 630578720997998600) (lf 16040714439) (lf 16040714439)) (node (lf 1941737) (lf 6789203534629336137736) (lf 1941737) (lf 1941737))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 1062960569982206000) (lf 11476787339)) (node (lf 1417261) (lf 1116976278525247512) (lf 1417261) (lf 1417261)) (node (lf 16577650839) (lf 909808494965243924) (lf 16577650839) (lf 16577650839)) (node (lf 16712130805) (lf 7231889365801174908940) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570453523) (lf 15033720928) (lf 9002956971651933814852) (lf 5570453523)) (node (lf 1387172460663029796) (lf 116559910174766) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1827031) (lf 14967078960) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 6567806583544469602324) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 136352529055816) (lf 10268893321) (lf 10268893321)) (node (lf 614467) (lf 9150512896649229615148) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 129757136912479) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 7231889378995314442276) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1062942977795948586) (lf 1006706695)) (node (lf 10805813393) (lf 9150593946049359642640) (lf 10805813393) (lf 10805813393)) (node (lf 133605092925651) (lf 945830694914506760) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 7453367386077380771848) (lf 2007157) (lf 2007157))) (node (node (lf 80999653353768227677749252) (lf 981891931351760920) (lf 8560172053591711318066) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 119857237147676) (lf 15906218155) (lf 15906218155)) (node (lf 136353804877976) (lf 828752497765449764) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599027) (lf 9002812825677532119052) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893637) (lf 963877534184423468) (lf 9002956974950468698186) (lf 1677893637)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 843843) (lf 1004418177973239864) (lf 843843) (lf 843843)) (node (lf 3440913) (lf 7231925398996240449556) (lf 3440913) (lf 3440913))) (node (node (lf 6107389979) (lf 981902379597906006) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 837765193034842158) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621353597059760200) (lf 7231754255613330292744) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3178821) (lf 7231925407792333471780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3441021) (lf 990902980105027626) (lf 1122313)) (node (lf 1466531) (lf 119856968712216) (lf 1466531) (lf 1466531)) (node (lf 64327135043605) (lf 76972189679628) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 9003056017858387312648) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 927848736091652124) (lf 9003056040948131495986) (lf 5301739535)) (node (lf 131403384971431) (lf 7822203199355556839452) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139035) (lf 1099000915631702052) (lf 138003542139035) (lf 138003542139035)) (node (lf 1711438235534524524) (lf 9002902897670079692812) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 954848892909928580) (lf 1008913530592428078) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834533905444192282) (lf 123159530176596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990851) (lf 1062957271447494724) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 7305793440084505690132) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635348) (lf 5756068777307456864272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729259987013) (lf 1008906378532159542) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 8560172045895129923620) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 8560181053094384680996) (lf 155653)) (node (lf 10537361557) (lf 7822104113566684741648) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 8265123229802647207990) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 6567779555349635563528) (lf 1941613) (lf 1941613))) (node (node (lf 40133315338245) (lf 3408255) (lf 9003056036550084984874) (lf 40133315338245)) (node (lf 125355869642914) (lf 6715389545532692463640) (lf 125355869642914) (lf 125355869642914)) (node (lf 16443416787) (lf 882782499154460684) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 6567707499954620760076) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 1008895937198424092) (lf 990899682509619256) (lf 13892722831)) (node (lf 130853629149326) (lf 8264961085922410414108) (lf 130853629149326) (lf 130853629149326)) (node (lf 9224371956933029675210) (lf 882796792805621798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599021) (lf 9002956940865608237068) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691175943) (lf 927848737836482614) (lf 3691175943) (lf 3691175943)) (node (lf 12550824091) (lf 136353804124246) (lf 12550824091) (lf 12550824091)) (node (lf 7315726437) (lf 1004413780866187334) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 7453376399873705295892) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3473751) (lf 765703199339659302) (lf 1597579)) (node (lf 270363) (lf 116557896908816) (lf 270363) (lf 270363)) (node (lf 7315480589) (lf 8265123242996786741326) (lf 7315480589) (lf 7315480589)) (node (lf 1958119) (lf 9002776794681489833992) (lf 1958119) (lf 1958119))) (node (node (lf 83572548509828) (lf 819744752043212816) (lf 945863679390810160) (lf 83572548509828)) (node (lf 58827026554891) (lf 819738699897421848) (lf 58827026554891) (lf 58827026554891)) (node (lf 9003002017000365523092) (lf 1004392886789505044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 7305649320498383061004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956873) (lf 13087752250) (lf 9003074058645175894072) (lf 9731956873)) (node (lf 3825623077) (lf 113261241024556) (lf 3825623077) (lf 3825623077)) (node (lf 9298167940976811344028) (lf 1062942977796333610) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056439) (lf 990882087907393556) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 1008908582051905594) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072749) (lf 8264979109117012951084) (lf 2072749) (lf 2072749)) (node (lf 15906676901) (lf 1098989367538212938) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 9003056024455457079316) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 9002920926362240368678) (lf 10000343173)) (node (lf 1826967) (lf 8264961079325340647440) (lf 1826967) (lf 1826967)) (node (lf 1695889) (lf 1004392885984198664) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 990889783683596296) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 878287699444989976) (lf 134155183489072) (lf 1155085)) (node (lf 59926403964965) (lf 9298122867041077215256) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430150809) (lf 122610311659540) (lf 14430150809) (lf 14430150809)) (node (lf 16712114409) (lf 801717702841729036) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013723795) (lf 16913031292) (lf 9003056050843736145988) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 102266795671606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 1004410480989077554) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 801722100888240148) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 1008919577168183374) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1062977070374420584) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 9002776810074652622884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 8707664936990316838954) (lf 4765048839)) (node (lf 15100813465) (lf 6420169582758764707864) (lf 15100813465) (lf 15100813465)) (node (lf 120410953375891) (lf 1062924286098661384) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566565) (lf 990900778800037896) (lf 8389566565) (lf 8389566565))) (node (node (lf 95117487743109) (lf 10940022812) (lf 8560181060790966075442) (lf 95117487743109)) (node (lf 15906218125) (lf 6715389547731715719196) (lf 15906218125) (lf 15906218125)) (node (lf 67626072694811) (lf 909817291058266148) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 8560117989505461846028) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321931657363) (lf 1116987276527599660) (lf 1062970472432238674) (lf 86321931657363)) (node (lf 1515577) (lf 14227767368) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 8560090972305744085012) (lf 3211543) (lf 3211543))) (node (node (lf 14698127515) (lf 1008926169741606947) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 1135002771931070510) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016101) (lf 8707493781512778776584) (lf 16712016101) (lf 16712016101)) (node (lf 3162439) (lf 8707664933691781955620) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 990902979702374436) (lf 77978150488493595035746308)) (node (lf 14832345243) (lf 6346382602065745772560) (lf 14832345243) (lf 14832345243)) (node (lf 7181393995) (lf 8265069188806141919290) (lf 7181393995) (lf 7181393995)) (node (lf 68726792429613) (lf 7453223270889304653832) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79791760533807327459983364) (lf 89619861889040) (lf 120958224842800) (lf 79791760533807327459983364)) (node (lf 56628003266567) (lf 7822194189957278826520) (lf 56628003266567) (lf 56628003266567)) (node (lf 121510330785941) (lf 909804096918732812) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 1135014318951071772) (lf 990900782021263416) (lf 13892706439)) (node (lf 1369121227842879504) (lf 8265069172313467502620) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9224371956382669815962) (lf 1004418176765280294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549853) (lf 8707908114877520871436) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 10268893319) (lf 10268893319)) (node (lf 16845856923) (lf 138553095848026) (lf 16845856923) (lf 16845856923)) (node (lf 7852630117) (lf 122610312069190) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 9002902902068126203924) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1062940778772693030) (lf 1089541)) (node (lf 221199) (lf 136349106503696) (lf 221199) (lf 221199)) (node (lf 182526178525196) (lf 9298167936022699835476) (lf 182526178525196) (lf 182526178525196)) (node (lf 16040943791) (lf 891787497708060680) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 89619861930000) (lf 1098986069003108400) (lf 5033271307)) (node (lf 96218878664843) (lf 9297978751853001097240) (lf 96218878664843) (lf 96218878664843)) (node (lf 12618104422856248672278) (lf 801722103908155412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 8560027917512914272268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 1597512) (lf 8560181070686570725444) (lf 720655664502898824)) (node (lf 7852154917) (lf 123156845821996) (lf 7852154917) (lf 7852154917)) (node (lf 1826911) (lf 107758515421232) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 747678905225494548) (lf 1958111) (lf 1958111))) (node (node (lf 10330428896601853558792) (lf 1135014320964337722) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 981879282807144492) (lf 516151) (lf 516151)) (node (lf 9003074085041038983332) (lf 1044950569250971730) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457327) (lf 6567788577942053109796) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 9003074048749571244070) (lf 11074117765)) (node (lf 2214830105) (lf 1008885487811231760) (lf 2214830105) (lf 2214830105)) (node (lf 50033618231379) (lf 801715506838388744) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 7305739390291907379208) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946263563) (lf 878296495538143256) (lf 7231952437086679138354) (lf 1946263563)) (node (lf 59926672416781) (lf 95667980976156) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711950549) (lf 1062972117538930708) (lf 16711950549) (lf 16711950549)) (node (lf 1121531563521933496) (lf 120955674689548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161436819) (lf 837764099630121004) (lf 1044956073117417542) (lf 14161436819)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304993) (lf 1062972119552196658) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 909808493555744788) (lf 3211529) (lf 3211529))) (node (node (lf 10805780617) (lf 1135020368882270286) (lf 10805780617) (lf 10805780617)) (node (lf 5704818693) (lf 9298140892434703007788) (lf 5704818693) (lf 5704818693)) (node (lf 15503777959) (lf 1099008066416705644) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 891802890870849572) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 7453367404769078444074) (lf 13355786375)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 8929188018558074372242) (lf 1004384090159480844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 8707773004689676255240) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 702640716170477700) (lf 878297595318222876) (lf 8560199075189475590194) (lf 702640716170477700)) (node (lf 61026184060971) (lf 7822194192156302082076) (lf 61026184060971) (lf 61026184060971)) (node (lf 12765696389844702937114) (lf 120957285687332) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9298289549712696230074) (lf 990899679556829196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525703317) (lf 878301994572759086) (lf 1099005867192123496) (lf 117108525703317)) (node (lf 8120639513) (lf 16643981384) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 7305739396888977145876) (lf 3490073) (lf 3490073))) (node (node (lf 14698111115) (lf 1135026963804553306) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 8265123225404600696878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 6272559592575707807752) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 8560118002699601379364) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 8707809048879858073636) (lf 1335429)) (node (lf 10805813389) (lf 7822122127965194256400) (lf 10805813389) (lf 10805813389)) (node (lf 120410416439435) (lf 1117009263874179144) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726061) (lf 9002749773083725561864) (lf 15906726061) (lf 15906726061))) (node (node (lf 9740205143287027277828) (lf 734170311808974864) (lf 909828284765110320) (lf 9740205143287027277828)) (node (lf 127005875364007) (lf 9297933715856727310360) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832803989) (lf 122610311593996) (lf 14832803989) (lf 14832803989)) (node (lf 16712130791) (lf 8707529812508821061644) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175854093) (lf 13087637548) (lf 990902981044551736) (lf 26939175854093)) (node (lf 3959873587) (lf 8265123215508996046876) (lf 3959873587) (lf 3959873587)) (node (lf 139103053766869) (lf 1062972118746890278) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 6272631656766815633428) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 107214866546746) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 6862972516317008347180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852564517) (lf 1098987168514957382) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 9002920916466635718676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 7305793449980110340134) (lf 4630585349)) (node (lf 1319067) (lf 6862963493724590800912) (lf 1319067) (lf 1319067)) (node (lf 13893198023) (lf 9298276025712291807322) (lf 13893198023) (lf 13893198023)) (node (lf 16040960233) (lf 1044909887320358920) (lf 16040960233) (lf 16040960233))) (node (node (lf 10403029131) (lf 963877532305375248) (lf 1098987168514752560) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 8264979098121896673304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134423) (lf 891794096455729172) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259417144) (lf 765688905688498188) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 14362632278) (lf 9002920942854914785348) (lf 3422724115)) (node (lf 7852204053) (lf 102266258800686) (lf 7852204053) (lf 7852204053)) (node (lf 778319) (lf 111057050353712) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 8707610881700160389140) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715094462613) (lf 119859854393416) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 7896134299634698403884) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1099000918718709842) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 765702099828031524) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 891806189405732906) (lf 13221798021)) (node (lf 6509830169) (lf 8265096187314162008080) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020455122562727954) (lf 891787499385962504) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 8560117987306438590472) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020038157) (lf 927848735823216664) (lf 7453367409167124955186) (lf 3020038157)) (node (lf 95119232770189) (lf 113260167282716) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354475983060) (lf 1004396186398179364) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255332411) (lf 6789203536828359393292) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946329107) (lf 927836092177694764) (lf 9003074066341757288518) (lf 1946329107)) (node (lf 100617327796375) (lf 113262180548666) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 891813887665029176) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 1062930883168043028) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1008922877850550356) (lf 1269787) (lf 1269787)) (node (lf 116561454579844) (lf 7822239238048180518958) (lf 116561454579844) (lf 116561454579844)) (node (lf 66527500738633) (lf 630578717843881992) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 1062939679261065252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 8560181056392919564330) (lf 13355901063)) (node (lf 1351843) (lf 113259898847256) (lf 1351843) (lf 1351843)) (node (lf 64327135158341) (lf 1004393985764278284) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641205973) (lf 1044956068956667912) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 774704907479523460) (lf 89620667236380) (lf 9002956961756329164850) (lf 774704907479523460)) (node (lf 91277957943850287122137102) (lf 9150359765465805717532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733439131) (lf 1062939679261450276) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711438235534573684) (lf 990900779068473356) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 7822122132367603810436) (lf 954870335063883822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622809) (lf 123159127523406) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 122610312052804) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 8560117993903508357140) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 1135030262339436640) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 7896044233139708969014) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 7231790284410349322248) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 7453367401470543560740) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1098999266364260388) (lf 1335431)) (node (lf 121506572181645) (lf 100065222246416) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173196812426) (lf 1135030259721961544) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135037413930598572) (lf 7231889363602151653384) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 684626317392527492) (lf 13087408144) (lf 1062950674377408560) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 8043564126041450856472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 134705007206597) (lf 1062972117002059788) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 738667307924226060) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 12215148598) (lf 1044956072177893432) (lf 10035172900632860393480)) (node (lf 1089973376620322978) (lf 95669054717996) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709890928797) (lf 1004410480452206634) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007711) (lf 7231862348601457147924) (lf 1007711) (lf 1007711))) (node (node (lf 7896026202252887867526) (lf 954870335869190202) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550774941) (lf 6863008545114027376684) (lf 12550774941) (lf 12550774941)) (node (lf 15638241477) (lf 122610312101962) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 1044956069761974292) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 9002893904764476096550) (lf 2483200005)) (node (lf 1269911) (lf 7895981161854204739600) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 1004379691844468744) (lf 13893165199) (lf 13893165199)) (node (lf 15973843176) (lf 7231925392399170682888) (lf 15973843176) (lf 15973843176))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 1098989367538040880) (lf 13624270987)) (node (lf 26941055131685) (lf 1134990677303164952) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804116164807) (lf 1004413777510744084) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 7305676342096147333132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 15033983072) (lf 1044956072983199812) (lf 10134659219)) (node (lf 1387172460663029780) (lf 119858445107246) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1827023) (lf 127550328922160) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 7231889370199221420052) (lf 3219847) (lf 3219847))) (node (node (lf 12416393367) (lf 138551552344136) (lf 12416393367) (lf 12416393367)) (node (lf 680003) (lf 9298086849239174463532) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 129757339156588) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 7305676355290286866468) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1098971775351783466) (lf 1543577607)) (node (lf 1319069) (lf 9298167898639304491024) (lf 1319069) (lf 1319069)) (node (lf 118211795902611) (lf 1004418174752014344) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389566579) (lf 990899679288393736) (lf 8389566579) (lf 8389566579))) (node (node (lf 86321394720907) (lf 1008895936929988632) (lf 9002893911361545863218) (lf 86321394720907)) (node (lf 130303739125901) (lf 123155772080156) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354475983000) (lf 882795693293994020) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599019) (lf 7231952416195958210572) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704458261) (lf 981879287706239020) (lf 1044956073385853002) (lf 5704458261)) (node (lf 1107986675685277862) (lf 123157785346106) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 843811) (lf 120958627864632) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 7305712375291212873748) (lf 3457297) (lf 3457297))) (node (node (lf 85232590957988797898440714) (lf 1008923975214694486) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630279) (lf 8264979110216524578862) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 7305541231908302716936) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195205) (lf 7305712384087305895972) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 8707773023381373927466) (lf 13745036271623)) (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 1531287650685304852) (lf 801717705861644300) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1135043461982863572) (lf 9003074032256896827400) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5301985295) (lf 954870333855924252) (lf 9003074055346641010738) (lf 5301985295)) (node (lf 131403384971407) (lf 8264925057125391384604) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 1004396186532397094) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 7748542315054057996300) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 954848893111279748) (lf 1116999921649516590) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11585104751532957909034) (lf 136353669906516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990819) (lf 1062972120760156228) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 990899680093700116) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635340) (lf 83572547584016) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 40136939708425) (lf 8265069186607118663734) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 8707529810309797806088) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 8707745998485074772004) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 8707755005684329529380) (lf 90119)) (node (lf 121506572230805) (lf 9150269686876188377104) (lf 121506572230805) (lf 121506572230805)) (node (lf 6107553867) (lf 9298140897932261146678) (lf 6107553867) (lf 6107553867)) (node (lf 8389501035) (lf 6789140484234552836104) (lf 8389501035) (lf 8389501035))) (node (node (lf 40133852209157) (lf 3441023) (lf 9003074050948594499626) (lf 40133852209157)) (node (lf 125355399856260) (lf 6862963498122637312024) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916693) (lf 1004410478438940684) (lf 14295916693) (lf 14295916693)) (node (lf 8121147507) (lf 6789068428839538032652) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 8560172056890246201400) (lf 11745222795)) (node (lf 130853629116558) (lf 8264979100320919928860) (lf 130853629116558) (lf 130853629116558)) (node (lf 8191345281055680184474) (lf 1004410480183771174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 1044956069225103372) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921751) (lf 954870335600754742) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 138552827412566) (lf 16845856947) (lf 16845856947)) (node (lf 7852597349) (lf 945864779774967878) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 990900779605344276) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3490135) (lf 828753594659766310) (lf 1335443)) (node (lf 270359) (lf 117657408552976) (lf 270359) (lf 270359)) (node (lf 7315431437) (lf 9298276019115222040654) (lf 7315431437) (lf 7315431437)) (node (lf 1958095) (lf 801715503818473480) (lf 1958095) (lf 1958095))) (node (node (lf 1138699) (lf 878301992559493136) (lf 120959432949808) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 7600878297068635340824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 747678908379611156) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7453223273088327909388) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 589859) (lf 7453376426261984362564) (lf 9731940489)) (node (lf 3825623061) (lf 116559775957036) (lf 3825623061) (lf 3825623061)) (node (lf 1135030266232520860) (lf 1098971775352168490) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 8560027921910960783380) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 1008913531397734458) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072733) (lf 9150422824656682041388) (lf 2072733) (lf 2072733)) (node (lf 16443547845) (lf 1099000918181838922) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 9003074038853966594068) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 9002956955159259398182) (lf 11074084997)) (node (lf 1826959) (lf 9297978747454954586128) (lf 1826959) (lf 1826959)) (node (lf 1843345) (lf 747672311309844488) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 8560090965708674318344) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 10939990040) (lf 1062977062656868400) (lf 15944059559947)) (node (lf 59926403964941) (lf 8265123213309972791320) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711950551) (lf 1044916484390510612) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 828739301008605196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 9003074065242245660740) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 12214403126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 1004411580500721714) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326211) (lf 828743699055116308) (lf 3326211) (lf 3326211))) (node (node (lf 10268876937) (lf 1008919579315667022) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1099005860212703327) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 801730896981262372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9002812842170206535722) (lf 9597689991)) (node (lf 1319057) (lf 6715317487938654404632) (lf 1319057) (lf 1319057)) (node (lf 133605092909203) (lf 1098953083654496264) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389566549) (lf 8707754990291166740488) (lf 8389566549) (lf 8389566549))) (node (node (lf 95118293082253) (lf 13087506460) (lf 9002902918560800620594) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 6862963500321660567580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765696389844703002698) (lf 1004413778584485924) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16846250203) (lf 8707691942095406694412) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108257235091) (lf 1116999921515298860) (lf 1098999269451268178) (lf 117108257235091)) (node (lf 3825655833) (lf 14362001480) (lf 3825655833) (lf 3825655833)) (node (lf 1990885) (lf 891820484734795844) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 8707664924895688933396) (lf 3375385) (lf 3375385))) (node (node (lf 12550627475) (lf 1008926174237950042) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 8265069182209072152622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 9002641686692668473352) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211591) (lf 9002812838871671652388) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 8707773020082839044132) (lf 1106053)) (node (lf 88521223348365) (lf 6715317483540607893520) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081278475) (lf 8265123232001670463546) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389500973) (lf 990882087102087176) (lf 8389500973) (lf 8389500973))) (node (node (lf 9740205138888510980100) (lf 94568939282476) (lf 1098976173398310960) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 8043555118842196099096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117112149942421) (lf 945832893937762316) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 7748299120674179547148) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 11543085091) (lf 8560181064089500958776) (lf 13892968591)) (node (lf 167129056133136) (lf 9150512887853136592924) (lf 167129056133136) (lf 167129056133136)) (node (lf 123709890978005) (lf 120957419905062) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980484317) (lf 9003056020057410568204) (lf 16980484317) (lf 16980484317))) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 136354475212896) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 1044943972181205062) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 7748542319452104507412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3440987) (lf 1098969576328527910) (lf 872488965)) (node (lf 188431) (lf 138548129792016) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 909801896485978120) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033385995) (lf 927831143100301328) (lf 120959567183920) (lf 5033385995)) (node (lf 102816082649227) (lf 837753098406936600) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 1004400583371014164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 8707601870102859120652) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 13825761358) (lf 8707755023276515573828) (lf 1204243)) (node (lf 7852154901) (lf 136350985551916) (lf 7852154901) (lf 7852154901)) (node (lf 794719) (lf 122608700391472) (lf 794719) (lf 794719)) (node (lf 137455464202462) (lf 6567788569145960087572) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 10330428900450345598984) (lf 116553870278691) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 1008900880974020652) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1062964968028889170) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 8560036937906308562980) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 801734195516145706) (lf 13221601413)) (node (lf 2214830097) (lf 7822347307946563190800) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 828737104602660872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 7453313342881852227592) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020005387) (lf 878297595049787416) (lf 990893085037101106) (lf 3020005387)) (node (lf 59926403915789) (lf 100066027552796) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101239449) (lf 1099000914557960212) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 1044912086343614476) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 878304193461829676) (lf 1098999268645961798) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843361) (lf 1099000916571226162) (lf 1843361) (lf 1843361)) (node (lf 3293449) (lf 945837291111579668) (lf 3293449) (lf 3293449))) (node (node (lf 12416458905) (lf 963886881576763476) (lf 12416458905) (lf 12416458905)) (node (lf 97926681115941660810297348) (lf 9150593961442522431532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 909817289648767012) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 990899681570095146) (lf 11208351879)) (node (lf 319523) (lf 100065759117336) (lf 319523) (lf 319523)) (node (lf 8929206032956583854226) (lf 738667311078342668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 9002920909869565952008) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774698310208405636) (lf 878301993364799516) (lf 9002920932959310135346) (lf 774698310208405636)) (node (lf 61026184060967) (lf 7895981168451274506268) (lf 61026184060967) (lf 61026184060967)) (node (lf 104576584825607806998102042) (lf 122610311790628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 8560172032700990390284) (lf 2072701) (lf 2072701))) (node (node (lf 117108257235077) (lf 878304193596047406) (lf 1099008066215379052) (lf 117108257235077)) (node (lf 12416639129) (lf 16912449608) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 945863680263340100) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 7453313349478921994260) (lf 3522841) (lf 3522841))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 9150593962542034059310) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 666607514862911496) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 8707691955289546227748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 9002956954059747770404) (lf 1597573)) (node (lf 121506840682637) (lf 9150287701274697891856) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173398212802) (lf 1135023662652096584) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980484325) (lf 747672308155727880) (lf 16980484325) (lf 16980484325))) (node (node (lf 84122371432583) (lf 734172510832263184) (lf 945857082320945200) (lf 84122371432583)) (node (lf 819750800901554310) (lf 6715398552731947221016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16443416773) (lf 1044912086343999500) (lf 16443416773) (lf 16443416773)) (node (lf 16712130775) (lf 9002677717688710758412) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175854089) (lf 11678277678) (lf 8707773031077955321912) (lf 26939175854089)) (node (lf 3959840787) (lf 9150566931048665137180) (lf 3959840787) (lf 3959840787)) (node (lf 121510733455517) (lf 1098969576328912934) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 738671705970737172) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 12282159239) (lf 12282159239)) (node (lf 1532077) (lf 8264925065921484406828) (lf 1532077) (lf 1532077)) (node (lf 6778560549) (lf 1099000917913403462) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 990907376675209236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 7748515307749944885286) (lf 1409392645)) (node (lf 1319063) (lf 774698305577123856) (lf 1319063) (lf 1319063)) (node (lf 16040714443) (lf 122606687084582) (lf 16040714443) (lf 16040714443)) (node (lf 1958125) (lf 1062924286098276360) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 981874338628845584) (lf 120959835652144) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 9297996766251510611992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16577650887) (lf 1004411578487455764) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710125199416) (lf 6567806579146423091212) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 14362894422) (lf 990907379896434756) (lf 5570207763)) (node (lf 7852040213) (lf 11677532206) (lf 7852040213) (lf 7852040213)) (node (lf 1843423) (lf 115455096930352) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 9002758786880050085908) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 123156241842248) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 8043708252224643252268) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 127558113624159) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 6567806592340562624548) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 120957687955498) (lf 7231862348606289805445)) (node (lf 6509830161) (lf 8265105194513416765456) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222074355730) (lf 1004411577682149384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 8707691939896383438856) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946263557) (lf 963859940656201752) (lf 7748515314347014651954) (lf 1946263557)) (node (lf 130303739125925) (lf 116558702215196) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159665344664) (lf 90166329212964) (lf 123159665344664) (lf 123159665344664)) (node (lf 8255266875) (lf 7231925394598193938444) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946361877) (lf 927848737165393964) (lf 990907380299087946) (lf 1946361877)) (node (lf 135801968418983) (lf 116560715481146) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 1004411580903374904) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 1098959680723877908) (lf 3375377) (lf 3375377))) (node (node (lf 3959660571) (lf 1117009268907638868) (lf 3959660571) (lf 3959660571)) (node (lf 125357547602052) (lf 8264961095818015064110) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196222757368004680) (lf 6567671468958578475016) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3350935) (lf 1098968476816900132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 8707755008982864412714) (lf 13356032135)) (node (lf 1368227) (lf 116558433779736) (lf 1368227) (lf 1368227)) (node (lf 46734814781461) (lf 765688908842614796) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 1098999264485212168) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 107212853280796) (lf 1044956071775240242) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 9297933718055750565916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003542139083) (lf 1062972118612672548) (lf 138003542139083) (lf 138003542139083)) (node (lf 1711438235534573676) (lf 8560181039900245147660) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 954848893111279762) (lf 963877534318641198) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 136351858475160) (lf 136353267253326) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925315) (lf 1044942872669577284) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 8707691946493453205524) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 1135030264486920288) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035945575395639430) (lf 8264979114614571089974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 7305577260705321746440) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 7748515306650433257508) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 8707908128071660404772) (lf 1597575)) (node (lf 14832345237) (lf 102264245534736) (lf 14832345237) (lf 14832345237)) (node (lf 8634058124478159274122) (lf 1135043453861691464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 774708755769425936) (lf 1098979471933243440) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 8264925054926368129048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330671253) (lf 1098955282677751820) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 6567779557548658819084) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436872716) (lf 12214362166) (lf 1062970470687408184) (lf 10035244966473436872716)) (node (lf 1089971177395601554) (lf 100067101294636) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053717661) (lf 1004411579963850794) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 7305649324896429572116) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 963877535123947578) (lf 1253401) (lf 1253401)) (node (lf 16980074669) (lf 8264961094718503436332) (lf 16980074669) (lf 16980074669)) (node (lf 15638241445) (lf 1044946171204460618) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 1062970468271489044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7748524314949199642662) (lf 4630683653)) (node (lf 1269903) (lf 8043555114444149587984) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 666607518017028104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 7305712368694143107080) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1116999919636250640) (lf 1098993765584617520) (lf 11476885643)) (node (lf 26941055131661) (lf 8265069170114444247064) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798001593970114710) (lf 945837291984273428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 8560054939110678544396) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 16644333688) (lf 1062970471492714564) (lf 10403094675)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 129749620613168) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 8560054943508725055508) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 954876383787122766) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 134155183489119) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 990885387516067876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 7231925411090868355114) (lf 2617319431)) (node (lf 15100813469) (lf 9298275985030361579536) (lf 15100813469) (lf 15100813469)) (node (lf 133605361361107) (lf 120955406639112) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 8707745983091911983112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 7453376416366379712562) (lf 95117487743115)) (node (lf 11611185293) (lf 136349911810076) (lf 11611185293) (lf 11611185293)) (node (lf 136354475966616) (lf 1004410480049553444) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980599003) (lf 7305739392490930634764) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946329093) (lf 981891932693938220) (lf 1062970471895367754) (lf 1946329093)) (node (lf 1107986675685277846) (lf 136351925076026) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 942187) (lf 122610311954488) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 7453286327881157722132) (lf 3522833) (lf 3522833))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 9150422825756193669166) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598311496) (lf 7453115184498247565320) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3260741) (lf 7453286336677250744356) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133315338247) (lf 3539325) (lf 9002920928561263624234) (lf 40133315338247)) (node (lf 10773348923200854310916) (lf 136349643374616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1531287650685190164) (lf 1004400582834143244) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1117027414004498644) (lf 6051198665889813790732) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956875) (lf 963877533110681628) (lf 7305793459875714990136) (lf 9731956875)) (node (lf 131403384938639) (lf 9150368772665060474908) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410684874907) (lf 122606686961702) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 990902978091761676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 138552693194836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1597603) (lf 1098986069003329604) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 8560172037099036901396) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 6346364587667236257808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259986953) (lf 9298086854736732602422) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 9002677715489687502856) (lf 16846250187) (lf 16846250187)) (node (lf 3457357) (lf 9002893903664964468772) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 9002902910864219226148) (lf 155655)) (node (lf 10537361549) (lf 9297843639466133225488) (lf 10537361549) (lf 10537361549)) (node (lf 7181295691) (lf 954865381221662778) (lf 7181295691) (lf 7181295691)) (node (lf 68726792478765) (lf 7231862342004387381256) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 40133852274697) (lf 3506559) (lf 828760191729549360) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 774702703623634968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510330785989) (lf 891789698409218060) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 1116999920441557020) (lf 8707746009480191049784) (lf 13892706443)) (node (lf 26941189365777) (lf 1008892084880998428) (lf 26941189365777) (lf 26941189365777)) (node (lf 9224371956933029675162) (lf 1004411579695415334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 1062970467734618124) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 84023517546404981246148614) (lf 963877534855512118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550758555) (lf 123159932829786) (lf 12550758555) (lf 12550758555)) (node (lf 7047258181) (lf 1004418178912763974) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 8560181044298291658772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3539287) (lf 882796790993518630) (lf 1597587)) (node (lf 778273) (lf 119856431841296) (lf 778273) (lf 778273)) (node (lf 182523896823820) (lf 8265105231896812109908) (lf 182523896823820) (lf 182523896823820)) (node (lf 1958063) (lf 828737101985349640) (lf 1958063) (lf 1958063))) (node (node (lf 1006739467) (lf 837759150552727568) (lf 1044942872669356080) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 7896026202248525037592) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47834326425623) (lf 1004393986301149204) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 7748371178268217606156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805715085) (lf 1335368) (lf 7748524331441874059332) (lf 10805715085)) (node (lf 7852204083) (lf 117659287601196) (lf 7852204083) (lf 7852204083)) (node (lf 1135028616763703452) (lf 97862910623792) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 8707601874500905631764) (lf 2023663) (lf 2023663))) (node (node (lf 10330320810210796666888) (lf 1116999922454822970) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138550948757660) (lf 927836086473392172) (lf 138550948757660) (lf 138550948757660)) (node (lf 16443547813) (lf 120960372695122) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 6272640672762163413028) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 1098999266498478118) (lf 13221568645)) (node (lf 999887088542466190) (lf 8264979093723850162192) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15034073232) (lf 1004393985495842824) (lf 15034073232) (lf 15034073232)) (node (lf 16846332147) (lf 9002812823478508863496) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740152582155) (lf 13087473688) (lf 1099005860212703280) (lf 24740152582155)) (node (lf 26941055082509) (lf 9298140881439586730008) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101255833) (lf 1044957719029415956) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 882782497342357516) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013756563) (lf 878297596391964716) (lf 8560199086184591867974) (lf 12013756563)) (node (lf 101717107957927) (lf 113261912113206) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585337444088922144) (lf 120958225211442) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3350935) (lf 882786895388868628) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 1117005970372755534) (lf 12416393365) (lf 12416393365)) (node (lf 5704851525) (lf 9298122878036193493036) (lf 5704851525) (lf 5704851525)) (node (lf 16577781959) (lf 1099005867393450088) (lf 16577781959) (lf 16577781959)) (node (lf 3473719) (lf 828752495148138532) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 8707691958588081111082) (lf 10134560903)) (node (lf 1843361) (lf 9297861658262689251352) (lf 1843361) (lf 1843361)) (node (lf 8929206034056162730178) (lf 1099000913752653832) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 9002902895471056437256) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 7748542335944778924082) (lf 95118293049477)) (node (lf 1433647) (lf 774704902646890524) (lf 1433647) (lf 1433647)) (node (lf 12765570287405265141786) (lf 945846088077295652) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16846250171) (lf 9002839847275296391180) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108525670547) (lf 1135001675037114412) (lf 9003056058540317540434) (lf 117108525670547)) (node (lf 8120639543) (lf 14630469704) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 9002812830075578630164) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 1008926176385433690) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 8265096203806836424750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 6051198663690790535176) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 7231952429390097743908) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 9002920925262728740900) (lf 1138821)) (node (lf 10805813397) (lf 702640711539064848) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385788735498) (lf 981901273039798344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590572) (lf 8560027915313891016712) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9740205143286557491204) (lf 117660831105059) (lf 882806686598234160) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 8264916047727113371672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832804037) (lf 1004418175020449804) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 990873291277369356) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 11544059948) (lf 8707755016679445807160) (lf 7600842263877932630150)) (node (lf 167129056116752) (lf 8265096193911231774748) (lf 167129056116752) (lf 167129056116752)) (node (lf 139103322218715) (lf 122610311807014) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 9003074034455920082956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429659287) (lf 1116999922186387510) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 138553498501216) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 1062958370959122502) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 990902978628632596) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7231925408891845099558) (lf 1409359877)) (node (lf 778263) (lf 6420241635954756255760) (lf 778263) (lf 778263)) (node (lf 12322920488879339945998) (lf 9150593984532266614870) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 945830694041813000) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 927848735286345744) (lf 1044943972181000240) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 7600896311467144855576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134471) (lf 882786897200971796) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 9002749775282748817420) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1543675923) (lf 13826023502) (lf 9002902928456405270596) (lf 1543675923)) (node (lf 3825508373) (lf 138550008840236) (lf 3825508373) (lf 3825508373)) (node (lf 778331) (lf 108858027065392) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 7231871355800711905300) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345582600) (lf 116561319460936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515681) (lf 1116987273641525292) (lf 1515681) (lf 1515681)) (node (lf 7449944167) (lf 1062972121699680338) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 8707610890496253411364) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 828755793683021866) (lf 11074183301)) (node (lf 6509830173) (lf 8043708236831480463376) (lf 6509830173) (lf 6509830173)) (node (lf 102157552558725185994768402) (lf 882780300131205128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 7748461248061741924360) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 878301993096364056) (lf 9002839868166017318962) (lf 24740957921293)) (node (lf 11068532859376786243596) (lf 102265050841116) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16711852185) (lf 1004393987374891044) (lf 16711852185) (lf 16711852185)) (node (lf 8389615707) (lf 1062926485121531916) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 94568939323436) (lf 8707908146763358076998) (lf 1220629)) (node (lf 135802102669479) (lf 138550679928886) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 882806688410271800) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 120956211560468) (lf 3326217) (lf 3326217))) (node (node (lf 12416393353) (lf 981901280086278228) (lf 12416393353) (lf 12416393353)) (node (lf 125908377182341) (lf 9298167914032467279916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 6051162634893771505672) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 120957285302308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 8560172049193664806954) (lf 13355835527)) (node (lf 352291) (lf 102264782405656) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 1004392886252634124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 990907375869902856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 774704907479523466) (lf 837759151358033948) (lf 990907378688475186) (lf 774704907479523466)) (node (lf 61026049810471) (lf 8043555121041219354652) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439179) (lf 1044925280483532836) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619436) (lf 8707745985290935238668) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 117108525670533) (lf 107214061240366) (lf 9003074085033454960744) (lf 117108525670533)) (node (lf 16711622839) (lf 116562057658446) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547)) (node (lf 3244315) (lf 7748461254658811691028) (lf 3244315) (lf 3244315))) (node (node (lf 8043618171440365453450) (lf 1117015863829921888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865442498) (lf 9298167915131978907694) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 6567707497755597504520) (lf 7181262891) (lf 7181262891)) (node (lf 3424585) (lf 9002839860469435924516) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1044956070835716132) (lf 1138823)) (node (lf 14832378013) (lf 94567664025616) (lf 14832378013) (lf 14832378013)) (node (lf 981897982089117834) (lf 1008923970718318664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 9002758780282980319240) (lf 15906676909) (lf 15906676909))) (node (node (lf 84122371432581) (lf 878287698908119056) (lf 120958627545136) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 6862972505321892069400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295802005) (lf 1044957718492545036) (lf 14295802005) (lf 14295802005)) (node (lf 16712130743) (lf 6125057699778824273932) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175837705) (lf 13087653934) (lf 9002920936257845018680) (lf 26939175837705)) (node (lf 133603213631667) (lf 9150593952646429409308) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766813) (lf 1099000915765919782) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 6567779561946705330196) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 927848738104918074) (lf 14429642887) (lf 14429642887)) (node (lf 1532061) (lf 9150368781461153497132) (lf 1532061) (lf 1532061)) (node (lf 15906709733) (lf 945866978798223434) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 8707809040083765051412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 990899681301659686) (lf 2483134469)) (node (lf 1319055) (lf 7600833256674315042832) (lf 1319055) (lf 1319055)) (node (lf 13893197967) (lf 122608834625599) (lf 13893197967) (lf 13893197967)) (node (lf 1958121) (lf 1098953083654111240) (lf 1958121) (lf 1958121))) (node (node (lf 13624254603) (lf 981891930814890000) (lf 1044946171204288560) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 1008889885857742872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430036119) (lf 909808493555867668) (lf 14430036119) (lf 14430036119)) (node (lf 136905775554793) (lf 6789167508031340363788) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570256915) (lf 14631329882) (lf 8560235113882099269700) (lf 5570256915)) (node (lf 1387139474911428628) (lf 113261375242286) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1827035) (lf 14764728368) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 765693303735009300) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 123158389325896) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 8265069181109560524844) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 127558315901032) (lf 7986798663) (lf 7986798663)) (node (lf 3326257) (lf 6789167521225479897124) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1044928579018031146) (lf 1105927)) (node (lf 10805813401) (lf 8265123208911926280208) (lf 10805813401) (lf 10805813401)) (node (lf 120410953392339) (lf 909801897895477256) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 9002839845076273135624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020136461) (lf 963877532842246168) (lf 990899682106966066) (lf 3020136461)) (node (lf 11611234445) (lf 117658213859356) (lf 11611234445) (lf 11611234445)) (node (lf 1117015867253227672) (lf 1004400584444756004) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8255135803) (lf 990889783952031756) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 954870334929666092) (lf 8707809069770579001418) (lf 46731190542357)) (node (lf 135801968320663) (lf 117660227125306) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 909828286174543928) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 6789203541226405904404) (lf 3408145) (lf 3408145))) (node (node (lf 6107144219) (lf 1135023667417153620) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276495052932) (lf 9297978763947629002798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621361843598311524) (lf 6789032397843495747592) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3547567) (lf 6789203550022498926628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 9002902914162754109482) (lf 7305658333200028598407)) (node (lf 1400995) (lf 117657945423896) (lf 1400995) (lf 1400995)) (node (lf 64327135158293) (lf 1004396184787566604) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 8707908112678497615880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3154255887) (lf 927831143905607708) (lf 1098999267303784498) (lf 3154255887)) (node (lf 96218744414351) (lf 783712101901647900) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 1098968476817285156) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065756268) (lf 8707754992490189996044) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 954846693886673028) (lf 981891932828155950) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 1044957722250641476) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 9002839851673342902292) (lf 3440925) (lf 3440925))) (node (node (lf 10477894764999764770828) (lf 1135043458626453624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 954863182198407222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 990873291008933896) (lf 15906726059) (lf 15906726059)) (node (lf 3260747) (lf 990899681167441956) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 9003056033251550101540) (lf 1204363)) (node (lf 14832345229) (lf 9664266256) (lf 14832345229) (lf 14832345229)) (node (lf 7315480645) (lf 8043735292514105196622) (lf 7315480645) (lf 7315480645)) (node (lf 7449731119) (lf 8560054936911655288840) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572078723204) (lf 878296495001272336) (lf 891820483057057840) (lf 83572078723204)) (node (lf 1400875) (lf 9297942723055982067736) (lf 1400875) (lf 1400875)) (node (lf 134705007206549) (lf 1099000914021089292) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 6789140486433576091660) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872712) (lf 13087719478) (lf 1098999267706437688) (lf 10035244966473436872712)) (node (lf 1089973376418857106) (lf 102266124582956) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232520916) (lf 122610311839786) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974943) (lf 7453223277486374420500) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 981886984287633466) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980074653) (lf 9150404810258172526636) (lf 16980074653) (lf 16980074653)) (node (lf 16443613413) (lf 1044957722653294666) (lf 16443613413) (lf 16443613413)) (node (lf 3195179) (lf 1098999265290518548) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 8560181054193896308774) (lf 4630814725)) (node (lf 1826971) (lf 8264916043329066860560) (lf 1826971) (lf 1826971)) (node (lf 1843407) (lf 1004384089891045384) (lf 1843407) (lf 1843407)) (node (lf 7852679251) (lf 7453286321284087955464) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 1134996725959720976) (lf 127558113624112) (lf 13624369291)) (node (lf 59926672416811) (lf 9298086838244058185752) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101255893) (lf 1004418175557320724) (lf 15101255893) (lf 15101255893)) (node (lf 136905775456441) (lf 8707628891700623392780) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 16644595832) (lf 1098999268511744068) (lf 12013707411)) (node (lf 65424633258023) (lf 136351119769646) (lf 65424633258023) (lf 65424633258023)) (node (lf 193522637217886) (lf 134148203995184) (lf 193522637217886) (lf 193522637217886)) (node (lf 3260675) (lf 8707628896098669903892) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 963883583041880142) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 9150539918246993887276) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 134155385667700) (lf 15638257863) (lf 15638257863)) (node (lf 3506485) (lf 8560054952304818077732) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 7453286339975785627690) (lf 4764803079)) (node (lf 10805780625) (lf 85772107743256) (lf 10805780625) (lf 10805780625)) (node (lf 120410819158163) (lf 122610311561224) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389599349) (lf 9002893888271801679880) (lf 8389599349) (lf 8389599349))) (node (node (lf 95118293049483) (lf 1116999920173121560) (lf 7748524321546269409330) (lf 95118293049483)) (node (lf 15906218149) (lf 138548935098396) (lf 15906218149) (lf 15906218149)) (node (lf 1794139) (lf 891802892548751396) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 7453313345080875483148) (lf 16980598971) (lf 16980598971))) (node (node (lf 5704491029) (lf 1008900885470511148) (lf 1098999268914397258) (lf 5704491029)) (node (lf 1107986675685179542) (lf 138550948364346) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 106994141370981130044981282) (lf 1044936275599810616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 7748434233061047418900) (lf 3293461) (lf 3293461))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 10537361547) (lf 10537361547)) (node (lf 56630151028807) (lf 927837185985019950) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621361843598295112) (lf 990868892962357256) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3293509) (lf 990889785562644516) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852209159) (lf 3359103) (lf 1098999266766913578) (lf 40133852209159)) (node (lf 125905692565637) (lf 138548666662936) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832804051) (lf 828739303625916428) (lf 14832804051) (lf 14832804051)) (node (lf 1135041812513980628) (lf 6272559594774731063308) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956871) (lf 981874339434151964) (lf 7453367412465659838520) (lf 9731956871)) (node (lf 96218677297294) (lf 7600878299267658596380) (lf 96218677297294) (lf 96218677297294)) (node (lf 138003407855771) (lf 1004400584578973734) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599029) (lf 9002920912068589207564) (lf 16980599029) (lf 16980599029))) (node (node (lf 3691192343) (lf 878304194132918326) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 119861129461846) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8929278100447367282850) (lf 1099000917779185732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 8707745989688981749780) (lf 3359007) (lf 3359007))) (node (node (lf 1279039888305586188) (lf 6715299469142098378768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 6272631650169745866760) (lf 16846250155) (lf 16846250155)) (node (lf 3539277) (lf 7453376408669798318116) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p35180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462a8c8c59b2321460628b9180a32f16748cb529b809e46728cdc05123350a161398284850709cc141443d8a7610f2157c277055d0ace13b82b2856309dc15845038a6e140a1e9c3bd07a50f461de83d0883b0f0420e44178782105a20ac3c10829416613c905888cf0f0c233429b84ea0a6a14bc275052d0a7613a829c856b09dc15a431984f20c6218ec279063911be1e1846e88d30f0c234429584ea0a521fac3bf07e912f629c84bc864309e4190431b84f20c6a18fc279063d0ade13b82b687ef0efc1fb43f3877e0fca1f7c3bf07dd0fc61df83f088330f0420c441b8782106a236c3c308d9142e29b850a8a0f14dc28345058a6e1412284c5370a114a061df9280a4b70dc481a52598b46496a923c3c3248d48ce13b92328afb15f492c52998b4e4812912c27324494a5e0269194a34f09d48d344a180a2128294ac5990cf14a4e0d4929190721da64348768a51f0a5414d85c506054a363138302a51700f41e652898ada19e2412c83f10491f1643487c4a50f01b4123503b8c4e18ea797cf2f20754a16249817487b316841ec52838c2218542bf42fd8e5a0bf4123528180ea172c1fb527f8212041401443cd876a0f3293ec56f003a0a6281ac6971e6306341ae4f2f9e5e3cc423c90349e5f11dc2398f2ea4f704048d5527983aa07e289bc47908ee44da93bc1eb01fa091a40fc7330a6213a422588291056220443b8835103e150c11284aaa4eb165c2f252738e6649c6930824f108249be0fc877d8fae1df2274c1d90dae112c274526d84be0742920d2411fed151e296854687af011c1eb526b8a7214d426952698b821792933c6230c4215fa932c18d06b1498e41c886790d2219a930c52d049e150a77fc41f084a3bfa90dc5a92435497e7cf913f08ea4592822c7230e1d40ee79a904508ea40ea92ecccd1b6611d46bf50bda1563d5423a90bca4b7012c1709188a4b315bc00e829aa4af08cc11d81d08f471f543d152558472090c0e8525380a60f62928c14108d9493e00a801d0131493600c8098a49714e429a84d6a49301a414d52478a6e14e423352458b921714396524384ae0742235c3c3028211aa920cf2308ea404291fc3c308d548f62d9805f0bb6023c91dc8510e9b20cc3a65239877e16fc1f9523784ea170414b52358abe0a3c3a3884aa467180406082b4a4631cbc32f86f2a45f161c2ed522d860218be317862b0afd0a9e13780a9054d3c1e77e8eeb083e3c1a915c3ff0b0e0f32914c4212279489e13780af054d0a1e13982dd050d1f7e41987dea44b16a40298284a447169c33c475f90661d7a140c04b05010a1e0258286a4431b1c24c81c702ea0e9433d521f8b3e1c2433c521d8e16124433d47618faa1d8290dc053231148667378e7508e6396a90bc56b0ada1baa90ac5630aca1baa8bfc5cb22fd484e0af81f8a4230b74763520f8f3a1e22906c0f30e59482e1df853b0a720fda904c6bf0e59481e05782a4a40b09cc0278284a407480c2c9858f2289480e7fd858b1ff948060a5846e86870eac1a1474b8e961f6a8ffc59d231147f60259188a3f702dc20b51f983c6077c20b47a791021e9a0fbc52d0a8a07dc8fbc83723eb21dc3ba40f38db61b642bf40ef81de003c079429984ea0a628f9c0b7083145fe13a917ea3e30dbc1d851ef8bfa106420a80210dc215fa8f6c1d709d547ae05b841aa3d31b8422e8506907b20fc41e51e78092468c01451e58dae07641be51e38dce4786310872ca3bf14dc374872c87ab01441ea51dd84ce0ec28edc10123b3099409551d78b72018c1f441e583ca00a28eac27d23a702348e8c78b0e9721c43a551cf824a02728e6c12501d5472e0ce808ea3931b7c39651c7843e03c28e2c81d11021d928e1c7370fb1470615d827ca37f159c2b083f2a37b0e1c123485790c2215a8ddc6a103320d728dcc1bd0362091a8dbc6330e5946d632986e9063d46ce12782310a861dfc4408834a3631adc39651af8ed620fc43551ad893205d28d5c627060905ee2ce828282eb05ec00881748147028c16482c71bc5028e6e782cb1c210286051800d014146a635e872ca34b0f048d251a78b820d34038829aa34b18040608418a34704f409d8246a33b09cc1404795a33a1e528d0c631060945e629d863108791e6e13c91788e8f1d1c3cd47f18f321fae41987ea8fc721bc3f847378e6e1f8a8cfc7e3233b21bc42647fd90ba1ff2250c3bd09411e76437879ca0d7063c12348118bda17ac83547418e822042427c5b307cd1cee39d884e8fcb1cec3f2519b877a125c1e9479790e21e5a8ccc2df1d9d465e2cc859b1ff912862d284a0a32b0ef42cd83d4894312841eb5193838e05c28c8c497231f0ef41eb5187a30e3a842cd8eaaa31b21bc3ca518b877a0f528c4c273050d461e2ce85a91dd9461641d875b90ba1d6a0cbc193032e00a28c1c195032200a20c4c18b031200a28c0c6dd03c6141a8bfc0750535416609f831c8d030aac181467b8d02159433d4fd39d7e3acc16690589d7f0b2416382bb1d7d3ece74d8fd3058a3eca8bed0211faa0b2c757517b859a0b247685179827e192c18e5115a206108488950ffa2f2445421290fea2f3108c210910684fb09ac13e517780da01c41235175809a0f628b9c04902f145c68b89173005a00c473e5173a2e2379c01b8dcca2e300bc01a803b1b9d) (ReplayFast.packedGroup 6 0x44c08b93ad8ede1da40d241158eee1dcc3b48763022a06929d5c59f0cf14ea602e828ea70718c49c153a7810e06b29d2c5ff05694e8e0aa824b03f14e8697c81fea73f05549cec31327371b440ea837d26ea07e29ccc32b1c6d15163988544a72f1c8c8da835ca72b10bc9c9c8071075059e0ee816704414e4618991e4a71706149c5538f8a8e4e3695386f2a71714c41d4868f06260d0c3e58720a71311bc25152ab8e624aaa9c3c30505220dd29c2c3c3078214129c1c10d06094e063478342a6ff00640b8537d8cca057c7cf537ba58a07d2993d32710094de60f38246a6ef21f40fd53758ef61f4298ec1af263a046a9b9c7690edd4dc60e38174a6df21f4379536d809203a29b5c3a90f9a1d8c1be817d06220d729b4c73b0f094af608692bca6cf1d0c3d0536586ca4c8a9b1d2a70a8d4d8602383d2a6bf01cc25b85c707e94d762d38282a6b74674141800f0ac60aca9acc04526af168c8c45355905620da9a9c0f902394d462ce85e4a69f07740ef80288fff05fc0d6475d8eba1ffa3bac75b0ee94d364158802a697151c94881aea693108485453478d321cb29a2c4052687187c21753418c9e1cb299fc61f05e14cf60279188a6771cec3c55339a14a108485a53378eb620ec2a0533585b603ba999c1d50da20dfa998c5f705614cbe2d2918ea0d714e4835532d82d2058c014532b821a111a994c2a106fd4c9e41084aca64b021c08f532384aa021c990c547252206b298fc04d07a518ae17f83050c560ad298ec7690eb14c6e0ea931983f64c5e8fa88370a814c563c987e0a62746142a353118f4e1d52987c24103a14c3636b840509d54c2e07d8430a6131ba428553078c2e15fa982c0e301ba00a2981c50b0a12115c294530187ba1a3c97fc18509594bf612f812aa5f7012407552f98eee1da40d452f790521dca43ec77d10f94bd60fd92b102394bce15b82e4a5e30a7c17252ef80d20a62811c2c320454bb6398860d25554bae37a887b10e620f43e6854704460dfa974c5c105314b9e2d083d0a5cb073c05052e3830206b2970c5a305054b7e0f18508a5bb172c1fa52db8d9e13aa0b5c25702d6088296cc37f053e0c0a96bc10106054b560228284a5a7040494652d18e22151a967c5990bc94b360ea81faa59702dc07852c983f647dc2a352c7808a4a8a962d1f50ecd4b0e0dc8246a58348a404e52bf82020aa494652bd8c620c0a179c61f05e54aee4008430a573170492452b78b7e179295ac2dd05014ace2cd83d0a5631d6c3bc52af8e821f72956c395063d4aae2a392a98dea4a9e42588368f031e8c3c052a5809e4a8e2ce8284a51f426c8479277884a3b1291ec787106948ae12d83b0a45301940338246a40f1d0c3bf51ef84c20ec28f6c01701314786367884ea39f03e408f51c1808a46728d9cfc90b223f52444c7310a8d221e2398f46910b379c23b8e129107374c71a82c51c31220676690c5058a415a43fc627060121de3e9884090eb052c32a831e90e314b48d9486f84ea4a3a40fc689103d21a61fe923c83ef093c0fb45438e66150a430c53724ed13a629784e890bf108c914485d806648aa36dc6db23c1216e2f79206909f14bc8f6483f876e213a419c3c123dd20be02091ce8faf16248e042f1875a0bc2152c26f0549103e1dc840e87c70edc1f143e9876e0fa21a2c3ab06890a3e136828e851b09b414642f3875a0bca1a0c3ab06810dee1d4837a85eb0eb417a4451877611421f2c3b707c90f9e1db83e687d70edc1f5444d8776113222ac3bb08a9113e1dd844e89cf14bc27344eb8a5e13aa217c533085d139629784e48ee31f5c3b847d38fae1f4a3e5c7d70f951db63eb876c8ebb1f5c3ae4231907e08c240cc83f10311dee41f877a901320fc40447d5907e20ba3b5c83f0ed5002e3ea800a8f6f1f543db47938faa1e4a3a7c7d50e9d1d0e41987428ea720cc3a9480790ba201a3d5c85d0f55205e43488168f7b21a43de482190d220823f7c8690fdd212e43b8874905721dc415481590ee20523fdc8770ff51f3e43b87ce8f7721dc3dd47a590ee1e923c3c8810f0d1d8e440876290532204414481d91022072400c88110011f3644087cc8f8322043e0474590b61d12424c85b10bd076e43081da8feb21843fa47b390c21eca0c3c871030d1ec643887b08f0721bc3c1473590de1cd2405c86f10151c864448720908f220c3904845910e1c82421c8850e411e1e43f87208abf211c2af4785908a157a3c1c8430abd1e06425855e8eff21242af42318f0a08c23bac78304611dc63c382308edf1e0411847638efe08c20edc76f03b51d163b881da830f1d8c0c3400b8e8a002a3a1c74300151cfe39f800a8e7b1cf400547398e72002a39ac73500151516127852d0a8a20dc43b877503aa07e443a86d10de620d444087cd065a0df2950c051093a463a1bcc3a906f10df61d4837c86ff0ea41bf44ed8a5e13b2255c531095512a629884a8895b14c425644318a6610c2229c3bb08a514fe296853e8a8314b42a043d9877a0f621ebc3bd07ad492613a9248a2eb0ef48ba5253877a494a928c3c324a10a061398280a44f17bc91351f9878247e28fdc3c123f5480632a9200a3d70f048f5529f80d646fa8dac279236947961d491e482f709cc0bd51f3878247ca8ebc3b723ad0f561de83d4a3d314dc8f4529d809a)) (q (ReplayFast.packedGroup 6 0x3f8ea4c84231eb93e9e26f844c9d2f0eec6fdcdfb1bce37f46e6863f04d615942c0832b066237bc6f8831d063e0d1c1bb83811bd237ac2da85ed0f02410239cc5650ac60044007800d026a1ce431f8e97066a38446e78fa710261e8c1968e03063e0ddc1c090411bfd3e9e22984df0836108c7054e978aca160474b8fa7066a18fc09a8faf065a158c7f1880d0fca108c7ee8419086610b47ed91178b660ff402f83e69fc7114c26f841b08463f727d7c32d1fc53e9e2b08581066a18fc09a85650ac60ccc18e831f1f4e204c429845108a6129426f83f508363ebc7ffc5b307fa17627d7d00508463ffa7d3c377067a1e8c3a390771f4e0d1c7f6904107023eda7d3c3771f5e41041c08fa6a08317b416282a69d2f18fc1dd8e97208144461a3829aa0ef16d49d44e97866a0ccc18e831f1d5a3a7c19e834707023a5c74c826d0b6a01742f69234a0830cb419a8e9c8e7315942c0802b00221ce47578de52082412e1948ed8a09316cc1fe85daa0833abc1978ee71e1e3ac618e831f067a0d1c1c08eb11d8216d402e82c3051e524413e4739826a15940158011077641048108e7b04d60cbc891832921f60c7418f833d068e0e0482590850b6a0174054828f0f2e1ce2820c5650b0200ac00890411c26410e16683291c8e0c7c1bb8381293e388a820c1350aca158c2c085610056003c1dd90410846403c80d841b083252642a484df085a401c2d983fd00be0f9c4d687ed0fd21d8400587410196113c0b084a5033a1352820c13500560044007800d04d60b3413e832f0f121e44405874d0652412402e805f20820fd4252844f09be106c2119042a083444487290772081410e88b90ed208641de1a3831ca093202c8c6873700560044007800d07761cd405480ab20920c7418f833d22420ff483b83f5094a1144227855709be0a3c20d9043068e445a83bc38120ed4486064808ca093003c00690ed0836106426f842d089e12941fa90e5107f0ff441f4fad8aca1604015801107763e8409a8fad1fd745bc80f8f0d1cf20b34135802b00220ca4197949d21f244841a3831f20920e0402e9083287a09f27d6c02b00223eb419a901c9f5b15947d68335230d3eb609a83bb066a383c19683331fc23fac18e831f068e0ddc1c08fad1f7e09b402e85ed058a02a49b382a69f433e847d18f251d220b341958f63063e0ddc1c08f3d293f17b413e920f054d5276194831d21f1526e35093caa933158c2b0843307e6525e00b8418a92b00dc0188dd8a927007c07854918f2e1e2aa47c01f01d95236363921ca917166432486c30cf9522609c864308a5521e38394858b3e19faa41c5f50c355206363867ca8ff1b1c33d547d89264dc2a3dd18d051951e600b80eca86f0104a1b54778022007c07554758e1a186aa39c2e9061151c6166827ca8df0234a36d23b0bb151ae2d985d8a8d301a4a2c54678c9248faa32c21901e11d2e3a583cca8c71d340ce8088a8c300cc1e6874b0119517e3f5877ea45f00cc3f087db0e9e1cec0478369245d51762b5861aa8b70494a2cc043038a026aa2bc18122ba46be8d781a8a8ab17d48f954538b3e1c1c33b446789de119aa28c05f011d513e2b98678a87b02a4a1e544d80be068c047544b8b660ff4a2254498e761762a23c60101820adaa22d33b0bb1510e2f68782a88300448c7543f8ad610628e8d1d104f950f63a18790a877172c03a829ca87317d48f55437813650d600b80eaa867014424e83d2a86310cc8d2542f8b660f8aa16c4ef23d550ae03583f4a85316941e854278a921352a12c48f07b1508e24d83d0a843166ca0252f181864bc28c8c0512321507e02985a9231d50762a48528a837166433e5419843645caa0bc3fd0b66017c1f454158b4a0f5aa09c3f90b6648baa08c4af281f16fc1fa540d828205daa05c5a5092a0f5aa04c565280f00441425405808e462aa01d18527bd500602293ff8b4e0a129fec06905294fee1d486d10f0d4c5698a827c88cb15b41f98464a7f309dc13a830088cb119425e53418ca64d021a0c68b06260d9c1a046f58da21bd29fbc549088d1a06014927f0d014fd6068824d03f54fce2d2929ca68703ec9a153f18e4e18ea9cac689030212b29c7c6cf10471cc4127938e900f095407c93950a8d1c5607c8823103a201c41a84310e2a4f7a9f7c1ed0dd2141a9f6c731271d4fae129808726954fa607e80ff0051025604b809500514f9e0ea93e58da20df29f1c69f06c14f8612a9352a7bf09542a353dd83021a2425553db8f9e211a857d0af07f6429a9ecc59507994a9e95386f8a3cf02d413b91e6a7af093c0eb92c8a767093c9d94f0786d23c1a1a2c36902fe1a2c1a253d5a7aa0b341658fd0a7ab3b341648eaaa7a74f4c76282c91d3d4f4e16682cb1f8d4f4677282c71fd94f3e80e90c5058e3c2a9e6c199048d4f2e0cc84bca7931b3c95553c784a606b28aec6890d5d3c1e0bf93bc90bf3c1c42f9131084a45720a2c149028a091a9e2c45709b54f0e1659018a783297c06b8a68a77f003c00b809ea77b1ccc990c25326414eee006801701e11ffe04387fea70306149c053b9816a4ede2fb82b2a76b192c33e53b383aa1b5c1bf937503f54ec6068824d275f22248c2811ca6270424148830482cb05940b680288eeb1dd408e411584aa4c4c08f411383aa0ea4126811503ea) (ReplayFast.packedGroup 6 0xca472382a70836137c229863d1df10a9e2b98601063e388c1bb90408017011c1458e6d00a6384c0288dfd026a372c23883cf0022003c22485f50836137c005879d1016114ca44855d0c7a391c7588e891c460a9c1bb831e8017372c0078047051639b42fa841b09be014c709826b00a237f409a8c6708e20f3c015801300220ef41dd84490f120ca47238e89236a3ac4442827d1c4639e42a980a908a6204c0058f330afe193c8db428b808e108c73d80ab00a6384c13580511bfa04d41e7802b0022003c1dd8329065e391c72b8e891cea37ec71185ef0c7239e42c488850f121e741538377063e0c6431e83470516385a799c5c10b7e385c0318e669df30c7c1bb83811df13a2615c82cd058239ec71185f71d113be68208e22851717bc3ce87350f060a2c42d4eb18bee0b646fd93ef05693a261c082b49bf71c3465b4dcb879e0f426d2c6dd0a0532de2fb82d90c3522162c4827c90af17d420c48498ad60a622f4c60108350f3e026804700a601440158011001e00341e285810aca16942d083cf0b360dc42f4847700fa39ec44290431bc901f6006800f002200ac2f48477109201f478784770b023abc2b185610aca215c3218ed9065e3ac477348579e12215c13e87890e6e1e443a68f651df20fd4252880b026a115426f832922de3b6242bc2b905863b0415a8381209501f6006800f002200ac2f48477109201f481085630846403c20c842d0b02526480385b307fa445c39b884d0bb101f6006800f002200ac2f484771092158c2c08561196e01f48b08419085a215c13e87890e6e445c219915290af003c15c82c1210a0ad41c08753865243ea03ec47700fa0b1c864407d815611dc8b6826b026a00ac00683bb04fa1e243c887350e9a1d4c02f915307e60fd425a8da500fa024c08b90c880fb017c8a980ab1b9601f406c8549087207c442b4da582ae01ec06c4cb7801a003c008802b0bd211dc4248581059a09f43c487910f1a1cdc3a687530f6611dc2b18561196e106421691171b4a056c0af8089000a03626d2c117293242ca65bccb70846457a65bcf65196e045c21190ba996f1524211914907e60fd421c84b5084642ec6d2830b05ce215c0f880d9015241f415b839b0565215e2948cb70a41212609a85650b020eec7f545e98aca16047d083bb0bd237ea41fc1cd0e7306ec12345e98aca158c2c085610e723a2442485e91e523e4c166841904fa10b43c48737222e10cc7c545e98ac616042b085e91e3e10642168f23107e10b44268737222e10cc78e483f8b0252642a48f1d07fa017c88b90490fda1a943a791cb09b917a6166827d0f121e443c6878b0e9a215c39d8f331f1e202c39b85491eca3e0c1f983f5087210ec25284b7096a20fc2f44cb78dba1cb23eac51f03c614a22f4ccbb0bd21cb2353c1e30a1517a67c78cbb197232dc31f86cd1f0a183c2aa85e90bae1a9435586a90d4e13747b68845033a07343ea8089048e001c0e984eb08a93e1665d86ed0a3e14a427c8217048d3d961fe805f222e0234216811127ed3cce166827d0f12202c39b863f0836106426f8537085a445c799800708aa12941fa8f8509ea10d42a484d30e5a0cc43608f6a9e670b3413e87890e6e10b488b85370f221d342198f8509ea10d42a491210112067474bc72d1d17137434a84d490933e947938f91109210643c4842d0e6e445c2198f889d13108c7d28f271d1217bc79f866713593a2642487890fc63e74135863f01560eec3c185b31f120fcc216840f09be152419591231ec9212642489ad86563d9239cc5810ac23a4c73e8e95135a1e243c68e8f10ae1ce4a258e888e733ccc1f983f5094a1ce42198e8a8e7310b440587e30c7e17ac39c84df081e002422a47398a92147c376860e86e315942b185810ac200ac008800f001a0eec7d687391d2e0dc47498e7d1d2a09ac31f89ad0f121cdc4058fa71d1617ac3c185b31d120fd4252832b089a3a0c26f916f1d1d3e9e20d841909be10b42269117094a0fd47444f3385923a024d6c5650b020cac13e8e830586199c73f43718aca158c2c0856107760dc47d28f270c7e09ac4d68f8907fa017c79987490f120234069827c9e6716cc39b8783222e101c21684191f2126b631f83f5094a0cac7b28849135a1e247c8880b1f4e106a4d6c26b0c7e0eec42487891016113420587830b6a3ccc198831d068e3dd2424c27d05823cfc333c381063d0dc62b285630b0215847f183711e52199c78e949908463c7a333c63f077616cc1fe89ad08463c7c791841b0832137c21691170fd21f9442487410f0a113430284a50cce3054352850f09a50dc6166827d0f121cdc1b884231f261064219842d222e3e2a1b8c2cd04fa1e2c39d837108463ffc31f82cd04fa1e244058f8307ea129422684df1f1e45be2a491238a3e14841cf831e907f045c7a543718c7e0b3413e878910161cdc20d841909be10b4229844d000e12941fa883f06e215247c2437189a61354198831d06e23daa890c1171e913f8e2b185811fc61e24a388f1708463c7c20d84190866137c2168f1d291216cc1fe805f101a1f941f34fe38ac615841dd880b1fc63ca478b863f04e204e4a44845109be129420d83f51e3e3c74055805f0e693f8e40585631fc63d9ca44842309be106c7c94fe3859a160413e878b0e760cac7f18fff1eb5))) (q (q (ReplayFast.packedGroup 6 0x1f64405832d014e4cf46c38451095a209c3b888210fb61cec2d784e310861aa42ef40a78a7214eca75405987fe00cc2a783cd0fb216cc2da85590ab6016439a80a7256a3222047d4c30b6616d4a7c8ccb194e1b1ca6794cb07fe00cc61a85b10a9e155c29a85390a563fac26b8d87033a11d409a83cd0fb21f8440587610e9e016e228845302c2075c049808f049a016c02c8db79b6e12b2a7cc5b30b6a090c29c87290a76173c6aa94f5298253e47d38c6b295212641918d4525020d7ca7dc79b19fd53e62d985b51aaa53d4a608079029e4954a7c94c38922530aa7cc5b30b6a53d4a6094cf29960ffc019854f1fd6492c6c386a508ea53de1e687db0e76177aa67c5b30b6a16b462a94cf1aaa53d4a6084950b4a35141979253295135162d985b50b9e46dc7d38c6b191252a419194e71a8953d62e78331066653c2a67c5cf299e16b462a85b30b6a53dca6084950d8e169433e864b1a8a0ca4a7a54f7866a53d691294a8a99f31ac66594cea9e711e423a94c11fd6361a61bcd07039e0114a624c358a7214ec61b9281186953c67d394a8a9df341ca76c069222153ae6a2928119fd361e29c853b1a164a046c34c558a7214ec1f74c478a7214ec62a9281188d355629c853b1aaa4a046804c898a7214ec6444f6598d6071c635813f1eca53a602492dd843205c27b2cc6b236e3d9496e8c84a9af15cc2b2861aa95314e429d94d6a32704fc10c91929a9331ac7d38d49295233b2950c0b50565352663592a12952332c6ae83231a9245ce09f8219093245ca950cc6b236e4a8464954e7827e535610c917299971b1c6654f898e9e1fb2665c1c70932492a65dc4a118d746dc64b8c6b1976332ca6a8f88a9cb0d1c18d54d5a9aa52b46584f899976332c64b8fa7224632c4651803f0b1253941e684711f12330aa72c7db0e76162465385d8997746dc63585370a7632ec891841f1961538e29b853b016e107265dd1fb19754a867b292a11909510e13785832885538618e83929f4f534c8db8fa724b231aaa6fc4831fd553762448feaa9ab53541fc8cb4a36f46dc7c894d38e5618eaa57c0370b120b1c13e51b7a9ba534c8db94aea9bb52bc24994d2a9b716d402e828c9b2336449408d12a45f0ffc91754d98bee0ad27f1c48b1fc5535e2da85b3296b333c9408ce0893714d429b849b2969534ea5794d31975535629c853b07fe0fc40358c3ea9a7534c2478f890846332aa69c421196152bea578cc2994f14e429d85b50b66329c9408cb4a9a314e429d904aa99f125c6e354cd8b0e0ffc2ed54cb8a7214ec2da85b3299334149408d66a98f010c0e194c580d2027aa60c5390a76345c9408d94a95f366ca578497298152be6cd94af29820f6602883d8a95f108c6dd4dc78e52371ca5754c38a7214ec2da85b31a1e4a046c554c1884235caa5fc5350a7250560e284d499e3505467894aea97b04fc18f54bb8b3e1c2465b54b98a6e14ec8fd54b790ce210aa5ac70b0a3d0f9e03185b907cd52ce0928446a2471cac29a853b2246111aa58c7410e7d52be29a853909a9448639986b38a8e498c3594db790421dba6cfc18104a61cc46bbd2930a8d325e8908d9f192e36dc20f8d76a957192c333c13f0ccd4cfe16e933ea94f01ac9054dc3874a147a6dbc5350a6e370c6db851f074a1482935c5350a6e087c2904dc7838e1b2c9354dc3891e36da678d2550d8e49aa663c5390a763e0a64bcc97295612446db4c97a95636dc2498dc3294e325c6e38cf1198d51762b0945c99e30cd467854ad8b424a72a55cdc31f1236da820c5350a6e4102a4ec491293952a638385350a6e127c28f54a79b86529c6db52a18b424a82a53d1211b3e10846bb94a58b42528e24783d0a9431c34292549f8ae611baa4ec5350a6e147aa48c5370a760304300841ca913192c18f543d8e16149299fc5a723f94cf629c85371f594b76028849702ed48d611c83b099e3496467851d181f64cfa8dbc5370a6a45be10e8520a2930e8429251238c76091411c85a1280a4a7409551218a6e14ec20a84172242158c007918b1aed448629b853b23f63e4464b84251b85421636b93db272141f60168117058e4744049504b87e20fbc00685612315410e174828c9ecb3d9464b50418e0e147a7f1c5390a6e3f8a7ffc47108f211d464f8c8f1fd719249234fe3828211a27d6c3c324013e862d192d49f0b0b7c9704f659f5a3e142c38fa10fc21f6c3c9873b19263d947f186a51ffe31ac7f58c9f25c20cd46374fff85720b7c13e8c6e9fd748746494c8999124a046394fe389263e227d6c03f007a31bc6358fa785be168c99e4fa199263e242388493079a00f46354f918a6e14ec2fa84149f1314d429b870d0a3d3e1629c853b07fe0fe461d8c891f0701ac1f84f658b0e14e429d941319124a0463985b50bb60ffc1f8806b18753d2e39886f89e8f0b8c0774f33a6723b2a77cce811e9610847a34eb18d5e3a2693185469c2f09841b983b08c9f01d496e42a7a4c61aba005cdcb054e002c19a864e9bdf018c1464de78bca1894904464f9b96011c028848f1bed0a9e0298047054d15763e7837c854f123c706428b85160cac1968de6851737bc19a8e028017011c029802b1c26002c73d82cd0b1e0a2c3c4827c8517011c0288dfd026a014c7098dcb08e2002c73d828b1cda0044007879d1016) (ReplayFast.packedGroup 6 0x33b262dc72b048a169c9ff8283001a0b441d18303244615b414c4559988e016c1fc85870b9e156401f8c5b190246dc04783cd0fc21e4ca578d2898b7156401f858700b60fe42e78ccb18b631aa2accc4700b60fe42c385cf191231bc7d3808f007a1562644c05b07f201642c385cf1911333ea5b915c994f055456d4c8f988e016c1fc858729be01642e78c8f191346dc01a808f0bcd31ce40e8862988f173c623933f18e631ac6a48ccb093233d46b0832329ce352a639c03d00b60fe42c38c5b811e15661e687db0e761562623c603186f173ca694c358e664f5a2f3c3cd09c751243ed42438b9e138c8db8fa718d631cc66780490486345c195833119fe464c680424384861ca46658d0106be0c8ca7d44e3811e016c6238d0507f2173c2718587079a30d462d87e10ec214d429b8c3702c207c42f385231a1d30de62d808f00b6311c68283f90b9e138c2c383cd0fb61cec0ce924b0d4a504a2f3c5e71a2e1c2c68745e7988e341461b8d0b0c7e0cd46448ccf0bce3424687870d083e344a644cc5b1911179e047805b188e34141fc85cf09c6161c1e687d9076e016429b853b292233ec13794430f06344c2f385a305be10740079188991314d429b851f1a1d316e68784911a2e316c68983351f0a333a62dcc371a16023c02d8c471a0a0fe42e784e30b0e0f343ec8d0f0922345c31f8c5b083e342262dc05b076e0164a488f9119f6510c6894c478b9e448a61bc5390a6e0f0c9008cff188e120c61b4c478a7214dc1e1920119fe3fac61bc32d1a2d30d629c8537026a04cc6858fad19fd138e01e803f1f4e333a1ebc245066a0cbc19483d71a2e358c6a68069068e44442b684e287af0ca4197940b1a0a35446a183470d8e073c1ba408f80b611c404783d7186a0cbc0ad8c5b1aa230dc6234c5b88e23fac23a8da9291a3562623c03b0b1231444348d730d4a487261bc5350a721b1c0e784d6986b0f5c0478c35066a35fa61ac3d7011e053c29c853708f249741e19201065235321ebc08f186a0f5c61b8cdd08f233e261bc471029e14e429b8c4708f230dc92e4c4788e214e429b8d6f186f11a4a04924687af30d4047847100b63fac6b78ce90b0e00f461b94011ab2053c62d925507ad30de2388feb1b52169c363867b050a1c1c0258daf084a3ffa61ac08f08e2016c23a847719ba35fc6b99401291a126e24d8583208235ea429c5a72901126e628802f029e49546a883d7a496068c3528868811f016c04785a908e2159492385a5186e49ac9b0849a811f11c41eb847100b614e429b808f186a45d4429849b988e316c23b849b18cd311e0a7917108e2311c674847719e233e2623c3fd00b216240ad946d28a130d661a8471029e33c461bcdbf08ee36a261ac4710a7214dc429d44108d11aa63f587908b63357462f855b805e5132047c47124a5016e02d80a7011e161c35480530b02463c04785852982161c2ad408f811e016c91280a6811f1aa41da85b108e2023a2d8c5cf00b6029c7d385b1283e53cc35445b180b6029ca0f86a9076a023e0478c4710ba1f6c39d83ff0ab301642ec40a78a7214eca5a405b814e016ca6085cf1b8e214a053c05b2982023c62385cf014e0ffc61a40a780b653042d8808f188e01642e788270ab20cac19a8331014e3d946aa4c358d52125c429c33518d5209e01885890bb20b2442987931109156629c853b1b21016e2e7805b236e31ac2ac8c888b6314e429d8d31250233f22acc499199616c46aa405b80b60ca4053405b865e355436385350a72209c0478c47065e355432586c70a7214ec2ac928100b630d42b083ff0cfa156e24a86a88ab3192c90f8589011e311c02c855b1a26176499d8558986b023c62380310b12341c698805b068e41f42b5831b1912538c1bb83811b0634743eb82bb1087483c9134827833a136a354c5390a7653222d8c0490646029c10c813f02f116be1f8800d231d156e29a853907fe134c24a8d048ab3341c0478c4700621624442947105720b0c6448cfb016a0e0415a831f0ad60064905408f998e023c2b585610a6e14ec295812519121054a028d830842359a295c5350a76111a271c31b070221ba0cfc21926d9023e2e794a7011e029c2718d55033e33847d39401066653020cfc08f014e138c6aa94a71a0e173c0cf8331236e31aca6091731911114602080b52399023ea538d0700d2090c3948311011e0d7414d408fa94e023c61b8ce0811f0ca468385cf298e31aa02cc5cf0b5a16d42d98059188e529c2288fa718d652a429580a7011e0cac6aa8ccb298114ae2e785ad0b6a16cc02c8c47294e114463584e31aaa53d46a284992981138ea5394ee88a316d42d98059188e16b4683819f29524b54a00856529820ccc1968d5500b6029a0cfc329065e029ca768d54811f173c191832529e1016e39582451a0e0d1c18e831b00320e04181829c80b316cc2da85cf29f2023ca608059236e3e9c6358c892952071c024832b014e04fc96e40598b6616d404794c1299e532c1ff8033186a16c42a785570a5611e419683cd0fb21f8440587610e9e029c99e8d8700b204d402d40598b6a16cc04794c1065a029c99e8d87299e532c1ff80330a9e11e41e687d91016155c0a88453034216cc2da94cf2996023ca608479066a52a40a88059186a067c29585b10aae0ffc019854f079a)) (q (ReplayFast.packedGroup 6 0x41c41fc90749e173c2c6f183fd1ded39de73b914107f6453a943d2870f11548e1ff9070a30b09542a39185023537be2dc8deeaa43051ca67543d8d9250f2a8fc27b051637f41948e46844b538c28441fd83fa088c0ff41af807609f20d5c1af044a06aaa8ec0d123ed49ce0af9272aa3712fc5935519845207e2a8bc44908f554562668b2aaa2706645935511a7d62c82a87c31320c5543643986f0aa171f1468d51f790ba47dc0ff550987e6042417f5507a9ce01d43188d00aa0b137426d847f0979540e15f8fb69f8301c414d4e999d323f0274ece7d065a3a72a46d48d0b56540624783d29fb70cb47894f1da00e3c741968fdaa90302cca4054ff816e03b2a7ed4fd1ff540360ef81e9074d3ab67fd8ead08424032a7ec2cb1d4153ee538815515a140161659004a9f3136ca7ac8d706e953ce3459120a9e30ff475154ef83da0e4a8c0d1812031539e03a8298a88301c4a2053cba9ce4f2c15f8fbf07fa3eeaa76d481048d3f067e082bd1d5953ae2da94db0f2b1e542ec54e79c22495615f8dfe9d330b2c15f8e989c270a2c7094e678e4a4952315c23d0c560bfa39ece671cf20fe472f41db8cbe1cbc07c853304a21abc43588630ed6202411893fb0f0e06a40d6842f026202b4367815502b201ec0ed873ca9c707b40f183a6a9bf01cc25b83f4a99f0e0c18f47bd8f7a1ddaa64c25329914d960bf9364a9931a2c0bf87330a8e20e43b487c510ce5322a65c6d12715532668d81a9065a1abaa61c3131a3533ee7be8cfb1f455306397865f0d5d52fe8d38246a96f01a40338360a96b1ccca55c2530a8d52a61968faaa94f1ec43cf5495843203baa40c20701d1489e0249226a8e305fc990544d82aa515aa24c00d27a9510e3cc87eb23ad51061a6829aa87b1b1c2d55415810e285aa04c5490e1d4ffe247931ea7ab02cc10380f0a79f00341e953cba03a4d2c70851ed801e47b29dcc4db09ba4e86240949aa6f32c8c9bc8b208c570e1c05e862aa70f0e1c15a537987ba2c9a9a5c3fd20094d1610e8174a61b093c35952dd87ba12b296cc68b0d5d4a1e3ce885aa50308640ba51a3a34605c2935c241025544b61fe83ff225948ee91d808ca4ab1464387525384ca0ec2925c3b1042603ba91ec6d72479491e5e0865f177d489e10c8171003e03a290ec17f02aa483e12593a0a417087c0775201828a11ba575c15b15d547fe21a91a4a327124426e51819fee107c8054ba18d162e828bac06b24713fce08082fe9d4b3a947f984231d413a96212841f1d49448e05a80eca0fb08cc11e812aa08345148b084211e1d40fe092804101d93ffe21a91f29fd70b9c1864fa780d60fca7b2c2590255371e43186ae9b5f005c1594da98aca15841a3911100320c820eec1dd02991a069fc86809b23094c9a54d8782124e1a6c1c5830bb135ee9ea93ce8fff09443ff4d6f9a96226264dc147193535ae01b94708ab3161c2ac4d6781f64d126b1c1d92619150e29685429a8b0b146a248d78d42235a6b0c0311109357601f949490bb093c44443b5876a217242dc26f10b5356602291fe9aab0b6c9dc4d518a6e46026a5c307121d3526009801524cd351605485ed054934c6277841a9a5b013c10e81789a53010c0e281769a3b166436192688b7716ec2de872c9a1f14546874d1b8d160d0a68bc0b501620c0a689c547272610c2687c4571a11342e00f8011024e08540754d0983c6141a683c7270e4a195c9334d0580e60fc2232c23b046a08820c9c01903261192680c5c307e533fe037824699fb096407f824699f711e47cd428d8b6a0a32678ccf106560ca47c54cf19eb60cd48724ccb999643e419a8f6299970cac1948fa299770ffc1fd903e8317491414d818b250d326e11f8c8fa6820c7a644c275077e172c07948d789064f2a46ac8d511ae15fa642c44b1f293206189833a98fb18a42bf4c77817e13dc20d4c6f816a0ad262dc7250e1d025612f8861012a14dc9bc4c4783a608f496c4c3b83ae1d2a413d3550a811d8612781f88e97093c0fd45b1866a0cb466b455987f24a2a24dc2db01d90f5e10c80b505ae4db2121c8670d5d023e2e7808f0ab2090c6bd8d490ab2023c1218d7b0b3e126c66e8709065e0ca46a88d430d8e192c33c4243811e126c2ac8cdd0b1209aca6f8d6f0486016c1db80590e9604d401d85b104fa1e243b08d1b104e3214a5c8d6b015e0f5a413c08f0ab2016402d83b70486126c66e85890e961d8468d803b29be35bc2d8827d0f1204d413580a907af1cd402f83d718a11d8601d94df1ade16c413e878904d652446b585eb0f0618f43218d4307020c6c1a3832f1aa11d2e02c85cf18d61264a5f8c5107fa209c69645b1859234b22acc4950ab2053c67845598b9e32ea24dc5cf1f4e053c2ac85cf1f4e023c121805b280216c46b98491093516c63638c5a8ab31254678408f8ab2311c2e785b10e9630ec63785b10ab2323c02d83f90b0e0164047803d026a0f343f087db0ec21cec19785db19023222637c5350a7231ac24c94148e97016c2c385cf00661d2c8db8c6b1a9231bc64d944b04fa0c8c1618c7d295631da3a5c03300b60fe42c3808f0e96513261dc5cf1876310c19791b68b6315641b1805b07f2161c02c85cf1f4e5004047803d079a1f843ed874f0e76176c352921d0b6132261b58160990314d429b81f1287a) (q (ReplayFast.packedGroup 6 0x2bde5f08be304a60e941cc854115ee2f6441b80d723ea552aac5cb951732094c1d283990a822b845758b93106e0754ac1d1f50ec154de07d9327830a4c9a5bfc1ff088a2dfa9bdc0fb02fe4c9a9b1c17f03aa035c0ab937a86f71b441bd46f5a6c61bd2a7ac60d2772094c97686d116ba0e5ca7a8adcaa6b183412993b925da1b445ee839729ea2bf29dcc65f2b1541ee06b95349713101483d4b7f96fe07fcac1862524a62e241b78a7114e629ec53687310c1a14fc3988839106e208442593010df229dc33284c114e92e260ff8b7f0c6e18d4312862714e24ee453e4b7f83fe560c5c4925306de54dc31383632b1a2dfc5a5817f0c1a18945b980fb0c6a18743639327170213045bc83c702b619948a2919b1f494c9e1ee868f264d2dfe929836306de189439882530a8e20dc425860d1e964f2437a873104a6151c41a880110721f1437686652b3213045bf8b71168e367c196938096ff1c9430e80fb268610c420183dd16ae2dfc0f682252b3711fc285559984a62d245aa817f072e35dc0aa8ad4ab1b2cf4598860d0e62094c0bf92ab0a8e3d2c6bb871910720cb43e28342aa6f2da412992ed0da22d441cb8ad129eb035cab94b8983fe494c1ba94f50c4e560c312861d171a2cfc5ba873104a6183407d8d1327920f6c5c494f989b6563426e54f58c4e07fc92983632b3218dc31a86252773494c1ba836304ca1bb42b285610e4e136c26e81992ab653d49dc94f904f646748e0800d05320d84188872f0cbe1cf419c87bb10ca54dc35a555b8e561c9ca7383f306c20064037955aab332dac5b493ed8cbe4fb2ac1c1ff088a560aacbd2a12b230acc05c812aab07560c5345039997640e2ac1c1ff24a656445908b2d0c4e0d8c3129582ab2b4f5409553218e624c82ac1c61d16362c8c07d95950982560aacacb1b16462cac9bc80fb0e62094c689558396562c9439882532b06344a9dcc36f277153e62d5943d29f219eaac9c48109790a9e153853eab2307fc22281ff24a629a41b1865f2b1f2cac9f6c72f04a63ac69f687191d61563622b949aab171cbc7a5c2531e9556260518e1125423afe15d8e209d333afc74c5587878e10aa836c2e920d9561633a8e66902b021c1b5815b0cc20f1c0d58767102a11f2ac1c2530e62151c41c881702b619946c883fb08f9560639993eaaaa7021caa9557f85420c4c832557d8e220dfaa87c2a12a1d46be8d786aeaaf7035c0aa9574aaf30e04158507181ae41c2abbc625088d2f6e397865f0c1a1be4121c24310f12f565ea831317b555d630681fd10fa1be2ab9c15523ed55c6399860d2abd4c7612880cf02aa4c72aa7c0d115cd371e9fd8dc6aa3b1cc49b253cf803e00640875293a526150294dc15504a247dc08b956ca0e305541b587332a9e35da19fc25102aa54720ffd56f014218943138563167627ec50c8a21143e07fc1cb83a505622874ab282a1067e183483886351c4141c631285610c6a18dc84083fd07fe41d483883ef07e612fc9e7433f8da203ec299861d0e4e3c9451487310a8e20d43d387cd10024fec17a837b08620a2419f831107ba286c51287fd83320d820ffc6272ade2cec50c8625144203ec50f89fb014218745048155049603bc06b87fd2aca18340ff86351bc51ff650c85630c2a0e641588a1d1d7e0a8474c929b1cfd07fe06b860d03fe1dcc3bc88010ffa10c41fd842a9677189c31287250c3a0c1c5358b35166e094404380f92ae62b2c1cb83a504b62cccab283b106c655d459e80d302361d54400842f08061014ab88b3aaaeb1b4404382510e624c849ef8229106a20ec3e6875b06fe0af408d557381f20944067815502361d5c8fa81feaadf55bc1d2825b076250561b186250c4e1c945348b21142e2c6c591941504a2111cab988050ed206ac0d6815b0302546c59255739ace4d0c59484032ae31444112556f8c4a189c5348b21142e2c6c564941504a203dc06881550236111c3ac91dd0ed20d8c0d5556d82aa217441c88370ed247d40d382290ec155ae28495698a1611fc294556783aa4c5e98b8760aacb2d041838a2c9e974d8c7a555638e66197c953556199963c741fe8e12a54f4a9c42e4e839c26045c73e8e9506563a0a575c15515d5547e1298547106e47d40aa8d771b2208a408b81f4a10b0eac8424fe186de1b2a7dbcfc3057a3aba792c25304a228a2665cccb1e4a3f8480f4f899f120232709d51f1c253ade7db8e9f05763ada7dbc2c7057a3edaaafc65f0df1557615e8ea0aa87035c0ea9542aab7533c1234fe1865a0cd47f05559a88637baaabc66124bd5556707832b1c894c9e9938430a7b74f6c1bd5553830255148e2d1c5035955461e38eeaaa8b0604aa2554f845207daaa6c17f1a35552e12792ccaa9305fcaa3c15526f555161ee868909593c966658f249e3b33c478e537b84964dec0d45543849e4b22aa0cf4105763ca2a9fc40726d154f61e381571ef554ee2878508aa7308b4218553787fe0ff48974ff187fe0ff47f8553582aa07f2315c62b048d54ce02f923b28d54dce9b981a89dcb051c1234edfa1fe3b9476d841f1dbd54c62cc859b1cbd4f169e284dcaa5f16e41f55287a50e09f28e9c0311ac20ff402f91d2aa5b06641af552b9aba54a6a93827c9ba3374475d83fd1d79549e3c687b3061154962499344a8f751ec3c4514fa102) (ReplayFast.packedGroup 6 0x235c0ff822504c20ec41b683630e5e2a64579c68b17b52a665a584cd15312186313826107620db4598868b06c62f6c5a042258c4e07fc70b88d7044a09841d8836d0c4a15942b18b75167e2e445a68b6b01f6218456e839705620c6c5ae860d0c6a543a430c7310c3a1c9c127885d1a2620e41ed83dd102e2e0c0c784bd098611245bd866502be11ea38cc7c11a35089646b81ff04c20ec41b1836d161a0c1c399852d0c4a158c392861d162a1c6457983970a3a2d3c5af868b210a2e2c0dd851510c210641124af38e3207fc13083b106c60db4586873311ae189430e8af30d162c045b68b7715be03ec1278d1307ba130c5c24b018e66197c12195708e3307fc13083b106c60db446b8b0d1c2e189c2b285630cf62a6c580839705620c6c38c8b4f2afe2d7a580c1ff04c20ec41b1836d1602235a58ac7330a5a189c30e95651436197c34586af10d6218c41e93fb10ba2c52586c7330a5a189c30e8b3116821a2c32f86af10d6218c41e93fb10ba2c325bfcb3f060e28aa58aca09072e2872579cb4f15e62b32586cacb072e2cca580ca9b0e662a6434586af10d6219441e884b24c255c456f4af38c1a558a54dc6610cbe2df254ccb4f16922b3432f80d702be55d246bc1ff1c2e2cb40ff826107620d8c1b688d715320e943dfc39916562c745908ac9163e1334592866102be0f1c640847d10321efa54cc1ff1c2e2cb40ff88d72a2a18940ff8e1704c20ec41b1836d156618745978b23164a2c843978533078e2a6c54c839710d62b2440c815f08f92ace330924691af189c0ff8e170c4a1c9446b8ab30c2a19d43878513165a1ccc58d853f106a20045918d6716512ace46b81ff04c20ec41b683631c2e1894313861d15662c045d78bd1173e2ee43988b1515e60e5c5d286d127162c3258ac0fb0e6218741278d1307ba2c362618bc4960307fc13083b1158b0d8c28e8b2e95672e5c5cc851d8e66197c28e4a9b963a2c7c34586d127f621cc91848d783fe09841d8836d06c6385c46b83a507322c9454d8ba516022bca54dc7330a7e20e4433866115331abc3458b1c94f31ccc98648d791ae2cb4399853f14c720e443386610d5e10bc5d048d797822efc92387198e62147629f842f907220dc433884b0d5e1c6491841ff96fe07fc58a87250cea1c3c289958511ae1894313861d0732147455e8a9d158a2acc07d84051ac64d34217451d96fe2c5439281ff0cea0e64387851d0a262c3446b86250c4e298c52f8a6f14f24f0415093b294c72a645318a9b152e035c0eb8d6325ee1d2a0ffc1ff088a235c53d8b7f07320e9446b8a5f14ea29bc580c15f03aa2c025bfc8d716fe29fa58ac8d716fe185453f4b0d91ae2dfc31286270e4a2a4c5408a890c2a2c34ac28675151e1c3c289851d151a29846b38405049e200c400882b106a4b444274b0d91ae07fc5bf8a9315160e941cc8a61150a057c0ea8b01088a2a3a580c24f262d2bfe06b93d695ef02e415948d783fe111446b4ae1983a198460a48d791ae07fc929836316fe189431385650ac61c9430e863515c22bfc1b7867309822c341d283990e1e0ac4289841515ee2c045f24af78c3a2c341d282530a8220d441b880123ea2bdc83d8ad31ace2b6257bcaf702aa2b22586cb6d170a2ddc9bd8b4e95ff2bfc46b85610aca189c31281ff15c22eec1d283990c6a1c9433a870f0a262f542b184150562494c1b18265178e2c0618d8b0116162c0c5828bcb16252c06125815520f61ddc3b98769105206a40bf8bfb17ea358c6014aff91ae189c31281ff15c22eec1d283990c6a1c9433a870f0a26094c2a085610aca2f54929836304ca2f1c41b91f5106a200483d8aff29922c546b38b0c95ff2c046b38afe97ab2f545f2cbb717462f245f1cd6317b34d346b34bd5a4a60d8c1328bd5178f136c23f8bc697ab2bdc0aa8af329922b8a5e3c1992ab6526a5ddc8d70c4a2dfc0ff8ae124a62db45dd82650c4e15942b18561178e2e3a5e5c2a10626101482f4bc789b60d8c3928253178e0e5c68782b1082a2f2c5ea8541106a20046b38c2529922ff25eacc33299230125e5c4db0e4e06645bb8b5f1716556ca8282a1080a41e25e3c253172241c456f4bbb8e4a18743938bd1179e2eec39982530a8e20e441a8821100255146b3930b26862f1c5e583db0806115c2858b93847612f2570c1ff24a60d8c57083a5073213741b78b9317aa2d2c5bc8adb26c62d6a5eac2530a8220dc8fa8bd502fe4a4c83d8bd782b62b525eacb43159a035caa54b9395d62cac57bc25325261504114817f106e560c5714ae183fe494c1b18b7f09ba0dbc5be8b8f17c62d3a46bc6370c4e07fc5bf8af70c6a111457092530c4a15942b1872511ae0dbc3398b41074a0e64387831b0a26124c20a8b9304a6150441b91f520f62b2a46bc62703fe2dfc57b8635088a494c132862511ad2e56129817f17b12e4e5f28afb17d62f540aa84051eb9235e26d85650ac21c9439383750332556ca8288d70e1e2d02570cb951732094c1d2839915c22e4c57cc1552acd2bde3138b7f03fe1114ac58af70c6a494c1b185630e4a13741b786c715f20f1c5eb83a507321c3c0ba82b117ce16a4140815b1efe0b2c7434be79d3250f4026948c97af2fbc5eb8be382b62f861298bd382fe4a4a57ccbe917ce2f4c1d2825302fe2be45ecc1552525))))) (q (q (q (ReplayFast.packedGroup 6 0x2c941b1861d0cc20c341d28397165e131c23d430d8682201c8ee836d163a1a2c5928661061a0d8c29e8ac906761abc3df8b2e86770d0440391dd02be0db458e83630e4a1c9c435886510321eec640833b163e0c441cc867b2a2e195a4fec4610cad201e596834104c20ec440383a515660e5c1b683630c4a18744fe8bb7173a2f3c5d185330d161cbc6e349fd868209841d883a51589201e1a08b2504c20ec4564836d06c6201c1cc8b2b0cc21ccc93092731072075443392d91735201e1b18b2b0e66298c930434194d20d04596447b8e5e2c7c59383a90da2201a1a0c341088a27f423d48078a62201a4fec341074a50548ee49618a66358c36b8b5288f70d0423d8961088a18d4733866d061b244c186496188f60d048ee83630c4a25845738ae915ea1cbc32f84bf15da4574639954492c30d048ee824b06c60d0459789610e5e5134a8d49618cbe2cba43ec1f90edb21f4918447b868211ec0ba86270c420e64158862323ba01843938375128a2b241418aeb23ba111459280ef0cc21db24a2c67d0c96192426c819913f91db67a0876d05d23cd41a392ef1d06285a3b6c961145d11ee1a0844506820e9c559867b15d647741b187250e4e0dd45648b25165e092c397945711920c3418b8657089211ec40d877d0eda2e82186c6230c42189c030830d128a499a276c40503b21b5c8f284ed08920c4468349598a2647a2464c3c3077e526c4ac478586ba0d6c0ca82988683189c03087250f0a2a0446488cb15222a3c31292670e662a241a083a507322984542824f03aa49cc5458547106a20046b39343151a235e201851311ad0d063c28a93151e2a441a0925306c61472577c73117951e163c28b2c95cb1cc45d2476faa161dba571c18126e51e163c28b2a9507066422c89fd86c2539ca4d48078d12333a3dec73317491e161a0925306c6094c2a1883723ea1e1456483a517a91e16929836317310d065968b2b177e0ec411a823304921ccc03087250c3a1c9c57189fd1192232c31086250c46499c54488070a8e0d04201883506ce1f34541835d06221ef418b850b150a479454643418c4a2a243138a8101ee188c31083b104b6298411a823304921ccc29680610e4a187439388070a8e1474201883515260e6454281d506822a0c1ae936b0f7a1b5c3c24ae38762096c399836b15c62e945054ae387620924119825b0c461894310836b046a1ccc03087250c3a1c9c28e8bdb2a3e0e645748ae5100e150ca648403106a2b8c3e6835d06221ef48f2850b15dd2f6ea8f8af4977f2efc53483a506c62f569f68b2e977f2efc53449459a9625125dfcac90e662efa3e2c72f17a90d061898839106a1f143e6834105d20de25eac24f173d2f460ea92129797094c0ad8d76978f19b43874bc58f9a4e425e0c04902e12efe1b18ba582aa2e925ddc5fb25412ee69318314974b092c2a38839106e1da48fa8ba1aa3206a25cfc65f1d612e66129815503f208a49494b978da221cc3794b539056211a5a3d3e9048d2cce1f9949a96630da4a644b158c5a31f219cc547067220e2586c2512aa51abe397865d0d5d2c0694881a69533005401180f092cb117468449638cc225860af80d11d2924760c292dc8673219c19c865922b924660ad8661235d235e22e850290c301240b947bd84f20f0c32a857e8f730c6432b47858a162a3238cc96312ca15fa389c95f12c215fa19cc68f030a1c9439388210f8a0ce235ad00307f63fe2359c45909b91ac607c9326895709dc13a8ff286872bac545815f14c10ce6255938108920c4432b43158d6a1c4c358430d913e22742bf42a79cc2451c1ff9124844b078c23641ff8e6214fa0c3c10f048d060e3998661054d01860ff86270aca158c70b826107620db446b82250c2a0e64158831b030601840ff82250c4e061c46b424386261a2c19c82430f7208a438c424386721ee43dd87cd10ca0df438886ac830f09841d8856506da0e6418d856305620e9430a8363030e0c3418a8243088a2d6a18ac36d1629061e59e8b3316622b2c2668b390cc2057c06b8c810f7a07f2030c1ff04c20ec42b2836d044a0e6418d86270ac60ac430a88d71c2e01840c1cb3f169a090c5ae406191ae060c39981ff04c20ec42b2836d044a0e6418d86270ac60ac41d28615033a18942c0861d068601841218b5303fe09841d8836d11ae089430a83990c4e158c15885650636060c1a1861d0b0218940ce83a50e6601843458363159e093c2a388391042219c98086af16ae19842618b5480c30eb42968acd16862d1c48e8919049e0a840ea80fb0a8e20d43d387cd10021d8c17a837f06f24c2c03086d50da60c541ef83dd030e1e121a1cb4504862d42186c30714362874121c2a10626543c16482cb1f6a0a0475a418391ae1874313862503fe09841d8836306da08941d283990e662cdc5998b3115960c4c345824f04860c343d7918d0d66151c41c87c506820d0c0c1828c8487093c39980f9019e2cd49ef86b3230a20d41fe92ba844b235c31381ff1c2e08941218b7f088a2e32378c44517d9090e31381ff11ae089413083b106da189430e886115320e5c580830706c6197c5868b150d161834222872f16b61b4412186f0962b11145a54b0d8e5e0eb45108a1b143a14cc34582a10da20c4c9ed4a9991ae08943138a9916032e3c22295649533) (ReplayFast.packedGroup 6 0x2d1e7d78f269677192c18e445f8a12117c294407781fe01da59cc5b31b052c4e01891d4960b0dac3e24afd8e56468a57ac5fb056d2bb600f831e95d7170c1f74ac7846a49aa55acaab156a4e445634ae9849605549cd4ae784ee09cc1724ad98cba44fa562c5f908312ace8a583fb22750bd605980b1048d060e17a826103062a4e0e783b08307189c0c1462b8e560be417d862a95232ce41838a22951f1cac5178af723792a36006800f021d1ce603783f283070bd40c186350c6e1ce418686212542018413082830c4618943958a8306720fbc1f9818f001a005c03794ec8e730c34030826107620a0c31a86210e563a6451782b3070e02e439c4a83966a0c1c50f44ad8d120f74a9c84ac94c701841414183888a060a46bcebf1c211fbe2fd82b288c30c4c9c04339a7960aec164908120ea0ff4710418380c2188c2f282f50506060c9298b6b039e188431186270c4a097c030959711ae1fbc1f74183a4a6073c19c818f0c4e494c1b6836300c20a0c310825f0e4e565c3f784bd11ae2d145b4868b00c2130c141825f061a18d474c80c3024241ac10393d515a2352461a84610306303a3f7c6230c4a097c1df83f3001a005c00d80ff2b2a1fba19cd253039e189431183ef0c4e494c1b680610506188412f959711ae2d945a28b6906c6097c18680610e5618d474c81210376091c9ea82071a922b44399824f0671235e18680610c6a235a4acc0bd048d235e46b929d1d31235e9e582bb0592453a359c24f23ed13b60c28a8a866f080407842f5866e11141868627066e494c132862500c21cac393828306ea0bd41cc8a2f0c6a136c74c81990242091c9ea800d1a92340435942f5861a189c19b925306ea018414182650c421cac30d82f5072e28bc74c80e127aa04849e684da85eb0cdc17a925314fa29ec1b18a5f0f8a29fa18bc5f923e50bd6186833705ea0c5c1d28b91088a53d45c6431785ea0c3427683370c4e018446b8add24a60d8c1ba8155062e11141cc8b8d16ba035c83d82a103aa1dcc0fb87cd2af90c5e56e8155127a24fc93386230e4e2e4422283a7171a0c5c6cf8a83170525160a0817091af235c19b491d849641c246bc44509b91fbe312872b0e4e499c0cb8193168d1ee6248847f1a0d1bc60aa887c89db0cdc313830d05ea13b41d2839915fa2f74125815503aa035c0fa91f5106e092c2a086f089db0bd419b8627061a2fc4a9a86f088f7092cab942f5866e111417a433b82fe483a19bc33b066e0c341bcc30713f50cee3138a6b066f189c186833706f22dfa19bc627066e2dfc1864337874a0bd43138399145e0c348ee80ef0676188c0308727066e0c1c14183751446287474c89450cc20a84386907e86770c34030863506763a643368d4923110de61868337060e189c03095650506188431185e50142287c1bc83970c3628bc50e8e990c1a0a8494e95892a4642021bcc65f0e5e55ec50443378c4e0c3459d8a1885eb13b423d8a8d0732494c1b18625074a298c18680610e4a1c9c17a83371606240c4828b0b160e2c14345831324ce55343e487c3104a1f3c48e939116222c4c0c987ef08c21ee219bc15506f2075426e833702aa092c312861d0e4e262c4c68bfb24ce035c0fa95470ee605f40c0880117fe4c2c22c83db09790de61258625075a2fd44d189a5181605fc933853301f606a43b2876303a6075c606895909b90bd61cc8625074a0c341d6861d0e4e2dcc56d8b5b0a6603ec12581550542075406b81f50ee61e9c3e682f506f20c443b1828902fa0d82276c62708f62a349298a6306ea1ccc1298399145e494c1b18625074a0c34030872505061ef45698acf11c623941509267151e056c56a866d0a8e20d43e68801105213b49a188d715b12a3e3998a8f15aa05d43308f132a820b243848f3e951f094c31187270a8e35dc41a822903021f3456b837906222a0a546ca63151a11ec53183a5061a0c1c1b58733174a2822540c52d247a498223dc62714c62a0423d487d8d9e075c43e447b8c4a188418680610e4a0a0c5c78b73127224ec32f9267151e0e5c5178b5b05422a4423d861b082a2e1c3068b8895232de433d8a90951f2e3c397865f2af62b6a546c30d060e28a2540c62714c62a0454683a7145e0c34030828329ea2d7c1508a8f0cf62df454d8a919f86056c163954104323b02547c0610c4618844a089430afe18945bb830d0e4a11ec30d841517163a64202821f20f12a36186839729ea2b7a545c1d710e1298e3138b3d14c60e943138a8115952a1678982bf1e4d2a061b587bc94c7189c59e8627061a54d45a04a618e662e7a517c5fb056125960c0868912330dac48c47bb82aa2b7219bc31302aa05fc12581a92a921d9c16387bb066d206616482c71d25201e0768e988d671acc25e47ef8cda13723dfd3d327a112a616482bb1e7d11ee28a8964834f094404381a6861b0c3470b956f08f61114595447baade12a4929830d06de0c3431386250c3a2c8458e847b09822c9a254ca692ade494c2548363164a094c58e815b17a512a61b7830c88034a442a041a787ba060498588050ed21fbc41081a7080211d4254465787ba151c9c9930a8683006c1f9430d8c4e0d0413083b106da1894186861d09862c8458e8b2708f72c6ca9b8b22861b0c34596433b8e4a18d4a04430d900e11141a0880723ba)) (q (ReplayFast.packedGroup 6 0x39c681d8f85203533c608282b48ea716549c9415199e2416c8ee86270a6a18e421f8445274e454c0a88e7106020c0c9b185c10212167414d902106da1d4c0508e7a9ce339c4810875325ca39ea738c2d102f51d4e31382e70b2a4e4c15c82c71e1e345c07780ed072e08640088c8f0ea63e920a8c3b723ba0b9c8a29421252e166c7388f0f26c60f548c5805f005a045c8d28fa500a6458481080ab04d60b1c18487af0f6a1cd43a68151011133c682d91dd0c4e0b9c21f844519e24e6c8cb858f05924eca8cbd1dd02f6465a9cdccf1087e4774313939b2782465e8cb8ffd26c64a5c8d28eaf0846403a9e0c2b919e2111482d91dd05ce163c9d9d39325ca39c6a988e5f252e0f448c58de5001612047385393806254a2678c43f088a416c8ee862705ce4e4c678854925ca4e6c2c68e75006654a480d539b85a216749b14cf18c4e416c21f844527264774173853502f633c49cd84251dfe37948d280a106020db495c53a7a47216fc39c807523554e6e2c680332a5210947574cf182f6189c68b920b01de03b481f83970432003400892392036323c7098b2107f633c29c9c3c50c060ae416582bf059205ec7e18eaf234a482c8c0538d8b820a6a9b1c301060601b42e0926906de0a6a82dc54920b640ec9b1859921854d8e82d903b23ba189c29a93630d8a4e2c9c0c6790dfe4dae2dd85e4a6c71524861534d8d924ada82dd1dd0c4e0b9c31c843f088a4d34180830300da08f4120810510ae4dac82d870927024d8c14d538b8c8e1914396538184ce14d41b7834f0cf2191c17e53638ada4a1e33c84cb0cfd416e9b58f85218e42ec82d928721564d8c171937b88423b42943cfd50b125014a5683d51da245c41609286a6d7167c30b936aa69b111421f82d9234a4d342cf936b8b4242ec85593638842430c9058ed0a69b37ec65b8709218507ee12680cf03f54c6e2d3867ea62f1b7c1c9530d8e621994368938d0a7d0bce07d82f28d231a4c348857ea6170b5c9694fdb84a24e9a049c413087902467ed8fb48003024c0008090a5ef0fbc57592c58b8e1cb254dca9b25894b660e391dca26f193c182863115d5077e0b4816324fe091c0ef932c99f74fe4014927f00d20c124a8c951226e33ea962cb7b0cca2e427d7c013003602720e8c18d03a125467d79142868315c41a0494f929e254401452bb8ada1ce2949d0a5218611e47a7529180d60272935d0a507fe38c2931c05107a5491e2fe8414a47b1c9431d52138bc61784079408f811e325a907c05f0b0616cc1fe946ea3ef29f40438a2aa3d304d409990d4a0af3b341609056a16f429c7668421216d3ece74c8fb2a03b165480e4e838c063a0a8eac6dd2a7546f630f930a83271a640c94d6b8b1e35aa8d9c6a12a5946be2e594e69fff17e47ff407d88e201f26f3c53b1bcd459e84c908f07f242422e2c5c52a0d454621c8d009603094c5804fd38022006404f4fb39f6642bc7e982c11d9d453e0239500a29717e420a51478026006c04f514180d63402892c1b7048d42f62d094049f5f459c23a8fa29eff44dc8a14f219e423ebc7944f2188e611e479048879efe221c85e4b5983ae07545ac5119820204aa880c5c5052d431607d93728f0317bc3c0885aa15f3ecc1618fd2a1472c745958a691e0e2cb2842c253252542066eb83ff1db5378684c908f07fe389a6edcddb07f2378283cc3ff07f6454283ac063240d407e2c8901ea0e33da47bb84731edd417e2c990c8a03b16342c3901ca0a716242c78595228140562e28298a00746cc2c9859521553fd67fa847908ea44627fad10908ee44027e5c06304da02bc9034faf88ea40527bfd0bd08ee11e48514f4d8022524a79fcff51e3611dc7fe4ef59c6a3b9670082c31c313afe12793189d6b526c26d4e33816603c2714ceb51c6638ac1fc8e289d6b42bc1fe83ff213d3ac626e84d3031e12f2749c05f00ba40a25f7cea107f63a8a32ac65517dd3a0e2c692029cc342a485883fb1c6938867e8905705864312708ce990619371e82882c31f9136de7e582c320a5367e1508eb89b07093c98d4d4ba7264d0a6a4c4dd2b26136a234c14508d1346e009802101e1341e7ca84731ef51d860eb8760999f3b343558ed0910f221c7a64c8187f63bd263ec4dd08b6136a214c4290ff620da22fc1e708bd31ce2fc843508292e2626681788f971cac2fd82b7171202e4123472187521a2c1b383130e421f2c3e982299a3608a41be4c358a261c3a619c25501a24b22612c31304621f449f341db86d61a240c081da983b21d4a4d428f80c60a3a3e1c08703551c6e24984dc8abb05540bf836906260754089954d0e3615743e147c78a224b7a3d5c7ab0f8d303e02080ea97471464ac28ba324cd30362a4913e981715248b64c0590c65302601c24b273d2ffe34594c097fb09542a14bfb90961bba5fac51509b92fc6a3b8bc097df052c2364bed8d1e0f740c28db697d7018ca974be985d255625f3c04101352f963988d1297bb20f49ef4bdb86264f9a5eac733010e4c8c116918497a71dec0fe4bcb802600840754bc7876208d41af4bbf801a50d25d2c50303dd2e8e3928bc697434b140d54b9f87f251aa5cec3f91e392e6e1b1925297331cac3938361048e533c5c5c72b02863b92378c24b0de12e2605e8af4970f066426d4b538b860fda22fc45f0a15) (q (ReplayFast.packedGroup 6 0x362e64984211b3610947c88dba9a3f01e41228535047214ec0958446998753b468f94bb198534e629c853b07fe0fec64b94931b15330e6618d1f9a3e0aec69c4cc39b7e0cd415c8cc31a720b1c64980b500925192a76cdbb059234e2395c72b1cda18eaa73c13508ee114e31f84529ebf539c7b384731ebd539e23c847521e551ee041844683cf079c0a64c05a8f609f2114c36706261a2c3688c050f821f3411454e5a35e04341dc477581ee1dd26f2c235076119ce339866b0afd37566ea8de50656373aa49c5bf07dd07ae0f59492a70301049c05377a6ee1bcaa67c491185153266d684751af14dbe9b793f4a97f08140b954a78aca0f429f3c3c10b3e4f9aa49c1e70051523e909872ca91b090425e5475847a142aa37c6dd0a154c260f69308a89b1b84372857ea55f16449574c23817e106a60fc5330a5e14b461184bf183d50d619a8ce6a85f087c29454158a5a3042a04c5bd0d3215fa9fcc04d016e03aa9ced39d19b54f9e2fa857ea7b731a49ebc33518d94f4666093cd866a33aa9e5ccc9066a33ca9e0c5f528e902be299852f015e17bc20753b38b6a17629d4c045013d365e2578d96a74b00640b9539da95e34aa928c48b24a14abe23983cd255e4e6e29785310c7e11329c9c33519b54e0605b8028a6eb02d4014536ba4b233da98ec5330a6250ba983d2af245f14bc2988135089d47de39b9416a2ef017c1f25111892e0f62834c59504f93fc6016808c8edf16d402e87d9245e46349d4412f826204bc099876e9f6f0114034809c9e371a5c3964f0d8c264c1a2f4c0c10bd13b5e221810123560ee603a83b89c47178c2f0857e9c371a543654e0f9f6e0b1c15d8ec09c170044a474e09802600840764e03a2ee0a726c3c5750ace186a3c0cf1b066a0cac7ac4779a0d241bc1fe8e1a8d6b021c156c25102aa03440fe87770ef21da43ad81a5045a046a145c0d32a9d09c68cd956082cf3aa41958ed682a3383c7f886b48107189c6c3843f20764774133853501060e641d1870d0e061844156872d232e17241a7936a8107189c6c3903b087e47747c28f0d02a214d40b3839505b20c04181810907721e040418373099a2b840b7c1cf038e5582041c5350c4e47740b383951b0e40ec16c83010f0210fc18181090772185c17183a10572388c7c284451e1a054417380a101060a2c0b7955507aa1614a958270810747740418b51242a29c45688b6d143e0dbc1288155273a2d12041c0a12ac20f540ba8e29010628b432f84cb1455020e08b808317de164ca944781a68253921dcc5cb07e509c62c28e031c1638246ff82710c820ee42d9878082cf189c6c3903b23ba3e142228f0d02a20d8c133853526ea0db41b79313263a0d1c1a781670e59383e7078e0707f238220b7ce01065638920b3c627242a40ec2f9861b0ace10fca2e83f3088a02841b193f90a6a558454d92272222146c0b3816f055a00a2888d38122220e9c1c4830301ea47da98ed03b0c4e46ac18080f5020a53648889215072e4e048fbd1f70cbe2b7c5168087263947de5158add23ee4c729c0ca7d0cbe29fa9bacd872076189ca2e91dd04ce14d4822936b060232dc9b185650e5a1b041ba84c70d454dae14d94410212091c181838729b14d8e1c493a4a42b2dac32f8b6c9e373c6c1968fd8a32f189c8d58cf199e20c028c0c56b0ac61792888cb2f0cbe2cb282dd341063540360ea933326ea4fd2570cae10cca197c6094da99b52275c33089f69b53199432f89d49b0f15248ee8f0d02a2189c1338535088a10fc31c92e520b6158c2cd859d1b0e0e941d083971b520ad4082900d216b52fc8d54da98ac61d4c2c091dd05ce0c046d4885f043246049b1833506563e741648f42a08b005c082829b2355361e313843f20b6158c3a985650ac218e48ee86c91e1a14d485a9521232e361c1ba9111069646ac180872d020a0e04822921510ea14128cbc5650ac214d41b684c706361a8c1c2872ca16b189c21f905b0ac642d43a9d1a50ea6106285ad05b0b3a166c2c0856123ba111497286391e1a054431382e7232e42d4181810905360db442f80ef28ee0ae45e0918126c7384c19a832b27263d0a85ac4452169465e2228627216a0c028a9c2d701dd416e8ee86c920b615b42f250b5a16a0b5c42f50b581de217a841d0c1216a108c765464d8ca21934396505b8a6a4774364936b0a6a3c3431c862723ba4d8c3649269235604148228241047a10fc8d293f9071217fc15a86eb05ae4e14282857f10ea4f8c1ba84cd07a2217a822c3990746411436d82b49e1b4774313853527163c34362859927013c3629a86272716477481d86c7243d39eea0b8e79a33e51aa738c2e3241539b62d0918a9c47215c8d28753820a0c0a184c48725cd05468ee844525ca05442a4905b05ce39c4184916b058e549ca5742ad8c4e005c00f8105060646ac8d280bd055a091c0dd834d033612cc25c85050e5a1c0c90a8cb6861314d482d81510c4e10fc22285491ce240ec17383091a2e3c22184ce2310ae1d4c1844e2385720b8c7868de50b124e4a3a9c3971e8e3c22184d4d9061252b47868de51d8216247114309a9b20c243a94e2385764e4a3a9d0831cf2450c15d87528613536473d8e231cda02bc2f782bb054a529c1844e7b8b1253649c982bb1d823d1c076821900223d04647832920c9) (ReplayFast.packedGroup 6 0x48c04a47a1a1121e84a57484984ea0624a6247eb88363d7442447a1a112379c86885b30f1a1e2c3d9873b0bae1a942a487eb0f4210dc09184468fd701a497281cf0222136c26e830b08fe0b9ca4d82948f431a9403490cb0d56436c24884d309ba46ec0e5829520d613dc7ae449d805a330a209cc77048d079e03e84250846434c24e902f21ae43643d085c103ce005c06082990c6e0c0a0f3c42500fa436421190d321ae350c0f387eb0c6e104c8d4854b8bfa13d420d4413a302110c20c41e7884a01f486c8413093a40bc21190d31bce422416590d70f42170413a83c11a86030c14c829b1eba13bc27a84f71eb6526c2a591a703ce091c014812900aa18dc2ce920924d1152e84482750782350c301854b0252091c8c18357008a39ec396454b82562b1c936854b1b76136a6f3c43307711fae6f3807d084a1274817842321a6435c86c84130f42170413a8f590782350c14b8f5d09ea1fac21a84110e5a3c5c2f186909ebb17a495e84169bcf01f4212849d205e01c421190d321b217047ad84170836158c2fe91811bce36ea7adc42500fa108c86990d721b2104c24e902f0f4217047ac8d4309ea1fac21a8f1b1e2f17942ce9507066a3f623f5c4f709ea17048d28ac5088e0c0c2a58e030e5a0d5c12347a1886e4fdc03685c102020a6224ec07d084a104c7ac803521ae108c869826d093a02ec21b8e7908324694277856b20ba47a486a873901520eec86880630e861e8478b449d884a01f41448f5b093a417421190d30c0203048d09447072a0aca24ec42500fa108c8698f5b086a10b424e90d100c616e41db826d08263d6401a8d4321ae02a484494ed0f421fac3a183eb025a47a425284ef0c9a11ba7adc42500fa1274868807d084a108c86991a520ba4224a7682e90f3e1e5c6f7449d80fa109486c8d4321ae108c86984332472005c039841709ee091c2a58f5a8827109403e90d9093a104a73cc0bb086e105a209ce7908253c5ea7690889cf301f4212854921ad104e03e84251a86435c21190d31e2e13d431b91a9084a01f421190d3205e3c5c73c8f5b085a10cc21b8411082643442dc80631eba0fac3f687a300fa109481790d70846434c8d5908929da4174a2382b307360e742944f5d894a134a7adc42500fa108c86991a5088e417408882c521120ba4a76879f0f620c2a78bc42500fa435c73c916e893b109403e849d21b11b8627a9246840b13dc1028520893b01f4212842321a6435c6a1849d1c76170473c8f170dc2109403e86030b3a541c7ec943d0662432a78bc02d084a01f486b842321a617942ce94991fb24344844805f022e35ac2a4879128c6137273dc30d23fe0b92370c6370dc217f43008f1b1c7f0a6c91b806d06051b8631b85c104ea0f04348857f291e1cb43708833087e147a24ec5c1093a38fc2b18c769cf3109403e849321ad38fe034804325de531404e8101237112760218069298e4ae404f90350bc901f671f807d093a498a03ec07d1c7e3d8ca8d8f60893b0f5424e859b21e938fe03e84231cf238fc8cd848f1ec139e62c1807d244a39ec1fe919b1ec23c5c16691d31cf2044488b842d27ed39ee03e84231cf60f3c7ad943321c139ee87494331eb90f3ea4c843323160034007943f07e50dc621983f280fb01f41e78495244a0dc21e7c48f00f90dc67ef833521ed01f603e801107a501f6a53950f00f2507c0a78423084a180c061807d21ba546c73d83d128520f4c1b883cf21cd437603e94a72a1e053c2118425018601e4a0f860321ba39ec2e783d128520f4c1b890ee80fb529ca878079283e053c2118603018639ec86f90ef21ba173c03e50dfaa1e053c21186030186546c87583d1079f158ca4c83d3001e0f3c20c90f121be10b41fe9518a1d701e4a0f90e700fb0f44a14807d07a539ee91f84af1cf6437472090eb2a37166ca5150dda56643d273dce7b07fa438472090dc9cf7160c91f84a51cf63904a8d4e7b8b0639ec86e551b9cf64382a8cc58321be39e488b55178e6e445aa8ac42d222d543e2118e3eaa171924720c4ef08d938fe1e8936107a6158c7218e3f001e0f3c6988e40aa0f16642cd90da983b30748dd548f8c6e523aa7ac5630ae619fa979c00f0082011497954ed85d23512a5dc2611525023e047938aa68f14e49a354b98ada15942f254b3a6820c829aac383064113ae2a3935509d5524e18380f7023913b639984eca0c703449bb504d865a3f52167c0d70c1a0b3a121c313209a418c164809104850bc630e818305e141c6381872c92b315842b6867e855f0abc05c89589feb3fd483854658ad615cc18f8784a88b17d420d52b78aee15a430d51b78e4612f283ac27b0f02436c1948f80a03f161c80f4f918ac20fd26dfc6270e5936ee34b835c9b37166c95b4d8ba4ce18ea6b9c54910bd347e00f800f02e133b636192ce9927187ca9b472b9a3e35cc3958ced1b16366c6df8dbb24b210846494dbf9b16366c68f841f1ae5362e68f8d7329723e446c58c929a7309b483a4d1f8e5648946764cc3822e483a62fc5390a76524a395cd1f18be35cc026872b18be35cc94b8d1e98bf347c62f85370a7647ec6cd8639083e36ea62fcdbf18be34e42ca8cc3192e0164a228d609b7f347c29a853b2965362e2128dba9a3f324c68f8c5f1b1635cc8db940b066a36fa8dbd421236d)))) (q (q (ReplayFast.packedGroup 6 0xc7c0b882852342237c33c872f0cbe384c9bb81170f2e3f52118c24d1c2e08c48a0898f132225fc397865f0da2418a118c02707820f0c0e981d703aa26844bf850b06da06349cb4185a5fe08c41ca801d0ade0f041e1833d030a074c0eb81d5134226ac468850b1c2e1b3439289a70e5e1a2c91883670cbe0a6c43c830110ce0b6435685cf207508c629685310a66271446984c7137d06161ca824d0ee2210443681851c2e08c44ce89431c2e30ec114885d13e108c643683ab04621f243e887d3133b26ac4d3836717fd1f4e5ed89f706ce530a0c2c3ab049a23844688c250af2159c2ba856f077e0f0c0be818511aa12f434a822911bd1dc61d5833d072a09342bc801d0ace15d42b783bf07861df43e9877102fa061414d8943133a234446a9333097a0a7c3938300933b385c4ce84c312622f444914c3b9c2e0614263899d933a08a44ef493787820f0c0eb81d512ba4c244a649139226226c041893b019e09341e083c31286217441b91f5259a30ec4919309126d236646c930911a1264e1e083c313264c244d942fd988e0e8c0f882fca5634ac461d42fd804615d41e083c307321c1415a82fd28ea4a32a53c3bf078605fc0c0898d29362772a47c4051379518e0ea93a28afb15d42be83a1072e465a623cc47113550f680d832921ed311e62383a1074a4dd62b380230aea0054076861b2389311e011801501d6311a98cc8ed293623f20b3c1671e11311e8e28c471b4a1864381839905fb009c00e80230aea15bc8cb82b503de0a6c9468237048a09041d8834f05f936961e083c31b49311e30185670aea186c1ca862701060b64623928d121608f49c2943c988f093462389ab134a4f2498c89a103a64e12623d2ff188e27144e590d38da2434a623c1d501a209341e0931913ea4dd43688efd0ee610143e689e7188e4e1298cc0d1049a4c62a27c237251950f6482890104aa4f229d4cf091cea045c861537581a24b3298ac21909454c0628891e8a5ff18c497f471587ba1c5498052ff877e0f04086843ca58711dc7bd5275877e0f04312843ca4db1c8c75852418d86506a8f4c1e3270947961fe9128a38b0ef41e0885ea3734f8498891d0a2f30efc1e080f701f246e24e6c10d22f126164c2949b139946e64de917912e546861b7869706ba08d48f8516f8ac215b42f08d8aa1e30754127873324c220e441a883710ce1f348fa91e503f20c94196915c9d5b4c7c93182209d4b3a947564ed7a9ca0c0a04ac0951dae43c48bf80a1228309841b683b0a1e30254878938324f602842638446a1e3193c9c18f82a1df1cb427d90d4a1d71c0439650e984ca47c2873c43310ad025604a90dfa976028286ac64d08d93406a71838b242d25462df9274812b110c04a45c784a62e44ab68adc812b171c03580951fa625448d78cc71a0141c61ba92528b8f25440c190d50c7625440c190710b8e12d4a155071998e437c838856108863e9a86fccc70be141c6838861aa1bb1c0ca2e4d019f063404929839506ea323c3cf508986da499282ecad10a8a2d420f2cb5104522db204bc395056d025686a8cc700d60efc82e812308864a7c1a08f8307e6171c2b6872d012a1c0c6c54095831e025c12f872d20d6025490b908903c943562219174a1a7093c9554f5b8d9619c426a4b7d8bfe0e2415b495180d645440888cc7088611148ba8f5b1f060fcc94f94050c76385c929872d013e0d8c9d487030056010ca2e82b907421b1c26084af0a520c3c3d8878b12a229d45bc8ad515ca2df24a8d241110a2542844d06b0e5a07a490b507589f6128a82ec625228112263c084888be317c42f9872ca0a703ec30f8d12830f0bd40c34f638b2a3d8a7fdd383158a3fea81ac563289d40be9b1872ca03b1a3c0c091c525fd3fee8d283009fb3414c80e8ffb0b063fe27e0c6690cde15fa7b1c03f262a0f327b0d38323493d7635083749eb7171c34a83f6838709dc03583bf00824dd20bbc043038605da22fc45f0a493d6624f93449b7717dc6dd4f1785b24eda73dc10301fa10626e5c2d3254136eea6c82b101720c125a9c62516a5350e6e583d2998717043fe48498bee0b6c63747fd831a3f023f5c30d0c751e865908a17010e29a23cfc6a10ff91e5e84683291ea9122683a8ffc88d32b3c1148ade88270514277847f08d23904259857308250a2e1458a3483cf1224a85407d884a01f421190d30f3e02ec05f8d430f2e079c3d0479780fa10943cb90d10846434c3cf80bb017e350c02f87a19c761e8412381b9277d1e8609481cb23d91e5e212807d21ae152421190d30f3e02ec05f80171a8610cc6f3844707e240bc3cb84b700ba091c0948e3a83cf109403e81e70f2e434424e90888f2f109403e842321a61e7c060905d03ce379c817879721111e7e03e84250f4240bc0f3842321a642243cf8e3b00ba12743cb90d1286241723cfc07d084a42243d0902f0846434c0f38849295e3f643cf905d0c02469421b87ea8f3f0b2ca76879f0f6251ca424c1e70b6a160c212807d1a86435c21190d30f121e2c3ce87370e7653b42eb905d0d4a18048d2943118ee10b421b90d100c60fac252854909b6072c96147eba3420b441594797a9da0ba43cf879705191e860f385830846109403e90d30782435c13a8de721a24224165849d1c7601a43f587a11fb201147db94c51092) (ReplayFast.packedGroup 6 0x279c45d82510a861d943ff89b68a8722ec4d7852f17b61d8c46581d906ff0e7c4d2416b8a86133449d873306fe4f7c41d875b02d607e44618863074a1daa431c255019e524c0c28aff12ed1dae399837f27be20ec3ad825502d6034c0c2949311d50dfe1bf81f9118622dc3b5889721e20e64454416b86fe05ac431889e82d70dfc0fc8543099a05ac38692f9108f111c253c6250c7505ae399837f0a861334011801510c648c44aa92ff24ea251c07a823d075a03b41df83c302d623a4068893710e23c042538ef286ff0dfc2a184cd12750dfe0fc88c3030a0e8c1cc83a511921ccc344853111a6240447488f111d6076436b82a106fe1f3c423861d0c3e040c47c48d38e66234c878954312b9234e4d08aff1299040e1df83c1020523363999260919724145ed88bb03ae26bc3b148c987520eb44b648c38a2636923b5c3a503f1150e46381f9074a06041b581f910c623242a1876b0496230c482476b86d6060400a802702e2150c23883bd078606a43b287670ed620748fa886b272a232c2518659062a16cc2b3801523120ef47bd8f2307f2161c01f85e6919715e42b385750ade1464389907b1209150e12981a90ed220e42a148c986d612940aa84db1187111447a8897161a21f621f88f890c70e8c0fc4761877e0f0c34490ae8d1f3c4c79c832b1e81146e830832b20fd11061cb817085df3adc46441f9928607e426182ef0882277c3479141131d110626186890d1645044c342ef83f2133449d893f05de21ac41e81fe85df53041b191ee83f311041d682ef0af2159c2ba856f0ec207e446f887d0e5e5304431851b11ba12fc46a853111861e1c9fd88ca9187187c21f88d28a3721f4a60886b107a1cbc29f41f985de1d8446181f90a36094c1d0872f188e3a24a60451b85de230c0fc87610af2159c33c8471004e0ef400a83c3119a05c462389050946530425f851b10d623f4412876b030210fcaa284451fb62842466c3a105dd230e1de85790ace19e41e18015004e07c40b884a305de1d845728155119a197c7bb815504960dd419e88c2919b15244f848c38e5e197ca2b8ff28ec30f041e183631186237c8ee83a113e2241c398825302aa151c41b91f50ec249e44ce48c386c6197c1b591dd11ba0e8446188230da2232e36788d88883232c2208185119a0dac4bd4441919e232c1778185119a197c397896f1b0e25e425f89750302457443588250ed655147ed8971088222826c3c185119a2c141d088ea9197130c26688cb119e1cbc32f818512ea25e48ae886b107a14fa465c8cb119f06144bd48cb86ce06148a0896a90fb15e42b385750ade0efc1e186890d162354a4d88ce85df493c2bc85670cf2009c2ba83bd0ade00541e182ef02e2128c6c388cb0e3223a4582824b02aa1c4c43e850d12b9361e2b3801505de46240118575030a0acc2b380150c3603c47d948c9a09e3f1c1608ec485df48ac2b380152312008c2ba8185056647dc2bc86790ade0d8c1cb8bff2616361c7d98719128e25744a6872f0cbe14bc11481d91292232493e868922ba218c3e693fb06fe0bac177902ca6170ef41e1821f26294be62b3856f0bc9493e9278567002a46242bc8679004e15bc1df849323de0db40e7831d0bca5584495524f84c215e42b3867907620ef41e181c70945195e30f8656a46310b422351f78a2a47a28f0c5310a5e2762153c3bd077e0f0415349af81f203dc4d748d987820f0c46c51cd8ace15d41de83c10c362a646b94841877e0f0c0c0817f108142be3458840a0c70efc1e1896b293625d27f9c3bf078624d4a4d891e988f0efc1e186890d164c6261dc9d9293626225fdcbfb106d30968479093083e426a081c10308792ffe36886cf13412f6e1d6818512f1025e04b82e4935f271497f89788a3726bc28d88f497a306144ba4ae38886034445d4a8b880a47824cec9a7261227a211fc23f0e590d6e34b835a92e706144b94965843e4732491c5310a5e1152489c7311515234649a83dd125d210e421827c90db47dc3ec428f8b720a3a420c991293627823e9c603215d1f261d583ad12d51deea46843c85fb0f041e1946e830b061417e80150f9200743bd809f23b51dee985877a8f931dec00e856f22820a6c7f9925305ae073c8ed477b8c4e0404182801d0ade0a6c8a081010c4e0c1400a94c51532476a3b8c50f1b4915f626a8e8b09790bf60c283a1004615d41cb82b525a506160c2857d05f91ab60748fb28afb0cf42be88e485fb06146238567004615d400a82fd0ef61ab4915821f072e0e8415a91890ee21f223e8c34f05351f264a4836d11951dee17e83a50d5b230c8a088ec85fb0bf41d288e485fb226c17e86ad12851dc630d8fb28d5b247c397836b04a20efc1e1949b11ca24d44b28a611262146c49d42fd91ca24fc48f825b23e107e61d08906830b226c97f83bf0786093417e8913072a061435689430ee2260c4bf853301f205541d481d50da207e43b9877b0ec621ec0be81812462261c4c7869509791dc62bc8027063e093497f83bf0786526c8d0893f125e248c49a836b0a6603e41d481d502aa2b8a356c185113605fc126815506ca4be4118c0d103f90616489839511364bfc0c280f91396265c4698e17046208a44e3418592260e5444d81850462233c92788d103aa2384368824d03e215e40138567002a)) (q (ReplayFast.packedGroup 6 0x19742b3816b0cee0074011857507660ef42b783bf07820f0c0c282b7053a15241e4d15f22ca44fc8a690f720fe411c321813907920f2c2dc85ef1f95102e1d0861a868b08ec0d4865d020615e42b3816b03b219dc1de8345081647a4459913e881715241df83c3293605ac2694345877e0f0ca4d823b035219742bc856702d6076433b83450d121a14343837f111e102c2a4851e88170ecc1de83bf0782457c89f914d080a102c1e483c728be0f8a1a2c3bf0786526c8f0823b0352197439786d10af2159c0b581d90cee0ddc1d48575077a0f041a2915f227e108420f83c907963c248b686ef1092186c170887320fe0ae4861901b0f0e0baca944345877e0f0ca4d823b035215e42b3816b03b219dc28f91e10e5e1b441d4843f068a270427487870c3e218a274c65d0e5e2e5a1a2c65d0e5e0ea41a289bf12c2187c5e843458da20ef41e083c3089613a489c91591052107ca86423b83b20efc1e18519293627840d4816b13ae08ec4f6881f09d2112c4fa882d10424f744708549068908ee0ec810312160efc1e1851929362784298823b03521d841d493010d4e27d44e587330dad14660ec8103121608ec0d487610752146498089f50a5a1ccc35389cb0daf14fc41a87870c3e06144be46a783b2040c485930107820f0c353816b0eca134a28cc1d90a3227d44f68185087e25f45f189ca8a3307644f68991035214645e288348a331ccc29f423b87820f0c36686d70d4e27b2081c1030da207640f8816b0476149c2bc85670cee06a401180150de6273c28c86f58dea1c4c38cc44501d51c4e1e08efd087e523a37ac0d1088a22c228cc10303521cbc0ea816b13a6093c37a92c90c06030c28c46f38e5e0ef41e083c30cba457c8b2913f0de6108423a8bd310f5040e0ec81f102d608ec29383a903521d844f686d70e2627d439988cd150220d430e88291ac6272c08187188e2705ac4eb81f1004e0ef400a834502e62384a9e89ba868b05ac4eb89ed098e0d144dd423b8eea0f041e1823b0e461524281423b8eea08ec2a4938484771dd40ec83bf078608ec25e8831004600540f880eb0e2615e42b3816b0cee06a496c889b12c624c2418c4450eeb07640b583bf07861ffa38cc023002a07c407585190c0607540ec81a902d61c644e989f511761cbc32e936e8e330754399824f18661bd4460451982d607640f88529238907660ec83c31aa2146438c81d905fa08f4119877102d604ac54984dc8e3307641e18d5111ca1c6401181d9002a0f0c6a880eb05fa074c3b881a902d615e401385670cfa05e44b1927311751c660ec82fd03a61dc40d4816b13a622c43998c328e2705ac26c41d980460ddc013887d03e207bc38c81d90a5e1c4c29a83a9003a10fc222808304ce043c1d1824702fa1dd46b18be3106222843be93f48eeb22bc4b88955049a0344183877490fb1c643898185074a23ac5f1887c868b0ef41e183c7068a44d4225843f137d22ce1e388f4913f12e4351476b835205ac1df83c30ed51c660b589cf0e260ddc0118575077a00541d1895d056a111445b80ed1366034c1e38eb90542218a389c1a90e26279c38c87332a860e94480489790e2218e0c289768e271c4c0d4816b0e66218c0d4816b0af2009c2b383bd002a0f0c1d285210cfa05e4aab487184aa2ff4069883b0eb6524a431c3a312ae550c1d288fa8e2705ac4e9818512f2008c1bb8575056e15e42b383bd0ade00545f189c5088622ec4db83a3078e1c4c07680d31b3d1dae344868b13091c661d1895c86ff0efc1e186890d1630ea0d4c76b077e06a41e1837f13d20f04353872302d63ac21bfc76b035205ac26f8dc30e32110c1bf89c683531c643b5816b13aa06a429089e90886271c1a289b883530f041e19309134e06a43b589f11b06241a0d4c863120e15e42b385750ade035c0d448638ed627c4483824f0e3205ac1df83c313ee222441a84431052271c54589e90fff49b43ff47198ed605ac4ea85790ace008c1de8015078622f443886770e32241c075852901a23bac78084731e111c6645e88630aea159c2bc856f07421c62438c8bd10c615d42b385790ade06a2431c76b13e209542a0883b0eb6034ca4988ce8fff0f041e1850b0faa140a3bdd19f20911dae222843f138e05ac4ea89b90ef64c043b589e88ef705ac4ea89b9117a008c1de8015120e03ac06885492aa11dae2a4834486ff26e40b589d5068b0ef41e08405078e44c20fcce5b1cc60fe473941a987461c620b5c93f02d606a4261893483530d140d4816b03f2230c1df83c306fe526c46394b5106a20043b587ff08862cc43bd47ff877e0f0ca4d8b310f83260404388a48ed707e40b5834503520efc1e1837f2936231c3998f070ed62294223927501ea461406983a312911dae4618f07131252d441a880108861daa3bdc9890ed7260c6b3818520c51d961df83c107861c8c392877a8a87094c6bb451987462a621bfc4db068b05ac0fc88c30af200742b385750ade00541e084cd0a3212fc4ec89b111aa111421f88b3013626fc04384051cd106a60b581f9077e0f0c4ee949b0986263446e85430352092c3b541a9888627141b4817f1186279c2978bdb03521f041a2828924f625e407d876303ae07641bf890483531d940d481550ed70e944824543898623741df83c3293626341b4817f1186) (q (ReplayFast.packedGroup 6 0x5611d801d02d615bc14d891f054e226c4958015020605e4463817f1fb609443b488390a8224ec262843f126a234480e42a7a4f6245c222892b054e231c0bf801512764f1c1298400854f110c497861f02061324a9b8934847705e411d429d86e6494a11dc23b24a608ec49581030d921b1c00e816b0ade0a6c00a83bd0786110c93d8445118e24bc49d891f122e324c49a84c112620f1c14e8be107fa3dfa14ec07902061b241df801d02d615bc14d83bd053a09b436386a507660f0c1539127225644bc31f85b50b0a24bca9f85d6853b40e465d83fd206505ae081836f02d508ee463892b010e226a0ecce4b07f2394a0c2c3fb07fe44320b5c103030a49f46f2816a835318e471440158206385c00a88c682f3385c08140159736005208dce1b09a9008e06782a11d6500560c280230029009e1ff90728047046c0818579004e0c7c8d0401582360d8c1b2801d0ade0a740118575056e00540ce809b12fe1f04452896b245605e43ab91f528c623b20bcc0f704a20674013801511da05c40aa8deb1bd20ba408f416b8d2e0d7a08dc39711ca0f0c1e09309077e06141b18399072e05e41ca81a92936478400a8023033a009c0b8824b02aa494c074816b03ae046c420897d12d223041d680f7019e1d8c3b981f482d725dc45b895d060e033c740411b8496075c9d1877323ea20dc444811b239a529a08dc1031196132c08d88b102d61d8a0d4c365123d05e60138471033a00540b9839907860f0498485790ace0efc33f81792936056c0d4890b120223f4332844b1f3106a60138471002a05cc2bc85670cfe0f0c0d489ed13c2149c64241a988e24df42a4852282f30d942bc8027063a0e6423885670cfe067400a8173132223b433281571ece0c8c1ca91891e5105ae07a917882370eb44b9410382f2046c0ec8103035205ac2bc8567077a0f041e1823b0cee0bb428f8529261226ac32e851922b244cc77f847504363e4a11dc11b03b206a40b585790ace0ef41e0867d04761984899423b8746076408d85670af205ac33e82ed04760f1c175423b85720f041e182fd22b211e47c6823b1df61094386915685fb0ae41de83c108e611d47c9823b0e1a13a2176c3bd07820f0c898915508e6457a175c027003a008c00a894e8477086c54c4179823607640b585790ace08ec33e817884770ef41e083c30a9244c4239915482f30f042a4915e8237076408181a902d615e42b38023002a0f041e1811b02f24c243b893010cee26ac32e871905d505e608d843f03b206a40b585790ace0ef40bc86770476197417582ed1816107c60642ed8ace15d41a242eb877a15241bf423b93da10144e541798206046c21f823b0a9205e211dc9a1080a265a0bcc44503b205ac0138023077a00541e0839f01d6102c42f870902f20dfc23992c28237040c1e083c302364c244d2823b07860f049848d5105fa07640e98103064223c211dc3c3023605ac1df87fe8237076408181a902d615e42b383bd02360bac4f3899304760f1c33b851f15b227b2175c11b03b2040c0b582eb134a26dc1e382ed07360e7c290439b936e110c01183bd002a0e7c48280eb15c65542176c1d9035205ac2bc8567077a19dc28f8ad913e90bae297811b24ea03d41df844325fe076408181a902d615e400e8567004615d42b7801507861ccc29f883510761d6c11d86770a3e3ac4269868329360a743e4937505da030c075839b13562ffc45482b712da19743c38255023a0bac83f42ed8a5e4bfc1de83c1081613843c38f3306fe1974239897d05da40da1bfd13f08423c2211dd275047a0efc97f816b0af2009c0118575078608ec36f839d05660e4c1e4831c8477110c97f8103035222a44b688710475046e081816b0d4e046c4cb89c10d0e06a439981d902d615e42b383bd06fe19dc4e5865d0d9e0f2c89f437f8206265c0ec81a902d615e40138567077a00541e1867d0cc20e7c0bc925e8237040c20289a10dae0e640d4837f0e6614fc41c886703b205ac2bc8567078619dc4f6865d0d5e45941b1925302351b5e08189a102d61a1e3438520823706a4399853f10761d6c45b889712ba03e412a8103134207640b585790ace008c1de801507820e6c48080eb01a2217c08d8eeb0c3201e4239867727511a9e4f3840513891a1e1cf851e8d0b4454770440b877a0f041e19155226a108478043c9a936134a190d273035108ee1d1894c83b305ac0ec89d702060e644cd41d982d6040c4cd81d9072e23ea0ecc1d902d6040c4cd86ed07860f0498489cf004600540f885270de907660b5810313361bb41e183c12612147c2bc856702d61bb433b8da90791040e0d4816b0752040c11d872f064223ec3b581d92602273c21f89bd12c2187c4b941d9864205ac08181a904761cbc2bc856703b219dc6d489d311f60ef41e486850d0e102c8a24687877a0f04301821f09d11a1636883c10796146410f8efe8a330f0420591608797107c5fd81fe8793159c2ba83bd0782457c89f8421083e3c248b6834585c6186a190c23b0af2159c0b581d90cee0ddc0d48027003a008c2ba83b3077a15bc1df83c1078619741a28321030a0adc14e83c902d60f2c0ec8529047606a432e85790ace19dc1de83c1043e102c274d0411dfe44cc2118ef08817159c2ba840a879706a40ec823b068a0ddc01385790642) (ReplayFast.packedGroup 6 0x3394a488cd28e974cf466b46f98e12186a362c0410d5b03b4331c0170139196e6d9833519d116c62d88ccd19460cac65645b18b6235341948cf880b7017402f805a8c172e3c32f8b8c8c0f0034a3c45b78b0a162467c457787a60f4400691be8a8f13d483a45278e624c8a275c1cf22cd13865a38335135902660078017017a02640e49124860f04fca7442698ef6505a010c0cf275d006e01083dd003610fc44c893d127221c45fe890f106e0e841ca91f511c609a4490401b9c2e3ebc00d8899124e021c462401b803609e401282730026384c183852702e110c619a8f56881b0e84075440b9d363b0c1958ed0860f09e41398306879742747e3832b210d006e2bd85690796006c90f840b0cf1006e1e5801b0d5a146470b83a1072a0e8c4518893112a229c60188be8797006c206825507961ab428c8e1707420e541d1891b118a238c490939f12810f2e01086250af60f2a206c021087e24e2205c3a3074a10c444e401b804218942bd801b0797487c37b863a8037226401086250036004c28c8e17123602644628365079618ec384843f128224e4a8e892687971b1449380871c4d0dee12a811c860f38049cc8e248447055474041ed9eaa3d0c1958f14804705fc0c087f08043008c010839512410086205802304460f2c1ee802112be268c48180cf03da0934a4989e50eae075c0fdd1f503f500860108223002603a41ee840b004609cc13b825506f6239c477830703da0e6447f89090fa64f221bdc25507ba0dec20680cf29261d543ab875b100247d441d885d09c226544d4899f2686100c36e874b03fa074c0af85090a262662270c1ed073227aa206c94b03da256a1bdc2550a5a0f7407b83ad03ae10344a58953111a0e6430f896710ba1cc49e486cf17ca4e3c41a84eb24e217ac3c3866306f5103612a83dd019e4ac4a49440b8046088c1e583dd075a2254456888b1172229c127853301f6187c0f688b503ae0e5444e8399117e217439893c90d9e2f949c7883509d649c430586070f0e0dee32d86f9081a05740a985b71a7109a60ea93f48047088c1e588e31272008c1d1840a80471ab4011822307960f7444a88ad1172227412781d5054247443d687a9107a1f3c96893288047088c1e583dd0046270c4af89030542093406791d12622524a011c0210446004c074826907ba09dc47b802312a509a6487826907b9088e1e583dd0a4e0e841cb83a5044622fc4b389a9139227cc134c2a101a646e2111c3970742149c1e583dd075a09e413482750446151c4e1889112be268c30f82a123a21ea43e7837b0626262c3cf84e10a32276c46d81db13dd151e1cb83a112420954368854725da254a2a3c3dd0a8e1eb48e882a1121d151e3988bdc84470f7445688b9113a229c39886d1054247443d687a9107a1f3c99482230a8d149e1d086ac879722f429383cb07461ab21e5c02100260f2c30c80eb15cd0f2e1ee889901ee09e4139802104ee004c07488e3125a243c12680cf023a1d543ab87a723ea47441508921262e074c74d83cb1d85149e45e857b0ad24a1c13c801b04e615a401085770ae2004c29384191796462c1f984891e3a15244618ccb07f222ac47980d102cd230e31c885e91832f6454548bd874200842bb84191c1215a400983a5256e462c6b948bb8b3219fa45bc07319fd18060608601056522ce93491aa8217042c01444eb83ae093c275449b816a126a19bc0b3066d22c631d88af8e4e1b2a3f8d443051d177e2e082750b3246c49c585dd8bfe15fa2a7c5df0a9e17722e1c5c325890fae2dc806305d20fac3f88dee802b00547e048a9802a45ba339c0150ce5229600a938091430054a26489b802a502244bc0151b1507ae00a81ea911f005467d487d802a4d3a43dc01524251a4600a869083bf00540ef4873802a388a431c0151e19210600a8ba29063005458a47b9802a1ee2340c0150d0120b600a93e8905300549964165802a0592410c01523cd18be00a862e903f005498247ff802a4a0a3e4c01524cd1f0600a922c8eeb005490640f3802a03ca3b9c0152305062600a8188832f00540cb4029802a00a22bfc0150afd1dc60bd8f850c751c6638c917c8ed739fc19a8ec08ecb3a7475746518ca213c4237476185f20b94708471d858e0b247774719858e0b247874713a09a3f1237cc27904e609d419a94a88def15a42b885e48deb1b2492946f380822592315c6dd1869159e315856e88b311642b346ef807e41a2373c14726a91b5e2ca901e8d731254a1446af8a6a36fa356cd6f07b91a9e00a82e707ba49fa217c72f085d1a1e127956c8af31cc47a5457581ae55d22b7c5fb151d159e2b68b328a7f1cc49534527804a004c5c481708a471e7c26d451984f209d41b7835a89c309e413a9088889708dc1d84431857209cc010827700261ab2205c5451281100613a827710fd0f7613b827510fe24521e5c32903e90f2625a83f485db37941ac41ed83da0bb21b9c3730cf50f0e37c87110ded0f061ee8801103a10c438e92dc877f12bc32743bd8d721cb21d9c21b073702dc97d43938c6a4e2a1bfc5950b0e3f421a2c6930b990c8600a86e30dce388a17ec5b91a710bb613c82770dd20e4a175c50b0a0a1b7429442a783321a84a82423b9d92428421290b882f316441e6416b82aa4faa081c3fd21f900762448b9d1995)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185448549998b4232da25cc4d90a9a12e412349978c9a128a4cac015115d264e45089fc93233a446e683ff1d0d263e025912290a7120c429498d828a48fa4c5c6d104a64bb24c4d10308f2447a4c3cf3d057a3a424c2ce87057a3cea4c1c5c307e526064c08f7d1bf20fec7c3498193020ffc1fc8df4930337cc1fe8f788d3f1a7c34d857e895312a4542419b9c1603b40cd82f492ff17f4136497d960252aa38ec71d29f925ee0a882c912a9206640c8e7d05963c9a35dc6bb04d925e623c913c92ef17cc1de49758082126a4b9c70312c525c62448e1307fe332a4b7c01f033525b677382c71fdd25ae7df82bd1d5525a60ad81aa8ed70aec163876a92cf0e1c05e94d892cb1c0c13649638d8209b24b0ca630c75257e030863a92bb372c2b191fc92b746ec26d49579bae3b6c1fd8edc92ab39dc8968e5d07f239923bcc0330b0e54ca013c77912aa009c70e495587f20fec70f49538c361b642bf494f8d221b2a4a6c0d701a6283a4a5c1b50382091a4a4d0811dc5251e05f8856928738cc83e47d18b921f4249fc5b106aa17c42bf493b8a4a14a4450959a926f0bac2904935853621f43b98246911f00644474931a3020ad210ac7230d95082610a8209048d24be7898fc3065a3ed2495c19b048d247e12b906a922f04fc46d49158b42186a485c6910a5524261a588da920f12dc1f841c9839206dc17a49058022236a481d1ed039706e40e5824692030bd407648ff904218ea3cbc13f00511c4e3cb871291fb23f40ad815f13f123f65018155142523ee19783331fa923e67ea917b219123de197833322f923d675493c31f9d23ce0cb84bc91e31c0c2dd48ef9142140a476c1ef048d23ae1c382e48f2f0cd43cb42bf85920afc7de48e99b6e42c2473cfcf20aa0b0c86048e58f7e4f4c84d48e18b1e164c7d248dfa7de511a0a1c143048d23767c683352011236e2d8831c89ff08e427f823e87230e4415a48d99142142246ac391056d20a62dd85e48caf0c8413641bd849e195a0d8c049036206f417a882901d6080429d48d39a962172468c237261d233e0c68246882310443729475087923361c088749053006c17a8049105203aa465c26d005e4542464c53307562fb2463c07100da091a461c591251522fe2e28ed7235d22f610082469173127ca0c48b79a0e3e7a45ac62704ca494c080927b116a091c3bd94410c7615842b585370e06186a45ad2d324a6189c1c380bd107a536415a903b0d7e46021a6c34f069a20f4456c0bd048d22ae34b8fe090471b4441145078832105c2fe8506914f0b64abc464785f22bd22eed1a10e5216c42ee46458cee1914323863704d900be01788b68bbf00bc2ef45c3805e170a04cc02f01310e4e0178392877b00bc1de48a3805e416a44ec02f2345061e01781868be300bc2f84895805e43ba434c02f21a920fe01790ea907b00bc8174821805e46a23d6c02f107d0abe01782ae8f0f00bca594413805e104a3c1c02f191d077e01781de8ef700bc85a42f5805e0bd2326c02f0c991dd6017938a8e9700bc97b472d805e380a395c02f25811ca60178f1a831700bc0c546db805e33f22ddc02f0b75196e01791c88b6f00bc74b45b1805e4d022d7c02f1041051601781448a7700bc9144539805e1b6a29bc02f248914d601792088a5700bc3ba44e3805e46c2151c02f23c509b6017872c848f00bc123424583aa1b449bb4239805e193490040c796c22cd45a88be316cd029601788b707e5016e03492e880a7014ca1240598d9249a2017c02f1f0a016401794d3074205ea02cd235005e1cac12282390a76016464b865b02f60b7409593f680b314dc61b402fa46a1cac4458895246a1cac2d8802f00b633e46518477014a1a943648c970b6e016466e80a7891e350a02cc0590ab20fe43ed873b0ba9029644a85b100b6328c67c8477005e0f6c44e92350e5614d429c87291d62136c247819d039e1eb466e8c430b22017c1fd83cd0fc21d3c04581110a55016e01788950b6248d402d83350b2631ac32d80a5114e1eb4451805f07f611cc1e687e10e9e472c3c3405b805e0f6c44e8895246a1cac29a85390e52333401d805b091e029464b85b71d621354352819d039e21a445340a58e56123c29a85390d92134a02dc895199a00ec2d8813504d600bc1ed83bb113a48d439588a324ba165402d865b114e20f402f83cd0fb21cd47b1946105720444063920b193d016e44a88a3192e00bc666889d24ba15643ed873b005e0fe402c85950bb100be44e8895005e22ac62f8cc7192e31ac45380590b6e0cd4a6888a324ba138a017c8950b620eec39585390a7633e43a58ce1014e328c62f8cc708ee04d464b8c430b6e016c01780a50fb20ed466e8c55091e15842d740a584da1cd4052805904da46343c18735051a1dec15182e719ea3c5c66948ab912a32d419a8d94914f22546338335187d228e44a8d7f066a32c244ec72b089253747f185b089c70ffc27183b49133124433f48958e561c2ca4e48938922147a448d36729d92236006937e91170874a3e45378e5614d429b94a0907b319c6bf83fb1b291f4e36193b48f9f124c69447ad8f5a00f40198c3e8f5b32c40178c508f53010c0b8441da93e107232dc1cf0f0d16c629b85390b623eb432d8cbe8f0f14d429c86c909b51d2e31f86410e9633a23bdc5eb0bda) (ReplayFast.packedGroup 6 0x414013809505724d649df8f17057a494c1b1826508860aec0c585b300f2027c02b853b088a2cd45b08a7103a62da485e83ad01f614cc12986b30b0e51ac42688510e6e1f7c1f484a5030213549d684710ab11dae4b5826c857b3a6401390bd057915be2ff856e858f1ba4a7742bd83161acc1fc82ba8123383c3b58765057a024215dc9a705760b1c75d4807900e419c15d8fec900f0b24a81467f8b3e0e4c33f4099a76e17dc57b80988337084c0cd4351937e1ca219cc2f501e10b2e3ba93aa804f0d4415c896106a2009c082863b0c422a0c165833908824542165c027020a2a0c1a882b917761fbc165801722a1110615c800d002e0acc4034351804e006c08282b906a20e9438186150c220e6414180ef05622a0c4d185c3088218d4485444186a2009c00d810505721c0c1d280ef0c220e64158861505062a0c4d185c30ffe1c24386818316fe09b4326934712da25ac1f783af002e0064017843317490d46220859f05720d444b7c61b0c6a25da44fca1b06ca27ea220cf85004e041454182b90c6a51741a8889f12f611042d0918b25ce003426083f48883009c0828a83057218d444f897b06a222aca2e82971c2e11040c586b307fe262ca6f8e0f1c2e0ae44538e1b05de0fd4199888d1309229e1d383af12c625bc1c5806088834edc2fb88a71b76003c00f844112e1227ea56889e93170e5c4518dd5058e27124b7c3a707160e14017897107e2247626081748793005c4b7435186a20e4c90f4351804e041454182b906a20ec412d945d01de24742d1922526ae32dc30d800d138e0f242f8491d820a009c1a883b104b609848ee891c86a3041401382b903061dc4a2e8351131652b42d0918b122a00342f88a830792268a4c5c2b9020a009c0c183510ee22dfc4c5889f820a009c15c8f471c160e5c10c878312e22a0a1a8d45d075e259c2fb8cb715ee15bc1a88565048e227c136491d8c0624724b6ce0f03161aac177491d857203bc5bf896d1239262e707865f2ac90d464b38af70ade091c1a8826c830f081c17a8187001a03b24b5c5c307ea1a643ff495fa376193a359c9a905760b1c75c456f87120ac223dc64d247d062e4b582bb058e3af2030c43b048d009e15c802712c201840c58ac7004e096408282b91d3215bc31d418b804e0ae40c5895f050d062e0138061040e087c12c8443020a0ae431d83970e4e1c945178fff11964b7c19c80c6804f0ae497082b900c2110c013907d158e1b6c4ec81051eca03f478b84450c06268c1cb83a516a22db45b48b350da20a8439892ea804f018412c84430572036c92c80e1040e1114a5689c9072e0e94a2e92b7014a06240138a7116d22db44c58b5080c3041415c847b0c760184141818b158e384428dc2650add062e15c863b00c20a0c0c1810517764eec8a883391c2e062ca7d84a888f7041415c851b20fa18d4221844504ca04ac3b880ff01fa3c5c42b847b0e1a1c0c1cc85091306268c063447b8c060ae4a2e83f312f62b445b48b6d2ac6035c23d8b6b1c2e29c228dc10505724ad46aa84430d661c3438487030c2a18441cc8d1b27763d3431a94ad130609b43c180270d3e2cd45a28b5106260a8428d8fde8d67110c95a80c30c060ae49dd945d088a52b41f9802716da2b445b486b32ac653ec70b8b6a93b3260c86e83f292f7268c4cc897a93231cccaa14985930a264415e8dea93af00bc1fa49d5801a520446349d3918e0a524e7c9c905ea07ba4c3c2c7200926164c283ff130d25ee0a882c712a9009e082815112f60aec6aa8026939714dc39645078a0e217a46bc8d705924952382c70504d927260938121048d041608292bd25a651ea4e3c027057a25524d1c9a3058e0af44b589a707fa37fa4e2c2bd1bfd270e30886150e06270634f826c937f1c8c1c2835c937b0c04181806d136526ee036829a911f005c44749af9fde3f5c1968f18935b4e0c086834c820b041481d4955935a376c1ff8c80869b0ebc1a6433f86ea0ec2165cd7b0596028a19dc33f04d90b2e16583fd1e160b2475142cb85720b1c1658955243635ec9a580a2820b0ae42fb81050e060e64a6c8017135d062e7a68bc0820b0ae44b3945d116a04141d3833b07124504130818b10cb4e0ca3d41058c4e259c12d8397076253646dd944102090cee15c85f70c36167c2d183a707020e2419d433f8d42136a19dc2b90c4e22d40418603067e1ca443289bb14522b6c53d8b4b019e0cea4ddc2b901de1cc44dd89bd14be2b349b28ad0937b033c359853f029e0cd43b249bb93f6282406b847a90cb2b7c53f8b4f01ae0cee0aa836506750cfe15c862704da22d407780830c0624744dd886512da29f45c6833f15b925b632f896d06d629ecab18a5e90cb1a0c1b1886514fa2e345728adc90cb197ca60886510960f0a48ecadf171e29fc48e8b90820b041412349bb94522824ab18a2a935f0b9c1ee86270c2a26bc8cb49b9a77e04aa4dbd24902520d5c12349b38a6e0a6a4d8c24f049a28a24d7c26d0a6e1a7c14d49ad9dd23bb41fe8dd893570d3c13649a9aaba3ee24d3cea3057a3eea4d2c329066a41924bccff708f2406a15fc2bf12f245b245bc8b708f2497a4d1cdd1057625aca788dce8dc71b8c2bf488f801a223a4d0d24924f5267e9a3869d0afd046e08d84dc933b384c66595331e39266e31382e707ba)) (q (ReplayFast.packedGroup 6 0x48e415e892d0c6e0ae437b8027088a494c1ba80db1e9a236c0458399058e1494473408b857a1bdc929837501b60ae404583a681b7036c07082070485022e0db82bd125a246c9699237004e3a4c94b887311d2111431b925306ea067415c8111074a3d3449980b327aa0aec0f7802b0f7e1b74315808b20061c3c26987490e9e13cc25287370fc2221c8eb83cd204d24ce09087ac925b460415c88b52541246e0138ef4919f048409380db01c2081c4e4906b03120f7449689271236324c4994873804e23a4730887307f63b921c4c5bd0d450af67d982bd0bf60e1e8c0863a857b3ecc0db82b9116a0994ac841b7857247040948123024a0ae47d9897b07120e1c12382bd116a18ec1d887ef036e4efa15ec12902460ae431b91810b7609b44db927b05664efc46782bc92f704947d9812902460ae44bd82b9116a28bc31d4985a08a0ac24bdd18103420ac415a9197277e330c12349778c22185407989c092d72adc608815b1df123de38185f30c35235e9ea907c91672aa455e8a9d19262b02441c8571e6521ce0138dc6903351b400045838b0e160c8544807804e220a38ec2b902f512a62d685b50b660fcc81442c5804e413c84d82c51d890afe2c7905e830716c443941018d3e0d7204cc69f1e61009e01386390131028e12091a70609026638e80a3004e0ae41308e172282060c1d881cf230252e43df81010e323a640d087ad01722bdc41e82b5021a16f43518399274e1794261859b01322b82080c2bf0146385c01382b9230209841d884a90106040499544a98f5a068494642bf804e0ae40518e1703064a5c3df82610762071c0e791410e3a040454182bf0b7e16ec164838511450afe38e80a31c2e009c15c818323024a848a082610762073c0e384a902022a0c94b87bf100e03bc10f8397057e228c54882c90986275a403c20701dd1efe67683e90ccf1bfc2dd42bda30252e457b82bd034302f49c340a38cce028c0d081010036009c15c86270bc617840bd8e990bba41144b5466783421c7474c82b90306028c08080830cce0dd44d684468ccf068438e80a30106009c26d94b91d321efc40385990cce23dc40c4667876208dc8d5825b111a4e3433391ba900f0ec411b88b28e3b0ae40bd80268147068401382b901461c7415c80270ade110631b882081470ae40d0802701461c721bcd217278a12f2051c02702020ae40508b7f06f206842b785bb02f6028c8c08a8319da0ac404387190732197c51641a18342009c3648976834306842208101257a51ea356ca09010e2b42341ca2b010e2daa220c9770572060c0d08d17107a020c157cf5d09b50686080802705720abc1d792270342275497441a18202009c05082b90d5a060c8c092a111ae2a0c1bc8087055e52e494b8b7f0b9e12a40d08683087e382c0778441074a0e5c91c83e90f060b22341c3af06c6136c51491210d061a2c1368a1b0f3e0664a90838510ea1e0c17a82472936006421d810e855f040401380a105721ab48c092a111ae2a0c5bf91dd100e136c1bc82af010e0da418391bb14350de6080837914d525de15c8101249525b63ba899692d74d8c41049358fde20f2359c0bd0569040608082b91169040601386390d66009c08082b90c6e494c3b885350ade3a62359c101004e0ae40c186b304be4604a5c89351ab2048c74c856f05620e1c13685bb20d6233c351493584be040401382b902562bdc38ec17b1d311ace15c81830202009c8c082650ee23a641598af71371090e0c489c882030ae445a8243004e040415c8e170d65090e929810102421eb410382b90202385c01386ad24a61114090918125420db43d693d5009252e494b83630b9e3d3418e871d073224d45ad8b3d171a090c5a54935a4a6040415c8e17088a009c94b81210e3a0e641b694b91e9a0c748c092a106c61ab406185cf0f5a074c9ea80491d7e2b2c5678add04862b3238ec36d1c2e009c15c918125420d8c38e8b8d16962bcc5c7471d86da385c01394b905723d3418e83a7058e14940c183e90d5a030c3d693d5009212a415f8e17004e52e415c818306da1eb40e9838b0b7608fc3518ebf09862b52080c71d24a60ae401386c90306345c080818306ea0c1496b834f10791b6e12c820701c21b6c49a4961816a2eec41e492185721aca45bcf2f116e41b2485c921128224e486988e291e349a49f1471da4a6009c3649253004e1bdc38e80db040e03844e4877306e91c7601394b9088a0ae426d8121024e494c9dd92e906ea1b8e0cc879f2a42091a359c59723021794478861a8d5b16748fe45e78b221654741902087d316643ba867884870a841214337816e10f204cc09901450b2678e848907f6384a15ed06b0d450aee0248336850f167414342af91ae201c0d184a8854709b4082c2a30dc5026638e83fb130e1c741fd8bef05923bda048d1071caa0fec88740278572009c04880410d5a009c0928091804e025408282b90122028454182611c2e0ec40c191c10c76026415e40918576024415c8105004e0fa412f8e99024606e60dc81cb070e0aba1f4c2b9004e4efc082809105763a643f7863a8577009c0c5c2b92381024604894bb004d024615c802726b204149df8f1703160fa402386b30b0e010c0158095057a0aec2d98fd3088a18d404884dd08e2179a048d25321d21b1c46d809087d3) (q (ReplayFast.packedGroup 6 0x1fc1ef829d06da0e9458d890d12222cb41cc8b1d15920eb458f868b03aa110c2228b2316422cac29980fb0c3e1ccc1278a791b06344c93887210ba2174c06580d507c204bc36986d5240d0f7e03f836300020a741b68b2f165a2c741148b1f072e2b2422287c5165509660bf824b02aa075429993728263053c38940ad8d920dd203fc07f015a0d8c0008a69088a2cac13291f1074a2cb43de8ac8815b02b41b1800114d22cbc564844501b32b9459540ad80fe0d8c12c800114d22cbc2228b2b04a602168f88a61165901fe93d807f010a0004564800114d2092c58e817f16360eb41b181550732110c58f8b2303aa14cc8624085874a01fe93d8363000204442218445163624344888a69163a2cbc5958b2316420eb40bf87310a5a094ca5580fb0c3e324c9908543106a20dc593905300fe021440087630ff60fec1ef8d672686074c0988b29080602b420387430e6a1cfc3a880d903e2075498186e9163d03663a280d927f610ac34686090efd22065c5831890e7176499d86ee90a3189c880481990f6208218dc3850635201e05f84168fdf231c14c47e18e0614da3dfc4db09ba1214a4d479584da1e161c287828db7096413a801701fe065436d812a8e93440414b945d0c751ce626080da8a3f13c428f471d8eea506a37ac6dd04d9031e68280c68dc71e7c8d7949a8bab170c4eb40c7a35e4f8c1f740018572000497080c68a3725dc14b44d5a0a20ffc70c41eb83d6141219dc38d266109c62cf867682ef07ac61140c7818e494c00081770c6a25ca0bbc2b90886031c929836304ca47c414e851b0002009ca2e817704e2111431a833b09820fbc19f8e290b4212a647b8962867f2b445388b6d15ca2da219dc2bb28ba0d8c9738339067e0fbc25b88a684e305dc15c800129ae517422180c724a60d8c13291f1053a146c01383970636111431a88b505760cec19f84c107e609c471443f396da2cd45a28b6116a22da45b287310c3e532a19fd2e71c520ce219dc739014a081c095433994e22db45a28b6916c605fc577417785720004a2e8443018e09948f8829d004e26840bb83a7088a18d409290bd277e3f4c78b885711b60b1c2928f3282ef0ae4000945d018e09948f894d70886494c14e851b088a18d40928123217a4efc7e98fa70576215c0bb84c101b6080c10594e3271105de8f882b929ae0e5c18d807906c6009c0bb86c112c613542f886eb03c6091c0be84b3110e29d400e896b2642305215dc59f11ee1aea06dc53b1255031e00082b9018e535c19d93ab0886494c1b6945d256e0cfc28d80270c6a22d414b82bb0be209b448a84a90242036c1d3838b0f590aeea6b93ab28ba4adc12f81110d46063c28490030952036c4e493bb06720aec37383f3005638a44ce44a9833a044497e80fd01fe1ce442b84a88a13130c97344a9a00638a45b58b6d216e197c25488191c6d031e19f833b08860e941cc925306da000438684450e06185430887090a36009c15c8635116a228c063929d277627647148b6916d62d444c88ad0818f0ae497e907d01fe39ec4ec850902de031a2c1cb4b167a2e046498b728677111415c80010b06168447b90710c6a0cea2c1c33f04ca41c428d80010c6a110c0008603004e0ae42c1945d0baa38a41f980a5001a235a2eacb6914e22dac9dc8b6c8b071c0c19d454f8eea19da1abc69d0b990cfe09280010c6a52ec0948123088a4efc19f85610ac615942a7835725a6136c97786e286af000415c81a1276e4d8c123927b06ae09b22a7c001277e2e6c924927b1e2e153a19fc001228e04a422282b911ee09b419f8cb709b61a845cd854f86ea0bba19fc6110d3e0cfa28dc0010a3618cc2cb82b911ee208228dc921000111060138ec71f920b0482842fd8b6a1e5483b42a7804e408c7d442818aca2e62121c2a709b506e610f92ca8317065c3b9838882b315fc34f85b10f0902361db82fc811717fc1364001811643a404586a5088a110c01382b90222062c09281270502090c81d863b0c462eec880891b1c4206e44748e9307fa2d145b4854f109a214439b874d282e0004046818106ca056484242438dea022a0dcd151289202920c5c08b0d4a110c01382b9022206e4121818b08820a0c8ce85610b020034015829b07e649ec9ad880711023a4c254923b0ba911060dc824303160ae490d80270c7638a48a8800d2339090e15c817b03733ecc0dc8441048513ce2d2918a8883022c13b88a9057211049b190450add0af60178907048d06e6045827711520ae40918129249249ec2b781b9277e1fbc47f41b7850646742b1800f0831038653f836b1721022e15c808b05020af496980e1247a4fc415c808b243606dc2228443004e044483e8ac7100e220431d826511961884311812b1c5203fc73d8299095213cc0ce950510bd13ce2c18818857b038404582b9057a40ec4ae42bd81c206dc121c2b9158e22d428d863a81c31c74045c1b7088a110c15c82bd024e0484045923d01c24b4c31d925304860db426d84dd033227249ea800d202a11645cc42439236009c7108121057204441ba88cf0f5a4eec9ea89830056013447488731fb254ca070c08b27e20af415c88b512c1022e15e8445057252e449692d324a6022c1b684db03321a844e4952127aa0d8400692e88117110c15e92530dee0ae41ba80db2776) (ReplayFast.packedGroup 6 0xe04172417da9f207ba091c253000201fc1a58347069249ec1ca81230c6e09b464d878301aa0044951817c8247094c03f8001068e49ec132839510ea0d2431d86230f960b94091907d014a3ad2091c12305024b520c1c2790c66060a129c25304b345040004253a4a60004874807f0002185c13c86130d3e0e541d083630c32180c188863504da1b340ff83e1172229fc3de8ade83ff2b6c5c78a7b15d22d6a0f4c8630327136c22c84dc8313136c63e949a82e3142c24388d880030004929416f873a0ada0b2c41f222504be325931a8253241414240fd803e07a4a7040db9c92109472a400789b602143918378800301fc1d1844500fe00040038e17072a00765a58b8f171a08a45ad40078002001c03f80e501860d8c5a58adb243a29ea003c445003a001c0e792fd01fa41f403f825f2232110c00080db074204a4912812f0e4a0592097c007039e007403f800104be110c88c92fd01b60e8409492250c76460473d8253098601da094c07f072a073c97e80fd04be44640ff8387012d036e2648076803b001c0e7863904be44642218001127201dc26484c30a12064a003c3750d92001c00e8443025e00041b1807f072a476407a8b4b14f62dcc5ad8adb0756096203bc58316d1001e003807e803b3f4c03c812f06ea1b24000836300fe09941ca84430632007426080770c76187409180db03a60624094816f02aa2e849d1416f96062c2c0b89327162104a60948b0680ef09942218375000204bc9fe8fd300fe0e5418c801d09823e0c3d49147277e1b0436386c90c2e42f442b80770946048c31a84ff01b501de3dc834500ed00769df86c900fe007431d862126c21064129401d9fa61ea49df86c70d9242f416f88570a5205bc7998095003901de49d8077047d06264598ab682e32bec07d8b0a82df306c583937d182104a660d8ab717f2300c604407789f21492012c5730bfe0e241364007a5a60b6481d400180fe0e8c03b81710dee00941b1807f0002030c07280dd01c606240b740018252009412f844300ee05c4a5c9181033a01fc000811125fa41f488c863901fa03fc73d89d32472025c952859d244a488c1d085e5050a16ec1ca80110056485c18d84df053a11c4261922509d2217c17583730ca20c3c3d787b510161d34044800700be0174229903c86e70dcc1a0c3411bba107c6f143739be60cb471d4341884a108473542eb88560f7a14ec53d04a714a442f41f3817a0ada03bc17106c601dc4a0851d127901de012807f00ee0374071818902e20d8c03f80e5018605be4e481d302c33afc56f851d15b901de03b80250986058491286b90252009412f807f22324bf407f844307e214f41b1839507e605bc451863503fd058603f8025025241f497e80fd0742110c0b0853d1f0a48f431d8165958a101a0b0c129004a4bf407f825f088601dc07e816509860fc403f911901ea11c40ce853d06c60004088805522e220b4096839507e60544714895513020c3c19a87b50f621d7c3c581611ad6093c29f81f3169e2ddc4648b8480ef04a422181710a7a01fc2698077244a0f4497383d3263e15dc1728565247a4fc4008907d025e3ac48d2930308d901de175825300ee01fc16b92d3220218ea03bc253004a06ec17589c903a614f403f80e50a5204849f8817109a6097c094927b00ee12bc06181c705ae3afc56a8acb06e60a7203bc0771d62051440f42eb84a614f4012812908864bf407e812f0a5218ec562885e84a714f40b88025025201fc1718193838e06ec12f807f25fa0b7c03f911920fa274c3098e7b0c6a134c2218055105a064c431869d0b9a09b4257814d07420bac1c2921682e3385c0124129839e00961ba807f088604a400985690682462c1d086c9004a004c0b89147124e23144718155130104a6364812882fb01fc17291d901fa2df2094c17d025204bc29e863b247a188412992b5244a41f48ec8e7b080f217c1bed5690a49094e0be903b0c7601fc1ca8265025204bc221853d06c60cfc36381ff0242038c57e888104a60f4c2608aeb2ac1094e363897083ff01fc56381bd8f960b920bec07f0c26185c34886350c0604bc1b1826d0d9a0f8456f8b4f172a29fa094c6c9277e0494094807908860d8c03f812f072a05f431d903b0c422b1457a92f305ca027c14292250b4e14ec0e9853d10be13a429484c104a61cc40ff88350f9a101c368837d037a0cb46c841bd86262a945538aa314ca06f454a442b8476107c2119210880f1cc4203932128e206045f9440795622a845578a9719262ab2129c40704a6150441c8769035a05fc0c08c00880f2afc55d8ac3153e324c55543df84764d248cc417d80fe04bc7e98395277e048c0928129088614f41b186030c2618d430b8857217a32dc34892d304da4ff41ef86cd00f23ccc04a8345114207bc123817d07c2101c129824f14cd101e2a08839106a1da43e681ad15690f8639892a903fd0f7e292852909f21ce214ec8b7110d04be1d0807f80fe494a079c6150ffe03cc9a340d58252048c1234085933e09b203fc07f010a0db445a9101052e48dc3a487e10c75032e43d8534810b01fc04285c104ca22d4974805b246e003446386db128502160008445165629a41298085074a0e645648af9163d021645a826500021114595825300fe0d8c3a48085165d01fe1b1800124f6)))) (q (q (ReplayFast.packedGroup 6 0x6c310862313291f865b68b690fc22d420cdc0ef01da005c0cd48818e622fec44447b9871a1ee2143c37907560a1a438c0010036195c3c1481f804e1c82143c379050e0ec412d85e30bc2000400d86bd0c6e195c295864106ca2d2c5a18acd0a8a2d3a143c63906f20ec412d86c30bc61784000801b0d7a18dc32b852b067e190440f80871c9239541438745884a375a143c2870e89207e5168a2915ca28220facb5903e91ffe76683ff1ba50cde058833686f30de426d91b306cd0de60008379110e21c43ff888f1bc2111c1718949103e045c7248e5307f222042198e4a903f136c8d9881e911f0de443887ff0c320e8419f47ff80021ffa438c8870002009c6f0908f1c4e409484c8a1f16d22dac2c3887129d5221e31c8378903f000451589fb103e28a23ffc4db23661ffa440c1171c9210847264873a11e409484c8fc706fe16d4439482d9452282451690d31439171e10d92fa86fb26247b8408b811631ba1bcc001108e0ec411b91ab0002006c31b837d0b8e136c1ca83a3076208d48c0837910470b942918ede86f316742f28085113616fc1bc45c786fa0e541d183b104b600040618641067e136c8d9801d0b8e28ac40fcb311435171e5ea80870b8d0df61d882372356096c00080ef06fa00043d080db81b6375a1bec027058a1804612416586fa0592081d105020639223ffc7a121451fbe8818ee1084a44720b2d11d02ca440a3f5c255049e27e23f0c60d0da20f8233ac545155919b633686750afd1f2e17a80ea8f8b392408b8eda8f8300341fa47bd9ba6002c71747b98bfe1baa18ec14306391ec61cc8b1e8f5f477c1d347a987ea44dc6d7477f8002111a3bcc5bf13ad1dce06b80d314110da61b48a708ebf00040774369968a0da45b547518b8238fa3a4c26d0b861a8a2e6c033007a37c21b3c5cd14fa0d9c53645cd86d617323a2ce051cae0cac19a8e39122e37c239fc8c725d11ce6974801928c91ade35b852b0eea22ea2d2c5a5284518a63148b6a8e6b29c41b28b44864f0c9c7e2472194d20d9458e431f82860c7a38cc493297d1c4e24885288d1f1a3c4d2892e8d3b1a741fa46f79e423cfa36dced506563bc236acff7227e0cac86b46d386920e0c123469da42e170a273c1d709cd082e10b820b048d1a6e2fa8c76854f0a9c815468d8426081c12346818ac24a22331c0eb074203b20f2cb4503ca2daa320c64114f519461948335206119063048a5e8c530dac53845838742160a304ca6f0a8a29fa2fccf1f201e0cb47ee45d3804e3d8a284c51d0829051e69885731c81050e0a381428247142409145d18a3a106a2e6c3651699160e1d7839511d915a685290c1084a3b2a255c3811f6508ee255823a8a7b2cb41b58a688a6b3f1c7a28329210d148e3008395288d14762fc897e835705540d5450b8ad6025a284c8fb1e2a0cc47aa44ff8e5226ca1d5c697075507be0f7831e83db07bca444131826207b2276c433287e3e9a274ce9b1f9210847e644ab89564d2476744ab883e108c763424396da2d445b4882315a104ce2a48242811b190409980a90bda023222ec45d11dd114e84e8f4508f2423a222d08f1e8a11d484a4443a33e504a182c62f060910be9898680885700040504411868e16c40724407a1564dec85d41e98b1207a21f9d00b1fee108475443dfa1263b14210908e87570dbc5e3439d87f21de21c3c71911f10dce01388e684af009c47441a78c3e069a0efc25703bd0d660138e20868b009ca39431b8c22266a188c36b12d10c3e01387ea861b10043e0430b804e0c3a175c02706150b3e329831a856f0b4c4c7429d8c521042149c03f27b10a0601386ee84bf0b644b3425989de121c2b1841b003e159423641ff87021594168856315da0ad20f4c0272a51064e32f842e83130eac276417d804e0b3a0b0c72f2abd048e7a28fc7066a4272080cf151e6e0b0474040ff804e0c32072c6170002006c43187c90b9903760138f151ea60b34740409f85d2286203fcbbf05c9016e007866280031114000400794ee29b46498a6a8003048c000914100fe0e54000800705ae4b4c07280dd024e136c0cc879f235e0624a7c89ce800f096403f805b0c26000404f8ac701ba185c31a86190c06110c8ed83a123b20e5407f890b0d3e0d841dc800705310356080827506b1016e04f8ac720fa016c06e800127e248f41b0826523b614dc3f7409f813e01fc06a86170c26000406e816104ea073c9324161839e026206ac09f0002016c06e93f1039e3cc204fc05b01aa09cc02280dd000201fc9df809f298a1dcca5b93e327e21a6c43140d581ba000403f81610c26451c30b869f296e18d41368619088605f426d819303321e7c43180d5235e0e2c0034161800203740be807f09b60b940cc879f25de03542b5816082fb189c447927b00020a4c255807f088607a4313863b00b700048a0805b0002037456381f30b3a05f20f9c8f10bc905f6000807f0c720b9406e817d0c6e136c350879f04da4ba400b8b7c82fb016c8ed416191d607ca02dc25901ba00040b0805b0a45058603f83a100fe00049df8fd3257e110c8ba817d00022e1c06a4123a1d20002071c2e503de0ada06ec00121d200048a0844324a6048c000807f01ba09e407187731392074c1b180e501860c441d1839502c207fa091c12324a5094e00b829883df) (ReplayFast.packedGroup 6 0xbc60008a2d247a28ac34482f110d608cc1b194c085e300045158625144218744128809095a287a150d23d0c7608cc1b180010c4e28643128a2101f61d2c4fd83a31c2e45041cc8a171436287415084610f560bc23a5c3a5247a18ec31284a50002006c0ce842b115a0e8c4208a1f0e9603fc0ba88fd124108ce252800123de47741d889fb0466096c0c088d3110e136a469c001141228a43138a19075a189451080fb145a244c4698a27080655aa4d2c017001e0276000809c86e316fc1b849a384da0d2c45149a1806e09f24cfc5490efd1916361864486af0d5c26d499d939a10f411e8237048246dc4e5499b8f424de4715499786ae22824cace6f0016377a4c8d17f119e0de425e498f810e48624c6c8c70fa1262e9c18631135526268558e3707fe431a4c3c5ff056525fe1d0817492f73e448c5456f8bfa13ec8f545678ade159c13645778aee12fc8254655897e19524bbc549252525ae259898c8f7316c43dc826c907f1a4441f49558b860fd21a0c34112a9127672d91291dd644ec24e913c91ab10d411fc0bf12d608fa05ec0bd047e17fc46a49738dfa08fa2f3c5e7240525ae280841a92d35584590492f852212f2452d1511c511b564b386d507fe229239ec10302a20cc439e480789ee201a20ec92f076905260a480bf09fa10722d4c5a92809259e80b916b065643d24b0d0e120020cac8a647eb8fd63c9453d446f85460eaa11cc239279e11ba0c4c1891415257620f8f8e92ab397472c84231bb10dfe1bf8fc90b12429a4a6d0571fa124b66f6892d1c6d252627888a686c34a344dd8300832b1c9c3cf8361032a2d4a0c4ca31147a28fc51d81891481250e58f8b2f163a08a4596454f8b3e153a4a0c2c70696477a454d1090656432a452ce0d1cea0cac72148238a5a14c42998c208faf189c80a46db8f261f5a353cf630db6045c35347198b5a17622f7c5ef26d1040601381008043009c010462d977e22922fdc6c31045100609e8718860b100418243578c5a0d5a2b8c57111510bee2fd82fa8f2f09e43cb493f8002006a19cc735067112e625c8e8a8a3709d428d493d849a4bd20b8c8a102e100962fd8024927709e449f46458b321912275c4eb1c511e1639287849273033c7624287850e3baa48bc917205924ce7b0860085f70bec57b492faa2e1f620a1c14306311fae79287ea925b0cd4700492ba87a3e7a493c2f925d1233e8bf89cd119d24866f68f5107fa3d2248bcf2b066a3ea2485c4851d692316008924c8daf231436b8ffd0b0a3fe217fc34b070a09b2155c2ab05fd229600d94771149073e0e7842a920f12dc26d47ff8ffe3b1a482ca9b0e790226018808891ff2364a1d48bb89b64f1445d48fb87f238f247cca1b143a08a451648d9a57a2362084d137021204341f848f7a4d642fa46cc8d907721584a8446db9ec61b6a353ce5f065638ea2a2c6a70a8a2962478c00d254523ae5168a0926fa288a474cb6d20ba2da22a2ca1514ba151452446a791d223ac5988a0d160a291217fc6a705fd039e0738f4e91df2db45b58b692ac62b42234cacd08d22b72476c8d9235d23ae52d8a430452291a474c9ff140a28041148a0691cf003c14248e38cca2db2073cdf7022e3a3a06fd2bd0bd22732014c0df01ce00a246cd2bd07720c3495d82fe871f02ec42b40c787de031c3a58d0507e215b4037838e91af0d241a5838f047e091a467d1af052a4404036843c8217041c085435787da0d5a447cc77111d232687684211db10e3e123838f063d231636b85930b12450a45dcb930a0911ae326846a916f44ec782842122b522d600693a491673ec41f3900685231c8c393808483bf29640688b16831b0a440c681df248522b600095768e7b1cf483c912f07fa450a1c8c0bd0721229e258826c912b28fc0688af080430954010487381a2360a1c4c4c30711208e24c941a903f4e0c9d347b188760292333c66719d9098e21f83ee83a3098c0e840e5a3de03922bcc02f048e029408380288a0f02e4456444785ea4db21d5c13f0f0507661f783f10ad6525a0c2c4c507e1040e081818503b10a2e4a6828a86f312c444a4287822e396a072d1dd01c90596000884681cb1ec414383790002006c1d583a3072a0e840b286030c2e184c171894f0cb21c4c2bc80010036184c30b8691129e1a141c980e50866111a0b2c3790f620e841ca83a307560a1c000801b11524fc431d86cb0c4219cc45b800100360de4454828727e21b2c31d86210ce618941d882330f620e841d18165267e169c142931b001e1924389850682cb0a1c31d923d076208dc8d582330f620e841d188231ffe05923d8c87306f20eac1d8825b103e009c0008b1d165629a450b8ac902fe14b40aa8ae502261ec4597487386f20eac45988730c2e0de4000801b050e184c4a786590c32180c1ca83a105be22d42bcc8a70c820d942bc8b4e90e7000400d837911520a1c9f886cb0c761884339888711660e541d08873116f1904453836516922d0c9868b4e90e70ae4847909b1bc221cc99f927691670a1c45992e106f20ec412d88b50e42000407788b70ee63b441988e9a916f18d42cf88f7077922d60008de110e61dcc7a38ec491670a1c1bc93f10d96000400d88a90c76188433988870762096c29480ef0ad1229e5a5836514f5226e443865a911f10dc12348878002)) (q (ReplayFast.packedGroup 6 0x230a044d26901c901f617381e880b342340618fe5004e022487d858f00b21e2414081af21b6466c7b34059813243b403e80c31fca022487d858f00b240c4013879d231a202c6f790e5079e50c421990db20ca00fc2f68d45054a3b64002800923f6301426f81d90aae129422a84af21e5026603e83dd011243ec02c9031004e026476c841f21b64a5c02690f901f61e243c6879d231a1ecc42d8def051a536c175906521ca015c7238111016a11444bd81c302c6026a07dc08921f6107c86d90f701863f942c78027035e50cc7b340998112108c87d407d811243ec03e805920620ba483282e7013243b416b86008133022487d841f0132436a044c63901863f9402c903101f6436c1408789231a022487c819f1c8e0494020849b20ca02541748def21c9067e2da82810f161cec2ca83ff0bb103eea56808981863f9404490db0b2a0a04464878b21ee1cec4cf84330c7243945cf90f881131684a5190f680d3010c0e2894480b3016487c80c31fca162484680fb21b6009c377878b0e762e7c872808921f601a4088819f039e193c8dd8de711fe25d4464419fa11a022487d80690222391c08b8ed91ce243da07dc08921f601a484690bd1c8e045c1a840898112030c7f2805921f24234013819f21ca06e407d8e46833f02241e7819f21d9058e0cb936108b6058a044c0c31fca423402c90f90b12009c86d86ef0f161cec20f8b9f21da379c872406981863f94846805921f2162401380891c8e01a486d86ef0f161cec5cf809521c901a60448e4700d2011c04e419f88463b6404cd3ff21ed02260618fe500b243e4846802723a643946b0878d0f663fac8d740598132391c0cf8ed9211a01643da826521b6045c8ca800d1fd64ba202cc26521b6166c846819f1db20264723811701863f943a683b321ca017c04491911ece068c02c45af9ad61e343d9830a8767099486d819f1db20f3c87684230c7243ea132d08d033e3b6404c8e47022e030c7f280270dde1e443a688c904ca439403a837084cb017c1fd8ff08133508486d842b2572067c76c8275084a43ec4648597039e17d404c419f8f6242340cf826521ca017c1d990fb0a7e43da1d9c0c31fca009c2c78b1302224a5c86d8f63083e11c487690f7043e0ecca3b8f5f1c8215cca164265833e42340138b21235e53942e282d70605067e3d590e500ea067c3e891af29ca17141818d1705ae20f20cfc7ab21ca01d42e083f50772030c7f290cf237650ec47f810d016a0b5c1978f67033e09942d747ab87f61eaa3d8ce4700d220ba0d8c1b108551eae94b90da83731624a258d6080b3016486740c381860b7c16e807d21f5030e90d90db01863b64025925921f6107c87b81b921d9030e061921b21b6109446490fb21ee168c9e0477d91e24ba229fc0011ce101f603e8ed8888f16749a641c9839247b21a8d4ad1db10c5605f89028463084c3d8868c834b489c10c81bf0366111a0b0c8c727190366013839715922cbc07f8161165a385c0d291dd0762036411a83510e41069653481550002285c126836306de2c740bf87a1034a1d9c8fa823081b303645344161872e180c29f91dd06c6009c597865f0e5e1cac1cb8001142e180c0b0887910ce457418a8b270b9e131c25f874b02ea50741a180e68a7f009c5648b2f0cbe14fc595472ba97610aa28dc027074a2b2439583990a351cae00080ff0e560e646dd472b804e03fc1808b1b142e1cac1cc86150c22009c1d28ac9121e03fc3be8b2b087e2c8c59089c30e06187c58e8085264e2c9a28dc0ff0f821eac181851b0b9225923d5c0ff004e4cc43d5877d16551f0611e8237131a25923d5d1dd04ce1c0c4b2898d069e097c4de477d963e00044398a168e9703fc013863b000203bc12d83b124b252b459086c501de382c1d2839704321e0c4b882bb85760b2a395c0f501ee0c0c58d441da17e38c420e90ac8d9f126469446b1a36646bc60e41dd977252d20b1c16303b91a2e00092690d130284072465d87a20f4c2b087c08bab12d42ea45759f3a25747bd450f8c3e1ac2273c041024a1caa272c96b048d04ee09d89c8895b0854387449da4560e9a242c8d7063911f6000804525211186a5c9294884f1ca437f839e878326fc1d34115845a04521cfc72910f622aa178c0f9239e0f043aa42a1930e09b2119c48526e1055e34a88f281f7502c023950121ed029631d80012aee000407d8a25014a131451540a58c761884311861d00024fc491e86af143210fc51080fb144a08cc5168157014a289a0abc72f075a14cc2028d670d9e200c404884510561a2c96d8a8b09ca286c0e98a090892526c12e88ca814b287c25f8a23078e055c50481e304ba1f1c28880a51ffe106475690a500b612720abca1f078e1974150847d02ae131c4fd42a18cba1cbc40d877d098e27ec125815724f215d450e8395142d08ce00086af1432288400d884114460a849a18d670806289c26391d50f8e08cc4fd81d31412206c125815724dd0a860008a1f0036210451183c70c421abc50c8a21100a200c40b87fb105608cc20a8a27080a2f8c2138a1d01860e7c50484e71a8635ca119c001143e006c4208a23078e143c3878659098e27ec0ad847c81f7000407d82a1145903ee07d86ed05e218ea07dc0012076286431d8625144203ec30e923d143e4c9c50d836f0465) (q (ReplayFast.packedGroup 6 0x2bac2a484cd23de06ec70b9141018a0ae41d1809528fe2412062c0d9004a18ec312903b04c2000418780c50ad103a606c802502c903160c380ee817b0e540de409596420e8c1ca81e480ff0364012863b098e22b2031c32d066a3f12012d1ef038e385c012859900fe1bfc4144025a3de01fc1d183991c2e4504130863700c624c428380a3031e0094158406380fe0e941d1817b0732450406c8637114604c40138ac9017a1bb400087510d1e03bc074805d00b2054c19480630eca3c7408b80951c25018e1db826f01d2016402e815d06521d947d89021018a018c44840e9804e13842c585ed0c1e21643db834501d20cb41958f1081d33eac3288f2c817b01fc1d1817b07320e9406c8e172282000431b88a30262009c5648a33148228c418980590cc228e4266862b147e28f4399939110ee498203fce17228218dc1f4807f0b3a0a0c9028129072a0e8405e8a9b08d2016402e815f16920c4c5aa40bda28218dc8f7807f0b3a0a0c1d08395244a481496392b51c2e0fa406c8363297246042f285bb0dd6151c2668001017a489411d834108d200744d881171b0615045ae819316bd02f647c8a2a80ff385c130807f252e166ca5c91810bca16ec05e80e907420e5c68086eb044214541e840e99c2e18dc1f4914100fe166c2f285bb059e02f4098802724d2460494b80d923de000495984c301d210fc9c19195001e025c5be83a71a022b2416387ad0a4a03d40b380d1031103a6266877e817b464403fd1ef038e18dc06c914123de0984000807f11460b3c46d81c10b620e5c1ca838101fa004400c80e9137a043c21f843708be217a03fc63702c2385c1f48131012a01fc70991410b7e173c8f783630452046203fce17230252e48a0917f103e16fc06c82610002130c3bc940f0e921a8c05e838b0dd6538c0f1807e823300040e984c714462d245bc8b7b023253ca114c5bf091211c40e984af0dee3d7c54d832900b9074e13184d282c3385c31b83e902c252ec164416182c211c470b863707d21224570805900ba0ca44bc8f210a92134c258851f04d9058670b863707d203648a0826103a652e48c092150912179c02c805d065200f481083cd083e1f642fc8737071209b411f854702c2491c21688b283a7385c31b83e90262009c8a08ba9182a304c5fb83950452301a06cc6351c2e4504000840b0596074c5b58b6d03ca197c1cb839501de0a2c06c8ed083a7385c31a863908160b2c8f78f8506c6450413094bb038e0e0c06c83950742228c4b8956125ce13340e943838262228c1c182cf11b609b400885d51cda13aa06cc02701b2250a205c6350c320e6438183a500023d1c38491ef1f0a268c28d840b07cf1dcc56480d1142d074e3bf8e170596180c8a088a3087647bc3d681d31c2e45048f780012976071c0988e13003a11a441681171d7d0dc632a8fac85ab12d40844291852211420b7cd1f0f2d05162d0948281e7500c1bd409f82de0b92037d42d09de15cc73c846d1a160512036c433133d017604f8fa500ba3a543da872b1bfa3d5402e8e95022e027c7d292250b5e3ca202ec05d1f26027c7d285b5083e3e0202ec09f00ba3ffc31d405d80ba3ca42ce804b231202dc000840c80bb1ec43958dfd013e3e94000841f1f2601741ff83fb1f463e2c2df837129be01bc3468bbe80bb3d5404f8fa50e5637f401388e1006209f420f8f931ffe02dc3c4918d0e6e00047cf854b01e63e8c136806d1e6a017416a8f8b06e24d7c0378209177d0b562dc83e72086155a036cf55004e027c4708fa50e5637f4018827d083e3e4c05b8f9f0a963ffc7b180f31f4609b423887910e9a000403683711f1651440ce85491d1503ce7aa80270e5637f40dc84df1bce3e2a04fc09f1d2a4964794872b1bfa18e4079409f85aa1cac6fe8f55022e1f2c16c8f351eaa00047a0887f013d0b563958dfd1eaa045c3e586170002287c3e882d5244a23b47c083fb1f151f463e586170002006c79487d11f461704319926910c616c4364805906463dda3e8c72b1bfa173c07947cb8e5637f40008f55004e045c50b4589807e1624013888526762e7a3e0c587222e467c5cf40f39eaa3e8c01381b91ac2137c7c587910fbe03cc2d094a31f3d03ce2e586351f46000400d8f81076a11c46f383b90c9e3e4c21f80f308423a54a178f9e8aaf10b48d28f4089bf3cd426f85571d2a1eac3d8cf810b6b0134a808f9e8aaf137c2da85571f4a1ec43dac4251f011ec61e784231f2516d60dc8f8a8aaf00c479a84df110a1e248c6805d0b6a155c7aa904305b23d022abcf3509be16243d58f811cda003c01888850f1246342da805d180a0b9c9db85568f5700c4442878b0e7616241ff93b28f3b0c8c02c4699886651522abcf4120863d5226fc0271ea912162fa84ef1a6231cc00f886888b7265c042445597ce50dc0328067041101b65df806d00e20822228c69109b50f261d2828a87671a644c94351a37624ec8d942a584820d744dd428d84320b740774265a5f602c4059894b1a3d05ce249817284bb009c47a8ecb059a43020f4c1c5118a2f9c26e886100ce019412e88bc8387395c1958e38838316c424241b582aa2f5a06ac5ff29be14ac45087b901a906be912859d258e02220d1c3c90a0d058e431863a81f7167c1de80c38be6254a04dc001038206d43e5409988f2) (ReplayFast.packedGroup 6 0x35f402f80c9019a474c0ab409d80ae368c0548d252862364c0228c650b2a0272054c0a9058209ac02b8da3008a319402f8d7d0b2a049c0228c65001237246f390e70866345400b92390f563712049c47f0909017e02b8da3008a319401680091b92444497383cf00ba11c46c983b700be114491781352961015e0048dc9084235f488885a125ce01742388dbd061236c4917880f0fea37ec02b404582ee00246e486391b8a024c6d190bd1afa011467b803f020e34940578d3f0db61fe20bbcc9d001237240498da3217a10846be409387ee024a05fd0e7086602ec05f821a808b024c03580091b9209cc02281931b4617d4873843302ee02ec10dc2bd0efd024e0048dc901263e8467b41938012372485e8d7d0842496464e40938012372404981578c723712049cd930012372485e8d7d07f24c743f387370fea1f6414980931b4610840578c9d020e3492049cdbd0012372485e8d7d08e214bc298852d0d36267c2a48485086a10dc60b8c19136a36c40e5809308ea137402e804302ad049e6c9809d85a634fa02bc0af1a49002602b800919ee027423e8c64813b015c0c98da3079e35f404e80570326368c1e78d7d001233dc1399431024d064e0048cf7083e11b202bc00919ee364c02b81931b8a0fe41fe8d7d0b5231920c9cd9300ae002467b859d0326327494e8d7d07f64b5463241939b26015c0048cf7032631941fd846c8327508422f40578326319402b94211afa086c04ec4251939015e0c98c65001233dc02b8737109a121a02bc0450a6614c41f280570139086e0c98c65001233dc2998531024a0a3402e821b0fb21cdc1f28057105d086e01e858d079a107c23884751b4636f40378db08327002467b827308f6327402584890b1a107c6d181931b7a086c965448988f63274299853100be0f9439b884d1afa4a5c243cb391b8911ee0048cf7084a11b69128d7c8013002469f44318a6614c402f83fb07c900260048d7d083e368c218858f05a6364c1fbc06d1b790b36013827c801310c4018858f059a3274004878907ee09f2004d2971b8a14cc29785310e6e1f8c40591171b260f3c6d1931f0bd6103c23880091b7a113c2438db0859b0b346e292b3232211c402e8d6b0f12202c9178451890236c2166c2cd086214cc6b087890e6e445c2118d93079e368a218cc6508623274228845f884a35f222ec4ed062b02ec18a4451a29e36f2218cdbd08624ffc6be4431883e368c05b86f31b790fde0138d3e85a7009c01f85330a62017c1fd827d0d520f920cbc5330a620faa0c9c0b705a636f40938c6509da04946c9828d00ba051c6d88475245e1d043ee8559258e3712093cd3f1b7a3494025858d016e3ffc10d80eb02224b5c09384311b2610cc0c988070ad62724017819707ed10c601985330a62017c1fd920f07ca37143f6874703121df468a421b8066086c02e81471b6211d491787410fba01b41e683fb1b251046a4d899c881b3f9c2128fec88170e8448043e98742181a1d9c363245506b60438251107220ec3b4875b035a08b418f438b804a13721c4d11700be3e2215ec54d05790e0e4e088da80b326bc1c1805d065201621c1c32b08610de602194c486ef1b742dd42298d9208a21a5c2f90bbd0d16198805c863f0944992430599e20c1218ec00f1589041639181048393072460740fb81f61b2a155c00f05550bee41b91f5106a1f3417d92cc8557007c155430da57a1dfa17dd2f126650b3e1d180ee83b310cc0ec42c78efe22b421e42c3804a0dd2153c64910a50a8600093348517167422385bf0b8a193ca72926922fe46bc25a928d01aa2082131c027054d096617d82a0847f29d40af8a5e8237152408d422980021a22110c54909221ae44cf84390442134c32786c30d8e0394a15856d290e18ea110c99f087610e40368549092212bc25b84b503ca082c49b41e592e61f520f1c7270a92267c21c8eb083a7167c3e483bc837b12bca3341bb800228720c9c43323e5062602f85b92085051e23f806e8277170418641218a92087c0c4409b84b2121c8c7800f0022051a01dc1bd0376064c20f81d30076004401580491efa163c19a8329065e450c86c91050c96522459d952107020d2483789c90586079201dc193083e074c0de81bb0b1e026c8a181e302763df401d8329065e436488280f10c9641bc0f2812702420c7c369831c83cb087ca3b948906ee210a09dc21b027622e20f1c027214d026e0c9841f03a606ec04d83351ef9026e04d81bc81e302d410f82d701e1074e9ff81bd8376064c211841f22763c1498f919b092a3e6c19a916a8377064c20f81bb2276489480b41bb8326107c0dd8ff90326107c21192b51dd906ee0c98423083e4ffc8c394a28327456c301818f894e267a0c4c70b0e2505ce2948e8b0e0904f6024809b8436026c0b9813b827a04eca3b409b8436012404d41878b0e2e7a062c56d018902f62bd80bc82c31c9c4844107824a25d2049c10701250576000849a82a7083445e41298696104208cc5990d6d03f639c923681d30de423d40d984ee1772062c56508b902f62b683b2812b000450b407f845630ca012d4bb23de071c0dd807f01b2009431d862527e240ec8a08261000203a42668aeb012a489435c931f07a60f4405e8a8d0aca159c3d686e71f6625a204ac07f01b2009431d862501d2))))) (q (q (q (ReplayFast.packedGroup 6 0x15242a588ad104216ec69e8027021a4d4467940a9806a015c1fd8c63000200246dc854908fe02a423c8cc9038a01a4a2c80430802084429d40a98a5e14b42108c2909de368202bc0350072002421092af1b4236b46dc852f0a5a015a049c039001200d4297852d07f210849578da11b5a36e402bc54909de306201bcce319d6026c6734035832600d401b8caf1ae218d402b84930c9a11ac4a4925080af024c0c980370012015c6418035195e35c42a484930a5a00046958027015222545de8d510cca2f3a093cd7507fa313a01bc037084218e402b8009012600d4634814f192215242398c8d028214b464a87cf18720ffc0938bac829f14b4648854909262ef4093c02718f102ae298852d255e365c60b4037806e00d465c8d990926049a01ac193006e024c02b800902ee02ac01a814f1ad211e40668d811b32267c21d85490a5a1c34000945d1a66537c013820b1129053e0048057012600dc0c980ab0a6214b4210814f08e211dc6b68d710a921c3431a851f1a5609b401384b11785053e0bb80ab0842053c3c787f7015e34640ec8d70829f02ac0bb8421029e14bc3a094e71ada35c40bc87f9015e34646fd88cd0b461e020bcc4211ae21e4c0bc81d99bf6168c9ce41798f261e8c2108d710a6614b468c80011a56009ca57885b0152336c1748d031f6e313c08b81e1147d02ae0bb8c83191602ac3fb80af18ea17dc63c8179066a168c63640ab88f200f40668c870a5e14c4296874129ce323431a8c79004e02a464884f104da170c25d80ab07dd05de0bb81d90c7236720ecc4210c7235d20c9c5a12222064ca518cc08327002491294a5279900de0498057001218e40c981d90b461684a4c8c791a7633546958d2f006e0fe406692af08e234d42428d3683b317d431c861b18f234ec0ec8c4904d634ac888922519520cd466a426b800218e469d83ff07910766000801b0c6a17d4298852d217a0c54695944510ae13b436e843f1a5e02141fc8c168327024c2fa8179004e0024298852d0c2a064c5e18bcf0cca2ef4260865f1799064e00080930bea05e42d080270a6614c421f85490a9a28dc5d38bb3128e10641c7906b048e12fc18a8a890966263c5d8417981fe009c29985310a5a186c49f80a90dba02145d980ab887e2f0a054c5330a5e14b45da843f1791024e000800900ae02a404980ab02f21684a0285f5079e39b497384810326045c0079445091e4fbc42b8013222214c4296843f0c32295426084c3125e526c23285448327002c62c4179a22248949ed40ab8126002402b9111244a4f6c0498009244a444405580e999720cd467140ab812600242d09111244a4b9c23880ab0902528c6d340ab81560ae4299852f2736204c40787930fea02bc207855101d2268465040e9866a0b64668409385be064c31c826b02f203a405484210126356c66c8d571abe174c1fc806d1aa5024e0c9826b08420b7c31c80e9057200240ec8db51b3a33bc086878910164e6c0498daa83b3064c135842105be002435581d90662338c675806d19bd064e0bc80091a9e0b7c0c9426b8c72015c64a817918fe002435580010c2e184c31a801b129e324429785310a5a15244cf8c3103be30ba0ecc3f908864c720bcc0e900ae002430b861303b218d431c8c91000235c400d8591084200e46da8d9904364abc0bc8da70fb6193439d87190afd086e1fc83ff1b12117462e41d98c26186430b805703b2320c13586390c6a00042a48057192a006c298852d0efe077c60b83ff25ca30e20efc08508b613d445084f10435076607486170c2618d431c81d90c3203440ef826b8a9245220efc53303be10fc28685111611077e000852d03be0e8458741df801214c4296851516322c4432f84c103bd0766000801b0a6614c429681d903c2294c52a8a5108ae021422d84f51142086e2e5841083c3000421f850d1499076600085330a5e14b452b843f149d03a623880e90e1a0e84a0e40e980ae002405480e91ae1064e1988cda821b164c4d040e9821a32442398da7013a050423884211b3218d40744135895e0762086c47308e20ae40868c8d0a92121464583c7026a31d405787f90fe61e8c3f2885b05d231c41df8c87263a05de31c8c94826b14bc298852d04ee17dc09a4157929616da09ac8ad1832305c30b84f101090436239847908e21c342108127090a043465e41278e1a32e4086c21d283902a616f80a8819b0fe40bc80c9a3864c72054c00100ae002466a8d37003631e4a528d2b084234cc2fa833519520cac6938617027e1e1431a8382813b11e4660405785c6015a02fc3f92639015e02b8009000203bc10c8ca9066a496466a40578c720b8c3a54045804e355442482db000214cc29780ef008a10fca2a809d176901160f080ff004e14cc29785310a5a2edc5e18bc9021a247c37491df1a1e1a5425c40098a6614bc29680091b9201146328057193a52b46be8d3f004e18e46e283ff0f82364c34c805f05b621241508bad1756027637487c680bf015c64e80091b9234949b580091b92015c64e8d3f004e52b46be804518ca165416986ef1b261e2434c87e3015e368a02bc0571b4600246e48dbd00be364c8738433002e1b844c1405f80be33dc9128d7d001237240228c650a6618e43e08dc480bf00246e480571b460114632826b01523494a188d93013a) (ReplayFast.packedGroup 6 0x2a62f980a880b7016c6bc800907261c1c2cf889881531c1c24883bd04e1016e01a8603000202a405a8c4f00b602ac21a8ac48157000402d854b0142002406480ab1ae903262cc84e3105102d600085330a5a34ac08b8a21087e28a2055c0090b9e12442a4899f115a10dc9f881e5039501a698e803d18c100d6004803518d201a42508c8280d300246488221190e02d461c803308620fec3f6874f00d20674a2840699922152401a8c69001201a464a86c30e3501a600480ab193232441108c87016a30e421887e90e8215242c6803518d212640348c8d0192135ca4d879b18f6033632181391245032629886a504d102d60048c91006a31a40e28f588157002401a8c69013b126433f8709001100d664880350922002201ac0351921026635c8008806b002401a85a5190500d601a8475191a01a60048649006e326420f8c8b03ce13bc233801f0962174201bc5490c921c1ca29851f0c6a0ef201ac035190600dc61c8067190e01a464c8639192a024e1fc807981921562034c41f19160024297852d0a92267c614843709ee13d40e59193086a0ef201bc037190e019e1108008806f00d4641852d07f6152460840358b4a002601b806900ce31a400493d7244a00d2034c03527fe019c66080f1006a48949ff8cea80cf466c01a405781d606cc0df82f4807b14cc2989176806b015c6b8803508e2000402b803700120274648828d19d60cc46ad81c7250100d602b80670126000401e8035016a36e201ec05700ce00f40048cc100d202644058d89273600d46dc8da7083e04d46cc406980ae019c01e80330012164403c800100361f641da83cd07f60cd46758d8902e636d2033c0571ae100f602b8d710002015c00480ab007a11cc04e8c5d1b4e5164034806580ce01940a9403d8156000402b80351b72317401e8cc1016b107c6cc8219073500f601a80571b72002401e841f1b3202dc2768d89019a36d419a92c719d502ae02b809281330fec21891c30131024e01b8c9080af015c10f809300ae04f465780b5015503c619a8008816b002402593928157024c02b813d195e002429780ab08fe35b4a73880f0fea03c468c80af1ad24b2c16e93928157024c02b8549001200d46bc858b0a521bb400080ef01d60ae405b80b51ad2346440880af0fc62154307409380ae04f402b80ab0292051c05b806d0a96024c61e83fb1965024e7ff8549001214bc23c810d01260fe41fd8c6118b22084a738335101a31043f2859d029e49a4622409380da002419a8cdf0096024a0a3c057029202ac0048147083e315c65c83fb07fe36046ce833519c609cc0b9c28b088e03920a3c1490156267c01a8cc91b42318c1fd83ff1b1e370421d85bf29be08240008035001214bc5df94111b5a539c40787f5066a02bc67982b71a4502ae0a48549006a0024298852d02e64abc0a3817900da305c05584af083e36b20a3c00902e64abc2a4819303b2051c65e41d988f2026408681d90fb1064e0048173255e152401a819308f20264a0a87d908fe076639b843118b1064e664841f197105e62a48035001232cc6c28d8f08f204340bbc41f1b0105ce019803d18790526092802508a9015e01b8c8300ae31a401b8035193200f40048479083e322c297854900da321c0868c8d29ce4abc406833507f61f946368c39029e00047db8c70821b14bc296847f09de30a202bc03700ae31b401b810d0011015e01b80351932002402b8c8d08e64e6c406841f0fca322c0a48c39086201b46434149843a071494240578916015a086c88b066231fa074c0b70002171a049c0b705ba471a02bc1411a5900de02b8425012605cc0a4800901d204346608009029205cc912809308920cd401b410d891a498a074d225089250cc04d8037066a32e2049c173029200240498d9928664894074409382e605240498009079e05dc0869225091e125c9e8410d8a624acc9b08d431b56043462c4177a44a1fa43a0939b006e369c19a9433197905ce0a480930012015c2c5852f0a6214b46b481771ada0eec31f939b102620343a087a30fca05e43bf84331aca053c68181730bd2278c6168d19293617b46a2855f05ce16b414b4173829235a40bc800900ae05dc3bf8433086a10dc0498d7102e614b427b81930a26354458780d10002294a0c9cd710a6214b40c9851503b22c44068800114a90766a4d84c10926130c657833306ea353a0c9cd6d273620343f28d65029e340c3a0863f0776162c298852d0a5227446138c2b29361814306855f177a0b4410b85ad06061cb20bcc5491ae105de6b881491ad2024c297852d09de152423f8c2882e7002466d8d71066a32bc198888b1a9d05262118056812711c40048057012605242a4877f02ee05e46b68477195e015c2a4877f015210dc21a8205129608740b941798a9202a427784370a42085c2094177884a015a0a7c5330a622faa0a4c09300ae10946b840a9884610946b4409388e2507c0048057233602a49e88449283e466c04d8149066a024a0a4c423006d02a60048471283e466c054847728690436a0b8d848153350c65e4093884632e202bc03500ae35e4004919b244a4f2a017c4af08660fc441181490a9a00ba02bc03500ae363c2108da100da36e202bc009006a024c6e0805707f6318c00080a91b5a11cc210939b1b42204c18a87931b72)) (q (ReplayFast.packedGroup 6 0x11404c80671ae101160338db50012488403386c7008201146d38037198101160048483095e009426c40418082016c017812525c90106001802f0082313401a8d52808300f402080451881016e0018c5300ce3172022c02f00120cbc1918c3d22e6312a020c003005e0024020804519661264a2d81c500ca22d2022c03d000601041978cde808300d4017403b800253fa01bc475260e0ed201ac125004a01ac5f3400580e600640248201041a15e2001c009000a000c2418037006a0fec01d8c5d005e0024020812500be01e40754035813200d201dc009024200ba01bc005013200bc049803b008a041c01b8d2b1a32065c02d8d02806f00240018483000a00ec022803707f236d2022c09900d100ee04c8035005e001402283f9007501160018005008a0214049c09307f20fec63040938132049a042c0090906522a034c1731af1011601780b7207e02642998531008a34ac02d8d0307d60b5c68c405b805e0494a3492e51f6e016c6574045805e00240018483024a18b403c8403000a0fe40424003800a0264001802f1ada0fec0224005805e0014001803d19ce02646b68d350b2a0b4c022cc590292369a01ec02f267e0022002c099000a01a4627803d0fda1d1c3f387f5008a35e439b884d0012120c32485310a5a2ce46ba85990c8a024c6b480af1ae234642a4899f0dfa09dc60b8831114d024e017856f0012120c04c800500d2313c01e87e70fea00bc7ff8737109a1fb43a380451af22ce46ba8649077a506a022c099001219240178d2b008a34640c480af1a0635a413a943927ce13ec29b4069800a0264017812500be010400484830c9203ac034854d004a2f9c46282250a7501a60178041024a017c075801b0a5e14c42968c170efe306425984631ae2042c10440058012120c01780690082049402f903f01d60ae40028079874a191202fc0b10166240a002c05f00d200bc092807919de002424185330a5e14c437787890e6e1f8c1f283e3000a1554207808480f300bc2988fb7056e34446908be91a7501a602f80790012120c324802f0cfa1b1c3618d5f00d231843f680330e9e51442ad819d198a0124a06405f80f2002424186490b0e16cc02f8737109a19f435285da810b00bc0428d9c80f300242418079001216642cf802f1b8200ec042c06f1b6901e6004859f00f200bc00481211b7101e6004802f083e01e40908d9880f3017c39b884d0fb21fb43a785b30012169c2b184830c9200bc38f8227045e1c5c7ff806f23d647cc67584fb09fa10dc01f8293077a13942a6807918ba533448c945080f3072c26e4003805e000c02684f30011016e6a7832f19b5000e0018035805e00240908d708007000c23a8471089200d4066880d0fca016a01ac3db006a0fec2188737109a061c0178079027a00246da8d470b321f4a03cc0090a5e14b46628cab198219142cc86c304f215244cf86fd03c604e460c829d010900d601a802f001201e40908cc080f307140178125118a01e201ac02f187a04f462e400380061f6439b880b245e016a001c0090a5e14c401a922f089e1134001812d0aa618f41e683f907f6024c61e85fb18c1024e01780790292330203cc6cf001100d640687e5006a016e02f814f005e002402d80790d8634740008ca5093207a203cc02f198a3444092946880b710c461e805b18c20fe4034405b801212642cc86c3253248849da8c41189a0c8c6254035901a1f940a784310012024c01a8c611a3a311201ac093101a1f940a7802f024a00d46888fb725ca33bc1978d5e806b00bc0a48146805f02a42a4802f013a016c01a8cc100f202ac6c480931b6a18e407840ab815202ac004843300d645447c1929f030a260c3ba84bf183e1b7433b4079813a330401780ab00b600d40048c5d019233ac03c82a71b4e48bc40687e5086210946c480bf1b7101e662e809d198200bc055805b1ab604346da83ff076a01e43b78d891bce3432086c00918ba032467585a700b60f1436180888193032404e8cc1005e02ac02d87890e6e202c218922f1b1204d46d340c980b60a0469b402f80b6043423a8da7005e36240648db507f24c743f68793006a054c67594af1a6d054e02d810d08ea369c00480a9054e4772064c05b021a11d46d380c90011051e004814f1a3a3432086c09d198100be01780aa8193192423892408157054c2a480a9815202ac02d8035001214b4068800114960f1c2488a528153016c054852d0156002458383c709222c3a055c0a900b614b4000810d01560324583410d8002016c2968a4b0193054c086821b0c7236d2055c0d1006902a6054810d015200242cf87090742186c2fa815281530024064870711260024064859f0efe016c28a813907261894055893f0152077a064c77f0192145428b814682e70fe46e04147813a016c1e28035001214b421084251b42332421984ef1b1e532460883f90c8a3702064c05b001214bc2968c19078e533a04ec0c9028e02740a98009006a016c21084251b421c1c10e852882a7016c01a84211b31051e04e805b006a10842a48d98813b051c086809d001104e6298852d0272305a0a3c5490012267c21b849f040a252c7ac41398a6214b41e38c26821b016c01a80f1884a36e2064c499001102d62fa8d31003e079a055c707092218cc361854e80b7002435c805b1ae1) (q (ReplayFast.packedGroup 6 0x404c19a8f96826b04d4959410d8296044c91286b9203245b48b18d43092e04320a5c4af09021972089c6b9244a052c98f8d4307a215841e9800d07ea12bc0a69263079e044c21188dc829b3c0c1e7842322b1052e09a8603029304f421c863a828f0ebc12341419f2a459419a9010827b15dc3bf4113a44a044a09cc139066a0f3c7c74139879e402a09ac59b0b7e46542f2800d0982503a093c3310f390376387885f0dba17a2031c4ab01ba018c1c34105945228245168a1d05f6217207fc59909420222079ca5f13f629fc8068a6e800f29cc0038a7081bf1b2491540a79c2e10aa037c0df1eea01bc7b480a701fe3a1206fcf7100de52947b440a79ee201bc7b484231eda026c0538f6e80df01bc7ba86391ee603cc742872b1be23dc47a2811708420e7406f40f380de3dd429f8f7081bf3dac0368f6c80df03cc03781350b9a37c47b983ff01be1f6c39d8f7116720412037c1351be201bc20f8f6d1e8a049c78c859d084a3a141e280050111049e0138f71024e3d8a09ac4251d0a05247b8412787f604160368f6a81ff4ffc7b840fd85563fea079c41f1ed9037e2c683cd00df01bc238805d01be3da42128e8502423dc206fd42900b901be238865900de037c7b78f7101363db4211931f1d09037e2388d4280df11c47b48ff506fa109420f8e8500de3db201fc67b153605d402e403d807e477401e802506ea009c01f8b2101062c6c0128a690002285c26584c5087e2c9459381a7164500fe013802514d200f458e817f0002285c595803f165e037c1b185271641037e013803f165e2cac0128a690002285c915929b159100fe01383a5159200945348155007a1c8458e817f0002285c1cc8003163d00f6013802514d200f456483a504b60ecc59791f1165a197cac78027007a2b241cb8b1f0752096c8f88b2d074a2cbc0128a690002285c4868911010610fc58d8b230c3e076c59384bf164a2054590403d804e00945348001142e094407f81f1007e2cbc0aa80df06c60e6458f800303022c9c35086f516421f0c3b391f5007a07d206fc027004a29a401f8b2f02aa000450b893f01fe47745958427165a14f43999510807f1bb40f880ff007e47c4394836f046a0f0201fc027004a29a40aa86ed03e2000450b825101fe2cb429e872f0cbe1bc4a2b8b29164e1a843d74039807200cc01f8dce8013537c00440618302094404382f0800b00bc030903b0002006c2b893f10c76188400286cb0ce64c7c86f80e502724052002c061005e000400280570c76189418b8847133e132c268931f0aea03560da823e800b0e8400240618d92035406440058002001401786c500c21b1c364830f01be03cc26594951c5225dc5b140f3805e0184076c0010d92211a06fc04d263e53fc07684cb01620b1a030c001000a018406f804d263e125407684cb024e1b2a06fc0010d8a181c07287d7005e18ec030c0010d8a382c00d85e10bc64a5c31b88210d7a0394190806110e200d4152928c81ab001431b8337252e178c01785710002006c41086bd1142049406f843d047a08dc273873f01c90186000801b0e4604140454035852e03f40ac40198e6603ca002c0010032466c0d88005006a083410088cb0e4a0354072864f077212dc03040d5805e1b2431d403580320004132400580361a4c09a8005177d006600c802f0996130426788ad0c9e18ec94b8228803300bc000931f01aa0064a3b803522a2006409a826d0002006c008887d0ae20e9431d94df0bc61b24a0888a101ca05343dc88ec81ab04f498f80010036454409a826d006a05042f085e324721b24a0794df01ca264406a88ec828304f48a8802f0c7504f6000813987d22efa09ac7230d2a2552096c9850569049e39383370efd049613688a10ba1015e024805717e104561d282ce82273a3475383351e05043619a8f9c82174ea407383351d52045c7e741078b6207ba078d1dd071503361978344819347743bf40af8d8602ae2cc94b90cce19e2054c1152779027618f875d2b0d026629b829881270d542e4829b00321e1a042c00100361f22039c2e707ba18ba034c6950a55000e001811280cf000c3b140658172536202dc131068e048a022d11f1fd20cac866403d8ee600f2020c59f0df100f60688ac8806f0a5c072402f8002006c01780370cd21bec0e9403785c600bc2cf896e805f0b8c000802f01da012431a863924b2382c45588db0e9604c2017c00105c618d431c8607295a4964362802f01625254077874b006e00f42a681c1026100f63bf833729be096c17a4037874a5172017c21509fe0392004c2070461000e01b8003001216fc6764003800600bc00481211b1100de001802f0012011401b93f31ac900de0018045005e00dc659813d1b1100de00180451b1a010401b8d851b12000c02280090906192401e86c7005e514c03781771b1d00f601e8003008a337c0178d531b1204f41978cb2808b019c6da806500ce011402d8041005e14cc1ff80691b4e366401b841f198236e4024815d1a6e22fc0cf8d0c80d310cc5b0406580ce00f4675404580b6010401e8531008a01a4677404580b60114020853100ca357c034c4af07fe2d92032c00900ca120c0de40658282052c19783231955016e04c803d19b601146a7832f195e016c09f83231a81016e0048099195e1264a6a802e808b) (ReplayFast.packedGroup 6 0x124c2a48156811f0dfc198832304fa1e2439b808f1c6e38942cf91b50705023e047909f222e429a047cf6308e2023c86387090eea5212047d1170f5642cc384808f290904667138fc7213222143c483df0e6e439c42b95152121041e1e58127064e3f52056c6c9207501f608380ad06da0dbc01e804f00a20124008800f074205d403e82e5072a032c31b9181012e020c08c881f121504661ca80cb01460ebc1a782f704da1dec2c1850109f2217a065c63b20762bd203ec107015a0dbc009803d00a2186431a80cb0c26185c34f863906da0e840ba84710002013c02180490022003ca3e807d087e215c3ca86d507e604ac50f407d820e00f41d0947d0466004c30980ad0c2e1a7c02886350c720db40ba836f009e0124015800f0efe136c48583ed023211bc45b83f300fa1b8a083c0ad020e0bb48d98135007a0e8c1d08395001a04f4a5e856d07e9041e01e8107028246bc16c88d8828304d401e83a3074202b41ca813da3ba013c021805111d21cf48a091ac820f0044024804f007a02b4172800f072a191c09283b123ba0984083895a826b4774056803d009e010c0288049002200341d8823504c204f409294b9026a07bc4ad413d8e4e1c94319835f0ec2026209cc4c9123904d62cb80888257009c35340ad809e010c0288049001a02b409580e5271a0a543b0863a825702b401e804300a200341d880e505b208dc43740ad804a0dd43648051007a02b40128375074205d430c8363009e010c008922128fa132c19f839506321b52056c03d009e014402483a105ca02b4a3e885f2076148a056c025015904968d08729070a0eaa08cc435024900e601c8d5d1c0e00b47504113887e211a086c6270c4618941298ac48217189c31293ce80a7009c84b82c5004e0ae438682ef0b46186c2fa805307bd03ae01e8731021600040758a1682170d9458e836b02162cb48748a1682171cc401e808727be1a1c41a883b15921f343ad831f045608b44be8325072e4f9458f40eb835a4f7a065c77508c21a040b140b38e1615a2058cb4f0cca2d2203cc6d10eda49e2038c9a30261016602d8916808b042457b87a88077012c01d402980e24ba412080eb234e00a42e0804500e20a6c1a992e90482032c02c40298b821ff4022802900e20a6c1a9819125d2469c12092a5016653a474f8627060610bc16c8051081901162e0807105360d4c3fe91a701624a9403c9345008902c62e0807105360d4c97491a7021602c402c410b80e24ba412080ea8163189c05840eb82f60b4494640b18b8209d408c871c805303ac13d85c100e20a6c1a981910ffa469c120823504ea02c403c806f0a6a0ca401e810b00520352085c42b1c7204ac76981171446056c4fd40798b821ff403c817481631704075827b00e20a6c1a991a701620162075c27b0b8201c414d8353234e11c4085805901d6125c454410b80e24ba412080cb8b3249a42cc80ca81d702c42e087fd06f24a94038829b06a606648d380b3057212640e18f6307f6124c327896081970d2c335807380e60c0a059c03d09320f2a058c5c10ffa4a94038829b06a6469c0ba83a512fe00f432283ca813f080c1078246811b20844144019811a00641d8823523ba00942cd85e51b3616f46a4408d80320ec411b91dd0efe18dc31c859b2316004c0078571026a10f4034c6bd02490066364801908c2166c36485e50b76000493486392316003c912929700d20b944328b7c80d3166c36485e50b76462c0088785000216fc93486390056003c912940507aa4a5c01e93631f6600943d08e011c6a37b46e98e371c2a38ac7128e19057e023200cc59b2316004c00680190b7e4544a0780690bc9006635c859b2316004c05880cb0bca0e8c2b6859b07a2462c00780130c7202c40659297244a17942de800124d20ddc00c826d26c63ecc2b586df060a00443c284cd280a0dd401e87a1087e07cc3cf87bd046a08e200cc59b2316003c2f2856b08360e9431c9225252e1dfc4e6843d013e0acc07a803d1f662cb41f38a1700322caa058c6390b360f4473388ac80bf20842f2404d800202c4026805f0cc502c605891dd27fe0004058804d09e64a5c05e919b263e120405980eb0e460854085850524ae22ea085c04d016e198a075c5031a124fe2059c0bd252e013427980b1233652b494e856323d622c49f888ad0efe10f412088d11a9102c6000931f021a133425f929d0b021584a569225009a4a5c05e80b10742042c01e91230336510419e843f1336246c12b826306b20ff417e40b1a63e043426584cd090252b49ff919b244a01342799297017a4fe407580b30162006c5df81eb06ea48f49f8843f0d5e1c3c0a383492ac22b445b38b6d166a23045b0410da95a4a5c423410b8426102a05ec135017a52b40a440bd8d724894089814b017a123c6a192e72336053205ec6b9244a466c08685a125ce42f48c5800d029e052c4ca8113000204f421f80bd09862554366810b145a0f8451440bd821a16848c5800d0d7248948cd90bd0026053c09a813d087e26640a589950282004400780bd07ea255426d85ad0d4a1e141dd892b0d1e259c31f813904de16142f785d6817b053c25a85f10c3612dc00083ed0c4a218c2d880bd0876042c2c180592376227a0a7c70312aa260c25a862512c905068cd814b244a1ae40a0414da2d2)))) (q (q (ReplayFast.packedGroup 6 0x194c1a3835710c504e630c91490002006c30b88ad0c2603d436687230c320d8c30191df074203ae3f588e90c8220b40758087055a4aac56f413189b602f49d0412d8c2a184441f411385be04c2085c10b11f63912085c3fb07fe438a080c7090575037e06f803901a903b621592e1007a02c4080808f29f5037e03280390002028436380050a52039c475406580720dbc000808309961314363817500ca0f9c1d1843f026a509c06888ea8197238c5b14065899605d406a8005087e267c74740418d920194133836f00820e5416c80cb098a068a020c36f098a1b04020406586de1b04032853907460e6491982b1232e233c3bf40658d820dbc03284c100820d8c03284c10d920dbc16c80de81d72b6c51486b514f5037e19f80012076044c0038077026a2b945a08b4f170a324c5bb40658d920dbc06a817508560ce40b2852925ce3dec7cd83ff1bed01061d781a3126a189c41e403984b60e8401e8041072e0e940758039266201942fb825f29b20ec43bd919723e210ac0d1891522fe1304714833880730e841d2804101620e941cb83a1093a010407580df08e20e84970802f007a1a9421586c9004e168431a84a8804f00e4220802706fe023ca7b40df87420e941cb825b24560dbc215810b01da0e84970802f007a0ce41ec80df011f009c3ff808f05821352076d2e1007a19fc09840eb808203b491540b1965629a459780eb164101061d0825b23ba0e94265836f008251fc002839702160004050803d1c6200f400087a12186422c76580b101a60c4c0dd4041a3ba0dbc26583a50742096c2888397268a087c0858001014200f40a187a1008204c43b892e1027101064ac94f526ba01040968fb2828700f46f68e25065a0ca471b935d1c01042e45183190216050a0a0c00100361afc32b413d8bfe0e4204fc09f111904e601e86270c4a452c517823b244a3eca09aca0915962b5c5688acd0a1e2b4a07fc4cb0092009453f8a2d097e2db45c291dd06c62c3407f4111874200f207fc43f16ed03d64e0802512c60dd204ac09515922cac127803d0002285c07a85130dba0f9c592815f01fe04749f0822b01ee2c8c0fb8b1b0c621ccc37a80490d26208418d863a81ff093c99b40f58002285c5648b2b007a2cbc398807f2761025604a8521022214945648b291656093c1f381350e221ccc024867101ea209c42740f583ae00f420184051646189407f88cf127a03d407b91ab163504d65958b2903ae30ca095c8df0bd102ae0b0813080b31b2405581cf02f6016409a803d025638c209ac03d1116018e095892c80b31b248c0813500b2068409c817b000218e401e86c9230204d402c9197070204f412e888b00c504f61eb813082730bdc1d7877a80b300f431c8637000205ec7d98301034a0a2402c8750826b18e40bd8001026a3ecc9058372826b00f431c80190d92460430092a1047504ae00080250f4102e605c8258824f00040e4403180620b32062c57b0189042e000810a80770b8401d4047808e2652013c027129903fe28c839e81af147446a409d8c4e0d8203ec2750319018646d83550f2901466678ec4809f000400d83bd129d01260288b2d00c22b7406b804f171a00040418a2b167e0934a49875723ea1e944258049172218340be83c3066a07f2024c051165a018456e80011456093406b804f171a020c59f94930eae47d402481fc80c32dac0288b2d007a013c5c68025074a29f45c8860d0002020c5158b3f01a603dc04e8b7b097e10fc5c1806116e90146028811107422b740128a7d009e2e34133868307620d8c1564049809e2e341d28add02be01242668b7a809f013c03e40218042217411581fb106d013e0278add072a2d740ea80ff17221cc40008c33145503fe1d1807d800228ac596804f15ba033c01e824f00fa4cdc08e407d809e2b741158ebe809f0e845968397074a2d745c886d1009e01460008a2a809f095497640498f7629f2015c88d02de004603e80510092004401583a100224dc4021c07d00a201240078493008610fc4414043892611c403e804300a20124007877f0c7210b479990e7083a4292015c88b0ad1004e676810680230124009807d00a203fc008928f0c5205a40b683a3072a477457082428023014403e804f0056004c021804900223784047812703de192c1988988824f00ac021807d00a238a4093895f05d9049e021807d005601446f080ff009e0d9c0b683a30cf6041a07fc02b002601f4027804300a2012407f8e29024e0e8409c4127801e0034084850b07e904664af835a81ff0034008804900a2010c027807d002600ac08c928f024a03fa08cc2e50e4a22bc0f688a5251e03fc1ad82f9013103fe70b873480570124027801305ca010c028800d0056249c072402b8092013c009807d0086004401580ff297207bc083402b80fa013c00886c30d7a1e5408340138c72003c015804900a2010c027807d0572046400987ff1c52439c04781272672088419890aa824f014403e8043001e38a487380490ffe049c2108e2c824f0144021807d001e38a4873804907fe42da047cfc91c020ffc7e84013801e00ac02480510086013c03e82b9023201f402780510092004c79984e90662101c384849f0cfd004e028807d009e010c01580130022003c87385f510ae511421b842d086a023c7e7869b0a96) (ReplayFast.packedGroup 6 0x1e9c40092e301710086012802b06c648ac06e80530002287c5688b6900422c82029c02b06c600b45b686290d2e00bc44d903b0d623d6a015c02b074200ac000922b00b201f2015c02500fe0dbc5b4805307464684015839515a201bc0aa86751575014e03f80e70002014c51a808d1591014e1b78005005a014c8d0909b27a607fc141408d80fe0dbc00280e70002023449c87a0811b01fc1b780010142039c713407f96d22b44012807f07460cfa03fc001143e009404680cf01ce024455c873317fa20ec3ad807f06f502460738049296a1ccc41d875b06f608b4a7d8542811b039c0008a35150e2ebc3d08733015100ee56880e700762d82045c0e700ea047203ec02d108d01ae01693f0801300247144051805a47740b2404f805a18ea01dc0d126a500b6012806b005a000400d86110c2a10fc3128094805b01ac013862500a200b4225843c805b1cac0288639005a02c40358027011601f430b81030bea10fc312800100360ecc292871303be253c8f784da805b17d4035843f0c72189400080270c0600ec30b802d009e08543668659143e2db45b48255110100ee20186031642287c5b68b6901a609542148888805b02c415c8091011a01ac0738639085a01440138e27211e426484885cd0372161c88b8fc70e6e00ec3ec83cd005a114c05a84448123185c15c80e70c720144013808d1c4e426484881b9240a3f1a046c0250c51022e0fc8ab307fe479203ec03d016201f2030c123020e04fc030407d80a206a203ac0f701f22f7a035c027019101460138051077202f404840518e56189402880270b2e02344a885f3030604648bf806a80a3009c02891af00d702c40724051887e189403580010036009c30182d511b204249c185f7096e12bc1f6917f06ba02fc13683510f720e3430b859f0d66022c01e80fb0a0a012402883e700fa2fd2035c0010036009c30a80bd00d6189439580e500ea32243b5406b817a186401383b901ca01ac4ec40e7800200f401283a101d60e541d188e900ca039a075c03d074247741d1839511d1039e01e83a3072a0e840128a1f16da2d4402494fb15a2093403c40dd872a0e841d188e881ab03541d882d1289d0356013903b019702b4a5c93510b3a0b4409d40ad804e02b2063c1550005030e20a84170ac6239a014c029020500ce01983cc81631ae405840b9a37a1fc417940918e560392028cecf004e0142036d00b2032108c7544029805a00a44ab806d0c723b7a014c029084a18e401690ff00da0242014d08f007a423c3e2863901ca00a42e08013000200b487f86370a92267c05c84f50bfa149410b888e817300b44cf854921fe208402f91810b3a223c1248217072a0412016c72b0fde1a1484b803d0c7200b40728de705be425c7f4910b0b12446a016c6851db63924016908f022e03247249105085a10cc87e8103071102c691292e701624444013848f1fd23c8c199901a8163444401392e7091e02c488f832f00b902c619a833100dd024e0918307020d011e0919059020d011639487508087000400d887b09c5004e00980190002010486f80e480830e8c02c401380020e941d180ef074601642e08ced003218dc31c801300860e040204043807a00bc934859d0c6e1d441aa865b0756048a009c3a300b200f401792690b3a1704009404181261c1406e402f8c6e000400d8818804f009c000801b004a099c04180a1005e185c30c8613074218e431a843f01ea0104022836f059602c425f80c70252010c023805d29f645ac73a83fd2299011e31a839505c60b7c050801b017239b424080470226059cab08117143d02e68b886130c320ae436b896d0946218c37584fb0b5a22dc79983f3110a1e343c587b30e760c2c2ec80e7050e0cb408540438162009c133802f087e0e8404180250002010c446889d1a3e043a058c02f0c3218d4022836f05960e84012808f82ea2a6c06a805c808b009c0128065058501062a48026805f009c0128001003618d408080650586270c2a48049007a430c54d865f01fd009e075803d0c6a0094000812d0be2009c215863906c603b448a802f06de00e48bf8e29067d00be075803d004a000431a80ed004e4b841ba82cb005e22fca72834c805f1efc02d4027804a000431c812d01d600f431a80ed016210ac02092e128ba1dfc9c180c30ac6167c2d0808f0d4a00bc06584710982009c49980b9008a10f2065c8f70196430a047c0010c7203ac012803d0c6a03b406185a10efe4e0c096826d01624b841ba84db0f3e0cec0478e0b0f09023e215808f05fe1f82096c6c1055d030e075945d0c6a0094000801b0c36030c2f88963055d03b600d86110c2a02561488964808318d444580eb0002482c012812d01d601041ba94a50efe04cc26d890708761a841368095027a051a04ac0eb004a02c4215803d25c218e404780ed072e1f82020c025085603ac096945d00024b8401e863900361a9401c80df0a4a02540208471004e16840a294e302e104b601287010c2a1844000801b0c6a04b44e0837481d7009430b813907a203ac098837481d70e8400088ad0c26186430b801b06c6180c075413985be000445686130c32185c00d83630c060e8409c80eb8d2209b41ca86cd01d504e61d080010c3204e4050877f115a184c30b86390036180c16583751382050c36a88ee8287)) (q (ReplayFast.packedGroup 6 0x5e01a82850ac6106400b92a3036e03f40128003007e48943bf804f114a0194029403fa5aa158c4d28418806b4694912872b01ca0434027859d254a17043a888330efe0744022868a8017002c01680051f660ae43b88625063a4672005c2b9000a00b48ff800b009e05ec02c88e48017469415c92330bd21ba48ff8363004a00041b3802d1042129a004c005005a4a3a002c72b001200140128035009a039400585c124d24b3c2ce8092806b0134072800b0b82000c01e800105ae0272005c00b0067001c001400b809a0394005843f009e0ee44288e290041002e26d804d01ca03c423884a500161714027400b805a38a401083690016423c84d9099212216344368032805f4f1427e87ac804f426c76284232125003635d903480170034724800b01623952005c00d1c92002c0268dd680170034724802f1ca2003472480350016009c7274035801a1694724402faa023942013c09b08463932006c00d005a3952006ce510e8a0034074841f1c9900361e2800d078a009c025841f1c9a02dc0484027801a01bc7288e0502420cd472b400d8c06036a000d1dd115a00d4027803f004a10ac07285c1076208dc1ca800d259e06bc1d08041004e00bc000805a801b013c2e086970e5246842f180d90ca601cc0064041874600d201fc01900a100d60288035004a10ac01bc01901c900d68ee877f0c4a006c1d88025046a00bc1aa826d137e1272017d1bb2342136a013c02723ba00943bf84db0c4a0492013d1dd0d4246ec09f88ad0f29008e011802d0026046c25640238cd219bc0428043005a01fa00ec02d094d0056016923c801b170401a4007805a40ea000c03d000e0b64003803d00060aa40008049001a173c31384610756039c012864106d60054305865f0e6601840b58ade802b0dac02e81dd194d003681d8002800f0c34001c0250006000401e801b07420e542348a5f000e2b6c01e83a10152008a003c00100920dac9f68ade80070004024803d0006009400d91dd072a001c006865f002a1cbc53d801d06d60554a2b86b1170100560008049160a1822006c001009229fc03080e116be15740638b4f03021ac45c2400380020d8c0f88049007a009400d8395001a29fc0308b5f02aa000c01f8181170a12fc5c7958101cd00360128007007a0e5400d836303e20004024865f0e5e00345378b0502aa515c5ad803f097e2d5a006c00100921cbc32f8025000e00340aa806701a20912006c0010092009403c8007849609340334001800e02b40028001014e0064072802d0ae2178c01786bd0c6e20840408027001a0bdc3dc80af01ce005401283b1234208d49c6809f0591005600380d50079003631b808b005a00f4172928d054a501c3c14007800218dc05385e3005a15c436486bd0032022c01a80e48003385c01e83a1005a18ec00693f10d961894052903b0036010445580650982001c03b80e700024a6c5bb8b850e2a2d3a006c02d0c7618842b88083001a029c997803d005a001481d863b0c4215c40418015008e00dc92d829700e900de01685712342010401b400d805a48f481d800d0132015c912940100eb1b1c0724057805a18ec01e903b001e18840028096808f04bc071801f03d900ee4e6877e804f22fc8bf87b9023100260048111007500260028053008e013401d8027004a10ac00486230c75014e01082c2808f00ec1d080588077014c023803b0d92009409982c280a7011c01d875f00fa01d403d86c9282248e4a5c940f11b210fc029852909860dd495686e2808f00ec013818e8077001405a80b3008e1d7c16e83a3004e01342d58057024e01ec01282c30c76129c03f8fff011e031425184590efe1a741b8803a816b02cc0238057009a049c3af82dd00f60e8c01282c3011e128c43a941105920082059c3950ebd00060008134815300043564069927e01a2050c00101e5015e0008056806b24fc01a409580020f9a048c0010cc5023649f818a811724fc1514015927e0052041c93f0ce5020649f88a080ff24fc44b407d8002454a03dc001177d01d6000947680cf00044fd4061800228b2023c00101de0e54000947729121b1c0578057009a049c07782dd177e009c0128375207618ec91e8099032a00ee010815113020ca401d4041803600e40ba80de80370e8c00d802d008202bc187903b00a618ec023921b0165011e7d98399145d006e0168041015e0c3c0128001003602843d083a50c76188c310866d02ea0d0c6f64041805a010431d8625247a267c3874041804a000400d802d074605ec01e804123ba019c3878c5b0db221ec26d80612366011a033c03d02f6549409140538002045201dc10b21b243441fe8e3a805700b40b24023804647741b783630042000401e83a1072a012401d81bb0056282201dcb0d055a2b5c40a84bf15a900aea3187770ed206aa011d1dd06de00840248001087e28848ee8363087e008c01e83a1055a2b4a011c251010610fc0118759063e03dc59b4023a3ba0d8c21f876925c60c445b7843f097e2dc2010c021087e2d840128a710002287c01091dd06de0d8c0418025087e039c19e807504a224a44928049166a00ac03d808100761d5440091bd26861024011403b8002022c01d80d307421e82011c3ad0f4e207417987f1051e008c9ee879900ce04dc3a1402b84a2047c3ac87550ed2) (q (ReplayFast.packedGroup 4 0x267c247843f0c4a10f412088d10afa16dc26e80230a3d002635c919b0199001e395800b001a00dc0038433001e0084073800d0032002c01287350011003e006800700321704005872b0c4a00140089237208a003c2f18029004a0d9a008c00b0001003e0348088801b0074003400b800e0074002802d00321b24005817b26a24a8c06585bb001e000c2a5856880170064395800b000a015400880588017002c00280070d9252e48c08437087e00b402c82e5018217a4046802f001a0ebc447400d805a001402c82e500161c8c36480070256262c161400b800a1b240038437086610fc312802d01ae09b402c82e5018217a45be84fb01461dec25e81cd09b5001e0648017234a002c002802d05ca00348fc83a5004a096c00d804f000e187456280bb014a2c6c488890d164629a401c8049165e091c1d682c303b6544a00dc637005a469400b800505ca00f400680af072e00642b486e1043a01c2006c00d004a00b48d28017000a0b94005801b158a347c564803d000a02541118a688037006c016800505ca013c1d3814112820b0a006c025005a469400b800505ca00f420a9247082e452c00f8d1f0036142400680aa802f005c086804f002e043401a91a50efa1d443a9834f0a39005e06181b7002e003c13f8ac5083215ac372805f009d) (ReplayFast.packedGroup 3 0x39580070006000435c80052336489401e8062800301640004005800e00b491280050056152412e4007805a000c01e8007000a08ea001c007000a00b40049225047603540014009800e0014016800b001200cc11d4009801200340038005005a1524841400d801600aa004c00b002a01ac004400b803202bc012802d000a0b9414f8007068208ec75285e70006039c01882e705520e84009878d01421ecc04382ea8003001c0008005005a3b7c00c806b002a009c004c0030d5e001c05e803a80031cac0038005005a0024072885f133e00044674009a33602f4912872b000e0014016800900da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35180 : (runProg 6 (evenMask 217) (s35180,get4 s35180 0) p35180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h46 h84 h88 h90 h94 h96 h100 h102 h104 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7261 u46 46),(R u1 Z3 1)⟩,⟨Z702,Z4739,Z702,Z702⟩,⟨(R (R Z1840 u40 40) u44 44),Z5642,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2745 113),(R Z6750 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z152,Z3881,Z7486,Z152⟩,⟨(R (R Z911 u84 84) u90 90),Z4937,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z2164 108),Z6056,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3017 u90 90),(R Z6887 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4172,Z7646,(R u79 Z334 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5122,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2341,Z6248,Z2341,Z2341⟩,⟨Z3211,(R Z7023 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z519 15),(R Z4432 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R (R Z5299 u20 20) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2541,Z6571,Z2541,Z2541⟩,⟨Z3463,Z7136,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7292,(R u65 Z29 65)⟩,⟨Z719,(R (R Z4776 u20 20) u84 84),Z719,Z719⟩,⟨(R u38 Z1931 38),Z5824,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6791,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3992,(R Z7523 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨Z1025,Z4979,Z1025,Z1025⟩,⟨Z2182,Z6103,Z2182,Z2182⟩,⟨(R u127 Z3063 127),Z6907,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4206 u20 20) u84 84),Z7686,(R u104 Z383 104)⟩,⟨Z1287,(R (R (R Z5198 u20 20) u84 84) u100 100),Z1287,Z1287⟩,⟨(R Z2396 u102 102),Z6339,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),Z7047,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z576,Z4496,Z576,Z576⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5351,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2573 113),Z6623,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3524,Z7170,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7369,(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z4797,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2065 104),Z5963,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),Z6812,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R (R Z7562 u46 46) u88 88),(R u65 Z239 65)⟩,⟨Z1082,Z5043,Z1082,Z1082⟩,⟨(R u108 Z2271 108),(R Z6155 u46 46),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3107 108),Z6945,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4250 u20 20) u84 84),Z7766,(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5221 u20 20) u84 84),Z1363,Z1363⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6411,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3324,Z7081,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z604 108),Z4632,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5402,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6703,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,Z7200,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R Z7419 u46 46),(R u1 Z102 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4905,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2121,Z6019,Z2121,Z2121⟩,⟨(R u26 Z2981 26),Z6848,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z284,Z4120,(R Z7601 u46 46),Z284⟩,⟨Z1121,Z5073,Z1121,Z1121⟩,⟨Z2312,Z6200,Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z6978 u46 46),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z481,Z4300,Z7817,Z481⟩,⟨(R Z1393 u95 95),(R (R (R Z5269 u20 20) u84 84) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2525 113),Z6488,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7103 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z647 79),Z4692,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1772,(R Z5469 u100 100),Z1772,Z1772⟩,⟨(R u120 Z2678 120),Z6728,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3641,Z7224,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z7266,(R u1 Z12 1)⟩,⟨Z706,(R (R Z4751 u20 20) u84 84),Z706,Z706⟩,⟨(R u38 Z1875 38),(R Z5668 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 Z2770 38),Z6755,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R Z162 u20 20),Z3886,(R Z7491 u88 88),(R Z162 u20 20)⟩,⟨Z917,Z4944,Z917,Z917⟩,⟨Z2168,Z6068,Z2168,Z2168⟩,⟨(R u63 Z3024 63),Z6892,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4186,Z7651,(R u79 Z343 79)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5165,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨(R u94 Z3221 94),(R Z7033 u46 46),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4452,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1482 94),(R (R Z5305 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2545 49),(R Z6587 u46 46),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z7143,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7311 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z731 15),(R (R Z4780 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z5843,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u127 Z2846 127),(R Z6796 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4004,(R Z7529 u88 88),(R u1 Z200 1)⟩,⟨Z1051,Z4987,Z1051,Z1051⟩,⟨(R Z2211 u44 44),(R Z6115 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3082,(R Z6913 u46 46),Z3082,Z3082⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z4215 u20 20) u84 84) u100 100),(R Z7737 u46 46),(R u104 Z397 104)⟩,⟨(R u26 Z1296 26),(R (R Z5203 u20 20) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2400 u102 102),(R Z6356 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3258 127),Z7052,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4510,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5375 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6660 u46 46),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3538,(R Z7174 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,Z7396,(R u65 Z66 65)⟩,⟨Z758,Z4847,Z758,Z758⟩,⟨Z2083,(R Z5975 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6819,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4058,(R Z7566 u88 88),(R u38 Z251 38)⟩,⟨Z1089,(R (R Z5057 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u108 Z2278 108),Z6163,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3117 108),(R Z6951 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4264,Z7775,(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5240 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6436 u46 46),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3351,(R Z7086 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z608,Z4646,Z608,Z608⟩,⟨(R u38 Z1729 38),Z5408,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2635 113),Z6711,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,(R Z7205 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,Z7444,(R u65 Z117 65)⟩,⟨Z811,(R (R Z4921 u20 20) u84 84),Z811,Z811⟩,⟨Z2131,Z6031,Z2131,Z2131⟩,⟨Z2992,(R Z6859 u46 46),Z2992,Z2992⟩⟩,⟨⟨Z294,Z4128,(R Z7608 u46 46),Z294⟩,⟨Z1130,Z5080,Z1130,Z1130⟩,⟨(R Z2318 u46 46),Z6212,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3166 127),Z6992,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z496,Z4312,Z7842,Z496⟩,⟨Z1404,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z7108,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),Z4704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z5493,Z1789,Z1789⟩,⟨(R u49 Z2701 49),Z6732,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3647,(R Z7234 u46 46),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R Z7279 u46 46),(R u65 Z21 65)⟩,⟨Z710,Z4760,Z710,Z710⟩,⟨Z1911,(R Z5770 u100 100),Z1911,Z1911⟩,⟨(R u120 Z2781 120),Z6762,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z166 u20 20),Z3959,(R Z7503 u88 88),(R Z166 u20 20)⟩,⟨Z960,Z4950,Z960,Z960⟩,⟨(R u108 Z2174 108),(R Z6087 u46 46),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3045 127),Z6898,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,(R (R Z4191 u20 20) u84 84),Z7659,Z353⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨Z2378,Z6283,Z2378,Z2378⟩,⟨(R u63 Z3232 63),Z7037,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5312 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u49 Z2549 49),Z6596,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7150,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7331,(R u1 Z38 1)⟩,⟨(R u15 Z741 15),Z4786,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),Z5864,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z6802 u46 46) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4024,(R Z7537 u88 88),(R u65 Z221 65)⟩,⟨Z1071,Z4996,Z1071,Z1071⟩,⟨(R u108 Z2218 108),Z6132,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3095 u44 44),Z6931,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4228 u20 20) u84 84),(R Z7744 u46 46),(R u1 Z411 1)⟩,⟨(R u26 Z1303 26),(R (R Z5209 u20 20) u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6368 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z7062,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z593,(R Z4568 u100 100),Z593,Z593⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5390,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2596 49),Z6671,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3546,Z7187,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7401 u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z763 15),Z4879,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2107,Z5992,Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z6825 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4076,Z7588,(R u38 Z262 38)⟩,⟨(R u94 Z1107 94),(R (R (R Z5063 u20 20) u84 84) u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 Z2287 108),Z6175,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),(R Z6958 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4276 u100 100),Z7795,(R u26 Z462 26)⟩,⟨Z1377,(R (R (R Z5248 u20 20) u84 84) u100 100),Z1377,Z1377⟩,⟨(R u49 Z2510 49),Z6456,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R Z7092 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z612,Z4657,Z612,Z612⟩,⟨(R (R Z1759 u100 100) u102 102),Z5417,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2655,Z6716,Z2655,Z2655⟩,⟨Z3595,(R Z7212 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7451,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2136,Z6039,Z2136,Z2136⟩,⟨Z3003,Z6873,Z3003,Z3003⟩⟩,⟨⟨(R Z298 u102 102),Z4144,Z7620,(R Z298 u102 102)⟩,⟨Z1153,Z5084,Z1153,Z1153⟩,⟨Z2327,Z6224,Z2327,Z2327⟩,⟨(R Z3199 u30 30),Z7000,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z506 u90 90),Z4340,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1430,(R (R Z5286 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u113 Z2533 113),(R Z6555 u46 46),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3446,(R Z7114 u46 46),Z3446,Z3446⟩⟩,⟨⟨Z671,Z4716,Z671,Z671⟩,⟨(R Z1813 u100 100),Z5508,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z6736,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,Z7248,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7288 u46 46),(R u65 Z25 65)⟩,⟨(R u94 Z714 94),(R (R Z4769 u20 20) u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1920 u102 102),(R Z5779 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2794 120),(R Z6779 u88 88),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z3982 u20 20) u84 84),(R Z7509 u88 88),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),Z4958,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2178 108),Z6095,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3056 127),Z6902,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z370,(R (R Z4201 u20 20) u84 84),Z7677,Z370⟩,⟨(R Z1282 u90 90),Z5189,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2386,Z6311,Z2386,Z2386⟩,⟨(R u63 Z3237 63),Z7041,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4486,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5326,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2569 113),(R Z6615 u46 46),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7359,(R u1 Z42 1)⟩,⟨(R u79 Z746 79),Z4792,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),Z5955,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6806,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4034,(R Z7544 u88 88),(R u65 Z232 65)⟩,⟨Z1076,(R Z5019 u100 100),Z1076,Z1076⟩,⟨(R u108 Z2225 108),Z6139,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3100 108),Z6936,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4238 u20 20) u84 84),Z7758,(R u1 Z426 1)⟩,⟨(R (R u26 Z1310 26) u30 30),(R (R Z5215 u20 20) u84 84),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6388 u46 46) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,Z7069,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z600 108),(R Z4584 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5395,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6695 u46 46),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,Z7192,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R Z7409 u88 88),(R u1 Z89 1)⟩,⟨(R u79 Z786 79),Z4899,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2112,Z6007,Z2112,Z2112⟩,⟨Z2965,Z6840,Z2965,Z2965⟩⟩,⟨⟨Z268,Z4104,Z7594,Z268⟩,⟨(R u94 Z1111 94),(R (R Z5068 u20 20) u84 84),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6187,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3151 127),Z6970,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4292,Z7807,(R u26 Z473 26)⟩,⟨(R Z1388 u95 95),(R (R Z5253 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2516 49),Z6472,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3394,Z7097,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z634 15),Z4676,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1763 u102 102),(R Z5444 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2670 u20 20) u56 56),Z6721,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,⟨Z3632,Z7217,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7464 u46 46),Z141⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4932 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2156,(R Z6047 u88 88),Z2156,Z2156⟩,⟨(R Z3013 u90 90),Z6882,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4160,Z7631,(R u15 Z309 15)⟩,⟨Z1168,Z5095,Z1168,Z1168⟩,⟨Z2331,Z6232,Z2331,Z2331⟩,⟨(R (R Z3203 u30 30) u46 46),Z7008,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R Z510 u90 90),Z4356,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1468 u30 30),(R (R Z5294 u20 20) u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2537 113),Z6563,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z7128,Z3455,Z3455⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4733,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1821,(R Z5613 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2738 113),Z6745,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,Z7254,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,Z7262,(R u1 Z5 1)⟩,⟨(R u94 Z703 94),Z4744,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1871,Z5643,Z1871,Z1871⟩,⟨Z2753,Z6751,Z2753,Z2753⟩⟩,⟨⟨Z154,Z3882,Z7487,Z154⟩,⟨(R (R Z912 u84 84) u90 90),Z4939,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z2165 108),Z6063,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),Z4174,(R Z7648 u46 46),(R u79 Z335 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5123,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2342,Z6255,Z2342,Z2342⟩,⟨(R u94 Z3212 94),Z7026,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z529 15),Z4440,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u94 Z1479 94),(R (R Z5301 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2542 49),Z6572,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,Z7137,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7293 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z726 15),(R (R Z4777 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1934 38),Z5828,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6792,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3998,(R Z7525 u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z1039,(R Z4981 u100 100),Z1039,Z1039⟩,⟨Z2187,Z6104,Z2187,Z2187⟩,⟨Z3068,Z6908,Z3068,Z3068⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4208 u20 20) u84 84),Z7687,(R u104 Z386 104)⟩,⟨(R u26 Z1290 26),(R (R Z5200 u20 20) u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2397,Z6343,Z2397,Z2397⟩,⟨(R u127 Z3253 127),(R Z7049 u46 46),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,Z4498,Z579,Z579⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5359,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2574 113),Z6627,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3525,Z7171,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7376,(R u65 Z63 65)⟩,⟨(R u79 Z753 79),Z4834,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5964,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u49 Z2932 49),(R Z6814 u46 46),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z4052,(R (R Z7563 u46 46) u88 88),Z247⟩,⟨Z1083,Z5046,Z1083,Z1083⟩,⟨(R u108 Z2272 108),(R Z6156 u46 46),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3111 108),(R Z6946 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4252 u20 20) u84 84),Z7767,(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5235 u20 20) u84 84),Z1364,Z1364⟩,⟨(R (R Z2477 u44 44) u46 46),Z6412,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3325,(R Z7082 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z605,Z4634,Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6704,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,Z7201,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,Z7421,(R u1 Z104 1)⟩,⟨(R u79 Z791 79),Z4906,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2122,Z6023,Z2122,Z2122⟩,⟨(R u26 Z2983 26),(R Z6852 u46 46),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z285,(R (R Z4122 u20 20) u84 84),Z7602,Z285⟩,⟨(R u94 Z1122 94),Z5075,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2314,Z6203,Z2314,Z2314⟩,⟨(R u127 Z3163 127),Z6979,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z486,Z4306,(R Z7838 u46 46),Z486⟩,⟨Z1394,(R (R (R Z5270 u20 20) u84 84) u100 100),Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z6492,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3424,Z7104,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z648 79),Z4693,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,(R Z5472 u100 100),Z1786,Z1786⟩,⟨(R u120 Z2684 120),Z6729,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3642,Z7225,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R Z7268 u46 46),(R u1 Z18 1)⟩,⟨(R u94 Z707 94),Z4752,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u38 Z1879 38),Z5683,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2771,Z6756,Z2771,Z2771⟩⟩,⟨⟨Z163,Z3895,(R (R Z7497 u46 46) u88 88),Z163⟩,⟨Z936,Z4945,Z936,Z936⟩,⟨Z2169,Z6071,Z2169,Z2169⟩,⟨(R u63 Z3025 63),Z6893,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4188,(R Z7656 u46 46),(R u79 Z344 79)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5168,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2347,Z6272,Z2347,Z2347⟩,⟨(R u94 Z3222 94),Z7034,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z543 79),Z4454,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1483 94),(R (R Z5306 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2546 49),(R Z6588 u46 46),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,Z7144,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7318 u88 88),Z35⟩,⟨(R u15 Z732 15),(R (R Z4782 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5849,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u127 Z2847 127),(R Z6797 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4010 u100 100),(R Z7530 u88 88),(R u1 Z201 1)⟩,⟨Z1052,Z4990,Z1052,Z1052⟩,⟨(R Z2212 u44 44),Z6119,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,Z6914,Z3086,Z3086⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4216 u20 20) u84 84) u100 100),Z7738,(R Z400 u88 88)⟩,⟨(R u26 Z1297 26),(R (R Z5204 u20 20) u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2401,(R Z6363 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z7054 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4512,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5377 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2593,Z6663,Z2593,Z2593⟩,⟨Z3540,Z7175,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z7397,(R u65 Z67 65)⟩,⟨(R u15 Z759 15),(R Z4864 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2084,Z5979,Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6820,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z256 38),Z4060,Z7568,(R u38 Z256 38)⟩,⟨Z1092,(R (R Z5058 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u108 Z2280 108),Z6164,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3119 u128 128),(R (R Z6955 u46 46) u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4266,(R Z7791 u46 46),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5243 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u104 Z2495 104),Z6444,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3352,(R Z7087 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z609 108),Z4648,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u38 Z1730 38),Z5411,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2636 113),Z6712,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7206 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,Z7445,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4922 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2133,Z6032,Z2133,Z2133⟩,⟨Z2994,Z6861,Z2994,Z2994⟩⟩,⟨⟨(R Z295 u102 102),Z4132,Z7609,(R Z295 u102 102)⟩,⟨Z1133,Z5081,Z1133,Z1133⟩,⟨(R Z2319 u46 46),(R Z6219 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3175,(R Z6997 u46 46),Z3175,Z3175⟩⟩,⟨⟨Z498,Z4320,(R Z7850 u46 46),Z498⟩,⟨(R u26 Z1410 26),(R (R (R Z5275 u20 20) u84 84) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,Z7109,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z659 79),Z4706,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,Z5499,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6733,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,Z7235,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,Z7281,(R u65 Z22 65)⟩,⟨(R u94 Z711 94),Z4761,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1912,(R Z5772 u100 100),Z1912,Z1912⟩,⟨(R u120 Z2783 120),Z6763,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z167 u20 20),Z3974,(R Z7504 u88 88),(R Z167 u20 20)⟩,⟨Z961,Z4951,Z961,Z961⟩,⟨(R u108 Z2175 108),(R Z6088 u46 46),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3049 127),Z6899,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z356,(R (R Z4192 u20 20) u84 84),(R Z7663 u46 46),Z356⟩,⟨(R u26 Z1236 26),Z5183,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2380,Z6288,Z2380,Z2380⟩,⟨(R u63 Z3233 63),Z7038,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4476 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),Z5315,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2550 49),Z6599,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7151,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7353,(R u1 Z39 1)⟩,⟨(R u79 Z742 79),Z4787,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2004 104),Z5868,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u120 Z2886 120),(R Z6803 u88 88),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4028,(R Z7538 u88 88),(R u65 Z225 65)⟩,⟨Z1072,Z4998,Z1072,Z1072⟩,⟨(R u108 Z2219 108),Z6135,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3096 u44 44),(R Z6932 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4230 u20 20) u84 84),Z7747,(R u1 Z414 1)⟩,⟨(R u26 Z1304 26),(R (R Z5210 u20 20) u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z7066,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z594,(R Z4572 u100 100),Z594,Z594⟩,⟨Z1659,Z5391,Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6672,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3547,(R Z7188 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R Z7402 u88 88),(R u65 Z71 65)⟩,⟨(R u15 Z765 15),Z4885,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2108,Z5995,Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6826,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4092,Z7589,(R u38 Z263 38)⟩,⟨Z1108,(R (R Z5065 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6176,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3137 63),Z6959,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4282,Z7796,(R u26 Z465 26)⟩,⟨Z1381,(R (R Z5250 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z6459,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,(R Z7093 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨(R (R Z1760 u100 100) u102 102),Z5436,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2661,(R Z6717 u88 88),Z2661,Z2661⟩,⟨Z3596,(R Z7213 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7458,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4929 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2144,Z6040,Z2144,Z2144⟩,⟨Z3005,(R Z6878 u46 46),Z3005,Z3005⟩⟩,⟨⟨(R Z299 u102 102),(R Z4150 u100 100),Z7622,(R Z299 u102 102)⟩,⟨Z1154,Z5086,Z1154,Z1154⟩,⟨Z2328,Z6227,Z2328,Z2328⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7005 u46 46),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z507,Z4344,Z507,Z507⟩,⟨(R u96 Z1439 96),(R (R Z5288 u20 20) u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2534 113),(R Z6556 u46 46),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,Z7115,Z3451,Z3451⟩⟩,⟨⟨Z676,Z4718,Z676,Z676⟩,⟨(R Z1814 u100 100),Z5592,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),Z6738,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3663,Z7249,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R Z7289 u46 46),(R u65 Z26 65)⟩,⟨Z715,(R (R Z4771 u20 20) u84 84),Z715,Z715⟩,⟨(R Z1922 u102 102),(R Z5785 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2804 u102 102),Z6783,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z3984 u20 20) u84 84),(R Z7510 u88 88),(R Z189 u100 100)⟩,⟨(R Z967 u84 84),Z4961,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2179,Z6096,Z2179,Z2179⟩,⟨(R u127 Z3057 127),(R Z6903 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4202 u20 20) u84 84),(R Z7682 u46 46),(R Z375 u40 40)⟩,⟨(R Z1283 u90 90),(R (R Z5193 u20 20) u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2387,Z6312,Z2387,Z2387⟩,⟨(R u63 Z3239 63),Z7043,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z562,Z4488,Z562,Z562⟩,⟨(R u94 Z1534 94),Z5340,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2570 113),(R Z6616 u46 46),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3506,(R Z7167 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,Z7361,(R u1 Z43 1)⟩,⟨(R u79 Z747 79),Z4793,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),Z5956,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6808,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z4036,(R Z7545 u88 88),(R u65 Z233 65)⟩,⟨Z1077,(R Z5020 u100 100),Z1077,Z1077⟩,⟨Z2229,Z6140,Z2229,Z2229⟩,⟨Z3101,Z6937,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4240 u20 20) u84 84),(R Z7763 u46 46),(R u65 Z434 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5217 u20 20) u84 84),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6391 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7072,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z601 108),(R Z4588 u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5396,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6696 u46 46),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3564,Z7193,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R Z7410 u88 88),(R u1 Z90 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4900,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2113,Z6008,Z2113,Z2113⟩,⟨(R u26 Z2972 26),(R Z6844 u46 46),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z275,Z4106,Z7596,Z275⟩,⟨Z1112,(R (R Z5069 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6195,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3152 127),Z6972,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4294,(R Z7812 u46 46),(R u26 Z475 26)⟩,⟨(R Z1389 u95 95),(R (R Z5254 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2517 49),(R Z6479 u46 46),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3395,Z7098,Z3395,Z3395⟩⟩,⟨⟨Z643,Z4678,Z643,Z643⟩,⟨Z1765,Z5450,Z1765,Z1765⟩,⟨(R Z2671 u20 20),Z6722,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3633,Z7218,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z3878,Z7466,Z146⟩,⟨Z864,(R (R Z4933 u20 20) u84 84),Z864,Z864⟩,⟨(R (R Z2159 u44 44) u46 46),Z6051,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3014 u90 90),Z6883,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4164,Z7632,(R u15 Z320 15)⟩,⟨Z1171,Z5098,Z1171,Z1171⟩,⟨Z2338,Z6236,Z2338,Z2338⟩,⟨Z3208,Z7010,Z3208,Z3208⟩⟩,⟨⟨(R Z511 u90 90),Z4364,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5296 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2538 113),Z6564,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7133 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z4734 u20 20) u84 84),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1822,Z5628,Z1822,Z1822⟩,⟨(R u113 Z2739 113),Z6746,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3672,Z7255,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,Z7263,(R u1 Z8 1)⟩,⟨Z704,Z4749,Z704,Z704⟩,⟨(R u38 Z1873 38),Z5646,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2761 38),Z6752,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z156,Z3883,Z7488,Z156⟩,⟨(R (R Z914 u84 84) u90 90),Z4940,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z2166 108),Z6064,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3019 63),Z6889,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,Z7649,(R u79 Z340 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5134,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2343,Z6256,Z2343,Z2343⟩,⟨(R u94 Z3213 94),(R Z7031 u46 46),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4444,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),(R (R Z5302 u20 20) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2543 49),Z6579,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7141 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7308 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z727 15),(R (R Z4778 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1943 38),Z5837,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6793 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z194,Z4000,(R (R Z7527 u46 46) u88 88),Z194⟩,⟨Z1046,Z4983,Z1046,Z1046⟩,⟨Z2189,Z6107,Z2189,Z2189⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4213 u20 20) u84 84) u100 100),Z7733,(R u104 Z392 104)⟩,⟨(R u26 Z1291 26),(R (R Z5201 u20 20) u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2398 u102 102),Z6347,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),Z7050,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,Z4500,Z586,Z586⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5361,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2575 113),Z6628,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3528,Z7172,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,Z7387,(R u65 Z64 65)⟩,⟨(R u79 Z755 79),Z4837,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5967,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u113 Z2940 113),Z6815,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,(R (R Z4054 u20 20) u84 84),(R Z7564 u88 88),Z249⟩,⟨Z1086,Z5047,Z1086,Z1086⟩,⟨(R u108 Z2274 108),Z6159,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,(R Z6947 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),Z4254,Z7768,(R u65 Z447 65)⟩,⟨Z1366,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1366,Z1366⟩,⟨(R (R Z2478 u40 40) u46 46),Z6416,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3327,(R Z7083 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z606 108),Z4636,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6707,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7202 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,Z7422,(R u65 Z115 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4908,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2125,Z6027,Z2125,Z2125⟩,⟨(R u26 Z2984 26),Z6854,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z287,(R (R Z4124 u20 20) u84 84),Z7604,Z287⟩,⟨(R Z1125 u88 88),Z5076,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2316 u46 46),Z6204,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3164 127),Z6980,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z489,Z4308,(R Z7839 u46 46),Z489⟩,⟨(R u26 Z1397 26),(R (R (R Z5271 u20 20) u84 84) u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2527 113),Z6535,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,Z7105,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z656 79),Z4694,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨(R (R Z2697 u84 84) u100 100),Z6730,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3644,Z7226,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,Z7270,(R u65 Z19 65)⟩,⟨Z708,Z4755,Z708,Z708⟩,⟨Z1886,Z5698,Z1886,Z1886⟩,⟨(R u38 Z2773 38),(R Z6760 u46 46),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z164 u20 20),Z3911,(R Z7500 u88 88),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),Z4947,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2171,Z6079,Z2171,Z2171⟩,⟨(R u63 Z3031 63),Z6895,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4189 u20 20) u84 84),Z7657,(R u79 Z346 79)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5170,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2375,(R Z6279 u46 46),Z2375,Z2375⟩,⟨(R u94 Z3223 94),Z7035,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4456,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,(R (R Z5308 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u49 Z2547 49),Z6591,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,Z7146,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R Z7319 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z735 15),(R (R Z4783 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6798 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4018,(R (R Z7535 u46 46) u88 88),(R u1 Z212 1)⟩,⟨Z1063,(R Z4992 u100 100),Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z6120,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,Z6915,Z3093,Z3093⟩⟩,⟨⟨Z406,(R (R Z4222 u20 20) u84 84),Z7739,Z406⟩,⟨(R u26 Z1298 26),(R (R Z5206 u20 20) u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6364 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7055,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4561 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5378 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6667,Z2594,Z2594⟩,⟨Z3542,Z7185,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R Z7398 u88 88),(R u65 Z68 65)⟩,⟨(R u15 Z760 15),Z4876,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,Z5983,Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6821,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z257 38),Z4064,(R Z7574 u46 46),(R u38 Z257 38)⟩,⟨Z1095,(R (R Z5060 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u108 Z2281 108),Z6168,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3124,(R Z6956 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4268,(R Z7793 u46 46),Z455⟩,⟨Z1375,(R (R Z5245 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6448,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3357,(R Z7089 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z610 108),Z4652,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1736,Z5413,Z1736,Z1736⟩,⟨Z2645,Z6713,Z2645,Z2645⟩,⟨Z3589,(R Z7207 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R Z7449 u46 46),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4924 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2134,Z6035,Z2134,Z2134⟩,⟨Z2997,Z6862,Z2997,Z2997⟩⟩,⟨⟨(R Z296 u102 102),Z4140,Z7611,(R Z296 u102 102)⟩,⟨Z1136,Z5082,Z1136,Z1136⟩,⟨Z2321,(R Z6220 u46 46),Z2321,Z2321⟩,⟨Z3177,Z6998,Z3177,Z3177⟩⟩,⟨⟨Z500,Z4324,(R Z7851 u46 46),Z500⟩,⟨(R u96 Z1426 96),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2531 113),Z6547,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3439,Z7110,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z5504,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z6734 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,Z7236,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7282,(R u65 Z23 65)⟩,⟨Z712,Z4766,Z712,Z712⟩,⟨(R Z1918 u102 102),(R Z5773 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 Z2790 120),(R Z6765 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z172,Z3978,(R Z7506 u88 88),Z172⟩,⟨(R Z964 u84 84),Z4953,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2176 108),Z6091,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3050 127),Z6900,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z359,(R (R Z4194 u20 20) u84 84),Z7665,Z359⟩,⟨(R u26 Z1241 26),Z5185,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2381,Z6291,Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R Z7039 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5323,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2551 49),Z6600,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z7159 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,Z7356,(R u1 Z40 1)⟩,⟨(R u79 Z743 79),(R Z4789 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2006 104),Z5890,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z6804 u88 88),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4030,(R (R Z7542 u46 46) u88 88),(R u65 Z226 65)⟩,⟨Z1074,Z5001,Z1074,Z1074⟩,⟨(R u108 Z2223 108),Z6136,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3097 u44 44),Z6933,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4232 u20 20) u84 84),(R Z7755 u46 46),(R u1 Z415 1)⟩,⟨(R u26 Z1308 26),(R (R (R Z5212 u20 20) u84 84) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,Z7067,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z595 108),(R Z4574 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5392,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6691 u46 46),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3550,Z7189,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3810,(R (R Z7407 u46 46) u88 88),Z87⟩,⟨(R u15 Z767 15),Z4890,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2109,Z5996,Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6827,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z265 38),Z4098,Z7591,(R u38 Z265 38)⟩,⟨Z1109,(R (R Z5066 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6179 u88 88),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u63 Z3139 63),Z6961,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4284,(R Z7804 u46 46),(R u26 Z471 26)⟩,⟨Z1382,(R (R Z5251 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z6460,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z7094 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z621 15),Z4668,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5439,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2668 u56 56),Z6718,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3613,(R Z7214 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7459,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4930 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2145,Z6043,Z2145,Z2145⟩,⟨Z3008,(R Z6880 u46 46),Z3008,Z3008⟩⟩,⟨⟨Z300,(R Z4152 u100 100),(R Z7627 u46 46),Z300⟩,⟨Z1155,Z5087,Z1155,Z1155⟩,⟨Z2329,Z6228,Z2329,Z2329⟩,⟨(R (R Z3201 u30 30) u46 46),Z7006,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R Z508 u90 90),Z4348,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5290 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2535 113),Z6559,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z7116,Z3452,Z3452⟩⟩,⟨⟨(R Z692 u30 30),Z4720,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1815 u100 100),Z5594,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z6739,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3665,Z7251,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7290,(R u65 Z27 65)⟩,⟨(R u94 Z716 94),(R (R Z4772 u20 20) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1923,(R Z5788 u100 100),Z1923,Z1923⟩,⟨Z2806,Z6784,Z2806,Z2806⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3986,(R Z7511 u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨Z969,Z4962,Z969,Z969⟩,⟨Z2180,Z6099,Z2180,Z2180⟩,⟨(R u127 Z3061 127),Z6904,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4203 u20 20) u84 84),(R Z7683 u46 46),(R Z377 u40 40)⟩,⟨(R Z1285 u90 90),(R (R Z5195 u20 20) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2393,Z6316,Z2393,Z2393⟩,⟨(R u63 Z3241 63),Z7044,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨(R u94 Z1535 94),Z5348,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2571 113),Z6619,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3517,(R Z7168 u46 46),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7364,(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4794,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z5959,Z2029,Z2029⟩,⟨Z2912,Z6809,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z4044,(R Z7556 u88 88),(R u65 Z237 65)⟩,⟨Z1079,Z5032,Z1079,Z1079⟩,⟨Z2241,Z6147,Z2241,Z2241⟩,⟨(R u108 Z3105 108),Z6943,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4246 u20 20) u84 84),(R Z7764 u46 46),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z5218 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2454,(R Z6395 u88 88),Z2454,Z2454⟩,⟨Z3321,Z7079,Z3321,Z3321⟩⟩,⟨⟨Z602,Z4624,Z602,Z602⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5399,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6699 u46 46),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3566,(R Z7198 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7413,(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z4903,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2115,(R Z6015 u46 46),Z2115,Z2115⟩,⟨Z2977,Z6846,Z2977,Z2977⟩⟩,⟨⟨Z276,Z4108,Z7597,Z276⟩,⟨(R u94 Z1119 94),(R (R Z5071 u20 20) u84 84),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6196,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u127 Z3153 127),Z6973,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4296,(R Z7813 u46 46),(R u26 Z476 26)⟩,⟨(R Z1390 u95 95),(R (R Z5256 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2518 49),(R Z6480 u46 46),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,Z7099,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z645 79),Z4680,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,Z5452,Z1770,Z1770⟩,⟨(R (R Z2672 u20 20) u56 56),Z6723,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,⟨Z3637,Z7219,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z148,Z3879,Z7467,Z148⟩,⟨(R Z887 u20 20),(R (R Z4935 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6052,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3015 u90 90),Z6884,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4168,Z7643,(R u79 Z328 79)⟩,⟨Z1174,Z5100,Z1174,Z1174⟩,⟨Z2339,(R Z6240 u88 88),Z2339,Z2339⟩,⟨Z3209,(R Z7012 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R Z5297 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2539 113),Z6567,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,Z7134,Z3458,Z3458⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4735,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1828,Z5631,Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6747,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3675,Z7256,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7264,(R u1 Z9 1)⟩,⟨(R u94 Z705 94),Z4750,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u38 Z1874 38),(R Z5665 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2762,Z6754,Z2762,Z2762⟩⟩,⟨⟨Z159,Z3885,(R Z7489 u88 88),Z159⟩,⟨(R Z915 u90 90),(R Z4942 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2167,Z6067,Z2167,Z2167⟩,⟨(R u63 Z3023 63),Z6891,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4184,Z7650,(R u79 Z341 79)⟩,⟨Z1185,(R Z5153 u100 100),Z1185,Z1185⟩,⟨Z2344,Z6260,Z2344,Z2344⟩,⟨Z3220,(R Z7032 u46 46),Z3220,Z3220⟩⟩,⟨⟨Z536,Z4448,Z536,Z536⟩,⟨(R u94 Z1481 94),(R (R Z5303 u20 20) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2544 49),Z6580,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z7142,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7310 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z730 15),(R (R Z4779 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z5839,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6794 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4002,(R Z7528 u88 88),(R u1 Z195 1)⟩,⟨Z1048,Z4985,Z1048,Z1048⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨Z3073,Z6911,Z3073,Z3073⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4214 u20 20) u84 84) u100 100),Z7735,(R u104 Z394 104)⟩,⟨(R u26 Z1292 26),(R (R Z5202 u20 20) u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2399 u102 102),(R Z6351 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),Z7051,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4508,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5374 u100 100),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2576 113),(R Z6659 u46 46),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3536,Z7173,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R Z7394 u46 46),(R u65 Z65 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4845,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5968,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2943 113),Z6817,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z250,(R (R Z4056 u20 20) u84 84),(R Z7565 u88 88),Z250⟩,⟨Z1088,Z5050,Z1088,Z1088⟩,⟨(R u108 Z2275 108),Z6160,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3113 108),(R Z6949 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4256,Z7773,(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5239 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6435 u46 46),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3328,(R Z7085 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z607 108),Z4644,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u38 Z1723 38),Z5407,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2634 113),Z6708,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3577,(R Z7203 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,Z7432,(R u65 Z116 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4920,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2130,Z6028,Z2130,Z2130⟩,⟨Z2986,Z6855,Z2986,Z2986⟩⟩,⟨⟨Z290,Z4126,Z7606,Z290⟩,⟨Z1129,(R Z5078 u100 100),Z1129,Z1129⟩,⟨(R Z2317 u46 46),Z6211,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3165 127),Z6981,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z492,Z4310,Z7841,Z492⟩,⟨(R u26 Z1398 26),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,Z7106,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z657 79),Z4696,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z5490,Z1788,Z1788⟩,⟨Z2700,Z6731,Z2700,Z2700⟩,⟨Z3645,Z7228,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,Z7271,(R u65 Z20 65)⟩,⟨(R u94 Z709 94),(R Z4758 u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1897,(R Z5769 u100 100),Z1897,Z1897⟩,⟨(R Z2775 u56 56),Z6761,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z165 u20 20),Z3950,(R Z7502 u88 88),(R Z165 u20 20)⟩,⟨(R Z941 u20 20),Z4948,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2173 108),Z6080,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3037 63),(R Z6897 u46 46),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R (R Z4190 u20 20) u84 84),Z7658,Z349⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5174,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2377,(R Z6280 u46 46),Z2377,Z2377⟩,⟨(R Z3224 u128 128),Z7036,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z545 79),Z4464,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,(R (R Z5309 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u49 Z2548 49),Z6595,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R Z7148 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7322,(R u1 Z37 1)⟩,⟨(R u15 Z737 15),Z4784,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2001 u40 40),Z5858,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6800 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4020,(R Z7536 u88 88),(R u1 Z213 1)⟩,⟨Z1070,Z4994,Z1070,Z1070⟩,⟨(R u108 Z2217 108),Z6131,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3094 u44 44),Z6916,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4224 u20 20) u84 84),Z7740,(R u1 Z408 1)⟩,⟨(R u26 Z1302 26),(R (R Z5207 u20 20) u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7058,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4564 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5380 u100 100),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2595 49),Z6668,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3545,Z7186,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R Z7399 u88 88),(R u65 Z69 65)⟩,⟨(R u15 Z762 15),Z4878,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2105,Z5991,Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z6823,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z4072,Z7577,Z261⟩,⟨(R Z1102 u30 30),(R (R Z5061 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2284 108),Z6172,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3127 63),(R Z6957 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R Z4274 u100 100),Z7794,Z459⟩,⟨Z1376,(R (R Z5246 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u49 Z2509 49),Z6455,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R (R Z7091 u46 46) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z611 108),Z4656,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1758,Z5414,Z1758,Z1758⟩,⟨Z2647,Z6714,Z2647,Z2647⟩,⟨Z3591,(R (R Z7211 u46 46) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,Z7450,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4925 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,Z6036,Z2135,Z2135⟩,⟨Z3002,(R Z6870 u46 46),Z3002,Z3002⟩⟩,⟨⟨(R Z297 u102 102),Z4142,(R Z7619 u46 46),(R Z297 u102 102)⟩,⟨Z1142,Z5083,Z1142,Z1142⟩,⟨Z2326,Z6223,Z2326,Z2326⟩,⟨(R Z3198 u46 46),Z6999,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z503,(R Z4332 u100 100),Z7852,Z503⟩,⟨(R u96 Z1427 96),(R (R Z5285 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3445,Z7112,Z3445,Z3445⟩⟩,⟨⟨Z669,Z4714,Z669,Z669⟩,⟨(R Z1812 u100 100),Z5505,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6735,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3654,Z7237,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R Z7287 u46 46),(R u65 Z24 65)⟩,⟨(R u94 Z713 94),(R (R Z4768 u20 20) u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1919 u102 102),(R Z5775 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2792 120),Z6778,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z178,Z3980,(R (R Z7508 u46 46) u88 88),Z178⟩,⟨(R Z965 u84 84),Z4954,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 Z2177 108),Z6092,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3051 127),Z6901,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z365,(R (R Z4196 u20 20) u84 84),Z7666,Z365⟩,⟨Z1274,Z5188,Z1274,Z1274⟩,⟨Z2384,Z6292,Z2384,Z2384⟩,⟨(R u63 Z3235 63),Z7040,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4484,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5325,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2568 113),Z6607,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3500,Z7161,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7358 u46 46),(R u1 Z41 1)⟩,⟨(R u79 Z744 79),Z4791,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2007 104),Z5918,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6805 u88 88),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4032,(R Z7543 u88 88),(R u65 Z227 65)⟩,⟨Z1075,(R Z5017 u100 100),Z1075,Z1075⟩,⟨(R u108 Z2224 108),Z6137,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3099,Z6934,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4236 u20 20) u84 84),Z7756,(R u1 Z424 1)⟩,⟨(R (R u26 Z1309 26) u30 30),(R (R Z5214 u20 20) u84 84),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6387 u46 46) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7068 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4576 u100 100),Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5393,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6692 u46 46),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3551,Z7190,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7408 u88 88),Z88⟩,⟨(R u79 Z785 79),Z4894,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2110,Z5999,Z2110,Z2110⟩,⟨Z2961,Z6828,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z267 38),Z4100,(R Z7593 u46 46),(R u38 Z267 38)⟩,⟨(R u94 Z1110 94),(R (R Z5067 u20 20) u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 Z2291 108),Z6184,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3140 63),(R Z6967 u46 46),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4288,Z7806,Z472⟩,⟨Z1387,(R (R Z5252 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u49 Z2515 49),Z6463,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,Z7095,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z622 15),Z4672,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u100 100),Z5442,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2669 u20 20) u56 56),Z6719,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3620,Z7215,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7460,Z139⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4931 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2146,Z6044,Z2146,Z2146⟩,⟨Z3012,Z6881,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z308 15),Z4158,(R Z7629 u46 46),(R u15 Z308 15)⟩,⟨Z1167,(R Z5092 u100 100),Z1167,Z1167⟩,⟨Z2330,Z6231,Z2330,Z2330⟩,⟨(R (R Z3202 u30 30) u46 46),Z7007,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R Z509 u90 90),Z4352,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1447,(R (R Z5291 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z6560,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,Z7117,Z3454,Z3454⟩⟩,⟨⟨(R Z693 u46 46),Z4732,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1817,(R Z5610 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6744 u46 46),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3666,(R Z7253 u46 46),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,Z7291,(R u65 Z28 65)⟩,⟨(R u94 Z717 94),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1930 38),Z5818,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2826 63),Z6790,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3988,(R Z7522 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z1023,Z4965,Z1023,Z1023⟩,⟨Z2181,Z6100,Z2181,Z2181⟩,⟨(R u127 Z3062 127),Z6905,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4204 u20 20) u84 84),(R Z7684 u46 46),(R Z378 u40 40)⟩,⟨(R Z1286 u90 90),(R (R Z5196 u20 20) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2395 u102 102),(R Z6336 u46 46),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3242 63),Z7045,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,Z4494,Z567,Z567⟩,⟨(R u94 Z1536 94),Z5350,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2572 113),Z6620,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3519,(R Z7169 u46 46),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7367,(R u1 Z45 1)⟩,⟨(R u79 Z750 79),Z4795,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5960,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u49 Z2920 49),Z6810,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4046,(R (R Z7561 u46 46) u88 88),(R u65 Z238 65)⟩,⟨Z1080,Z5035,Z1080,Z1080⟩,⟨(R u108 Z2269 108),Z6148,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3106,Z6944,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4248 u20 20) u84 84),(R Z7765 u46 46),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5220 u20 20) u84 84),Z1356,Z1356⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6399 u88 88),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5401,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6700 u46 46),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3569,Z7199,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,Z7415,(R u1 Z92 1)⟩,⟨(R u79 Z789 79),(R (R Z4904 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2116,(R Z6016 u46 46),Z2116,Z2116⟩,⟨(R u26 Z2978 26),Z6847,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z281,Z4116,Z7599,Z281⟩,⟨(R u94 Z1120 94),(R (R Z5072 u20 20) u84 84),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2295,Z6199,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6974,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4298,(R Z7814 u46 46),(R u26 Z478 26)⟩,⟨(R Z1392 u95 95),(R (R Z5257 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2524 49),Z6483,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7101,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z646 79),Z4688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1771,(R Z5465 u100 100),Z1771,Z1771⟩,⟨(R (R Z2673 u20 20) u56 56),(R Z6727 u46 46),(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,⟨Z3639,(R Z7223 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z150,Z3880,(R Z7485 u46 46),Z150⟩,⟨Z909,(R (R Z4936 u20 20) u84 84),Z909,Z909⟩,⟨(R u108 Z2163 108),Z6055,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3016 u90 90),Z6886,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4170,Z7644,(R u79 Z331 79)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5119,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2340,Z6244,Z2340,Z2340⟩,⟨(R u94 Z3210 94),Z7015,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z518 15),Z4424,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R (R Z5298 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2540 113),Z6568,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4738,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨(R u113 Z2744 113),Z6749,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3679,Z7257,Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35180 ok35180)
