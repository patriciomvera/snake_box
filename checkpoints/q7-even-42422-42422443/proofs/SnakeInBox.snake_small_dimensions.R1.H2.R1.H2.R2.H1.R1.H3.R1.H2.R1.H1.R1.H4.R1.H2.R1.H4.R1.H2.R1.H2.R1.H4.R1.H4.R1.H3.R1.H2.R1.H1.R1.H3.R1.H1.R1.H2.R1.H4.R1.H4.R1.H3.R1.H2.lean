import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s36494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 134148203610148) (lf 57349)) (node (lf 2214797329) (lf 1008892084880637976) (lf 2214797329) (lf 2214797329)) (node (lf 1477220814650114056) (lf 882810539720867852) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2072811) (lf 8117197971152999383048) (lf 2072811) (lf 2072811))) (node (node (lf 79790579942186610048679940) (lf 981874338628845584) (lf 8560199068592405823526) (lf 79790579942186610048679940)) (node (lf 127554691580040) (lf 9297996768450533867548) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995624981) (lf 6375735332) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023639) (lf 7231970428395444469768) (lf 2023639) (lf 2023639))) (node (node (lf 88520417976457) (lf 927837191689322542) (lf 7231970451485188653106) (lf 88520417976457)) (node (lf 4094107669) (lf 9298140890235679752232) (lf 4094107669) (lf 4094107669)) (node (lf 6510321755) (lf 103360468844592) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 9002812825677532119052) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 1080987068958376032) (lf 9003002007648207601732) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 8855401042256591503444) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 1098981670956818492) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 7305712375291212873748) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204363) (lf 3539297) (lf 1098979471933243428) (lf 1204363)) (node (lf 10773348921001831055364) (lf 1080959575597105176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241689613) (lf 1044912086343999500) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 9002677715489687502856) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 10939334680) (lf 8117450191423830261802) (lf 13624254603)) (node (lf 1548459) (lf 8265123215508996046876) (lf 1548459) (lf 1548459)) (node (lf 121510330785941) (lf 111063492804644) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007273) (lf 8560199052099731406856) (lf 2007273) (lf 2007273))) (node (node (lf 14161240211) (lf 1008906383028650038) (lf 9003056040948131495986) (lf 14161240211)) (node (lf 101717107957911) (lf 8043735274921919152174) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 134153237332016) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 9002893890470824935436) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 7822122127965194256400) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825606689) (lf 666607518017028104) (lf 3825606689) (lf 3825606689)) (node (lf 1908965) (lf 1098986069003329604) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 8117414150532183326740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 990902974870536228) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 981901273039798296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16174932113) (lf 801722103908155412) (lf 16174932113) (lf 16174932113)) (node (lf 1974511) (lf 8117315064743311228936) (lf 1974511) (lf 1974511))) (node (node (lf 9731940485) (lf 878301993364799516) (lf 990893079265738800) (lf 9731940485)) (node (lf 1071961176664227982) (lf 7822239234749645635624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 860285396503117862) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 7748299120674179547148) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 117660831105096) (lf 8117477220718175928376) (lf 1237015)) (node (lf 3825655849) (lf 8265123229802647207990) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232471708) (lf 1044940128856637490) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3187075) (lf 828743699055018004) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 7822203192758487072784) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 891787499385962504) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 990902975072010314) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 8560199058696801173524) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 756694357259911184) (lf 9002812839971183280166) (lf 11208302727)) (node (lf 31339370061861) (lf 8043537106642709839900) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020455122562727954) (lf 945837291984273428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 1044909887320358920) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 837761900606865448) (lf 990900775847247920) (lf 11745222791)) (node (lf 837769598262853778) (lf 1134999473396187176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 1099000915765919782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 7453232280287582666764) (lf 16980599005) (lf 16980599005))) (node (node (lf 10330428896601853558792) (lf 981901280086278228) (lf 9002920938456868274236) (lf 10330428896601853558792)) (node (lf 138001394393267) (lf 981901273039798344) (lf 138001394393267) (lf 138001394393267)) (node (lf 2105569) (lf 1004423675531460664) (lf 2105569) (lf 2105569)) (node (lf 3490065) (lf 6567806583544469602324) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 1134986279256653840) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 1004384090159480844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145129) (lf 1098999268176199772) (lf 16175145129) (lf 16175145129)) (node (lf 3375433) (lf 1098969576328445988) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 90119) (lf 3391829) (lf 891810587452260388) (lf 90119)) (node (lf 6509830161) (lf 819747494782369816) (lf 6509830161) (lf 6509830161)) (node (lf 7181295691) (lf 891789698409218060) (lf 7181295691) (lf 7181295691)) (node (lf 2072805) (lf 6124985639985762959368) (lf 2072805) (lf 2072805))) (node (node (lf 92918464454789) (lf 1080953530431176720) (lf 9003056034351061729318) (lf 92918464454789)) (node (lf 1400875) (lf 1008892084880998428) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 105015708942372) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 8560136001704948105224) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 1008901984982138926) (lf 9002857882564526833714) (lf 720655664502898824)) (node (lf 7852204053) (lf 7822239238048180518958) (lf 7852204053) (lf 7852204053)) (node (lf 51133398294557) (lf 108864469516336) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 7453313345080875483148) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069837) (lf 1135039060579942512) (lf 8117513257211776352326) (lf 51129237069837)) (node (lf 1024061) (lf 9298167936022699835476) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 1004411581708681284) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 6936804515414115024916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 1044938474622779428) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 1008906378532012056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12322920488879339946054) (lf 1099000914021089292) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040714415) (lf 828737101985251336) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 117658683621400) (lf 9002920928561263624234) (lf 13624369291)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 115455096930340) (lf 14832803989) (lf 14832803989)) (node (lf 17248886969) (lf 9002956938666584981512) (lf 17248886969) (lf 17248886969))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 8560136028093227171896) (lf 46731190542357)) (node (lf 100617327796375) (lf 8265105211006091182126) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766869) (lf 860290894866645042) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 9002902897670079692812) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730843) (lf 6420223621556246741008) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441222253529727008) (lf 122604673597448) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1876165) (lf 1004413780866187334) (lf 1876165) (lf 1876165)) (node (lf 3506479) (lf 7453367392674450538516) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1098993765584617508) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1008923970718318616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107815056) (lf 860290892853379092) (lf 16107815056) (lf 16107815056)) (node (lf 1990771) (lf 7305676339897124077576) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 954870333855924252) (lf 891816085010481200) (lf 1171471)) (node (lf 3288719377) (lf 9297978760649094119464) (lf 3288719377) (lf 3288719377)) (node (lf 14430036119) (lf 1004406082137194534) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 747674506507878412) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 131952334995528) (lf 8560280143281303289912) (lf 12282159251)) (node (lf 3825541145) (lf 1080966172667084858) (lf 3825541145) (lf 3825541145)) (node (lf 778319) (lf 1004406083345154104) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 909808493555646484) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 9297942718657935556624) (lf 270363) (lf 270363)) (node (lf 6778691653) (lf 1004413776705437704) (lf 6778691653) (lf 6778691653)) (node (lf 1908841) (lf 1044957722653294666) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 9002956945263654748180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 819744752043212816) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 57728185999397) (lf 6862972507520915324956) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410819158163) (lf 1004423673115541524) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 7305712368694143107080) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 963877533915988008) (lf 1044946171204288560) (lf 1187857)) (node (lf 8929061901273685835922) (lf 8855364989270316662824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 1004410480452206634) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050845) (lf 801717702841729036) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959660571) (lf 1080980471888609364) (lf 7453376426261984362564) (lf 3959660571)) (node (lf 138001260109995) (lf 1008923970718318664) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 1099000916973879352) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 9002776801278559600660) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 9298113855443775946768) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 747674510333100044) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1099005860212703327) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 882798990016725028) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1098976173398310948) (lf 1138821)) (node (lf 15100813457) (lf 954855485616750616) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 1004413776973873164) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 6789068426640514777096) (lf 7584211047) (lf 7584211047))) (node (node (lf 92368171745412) (lf 107212852920344) (lf 6936777505910978658346) (lf 92368171745412)) (node (lf 10994736881380117200906) (lf 7896134290838605381660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12544308438262509879316) (lf 103360468844580) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023669) (lf 8117450172732132589576) (lf 2023669) (lf 2023669))) (node (node (lf 5570453523) (lf 1135002774548742190) (lf 9002893911361545863218) (lf 5570453523)) (node (lf 7852040213) (lf 8855274920576303972398) (lf 7852040213) (lf 7852040213)) (node (lf 6510321749) (lf 122609103093808) (lf 6510321749) (lf 6510321749)) (node (lf 2056439) (lf 7231970430594467725324) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 79169669234704) (lf 9003056051943247773766) (lf 51131384569877)) (node (lf 16980091067) (lf 8855446081551400173658) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 945863686705791044) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 7748461254658811691028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 945863679390810148) (lf 2483101701)) (node (lf 96218610196615) (lf 116553870278680) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714443) (lf 860278798225293332) (lf 16040714443) (lf 16040714443)) (node (lf 70926084153393) (lf 909801896485879816) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1140957195) (lf 131952334995480) (lf 882803388063301680) (lf 1140957195)) (node (lf 11142328842871013425166) (lf 783718698971414568) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134705007206597) (lf 122610311200804) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 666609713080860684) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 1008913531397734458) (lf 7748515317645549535288) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 9298167915131978907694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890928797) (lf 891817741525762098) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056865) (lf 9002956940865608237068) (lf 1056865) (lf 1056865))) (node (node (lf 121506840682637) (lf 7822176171160722800656) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 860285394489851912) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 990900776048754758) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 9002893894868871446548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 828753594659766310) (lf 1543577607)) (node (lf 22542605918217) (lf 1080987063388209176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 801715503818473480) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 1080953531236483100) (lf 1098981670956531760) (lf 5301723143)) (node (lf 7583703081) (lf 8855274917277769089064) (lf 7583703081) (lf 7583703081)) (node (lf 1761493) (lf 1004413778718703654) (lf 1761493) (lf 1761493)) (node (lf 14020102025499227619420) (lf 846753699786424332) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905047) (lf 954876383787122766) (lf 8117450201319434911804) (lf 14429905047)) (node (lf 1531963) (lf 8265105217603160948794) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 891817741928415288) (lf 1827023) (lf 1827023)) (node (lf 3482023) (lf 1098959680723779604) (lf 3482023) (lf 3482023))) (node (node (lf 221207) (lf 7822257235954015617040) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 1004423672310235144) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807456308923179341512744) (lf 990907373118521426) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260741) (lf 91262686642212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 89619861930000) (lf 7453367402570055188518) (lf 1122313)) (node (lf 57727649128457) (lf 8855220867485170778140) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206034056162730178) (lf 1098983322371915796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549861) (lf 9002812823478508863496) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035172900632860393480) (lf 1080956280485314600) (lf 1044956066809086000) (lf 10035172900632860393480)) (node (lf 7852204083) (lf 8265096200508301541416) (lf 7852204083) (lf 7852204083)) (node (lf 138003407855771) (lf 1098983323848310826) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664395965) (lf 909804095509233676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 1008923977362178134) (lf 9002902928456405270596) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 1135039055815114824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843811) (lf 909830485197799484) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 882786895388868628) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 9298140877041540218896) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 105012756086796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925291) (lf 6124949611188743929864) (lf 1925291) (lf 1925291)) (node (lf 3359055) (lf 97859890708516) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 909828284765110308) (lf 1138823)) (node (lf 352291) (lf 1134999473395925016) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 990896930777956364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 7453151213295266594824) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 107214061027352) (lf 7453313361573549899818) (lf 5033271307)) (node (lf 12550758539) (lf 8265096193911231774748) (lf 12550758539) (lf 12550758539)) (node (lf 16443416787) (lf 122608700391460) (lf 16443416787) (lf 16443416787)) (node (lf 2023609) (lf 8117459179931387346952) (lf 2023609) (lf 2023609))) (node (node (lf 14161191059) (lf 100066497462326) (lf 9002920932959310135346) (lf 14161191059)) (node (lf 11437233557518980268054) (lf 1080959575597318190) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6510321693) (lf 120952655151152) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 7305793435686459179020) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 1134986279256260624) (lf 9003002015344788996178) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 860264503768612872) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 1044942878508122180) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 7231970434992514236436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 990900775847247908) (lf 4630618117)) (node (lf 127004935774343) (lf 138546787188760) (lf 127004935774343) (lf 127004935774343)) (node (lf 16040714383) (lf 105013292957716) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200722992) (lf 1098953083654012936) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 86321394720907) (lf 756694358065217564) (lf 846777889042399280) (lf 86321394720907)) (node (lf 131403384938639) (lf 8264925063722461151272) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 134153237332004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 6936642381429482881036) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558702747794) (lf 1135014320964337722) (lf 7748524324844804292664) (lf 116558702747794)) (node (lf 1515577) (lf 963870381587365942) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 1004418177570586674) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105585) (lf 747678904554389524) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730837) (lf 9297915697060171284496) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 882810539452432392) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1098987168514957382) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 8560181044298291658772) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617434119) (lf 89619861536784) (lf 1098969576328527910) (lf 2617434119)) (node (lf 57727649128487) (lf 756690504137375772) (lf 57727649128487) (lf 57727649128487)) (node (lf 63227757748243) (lf 909832138022010900) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 891787497708060680) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 783718705078321192) (lf 990899676335603760) (lf 11745239183)) (node (lf 3959873587) (lf 963862685005971496) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1044926379995160614) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675216444) (lf 990868890009763852) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338296188937) (lf 1008919579315667022) (lf 8560181066288524214332) (lf 31338296188937)) (node (lf 11585104750433446281242) (lf 1008919572671742024) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12987084341976450695200) (lf 909828286174543928) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195149) (lf 7453232284685629177876) (lf 3195149) (lf 3195149))) (node (node (lf 1319067) (lf 963849490866438160) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 1098953083654496264) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145191) (lf 1099000918718709842) (lf 16175145191) (lf 16175145191)) (node (lf 3211591) (lf 882796790993436708) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666230281) (lf 954852740864573456) (lf 9002893904764476096550) (lf 22541666230281)) (node (lf 128104447402121) (lf 8264961085922410414108) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 105014769303588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 7748461248061741924360) (lf 2023543) (lf 2023543))) (node (node (lf 10035244966473436856328) (lf 837765199141748782) (lf 7231952437086679138354) (lf 10035244966473436856328)) (node (lf 3422855189) (lf 8855401018067335692328) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029609626) (lf 97862910623792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 6789203536828359393292) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 1080983768276009050) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 1548349) (lf 8043744299713359953998) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 990895278490615868) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1098959680723877908) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 756690501989793816) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 860288693293219852) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 6936606350433440595976) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 108856349163556) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 828760191729549348) (lf 155653)) (node (lf 270361) (lf 1080949679992307736) (lf 270361) (lf 270361)) (node (lf 1477237857281687560) (lf 882782499154460684) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16980517093) (lf 8559919828922833928200) (lf 16980517093) (lf 16980517093))) (node (node (lf 79791760605864921497911300) (lf 981891930814890000) (lf 9002920926362240368678) (lf 79791760605864921497911300)) (node (lf 1044936279962468488) (lf 954848888547246108) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 14965669924) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023607) (lf 7305757404690416893960) (lf 2023607) (lf 2023607))) (node (node (lf 9731940489) (lf 954858789453594670) (lf 7453331380370105925682) (lf 9731940489)) (node (lf 7852236857) (lf 8855446054063609479208) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057755) (lf 107764957872176) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 6936804511016068513804) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 1135030262339436640) (lf 9003056050843736145988) (lf 1286173)) (node (lf 8389107771) (lf 8265123246295321624660) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 1099000917242314812) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 7748434233061047418900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3162467) (lf 882808885621522468) (lf 1335435)) (node (lf 1368103) (lf 1135002771930857496) (lf 1368103) (lf 1368103)) (node (lf 182525104832524) (lf 1044957718492545036) (lf 182525104832524) (lf 182525104832524)) (node (lf 16040943791) (lf 747672307484622856) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 13086818328) (lf 8560172049193664806954) (lf 11476787339)) (node (lf 1400973) (lf 8855419025868775440412) (lf 1400973) (lf 1400973)) (node (lf 134704470319253) (lf 111057050353700) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443580601) (lf 9002920909869565952008) (lf 16443580601) (lf 16443580601))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 7231970454783723536440) (lf 14161436819)) (node (lf 135802102669491) (lf 8265096203806836424750) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 134148203995184) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 7453376395475658784780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 8264843985735028801552) (lf 103914386186389) (lf 103914386186389)) (node (lf 8657510449) (lf 1004384089891045384) (lf 8657510449) (lf 8657510449)) (node (lf 16443580645) (lf 1099000917779185732) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 8560136008302017871892) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 1044946171204288548) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 1008922871206674456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16175079569) (lf 1004400583371014164) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 8560036922513145774088) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 837759151358033948) (lf 1044936275599491120) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 7896026211044618059816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 1004400584578973734) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 8117234002149041668108) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 119859854393416) (lf 9002920936257845018680) (lf 3691192343)) (node (lf 3825655833) (lf 9298167919530025418806) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 1098983324385181746) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 846758097832935444) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 7895990169053459496976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5704851525) (lf 1004411577682149384) (lf 5704851525) (lf 5704851525)) (node (lf 16577781927) (lf 1004423676739420234) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 9002920916466635718676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 878294295977984016) (lf 6936804525309719674918) (lf 13355786375)) (node (lf 26940786647049) (lf 8264898035527627112476) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020456222074355730) (lf 1004418175557320724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 1098953083654111240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 107213658587176) (lf 1044943972181000240) (lf 13892706439)) (node (lf 1089973376620322978) (lf 7822347321140702724136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 860288695306485802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598973) (lf 8560036924712169029644) (lf 16980598973) (lf 16980598973))) (node (node (lf 10330428900450345598984) (lf 1008922875703066708) (lf 8560280145480326545468) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 1008922871206674504) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843361) (lf 1044940129259290680) (lf 1843361) (lf 1843361)) (node (lf 3522833) (lf 6936741465019331723284) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 7822347307946563190800) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 105012755988492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 1098999263142862940) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424585) (lf 801734195516096548) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 909824986230177828) (lf 155659)) (node (lf 794657) (lf 837761893560287256) (lf 794657) (lf 794657)) (node (lf 5302214667) (lf 1004411577950584844) (lf 5302214667) (lf 5302214667)) (node (lf 138554573144292) (lf 6272559592575707807752) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 756683911430455428) (lf 1080971122617221136) (lf 846770192460939306) (lf 756683911430455428)) (node (lf 58827026554891) (lf 1080949679992668188) (lf 58827026554891) (lf 58827026554891)) (node (lf 51132995510293) (lf 101161445556260) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 9002857859474782650376) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1008913530592428078) (lf 7453367409167124955186) (lf 1204243)) (node (lf 4093943829) (lf 8855256906177794457646) (lf 4093943829) (lf 4093943829)) (node (lf 8389369947) (lf 108858027065392) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 8117396131735627300876) (lf 2105583) (lf 2105583))) (node (node (lf 18143888187405) (lf 702640708586242064) (lf 9002956972751445442630) (lf 18143888187405)) (node (lf 8389107741) (lf 9298239993616737894484) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 909834889686761540) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 7231952420594004721684) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1098981670956531748) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1080963973643681816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 105013292859412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 846751500763168776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 117660831105048) (lf 9003056036550084984874) (lf 13624500363)) (node (lf 26941189349415) (lf 9298239962830412316700) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416773) (lf 122609640030244) (lf 16443416773) (lf 16443416773)) (node (lf 2105529) (lf 8560280116893024223240) (lf 2105529) (lf 2105529))) (node (node (lf 5704458261) (lf 107214866546746) (lf 9002857885863061717048) (lf 5704458261)) (node (lf 135801968418983) (lf 8855401021365870575662) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 1004406082942500914) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056893) (lf 8560199054298754662412) (lf 1056893) (lf 1056893))) (node (node (lf 88521223348365) (lf 6715371526736136437776) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253529661472) (lf 1004393985495842824) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16443547845) (lf 945864779774967878) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 7748515297854340235284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 1044956066809085988) (lf 13221666949)) (node (lf 1384489) (lf 1135024762163740696) (lf 1384489) (lf 1384489)) (node (lf 131956429406352) (lf 1004406080929234964) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679251) (lf 8117333079141820743688) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 981874339434151964) (lf 909830483788398640) (lf 3154255887)) (node (lf 7583703087) (lf 837761894499958824) (lf 7583703087) (lf 7583703087)) (node (lf 16577650839) (lf 882796792805621798) (lf 16577650839) (lf 16577650839)) (node (lf 9298289549712696230074) (lf 76969035464716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 131954482479176) (lf 9003002001051137835064) (lf 14429642899)) (node (lf 3825541145) (lf 1135009369000837178) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 882810542673657912) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 945837291111481364) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 819734301850910736) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 945830694914506760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 1098989372571549770) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 8560280123490093989908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 57727112224777) (lf 783712101901647900) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 1044940126843371540) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549875) (lf 7748434226463977652232) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854093) (lf 981877088682983464) (lf 1098989367538040880) (lf 26939175854093)) (node (lf 4094107699) (lf 9298086847040151207976) (lf 4094107699) (lf 4094107699)) (node (lf 138003542139035) (lf 909820589593149482) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050813) (lf 828739301008605196) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107144219) (lf 1135023667417153620) (lf 7748524331441874059332) (lf 6107144219)) (node (lf 138001260109979) (lf 1008926169741606984) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 882810542942093372) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 801722100888240148) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 8265105194513416765456) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 1004393985764278284) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958123) (lf 1099005867393450088) (lf 1958123) (lf 1958123)) (node (lf 3244363) (lf 909820588183601188) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 846777889042399268) (lf 1204357)) (node (lf 123156108116112) (lf 981877083783626776) (lf 123156108116112) (lf 123156108116112)) (node (lf 1053962173398212802) (lf 945860934504169484) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 6936642379230459625480) (lf 7584211023) (lf 7584211023))) (node (node (lf 92368641532038) (lf 92369915805720) (lf 7231925411090868355114) (lf 92368641532038)) (node (lf 12550791339) (lf 8265069172313467502620) (lf 12550791339) (lf 12550791339)) (node (lf 12544308438262509764628) (lf 122608163455012) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896633) (lf 8560172030501967134728) (lf 16577896633) (lf 16577896633))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 8117459203021131530290) (lf 10134659219)) (node (lf 1499191) (lf 954858784151896110) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 115455096930352) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 8117414146134136815628) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 954842291477086224) (lf 9002956974950468698186) (lf 51131384569869)) (node (lf 139100906021021) (lf 9298167939321234718810) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 945863680263340100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8117396136133673811988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 990899676335603748) (lf 4630585349)) (node (lf 127005338443943) (lf 119852807815192) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197967) (lf 1004393986301149204) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723048) (lf 945830694041714696) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140957189) (lf 131954482479128) (lf 990889780730806320) (lf 1140957189)) (node (lf 11142328842320922066958) (lf 7600842277067709333544) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121510330671253) (lf 127556167467044) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615707) (lf 6272559594774731063308) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525670533) (lf 1080966176089964602) (lf 8117450199120411656248) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 9298239972726016966702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 1004411580500721714) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105597) (lf 8560280119092047478796) (lf 2105597) (lf 2105597))) (node (node (lf 121508719763613) (lf 7895963147455695224848) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 860288693024784392) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004423676470984774) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 7453376399873705295892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 846767993437683750) (lf 2617319431)) (node (lf 57727112241189) (lf 1135030259721961496) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 891817739512496148) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 828737101985349640) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 1080971123422527516) (lf 891820483057057840) (lf 5301985295)) (node (lf 7583703057) (lf 9297996775047603634216) (lf 7583703057) (lf 7583703057)) (node (lf 1843415) (lf 1004418176765280294) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227619388) (lf 882782497342259212) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 963870385950048390) (lf 963883583041880142) (lf 8560172059089269456956) (lf 963870385950048390)) (node (lf 33539064487979) (lf 9298167921729048674362) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 891813887665029176) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 6789149498030877360148) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 8855274904083629555728) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 1044940126038065160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282128667113555558440) (lf 1044950569250971730) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293509) (lf 801731996492808228) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666164743) (lf 107212047974416) (lf 7748515307749944885286) (lf 22541666164743)) (node (lf 57728185999369) (lf 9297942725255005323292) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043744303020015894674) (lf 1099000914557960212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 6936804508817045258248) (lf 16980549845) (lf 16980549845))) (node (node (lf 10035244958226898321416) (lf 1080971124227833896) (lf 1098999263142838320) (lf 10035244958226898321416)) (node (lf 4094058533) (lf 8855392010868080934952) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956933029675210) (lf 1098971775352168490) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980353213) (lf 990868890009862156) (lf 16980353213) (lf 16980353213))) (node (node (lf 12550643867) (lf 1080981571400237142) (lf 8117477227315245695044) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 8265096221399022469198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 945859282216828988) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 909808493555744788) (lf 3391773) (lf 3391773))) (node (node (lf 1826959) (lf 8855446040869469945872) (lf 1826959) (lf 1826959)) (node (lf 1035941177349128326) (lf 76972189679628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 630578717843881992) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 101158828245028) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 945857082320945188) (lf 1204359)) (node (lf 1368227) (lf 95662343831576) (lf 1368227) (lf 1368227)) (node (lf 6241738821) (lf 990868890211549196) (lf 6241738821) (lf 6241738821)) (node (lf 16175194343) (lf 7748299118475156291592) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 100066497314840) (lf 8117396148228301717546) (lf 5033517067)) (node (lf 15772115115) (lf 8855392004271011168284) (lf 15772115115) (lf 15772115115)) (node (lf 14295916693) (lf 108864469516324) (lf 14295916693) (lf 14295916693)) (node (lf 17248985321) (lf 9002902895471056437256) (lf 17248985321) (lf 17248985321))) (node (node (lf 12013723795) (lf 107214598111286) (lf 9002956961756329164850) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 1135002771931070510) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057693) (lf 122610311200816) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 7748515293456293724172) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 6198808649475800924176) (lf 9003056058540317540434) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 630578720997998600) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1044942872669577284) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7305757411287486660628) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 1044943972181000228) (lf 2483200005)) (node (lf 100617059360903) (lf 954876376337989656) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 81370236190740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209264) (lf 747672308155727880) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9731940491) (lf 783715955829489692) (lf 882806686598234160) (lf 9731940491)) (node (lf 855780147877691534) (lf 8855220874082240544808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 134148203995172) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558232961156) (lf 113262784528456) (lf 8117459206319666413624) (lf 116558232961156)) (node (lf 466999) (lf 1008906378532159542) (lf 466999) (lf 466999)) (node (lf 9298167940976811344028) (lf 990896933328093234) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105569) (lf 765693303332306964) (lf 2105569) (lf 2105569))) (node (node (lf 121508719730829) (lf 6715398548333900709904) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 882780300131205128) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1099000917913403462) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 9002902902068126203924) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 107212047581200) (lf 6789203551122010554406) (lf 4765048839)) (node (lf 31338833174537) (lf 7600815248872875294748) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 909808494965243924) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 909801896485978120) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 878297596123529256) (lf 1044942872669356080) (lf 13892722831)) (node (lf 133603213631667) (lf 981877083783888936) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 1044957720237375526) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498824769596) (lf 1044912086343516172) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 84626873552489231146975240) (lf 1080977171206242382) (lf 9002902924058358759484) (lf 84626873552489231146975240)) (node (lf 11585104750433446215706) (lf 1080977167783411784) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1585337444088922144) (lf 1004418177973239864) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293453) (lf 7748380189865518874644) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 981863889644355600) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 1099000913752653832) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 1044956072647655516) (lf 15638257833) (lf 15638257833)) (node (lf 3227975) (lf 909818389160312868) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 954870333050617872) (lf 8117459196424061763622) (lf 40133852274697)) (node (lf 128105521160329) (lf 9297978754052024352796) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 93464864047140) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8117396129536604045320) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 878304193596047406) (lf 8117396152626348228658) (lf 79724190736521)) (node (lf 7852154917) (lf 9298122875837170237480) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956382669815962) (lf 105015708942384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 6936777489418304241676) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 1080983770423492698) (lf 8560235113882099269700) (lf 12550627467)) (node (lf 499771) (lf 9298122896727891165262) (lf 499771) (lf 499771)) (node (lf 1990885) (lf 1004423675799896124) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 6789203541226405904404) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 819740897712504856) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 828739303625916428) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 7231754255613330292744) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 111055640854564) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 286725) (lf 3293523) (lf 846774590507466788) (lf 286725)) (node (lf 6509830169) (lf 1134992876326060056) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1004410478438940684) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 9002641686692668473352) (lf 1974501) (lf 1974501))) (node (node (lf 79791760605869319544422404) (lf 1008895936393117712) (lf 9002956955159259398182) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 963856087936204828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 46734814781461) (lf 105015306240036) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 7453331357280361742344) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 954870335063883822) (lf 8117414167024857743410) (lf 10805715085)) (node (lf 3825508373) (lf 9298167911833444024360) (lf 3825508373) (lf 3825508373)) (node (lf 53332555816989) (lf 107758515421232) (lf 53332555816989) (lf 53332555816989)) (node (lf 14093889000144529899614) (lf 7231952416195958210572) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 15944730714125) (lf 1135030264486920288) (lf 8117477228414757322822) (lf 15944730714125)) (node (lf 68723570860061) (lf 9298140914424935563348) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 891820491177246788) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 8560090972305744085012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3195235) (lf 909830483788398628) (lf 1335443)) (node (lf 30239724216359) (lf 100060390408216) (lf 30239724216359) (lf 30239724216359)) (node (lf 182525104783372) (lf 1098983321835044876) (lf 182525104783372) (lf 182525104783372)) (node (lf 16040911055) (lf 74770012209160) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 113262784528408) (lf 8560181056392919564330) (lf 13624270987)) (node (lf 1548429) (lf 9298140883638609985564) (lf 1548429) (lf 1548429)) (node (lf 14832804037) (lf 122609103093796) (lf 14832804037) (lf 14832804037)) (node (lf 2007225) (lf 8117513223126915891208) (lf 2007225) (lf 2007225))) (node (node (lf 1220629) (lf 1080971125167358006) (lf 7305757431078695960632) (lf 1220629)) (node (lf 101717107859607) (lf 8855392014166615818286) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 134155384815664) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 8117459182130410602508) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 8855139796094808195088) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441184869865881632) (lf 105012487553032) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638241477) (lf 909835989198389318) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 9002857866071852417044) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 1098989367538040868) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 1080980466318344216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107962574) (lf 860288693830090772) (lf 16107962574) (lf 16107962574)) (node (lf 1974505) (lf 9002758780282980319240) (lf 1974505) (lf 1974505))) (node (node (lf 10537246853) (lf 89620667236380) (lf 1098979471933243440) (lf 10537246853)) (node (lf 3288719401) (lf 8264961092519480180776) (lf 3288719401) (lf 3288719401)) (node (lf 14430134423) (lf 860288695038050342) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 8559955859918876213260) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 123156241842248) (lf 8117513249515194957880) (lf 5838675991)) (node (lf 466985) (lf 954865381221662778) (lf 466985) (lf 466985)) (node (lf 778331) (lf 1099000916571226162) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 882786895388770324) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 8264925050528321617936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6778593349) (lf 909832137216704520) (lf 6778593349) (lf 6778593349)) (node (lf 15503777959) (lf 1044946177043005514) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 8117513229723985657876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 57727649128485) (lf 8855193845887406506012) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605092925651) (lf 990896931314827284) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 6789203534629336137736) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 927848736896958504) (lf 1098987168514752560) (lf 13892968591)) (node (lf 1089971177395601554) (lf 8043708250025619996712) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050869) (lf 9002758782482003574796) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330428900450345582600) (lf 1008922877850550356) (lf 9003002003250161090620) (lf 10330428900450345582600)) (node (lf 138001394393243) (lf 1080980466318344264) (lf 138001394393243) (lf 138001394393243)) (node (lf 843877) (lf 1044936275599810616) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 7231889370199221420052) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 8265069165716397735952) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 76972189581324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1099000919389798492) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 828755793682972708) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 990889780730806308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 92363808899096) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 909832137485139980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 666607514862911496) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 1134996725959720976) (lf 1098971775351783466) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 1134992876326420508) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045589) (lf 122607894986788) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 1080959579020197934) (lf 8117450195821876772914) (lf 3422724115)) (node (lf 7852236837) (lf 7822257252446690033710) (lf 7852236837) (lf 7852236837)) (node (lf 6241869853) (lf 111063492804656) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 8560117989505461846028) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 756683904919994384) (lf 8560280150977884684358) (lf 33537050976269)) (node (lf 8389107741) (lf 8265123247394833252438) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 909834883244310596) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 7305739396888977145876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3211625) (lf 891820483057057828) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1135007169977434136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 81370236092436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 882780298319003656) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 119859854393368) (lf 828760191729549360) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 6715398561528040243240) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295802005) (lf 120959097602084) (lf 14295802005) (lf 14295802005)) (node (lf 1908921) (lf 9003001974662858768392) (lf 1908921) (lf 1908921))) (node (node (lf 5704491029) (lf 954870335869190202) (lf 7305793459875714990136) (lf 5704491029)) (node (lf 135801968320663) (lf 8265123225404600696878) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766813) (lf 882810542271004722) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 9002920912068589207564) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 6862945479326081286160) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441222253261226016) (lf 105012487651336) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 8117450179329202356244) (lf 3309873) (lf 3309873)))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 1098999263142838308) (lf 882786900221427845)) (node (lf 26940786663461) (lf 1008926169741606936) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429406352) (lf 882810540257738772) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679219) (lf 8560054936911655288840) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 990895278289027120) (lf 5301739535)) (node (lf 62125695688721) (lf 7600896320263237877800) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 1004410480183771174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 801717702841630732) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 138549404860488) (lf 7305793462074738245692) (lf 12282159239)) (node (lf 12416639145) (lf 7896134307331279798330) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 882806688410271800) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 990873288056274964) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 8855256889685120040976) (lf 270351) (lf 270351)) (node (lf 125358554259650) (lf 990896930509520904) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282160193960349040712) (lf 1098989367538212938) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 9003001981259928535060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 8560136018197622521894) (lf 13356032135)) (node (lf 31339370061833) (lf 7822203199355556839452) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 1044916484390510612) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662549) (lf 8117369107938839773192) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854089) (lf 1008898686447255592) (lf 990907372917112880) (lf 26939175854089)) (node (lf 3825623077) (lf 7896161319033439420456) (lf 3825623077) (lf 3825623077)) (node (lf 138003407855819) (lf 945849386612178986) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980549853) (lf 846753699786522636) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107389979) (lf 981902379597906006) (lf 8117459212916736180292) (lf 6107389979)) (node (lf 138001260044443) (lf 1080987063388209224) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 882808887433527356) (lf 942183) (lf 942183)) (node (lf 3473689) (lf 828743699055116308) (lf 3473689) (lf 3473689))) (node (node (lf 1564823) (lf 8855401004873196158992) (lf 1564823) (lf 1564823)) (node (lf 127007486173319) (lf 860280996711710732) (lf 127007486173319) (lf 127007486173319)) (node (lf 2056427) (lf 5460866824533992112136) (lf 2056427) (lf 2056427)) (node (lf 3342667) (lf 945849385739436068) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 882806686598234148) (lf 1335429)) (node (lf 303139) (lf 1008898681950502936) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 945832893937762316) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 7231790284410349322248) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368641532036) (lf 107213658325016) (lf 9002812842170206535722) (lf 92368641532036)) (node (lf 11745452171) (lf 9298086840443081441308) (lf 11745452171) (lf 11745452171)) (node (lf 14832804051) (lf 107764957872164) (lf 14832804051) (lf 14832804051)) (node (lf 2023657) (lf 9002893888271801679880) (lf 2023657) (lf 2023657))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 8560181060790966075442) (lf 10403094675)) (node (lf 31339772796967) (lf 963865983540854830) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 122609640030256) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 8560136003903971360780) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 1008885487810838544) (lf 8560280153176907939914) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 9298240000213807661152) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 990899676537126980) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8560117993903508357140) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1044942872669356068) (lf 1409392645)) (node (lf 100616656707719) (lf 123151745351704) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714439) (lf 860280997248581652) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323209264) (lf 990866690986508296) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1946296333) (lf 138549404860440) (lf 1044932977064558640) (lf 1946296333)) (node (lf 131403384971431) (lf 7822203205952626606120) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206549) (lf 127550328922148) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 666609713886167052) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 1080971125435793466) (lf 8560172056890246201400) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 8264979114614571089974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053717661) (lf 909832140035276850) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050865) (lf 9003001976861882023948) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386137229) (lf 8264898028930557345808) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 828737104602660872) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1044943972181205062) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 7748524305053594992660) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 891803990382477350) (lf 4764803079)) (node (lf 31339370061863) (lf 6420223628153316507676) (lf 31339370061863) (lf 31339370061863)) (node (lf 63227757764691) (lf 891794096455729172) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662547) (lf 846751500763267080) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 909834881834975280) (lf 9731956875)) (node (lf 11216124826914795094032) (lf 927833887450136616) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1843413) (lf 990883183862710310) (lf 1843413) (lf 1843413)) (node (lf 114852675792889672658288700) (lf 909804095509135372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143619751945) (lf 981897981551394894) (lf 9002893916859104002108) (lf 18143619751945)) (node (lf 32439015923739) (lf 9298239979323086733370) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585337444088922204) (lf 1004411580903374904) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293449) (lf 6936723450620822208532) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 927820693310603280) (lf 188431) (lf 188431)) (node (lf 1026937276495052932) (lf 1044909887320743944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960348811304) (lf 1098993770618060882) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342661) (lf 828753594659684388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666164741) (lf 927831143100301328) (lf 8117450189224807006246) (lf 22541666164741)) (node (lf 101716168335497) (lf 819740898920677404) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929188018558074372242) (lf 105014500835364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 7231952413996934955016) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035244966473436872716) (lf 1134999476013858856) (lf 1099005860212703280) (lf 10035244966473436872716)) (node (lf 4094058517) (lf 9298113868637915480104) (lf 4094058517) (lf 4094058517)) (node (lf 8191345281055680184474) (lf 1099000916034355242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 1044912086343614476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698127515) (lf 1135024766928781398) (lf 8560199085085080240196) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 8855392031758801862734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 1004418178241675324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 945837291111579668) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627507527822) (lf 9298167898639304491024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 122604942131212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 6567671468958578475016) (lf 16040943787) (lf 16040943787)) (node (lf 3440975) (lf 103358119936036) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 990893079265738788) (lf 1335431)) (node (lf 1400995) (lf 954858784151683096) (lf 1400995) (lf 1400995)) (node (lf 5033730061) (lf 1004423672578670604) (lf 5033730061) (lf 5033730061)) (node (lf 16175194319) (lf 8117233999950018412552) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 107214597963800) (lf 9002839863767970807850) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 9298113862040845713436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785989) (lf 108858027065380) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105589) (lf 7748542312855034740744) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 954870335600754742) (lf 8560280139982768406578) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 7822347324439237607470) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8389369941) (lf 127556167467056) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 8117450174931155845132) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 6420169578360718196752) (lf 9003056064037875679324) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 1004379691844468744) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1044957722250641476) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 7453331363877431509012) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 1098987168514752548) (lf 4630683653)) (node (lf 127005875364007) (lf 1008919572671741976) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079631) (lf 122605479002132) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200673840) (lf 6789149491433807593480) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 10537246859) (lf 878297595318222876) (lf 891813885987192880) (lf 10537246859)) (node (lf 1071961176664260774) (lf 9297942731852075089960) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 134155384815652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 7305577262904345001996) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848892909928580) (lf 116559171977288) (lf 8560181064089500958776) (lf 954848892909928580)) (node (lf 3825655849) (lf 1080963973643829302) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520860) (lf 990889780932476978) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952545) (lf 81367081975828) (lf 17248952545) (lf 17248952545))) (node (node (lf 6936696433977169445004) (lf 6862972500923845558288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 1004410478170505224) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 945866978798223434) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 7748542319452104507412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 6936777503711955402790) (lf 9597689991)) (node (lf 57728185999399) (lf 7822176177757792567324) (lf 57728185999399) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 1004413777510744084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 945830694041813000) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 819747502097350696) (lf 1098986069003108400) (lf 11745222795)) (node (lf 133602945163411) (lf 1008898681950765096) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278171) (lf 1098983323579875366) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599029) (lf 1098955282677268492) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330320810210796666888) (lf 1080977173353726030) (lf 8117477222917199183932) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 1135020364117164104) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 990896933730746424) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 8117315071340380995604) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 1008885487811231760) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 860268902083624972) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175145189) (lf 1044956066809110620) (lf 16175145189) (lf 16175145189)) (node (lf 3293511) (lf 990883183660941348) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926016521) (lf 963859940119330832) (lf 8560181054193896308774) (lf 40134926016521)) (node (lf 101166412513416) (lf 8264979100320919928860) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995625029) (lf 122606955348004) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023667) (lf 8560117987306438590472) (lf 2023667) (lf 2023667))) (node (node (lf 9731956877) (lf 95668450951214) (lf 8560118010396182773810) (lf 9731956877)) (node (lf 7852154901) (lf 8265123222106065813544) (lf 7852154901) (lf 7852154901)) (node (lf 1810525) (lf 101161445556272) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 7231925394598193938444) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 9002956971651933814852) (lf 14698111115)) (node (lf 4094124061) (lf 9298167932724164952142) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 1044940129527726140) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 6936777493816350752788) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 954848888546885656) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 860290892316508172) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517099) (lf 7305541231908302716936) (lf 16980517099) (lf 16980517099)) (node (lf 3162451) (lf 120952453464100) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 548869) (lf 3342675) (lf 882803388063301668) (lf 548869)) (node (lf 270353) (lf 783718697226534936) (lf 270353) (lf 270353)) (node (lf 6107553867) (lf 891817738975625228) (lf 6107553867) (lf 6107553867)) (node (lf 2072817) (lf 666607514057605128) (lf 2072817) (lf 2072817))) (node (node (lf 92918464454791) (lf 1008913528579162128) (lf 8560280133385698639910) (lf 92918464454791)) (node (lf 127555698237576) (lf 981870486714122268) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135158293) (lf 122607492284452) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 8117414143935113560072) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715081) (lf 981880387217866798) (lf 8560136024794692288562) (lf 10805715081)) (node (lf 7852204069) (lf 9298239969427482083368) (lf 7852204069) (lf 7852204069)) (node (lf 6241869909) (lf 122608700391472) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 7305739392490930634764) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025429) (lf 1135039058432458864) (lf 8560199086184591867974) (lf 33537051025429)) (node (lf 499741) (lf 8855446078252865290324) (lf 499741) (lf 499741)) (node (lf 1892515) (lf 891820484734795844) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 9002812830075578630164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3309923) (lf 990895278289027108) (lf 1597587)) (node (lf 56627600613383) (lf 954863182198259736) (lf 56627600613383) (lf 56627600613383)) (node (lf 1695823) (lf 1098955282677751820) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 801715503818375176) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 116561319460888) (lf 8560199070791429079082) (lf 11476885643)) (node (lf 12617859212) (lf 8855446047466539712540) (lf 12617859212) (lf 12617859212)) (node (lf 16443482325) (lf 115461539381284) (lf 16443482325) (lf 16443482325)) (node (lf 2105577) (lf 8560235080896750436360) (lf 2105577) (lf 2105577))) (node (node (lf 1946361877) (lf 1135007172595253302) (lf 8117414170323392626744) (lf 1946361877)) (node (lf 135802102669479) (lf 9298113871936450363438) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 1004403883919212594) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 8560181039900245147660) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 9297861653864642740240) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441222253529727024) (lf 74773166325768) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 2007269) (lf 909835982755938374) (lf 2007269) (lf 2007269)) (node (lf 3440943) (lf 7305793440084505690132) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 990907372917112868) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 1135023662652096536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15034073232) (lf 1004403881905946644) (lf 15034073232) (lf 15034073232)) (node (lf 2105585) (lf 7231889363602151653384) (lf 2105585) (lf 2105585))) (node (node (lf 702640716170477700) (lf 107212853280796) (lf 882808885621522480) (lf 702640716170477700)) (node (lf 26941189333009) (lf 8855256902879259574312) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650887) (lf 1004403883113906214) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 9002677717688710758412) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 123158389325896) (lf 9002956965054864048184) (lf 5838921751)) (node (lf 466969) (lf 1008908577555415098) (lf 466969) (lf 466969)) (node (lf 778327) (lf 860290895269298232) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 891794094777729044) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615890572) (lf 8855220860888101011472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4899512325) (lf 909801897895477256) (lf 4899512325) (lf 4899512325)) (node (lf 9076870068535266164902) (lf 1044946171204460618) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 8560235087493820203028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 7305739406784581795878) (lf 13355835527)) (node (lf 31338833158153) (lf 9297915703657241051164) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361361107) (lf 990873288258060308) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566549) (lf 6936777487219280986120) (lf 8389566549) (lf 8389566549))) (node (node (lf 7600842263877932630150) (lf 954870334661230632) (lf 990902974870536240) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 8265069178910537269288) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 882798991828877354) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 9002776796880513089548) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 1080980469741125716) (lf 9003056046445689634876) (lf 1269787)) (node (lf 102816351084699) (lf 1135023662652096584) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 1098983324787834936) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 7453250299084138692628) (lf 3375385) (lf 3375385))) (node (node (lf 1564827) (lf 8855391997673941401616) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 122604942032908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 1099005865245966440) (lf 7449960491) (lf 7449960491)) (node (lf 3162443) (lf 846770192460890148) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1044932977064558628) (lf 1106053)) (node (lf 15100813469) (lf 927833887449874456) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 909804096918732812) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 6567707497755597504520) (lf 7584211051) (lf 7584211051))) (node (node (lf 756683911430455428) (lf 89620666875928) (lf 6789203553321033809962) (lf 756683911430455428)) (node (lf 10994736874783047434250) (lf 7822347314543632957468) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135043605) (lf 105015977410596) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896681) (lf 7748515291257270468616) (lf 16577896681) (lf 16577896681))) (node (node (lf 5570207763) (lf 1080971124630487086) (lf 8560172053591711318066) (lf 5570207763)) (node (lf 7852236821) (lf 8264979110216524578862) (lf 7852236821) (lf 7852236821)) (node (lf 68725718605853) (lf 111057050353712) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 9002839847275296391180) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 783705503086870544) (lf 9003002008747719229510) (lf 51129237020685)) (node (lf 12685107357) (lf 9298167937122211463254) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 1004413780731969604) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 7453313349478921994260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 909834881834975268) (lf 1409359877)) (node (lf 100617059377319) (lf 1008908577555300376) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198023) (lf 122605478903828) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 891787497707962376) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 123158389325848) (lf 846774590507466800) (lf 1155085)) (node (lf 11142328842871013457934) (lf 6862972514117985091624) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443416725) (lf 120952655151140) (lf 16443416725) (lf 16443416725)) (node (lf 1153056760913526968) (lf 9003056017858387312648) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 83418980732527781374738436) (lf 1008908582051905594) (lf 7453367412465659838520) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 8855446057362144362542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218709) (lf 882803389875388466) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056881) (lf 8117513225325939146764) (lf 1056881) (lf 1056881))) (node (node (lf 121506840682645) (lf 756683907067609104) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 74773166424072) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 990900782491205702) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 8560172037099036901396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1099005860212703268) (lf 1105927)) (node (lf 31338833174565) (lf 1135026961187029016) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107962512) (lf 882786897200971796) (lf 16107962512) (lf 16107962512)) (node (lf 7718199347) (lf 9002776794681489833992) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 1008913529384468508) (lf 1044938474622779440) (lf 5301723147)) (node (lf 3288670225) (lf 7822257249148155150376) (lf 3288670225) (lf 3288670225)) (node (lf 15101255893) (lf 1004411579695415334) (lf 15101255893) (lf 15101255893)) (node (lf 68727329235005) (lf 828739301008506892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 138551552344136) (lf 7453367414664683094076) (lf 14429642887)) (node (lf 12416630952) (lf 8265069188806141919290) (lf 12416630952) (lf 12416630952)) (node (lf 1827031) (lf 1004410481391730744) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 1044916484390027284) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 837748700360425488) (lf 778273) (lf 778273)) (node (lf 116561454579844) (lf 990866691188293640) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282160193960349040680) (lf 1099000918181838922) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 9003056024455457079316) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 878304191582781456) (lf 7305793449980110340134) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 8264925057125391384604) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361344659) (lf 1044957719029415956) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 8560090965708674318344) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175837705) (lf 1008913530189774888) (lf 1098993765584617520) (lf 26939175837705)) (node (lf 3825623061) (lf 8043735271623384268840) (lf 3825623061) (lf 3825623061)) (node (lf 120410684874907) (lf 990896932791222314) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980549821) (lf 882782497342357516) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537361555) (lf 1008923975214694486) (lf 8560181070686570725444) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 1135030259721961544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843843) (lf 1004411581171810364) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 846758097833033748) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 8265123208911926280208) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 765688908842614796) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925323) (lf 630578717038575624) (lf 1925323) (lf 1925323)) (node (lf 3391821) (lf 1098971775351734308) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 891813885987192868) (lf 1597573)) (node (lf 319523) (lf 1080956277062172696) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 1004418175020449804) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 7305577260705321746440) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 95668450738200) (lf 7231952432688632627242) (lf 2885787659)) (node (lf 15772016811) (lf 8043735265026314502172) (lf 15772016811) (lf 15772016811)) (node (lf 14295916741) (lf 107758515421220) (lf 14295916741) (lf 14295916741)) (node (lf 16577798329) (lf 7453376393276635529224) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013707411) (lf 878304194132918326) (lf 9002902918560800620594) (lf 12013707411)) (node (lf 65424633258007) (lf 1008901980485648430) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 120959097602096) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 9002857861673805905932) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 1080943082922508304) (lf 8560280157574954451026) (lf 85837127537679366701088780)) (node (lf 138551150198940) (lf 107764958093380) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 1004423676336767044) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 9002839851673342902292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 1098986069003108388) (lf 2483134469)) (node (lf 127005875314855) (lf 131948912115736) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165199) (lf 1004396185324437524) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792662138928) (lf 1044909887320260616) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9887580933094851559428) (lf 138551552344088) (lf 1098976173398310960) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 7895990182247599030312) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 127558314950692) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255135803) (lf 6789068428839538032652) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 1135009371618508858) (lf 9002893914660080746552) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 954863182198407222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520916) (lf 945860937054306354) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050849) (lf 9003056020057410568204) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572181645) (lf 8855193839290336739344) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 860290892048072712) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1098987173548294214) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8117459186528457113620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 13086818339) (lf 1044926379994775590) (lf 2617368583)) (node (lf 26940786663433) (lf 6862945485923151052828) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834460741651) (lf 1004411578487455764) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662515) (lf 882780298319101960) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 1135014318951071772) (lf 945863679390810160) (lf 9731956871)) (node (lf 1466419) (lf 954855485617012776) (lf 1466419) (lf 1466419)) (node (lf 15034138836) (lf 1004423674323501094) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227422780) (lf 945832893064970252) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31337759285257) (lf 1008919577168183374) (lf 8117459208518689669180) (lf 31337759285257)) (node (lf 11585104750433446281258) (lf 954876376337989704) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12987084341976450695200) (lf 909832140437930040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 7231871355800711905300) (lf 3326217) (lf 3326217))) (node (node (lf 10551960966120767406094) (lf 954842291477479440) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1630279) (lf 1098983321566609416) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 1098993765584724050) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3162439) (lf 846767993437601828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209157) (lf 927848735286345744) (lf 8560172046994641551398) (lf 40133852209157)) (node (lf 128105521160359) (lf 7822239228152575868956) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206032956583854226) (lf 122606686879780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135041812513980628) (lf 7305739390291907379208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035244966473436872712) (lf 878301994572759086) (lf 6936804531906789441586) (lf 10035244966473436872712)) (node (lf 7852236851) (lf 8265105207707556298792) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029675162) (lf 105015306240048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 1098955282677366796) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 1008926174237950042) (lf 9002920942854914785348) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9298113889528636407886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 990896933999181884) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 990873288056373268) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 860285394758287372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 6789032397843495747592) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 107756703318052) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1044936275599491108) (lf 1597575)) (node (lf 1466531) (lf 1008901980485435416) (lf 1466531) (lf 1466531)) (node (lf 6241738765) (lf 1044940126306500620) (lf 6241738765) (lf 6241738765)) (node (lf 16175194287) (lf 8559955857719852957704) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 107214866432024) (lf 7305793452179133595690) (lf 11476770955)) (node (lf 12684976269) (lf 8265105201110486532124) (lf 12684976269) (lf 12684976269)) (node (lf 134705007206611) (lf 122608834625572) (lf 134705007206611) (lf 134705007206611)) (node (lf 17248985273) (lf 8117477194329896861704) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013756563) (lf 981884785264377910) (lf 9003001997752602951730) (lf 12013756563)) (node (lf 101717107957927) (lf 7896161322331974303790) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 127550328922160) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 8560172032700990390284) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 702640711539064848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094107697) (lf 860268901815189512) (lf 4094107697) (lf 4094107697)) (node (lf 6778560549) (lf 1098986074036666436) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 7748479269057321205780) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 945866977925742628) (lf 4630814725)) (node (lf 127005875298439) (lf 1135020364117164056) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101190289) (lf 860285395295158292) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 6936723444023752441864) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720901) (lf 819744752848519196) (lf 909828284765110320) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 819747495990444072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 122606686961702) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 7453151215494289850380) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558702747780) (lf 116561319460936) (lf 9002902921859335503928) (lf 116558702747780)) (node (lf 3825655833) (lf 1135007169977581622) (lf 3825655833) (lf 3825655833)) (node (lf 1135028616763703452) (lf 1004423675128807474) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162371) (lf 801722100888141844) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 783705504831881232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 891817738707189768) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 990902981514461258) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 8117477200926966628372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 8560090982201348735014) (lf 10134560903)) (node (lf 57727112241161) (lf 7895963154052764991516) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 945860935041040404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 990866690986606600) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 878301994170105896) (lf 945864778902454320) (lf 13892706443)) (node (lf 133603213598867) (lf 1080956277062434856) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694811) (lf 1098969576328912934) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245789) (lf 7231871351402665394188) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345598996) (lf 963886881576763476) (lf 8560199080687033729084) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 963886874261880904) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821469) (lf 990893079467360312) (lf 17248821469) (lf 17248821469)) (node (lf 3457297) (lf 9002758786880050085908) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 1080943082922901520) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 666609717040283660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241449) (lf 1044957723861254236) (lf 15638241449) (lf 15638241449)) (node (lf 3342663) (lf 1044926379994693668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 963877532305375248) (lf 7748542329347709157414) (lf 40134926082057)) (node (lf 127555698237606) (lf 8855274910680699322396) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045651) (lf 12818186276) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023655) (lf 9002839845076273135624) (lf 2023655) (lf 2023655))) (node (node (lf 9731956873) (lf 107214061240366) (lf 9002839868166017318962) (lf 9731956873)) (node (lf 4094107685) (lf 8855419032465845207080) (lf 4094107685) (lf 4094107685)) (node (lf 53332555817045) (lf 122607894986800) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 8117369110137863028748) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 1080987066810892384) (lf 8560280149878373056580) (lf 14698373275)) (node (lf 8389107771) (lf 8265105231896812109908) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 1098983325056270396) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 7231925398996240449556) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 981870486713761816) (lf 6509830173) (lf 6509830173)) (node (lf 57729259970569) (lf 1004406080392364044) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974507) (lf 7453115184498247565320) (lf 1974507) (lf 1974507)) (node (lf 3195219) (lf 127550328537124) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p36494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471a8f0c04b23c10af61ce82bc85870e74161443b8aa210ea279c54d09e50f3e1dc83ce879b0ee41e64415877a1052209c3bd0825470610f91c086630e6c198433587360cd219bc39b066d11c61df847086ef0e641bb437187320dc21b7c39906dd091e10d82468487086c121424984360922170c21f05c10b9610f82e488f30efc23c4473877e11ca120c21b04810fd61dd83f4899b153c266432f87360cba199c39b06650ba610f82e885c7087c17142e7843e0b9a14ec21d05390fce1dd83f287df0eec1f743f187760fc220bc3bd082d10661de841888ef0efc23b44fb8a9a13ea27bc54d09ed13d62a684f489f3153427c51b9877a46e21fbc3bb07ed49f61df927ca42b087c90a51ff873647fa95fc04923bd12de02584b6a57b057c95dc8190ed721143b542bf8482091c2df82bea573046409e52b7807a0f2a95ac04b02691ec642287b0a51f05cc0de48418fa621027abcf57251d4ace2548094a563170c2dd86aea55f17f43018592a55b05f409c52ab8e460ae40fa43f780da17141fb52a981c2037401443cb87620f2a953c585003e0912952c5430e62155a937cf77219a06347795073a0e628341a18abea0e70d2c9374f5b8d7a14b437a4475877e11d27abcf571eb6123c8394f57890e120c7ab52a3873a036409f52a183fa0df40b48198a53f121c8bc529d891e121c8bd529b83fe20840cc877b8f961dea94cc20b25114a5e35f8370a4e749cc8188f45090240ca2adc5430ab50f4e02283d28c33186c30c8592a52b030c0e252939f9a4604242919888eb198423a529182e202f40de528f9ebe42142429078a51b31cc6ec84851b454a2e86e8f79090a43ba23ac12308e94a262a187310aae488c1d55287877a17ec2c9437387320dca3d1c7bd0f454a1608c8476a507005c00f808aa50349ec93fc061048d49f62a6854f08e149ee2e185bf0e4549e61498370a4ef0efc08c8474a4eb1afc1b95273a4e63d2c23e8f4ca4e7122c2429046a4e30efc23a526f86822892936c82f0eab204c3aa526b877616e41f95269843616ec121526781960ac21bac39906e949961cc86bf06e9498e0b981c285830e7416052618b2e174a92fc219012e0a3292ec2bd24b7189c3118592a4b3086404b8290a4af0ffc2cb83caa4ab1c9c36a52538432026c14847d390261f4a3b2c7bd0ec949467528ead09063a42927c5810b061b2a926c5790af61b2a8e1c5c52385492e2d085bb2459492630a8750a48f1cac1d452458a861cb42ac47e7818602f43f380650051490e91687330e4549061dd85510a9e0fda354c6970d521c8a91fc09b051d48f614a8297083148ee2c9866b0c1548e609184788ea71d4c3e752378776019c07283f6a46b0c7c8e152338a9e4734014816f03e948c63df87a590aa1e92917c84d0ee548b635d86b90b25091610d8244a457028420b51c38436470a914c5f7082e104c01186c10b25489e0508418a44b1b0423384f6a4471f1c40ec81f103948861a0921f84160eb290ec6b702da0d6290dc3990d8e186439152198a9a0e64364872287a3012c1e852178ce61bd290ac66102460b920e3c6510cfe164a0e2c1c503b2071a909c5b300b60f92908c0a70b0e16142c0829d02ee00a2907c251241b0884424c0830f121d4e4248752a4171afc3915209901a21543b3520784d60882902c0050f99480e1328220a40315f42bb83f2a3ff1a340a88332a3fb18b422451fb820602328fcc6430c7e1c8a8fbc65f0d920b9a8fac1ff03ae155c3be8855102947ce347869b0e4547c62578094a3df07740ed82c10e320cd209fc61f058104e635e84f6812b04fc0098138812702540078092a3db1a543538722a3d30ef48f451eba3ca04d28f4c5fb0156105a8f3c6c706e1479608a811303e946f61ce82bea34b1544314843a8fcf06840d580bd03ea044c10d80c7005206840d591a48f37087c8de474f8e9e1e6a3eec7990faf204c3ee4741908e1f9a002c7410fad000600280010b6208aa8f1c7d7108e20aa25bc3b9096d1e76423879c90071f643f447498e92200a003c007000220b62d783e28e8b1d1441647d98e8a1f628f0c3b9095a0f3a3cac8490f2912de2d584b6a3bf0ee42d283d0896f12dc1e942bb873a0aea8eec79510921e7a8edc4ad23b30ee41e94793908e1e4a8ebc3b907a147562d885d2a3a7046424d813ca3a3206c3afc8390ebd473e10680bf037d47360a5814f0051472e0a68149005147262a680db01ae00a423484f709ea17dc20b51c78d7a05d427b51c581960b2407b51c380da091a3a8c81b0ea220dc31c51c1822e0b928dfc087011200a28dec1170cae0b928ddc1db03c6070a8a0d1bb226610748a051bb883e108489751b982e205d420c51b783ba07940e151b5891211f48a34221842a08828d7c21b0b060b6c12451aba35e46d48d54efb9df63b4417d8f16a36b46d481582ed221146be8d7830305d60bfc80851ada35a0c0c17f9000a36b0bc41839004a35346a448782c9111546ce7fa82fb215d46ae8d791aaa363045c014858f05cd46be8d782f7061a400a8d7d02105e643fa4dec2cb05a626f28d6cff3061a43128d5d01321ee0bec89551a985960b4c43351a780ca469603481f487ab01241ea51a3808e04f28d0d1a1234600b40188eb0a347468470380371bd946860178035007637ba8cfc20b0751) (ReplayFast.packedGroup 6 0x1dc62a18145247a156a075c16903f61dc40ca80eb01de1dcc3b5815a8ee31dd43b8876b0e9a03b40ad53afa75e05e417053c180a608b29dfc449273318a49cc53bd85424eee9688448a77307ac19b53b780f6058a9d7d215275e0b8a9dac12703f206629d9c1ff242d4ec617d8e62a75f197c27b53ad808602323fbc7f710354eae0b78131037d4ea616c921ca74f0b641ac53a5822e0b829d1c55727434b1c36a539f88f212e2964c72925914e7695482c0a7370efc1de84f4a733039416053978cf60c6a0c4c75f031203c29cac01b02694e4e333812d1f994cbe99787f4a7231df43fd477b8ef6066a3ddc7790f754c060b486b52602066a9c7c76b0ee5156628d8558a71b0a548de45758e8a15d29c5c22f057a0aec38c81eb06694e2614992d181ca4b429c3d1e502754d661cc9358a70b010c91d8028a7074b1c2ab5381808a0f3a9bfc76b0f860eb29bec1750a4e070a9bdc11702754de64078818a6ef204440b53758ef21f1a9b9c713260d4dc60b78171237d4dbe2ae8e5ea67f05a499f536d82de05c401447518e5a1d442ab533f870a4cfa9b5c14302c54da619482e4a6cf1d7c3bf47f390221fca9b2c55b257605929b1c6b506fe1b5a9b0c4af02753bce08c849b02753bc67798eef08363bc29afc6850e454d76203935b8c2e10aa9acc6c306e64d5e32d8722855f185c15753558ba64d4e3a28788a68705cc9a150e780c6023286ad0e70842107c86a50e7a1b2107487353518d8e0dd2924c72d2492156a9a7c293260e0794932534d87161cac1d54763819618543b1534b90321f8c2015313870a4c4a9a4c0cb059203d29a3c7290aad4d1614987070e160dd40f29306a6870a4c98393418e260dd299fc6b506b54cf610587310ab54cee395933707554ce641287c0a66f4a043e053358fca206a999c22f066a07ac09f533186f24baa997c80f097d4cb6104807b2657156c95d8162a65301241e753278f221f528e8d1d10ab54c9635b840709c54c16309872f26094c8e1d4876f02c54c868e58334a63f034c216531d8d9213ea98dc6050b254c6606080bb00514c5e33d9315828e12fa989c1690a3607fc40b922f016a066a987c2c901964c3a988c047018d4c3e1d592ed01e94c36361817705be0dda985c61505964c12984c0d9260f0a4c8de5305a5e24c0e41e8638a6031b5c3bdc77b10a14bfe0308244a5fb1ca428b92c8a5f716ec12252f98b520f3297bc14502c54bd60ba84f8a5e717141fa52d7a5ae18e237dc17f0d9213e231ec129033118de31e86fb0c6d4bc60fe92eea51307fc28c9288a5df1cbc1d552ed8ec21f1a975c20b25d31cc41d592e78f8e20742ad52e581b246f2971c0d925a54b869118556a5bf209c31d52dd8d7a13e296dc61307b210b241ec7c910794b5e96b855a8edf1dbc3e352d98c2618ea96bc81d10754b5606c829325a7187c8de52d18c5246f2967c61705614b362d283cca5971d243e844e18d661382964c5570dae4b1e4128816a557097c7ff5281904a1b5a93cc01324e149763e39257903a4b12925c6b30dad48fe3d18782a47b1d3440a523b80ba017c0fa52298e961e023b1c0f50c721d8c41e5221819a03da90bc7290a36155a907c4831ee1480e30f82bca3eb048c33082e6a3df209436d47e7808e1f9a8e4c0d5239147161ce92aaa363169c91d48558a8647d215fc21b057d214e1ce925c909b086c940484b8062483a423c21f23612116019925690870e7493c483f8436492a41cc5e9247d20de1de923c9067077c8f7482d876620b2414c7312441207e1de922890271ccc90b47f98b32480a148c21905210a3e10c828e881b0ed420647cb840e47121efc3b307bd0f961d983e4845b085c1164229842e08a2115c21704550a3610c828c88bf0edc22f43e187660f821f1c3b307c50f9e1d983e688b70edc22d4463876e118a22ec3b708b9138e2a284e288571524215477d8f961df23e4c7cb0f911d8e3e5876283af207c0eb4779903e1de23dec81f0ff11d8640f87608edf207c3b7400d8f7a00323c8c7bd0f211d5e3de87568e97204c3a5475b90261d6a402c8131009209e41c88368fef20e43fb47e590721f92405c8451015203e422880e8fc721143f14825909a212a408c84d1021202642688088fdf21343f747b7909a1eda382c8550e091d3642a874c901b215440647f190aa1fc23dac8550f691ebe42a87ae904720cc41f47eb90861faa3d5c8430f551e1642387848e7f211c39f47fd908e1ff2382c8530e0915d641285748f0b208c2ba4783905215d23c0c8270ae9075e3c181d68eff1e040eb477d8f0a075a3b9c77f03ad1d363be81d6801b1d34006474b8e9600323a3c74700191d0e3a1800c8e7f1cfc006455983fe150c2ac8817109a1dcc0b4819910961ad436a881510aa1ed417e835889c3151427044bd8a8e12f225fc547097d10a62a48428885b15242164461876e11822abc5430aad15562a18554a55b153495652c584164a9294bc399252d0f4e1dc83d28273153409c527f843649fa1eac3b907a94a1e10e9286a4eb0e6493a5285877e4a1291ac5c52469487e398921ea4a717a492952398cc248e2913c3bd244d4b0e0319200a3ef087c8fb522b877a48aa909c3b324250f461dc83d0a44b1534912413f873a04fa960c04923ad476e2d291daa3cf0e648f351c78a5a)) (q (ReplayFast.packedGroup 6 0xe74934824b04f250ec5e294690b360c1c64d8ba518560fec0198157091e36443a983ca978b351c5e29469860e32525e6c09701323394a208d8a978b0e6c1ce85bb0492006c00c804f001e49a41258279287651b4a34859b178a00cc5e683cb28de1f54074879128e20c1c63f80ef17c551c606381b50442301e647839f18fd2f3633287170e1e0fec6d784210836301ca388da4978b199438b870f179a108420d8b99178a51c62f785a10c8a182c15286f4a8db0e6c1ce85bb0492006c007926904f251b40db84a9027951be01983cb0ea6020aa36c1f103be0424a35c55d0c8a113aa34c47b0275519e15385f105395186322945d8de6507a6a3c39b073a16ec1248019009e003c934824b04ee09e4a1d8c891a962ecc6a8859f007e0fec110878f0eaa1f4c0418d47079603a406386a11ace123c2448c45036e3572a2dc49924e148fe2f4923f24a5351e6a88cfb17f201546a34bbf821a2efca2cd4590b32165c64a54599b32167c6594bbf821a2efc61854578b02182aa2ac103275950fe2f7922a9bc30e6c1a74d9180aa02126a3c0ef010530d62578676977f50ec1cc944f177e361464a8d2d28aa0ecc10a82f305f20bb46cf8d6b28b631346a585a70dde3784a3083971772128c0da82a1006201546c88c01287e33925dfd44f28762efc6598c9b190a0fe46a38c891bc22e9401994571972193417e82f71856323c61a86cd0de632b42448841079530d61cc8c34a8af2efca278c851a8e1a946444db78caa046425192709a8f0e6417882ef05d632e46158c8f0dde30d61cb8bd3837206d4656842117c52efea1d803f28b2515c17982f905da516c6db85a728ba351c15082a504421e3c3c4875b0fa61d1461a8bbf1bc2358ca078d50977f50ec5e98bbf173e0fe4a30847b079530d61cc8397030630d40dc86a528cb35742108bf8986b2f7461a8c3901de518e04b80b6a8c30e6c1ce86770b060924a2fc00f003604eaa2ec6ef1a8f1a946a34de184ea50026dbd45b007e50ec6db8de71afe31c42d783f923fa0f2c23d8095037206d46f084211849516e125940104960e6ca2d834f1ac5516e132826b1759515ea27943b28923504a2b824b04d650045d85457807e515aa2cc03f289e50ec33282fb1a623504a01824b28af514c1105455992a0bec69654538f121d14a07545180aa055c042544f87320e6c1ce944d85c60b842c1801b049151261cc839b2891512e1cc839b1b3e331469654499a6233146db5447820651162ae844ea8871604124544187320e74a1ec5fb01560a728fec7cf0e8a174a086c5a9021934de9a985d09a6b160420b410d98620f3408691d698b303bc9064c538a92034c0eb410da8760e641cd839d001e0044009802b0096011402482410492092c2c085830b5a16ec1749441021a314c64d82f91a6104360868c6b173e30ac2cc83fd00aa08843c3878f0f1200143aa874507c6020c2e8842701d247f2086c39907360ba40868ba505f22ec2086c39907360ba4a1e841918b2107c04c9443021a0ff42528dda821b085402a83b307320e6c1748d35000a1cfc1f2810f021a12ec23c8d36a8871294656482d8f0e0014416543f812e0444a1f82209a6b1e1c11082f90b32350262ccc5919420be469a544197ba2fdc17c8be2a87f1d2c3c7543d8e2e079c24b84a509ed50ee1cd839d287317140368248a86f006412454358bde489aa19c08d2863006406344b3809612cc1e7542f885e47a2a16c5af07bd50ae2729226a8531304a13c06307e950962d583cca847157426b44b189620f32a10c3990736048c33082e8a83f17bc30551db8b4a501a66ec04b23b5331632b82e298eb15742a04c31986231d2660c021027530c66188cc105da331417d86a519b950760db91a2a83719543768676a8331bcc1cb5417808a50562d491d6a8270ff42d7805507c950462d583d2a81f0fe42d79260a81b16e41fa540b823204eaa04c5ab09560f4a618c39907360b8c9d2865718620c4466e5407808a475aa02c6552509500e387839b0e3a0d3c357540187360e749ffc06104814ff61c492468e0b1ad438253fb86fe051c33d82d906760c6c92387af0f7d4c9e993822088db160c1f9846ca7f3087410d82bc88db11b426653578cbe4d5a9fbc55d088d4e3601492a92719066e05a81fb03354fd62d592c0a7e746f416082970466164a9f8c5f10c154d6e069935aa42f140c359872903fe485c1c693a0a7df05fc36484f6a7471ca49d153ed81aa035c01453eba5da0eb29f4c39124c94f9e3458336a7cb1cc49f1c2090ab50c7633d814706394f863d887b8a603148c98050e3a1c60fec86d53df8a362bd29eec2671ffd4f6e2cf83caa7b34b1c36d5301870a4c029ebd3d727b2407c13190c2a7b309c41358ff2a7af394c73e82651c514f560a884cc940b140c502416f840a058a090c16f03790476090811d03e94f4e28b85190a022a929e8c04501214f3e28b851914094f3621d8444a797145c28c851115394f26008801901214cae102932aa78f080c1c4872b278b0d1c1d453c3873205cc0fa539782e60dd29b5c07b26d54da68d79368908321043345367828e4e5a93ad3a523551ede3db87c0a47b05cc93a48378c524b4407282c1106e08c411983f508751ece0a3867b03ae1ecc18d51d181c208ec16040f5a6ce03d23b9d1d101ed) (q (ReplayFast.packedGroup 6 0x8845f34c0b98160fdc5f54e278952381a70cc03f17cd2e967058ba5183a381c23d84a9079600f45f04e0b8a9a1544704c5ef0825381e2a5854d0de614da5cec54f0aa20ffc1fc8b9d1816312603183f097af165c2a78551281e302c1fb8beb0b62174c1ff83f100c62e725d2c41b084230425cfc7290db52816364817f06e927fe86a8ef08f433ad47b9841d1ee1190e10d827e8bcb01b497944d993fe2814500428d8e6a482a113c11d28b50036022804b0026004497c800d044e0a347038ba9174a15cc1848e29094a179417384d91c62105c21886ab26ad179671a845127de106420f8e3089b30114321428d801a0c4414643dd80b608aa146c00d008a012c2b9800d008a012c14683071c210a36008804b008a089c146800d0b3a192c97c847b0056004c00783dd04421e1c3fe846109b2106470c84db0bc90f7612587a128ee0f723d0c58305ca0c7c1eec3dd1c110a360068045009600ac0078111021e383c14687870b3a0c1c7088221049638343fc824d1c3e38242dd9476851b043c0258045001a089c183830d1c2600440888e0f17462e7c005801308a20a3437986eb1c3a107c70c841927de0b9c9ab8431082d0a3602580451c221e745d18b9f1c1e16742d4802b0026003c30582a1051a18b47058e0d0b06196c32f91f91c3e1fe413287890e8a173c2b585b1051e3824154831f04911d2e322860a8d534fbc27b8175072d0a3615082e705ca382c7068351063e0a341558e08844f4be4022804b0bde089c0878e19083e17962528e1c87bb09347064227a5f200342f785890bca192c23d8045009600ac009800f076e1aa47038e19042a167404c83dd0f0e15cc186830705ce0b947098e1106a20d7418f8e0b1c124964110923f0f42089c3a543dd8b0217941db87fd0f0a1cfc22f84bb07ba524a354c00d25f20c4402285ef1c62190e20f84a51c6915ce2b982fb05fa381a2b9ce0f0622389a006c0451c8a3a8c71c804b1c42043c97c847b002600442f7841909b200343ce87fd08c231242b986491ce20c2c74582a11c9e49641a882e6801b4be400880451c8a3a8c2f7841909b238e410a804b1c42043c5eb8bdb08f616a401580150026003c1dc83b70f0e0be418583051ce23a2c73f91f70542523c3218e4f1d5e159c2b4809708c2201c3d1800d24b252541a8859305c2196c8fc834d0d51391602292f9083e525a321c3051cfe0c2c74582f91ce22f5c5ed948f04423abc12586a90c7e190c9ab8e6328e209347225497894a3ab2a4ac5bb0b72391402d8e9a8d53178c2c185b505ce0d84354549387ea385aa48c6bd09e5523e2cc822105f20c1412582531ce239fc722831f28e2160c123548d8bde105aa45c581048952262fd8418a90f4d4c11054858c5a520e2ae8444a90351e439c8722a8ff14dc0ba8540a8fb14dc2a0947b82ea13eaa3cc68109ad0f8e2d783fd00aa0f8aa3bc31f048d51d63a78782a8e716bc1fe85d28e871e543a15471860a0b9418f8e7ea8db12ec26b5469863e0b929eac68d27a9513e2bc8577085e0fcca24c019082d50ce01b80311bf5506e14c817b06dd1e5e11582d50f561e5a934cbf705da49a29b0c24d044133161cc81b9198949a63528bf8a3f70c545fc4c3f854a30025eecc3f161231141528bf705f22f72873c021053937563a687be989304446244cc58de20e5a624c64f08c130fe5848c45187e34a417c8c48987f2c246228c3e99733114653c2f31a593216166822a987f0c2c1798c3e9857169c33b4c078b4e506a584cc45192a2c246158c8f1912321417b8c0698570a945f14c078d4a32e2584cbe307322c246ea8c07198a329c2428c2b036a0e5a662cc071baa0e646628397037632b26eacc07190a37546538cc5195a1bc41788cb8998b122c615804719893756241847d19721bc46564cc5836a474a584cc8517c60bbc615810d062a0e641cd839d05d60bc46478cb9036a0e5c14f8c7918fe0aac3398b08988b31145f1839907364e941718657054a32e4615830f191d31363c9822a988b0b5c622859f0b3a512a622cc4d18b231146628c59189a31141888bdc988b3114188830b18be0a946bf4dcb808250ca6a3c0130042031a622cc6b1a8e1ab46224d47854a31241cf8c38998b309462fc3990736331262cc39907364e92626c39907364e94626942107320e6c62c8c5f17ba351c2418dca9a8f0ec408685b104a6351c5cf83ff108a1f3c3a292609b9733146384d4787320e6c170801b1a1301048fd4cf18082040c8734c59989a00fc08685b128420e641cd839d06220b84171810b004219242c48657053a30946788dd5090a31643fc8d2098b30ec408682170f0e1ff43c284610bd21364a1a8dca989b0b5c1cc839b274a512c1888c4c986310bc2244bd387f234225cccb99006600b46004b99977200e45cc4bc58b5e17425dfc06127592ec632a92708ea70e641ce9466821b30c41cd839d021a2efc93482791a8e1d4c5e29361176200fc0198ba497630e6c1ce85bb0492006c0078bb118fe32e45e9839f191d2f4e5e9946897630e6c1ce85bb0492006c027800f24d2092c13c943b0b3e0bfc176944f1a5251245d88cf71a860feca3481b518b22fdaa34c4af02794d865e2875307360e742dd82490036003c9b08d9e978b1d4c6a38bc5060a1a846384bc58d4232e23a9cd470736) (ReplayFast.packedGroup 6 0x1462d785b10e2a3554a588cbf29720ffc01985650ada055c028847b094e12641e592df108e1f343ea810f0ffa1d94230850d025d01460ab85af0b623554a588273197e52e41ff80330aca15bc2b8854b0a9a15447788847090a043c1e58a43147629043e687d50f9e033c3b287570e8a04bc04285d702d61414028872d10a932fe2d785b10b5a201465f87151aaa52c42558d33060a320a699c5af0b6217246ef8bd70966320c17682ff1a6649646b74d55860e320a65fc5c9197e16bc2d88cf51a7f1a94a584cf58622320a65fd4af17ad30ce6678c0b84ea0184a3b4bc39ade0fdc6644bab836e14e25cecd3307ee330a423c54f0aa2334c1fb8dac900b153c2a883ee8f07153c2a88bc307ee2eaa3c0c4af09ad1c562a785511aaa0fdc663470d86ba2f8461185b10b5e320ca58870d05f6330a386cc230a9e15441fb85af05f634ca259c54f0aa2302a1aecddf1846153c2a8835d0b6216bc6058c2306ba16c45f085af29621e0c5eb8117008e0a8c61b871503d20dd49d2831f1ab50d7661187830b322f5c08b92f317c2377c2a6835d1852376402394351b9e12cc6708253026a04ec0da81b708f6379426d82a325e637641db82150e2a07a467a83750bd20b9c32487850f021e1c402822100061182259c047022e1c540f4831f05464e9461b837486bb2f5c08b8ddf0e3e07cc386831f23824e942c184b306ba46f4124800f026a04ec0da84ad186512ce5eb831f274a045c6ef871503c207a41ba82a309662e7460281c325691c3661187830b322f5c08b8be10e2a1c340f48d3f008e04d40db81b50dea0a8c05e8cbf06ea211c9d282e7009e0c4c2c4857b0c1618b42e8882b0f2608b46adc30d199134fe5eb8ddf173a293c602478397ae4bcc5f08ddf18462f9c65e8cab0b2a192c3c14c838a9e1544a614c37836a04d23c1c54d286a32949798cab076e1c540f482a50546320c1ba8c7d274a08642f48313063e31dc2d8825905561e0c3a7822897c32f5c6ef854d17c22f9ca1a84b72932329464c841b19612f865eb8be1186e52643528d6105da0bfc69f8d7b1a73045c0da84af234530de5eb8ddf096630725f0cc230b322f5c6ef854d17c230cca1a8c371c0e363c01f847d07961f543c8854d286a1fe46884c37986e12bc3528d5b05da0bfc69c8d7524b3045c0da91a2997f09941298cbe9c0f136c5eb854b0a9a12bc5b0851116d531a663482ed05fe34aa634cd4905e6349a62ec7570fbd30de251925898672e746024be1896e2f5e6ef8c2317c230bc61b8bd7186530f618f82e297af166461b93f518a200fc5eb87d50f221fe461e4bd78a9a50d462e83cb083611ec5eb8c68986f52fca4e8c509867377c5f08c2329523144617803f18e653842a6943518ba166461983cb083611ec6348e07061a312a619c54d286a31741da8599042a30cc3e687850bd20a8c61b54e18a9e1534325864d18c6393c62154df836e152c2a694dd895214e2a6dc1b9012912ce5ce84b3180953661a394d782be53563b783a8a9a71264778449f893e3bc2a68c1b90a79533e1ca8094a99b008409e484b80a6212aa5fd4bf07f2315a6efce0b1bbd532e2a5854d1c89532608b8134a72300dc3fc4ddf9bbe4e4425494a29b9337243e754c78b62014c12f822aa40f166490354c58b32088229dc1b90a96153425a853a8943128492c54c38b6216bca60cc7707ee327a92ec20b0e6249741d653919bbe4e4462e54bf8a9e15441ff83f100c62e8a9c8c0af03c207a49c881bd297e12947035391a72252fe20e8c50a723152c2a684a50a71377e9c88dde9867153c2a885b10b5e30cc1fb8c56a977153c2a88bf4a7234e44a57c4ad29454e46a578421297510ae9c8842aa97b165c1ff826b0ba552ee20f8d8ea973153c2a885b10b5e52de66683f71b1152d602182752967018404854b18a9e154467083f71b7552be6e194a3095a10746cb54ad80960f3a96fc54f0aa216c42d78deb99ae0fdc6d94ddf98d2107c62e4dc98e8a17326cec657196f045c1734c239846528c2538ddf2952367420d92de98df37541d44c238a9615346f594a91b3a382c6e4841b083a377c6118cb70a7206dc6374cb79bd652b4637ccb718dd52b6a548d9d1c16372420d84a91bbd52ae0818446a953152c2a8927da4fa111a3a3c7490e8d529e25284d6a94b11eca51c54b0a9e135aa50d2bd0aad49060319240a93f153c2a88c48996f0c4465b549d8b524b025ebc54b0a9a2f5aa4dc6ed291f129ca4754998dda152c2a684b50a6d525e2d49495894a0f32a49cb8b05962c9aa47c54b0a9a14da29dc6f10a7551c632b82e681a31bc429e40cf819e034439f545ba6721b4a979c54f0a9a393a527c04b095a04ea26cc4d925e6293428d8a4ea5e714142878a52a5bf382c6e442af81a60aba93ec1f303c216a4a0392c10211482e96f87c49c334ce436a4bf587e20fbc007857723ad2e96155822a973b308c5d28bff173a2f841858be6973b308c9058b9d174a152c0f081e90a9a02540e18bd78dda14da5ced20b24b2305c6118bf5173a165c6148e1909060f2c3e7874517ad49662a7854d1d45482e6118ba517fe12bc614830d17cd3bc632a927c9d4704642394e4f877e48e25d2cba517eb2f9c1328bf49c8b1bcc0dc853a974b38645ce8597174a1f543c88e44990b174464280829c8b)))) (q (q (ReplayFast.packedGroup 6 0x11da424c0311ade0ff402a8848a9cb054419a47e18fe21f82a6dc4a929b531366268786a8ef006c04643dd8b660f729c6c11f28ed20460fe838b248d1dee9c681088ae720443e041cb82d61dec92541c98ae6388417c8e70833b06740e4819e82cb00ec110416182ca072c0b0419983a20662a71c4d5012915663948558a46f0fdc91b82baa9c30fcc07082baa9a7529403686291949530e0bb91bea983050c99154bf84de09547ef54b9a97239f412c8e3ca97309c412b9068a96f0cec56354b184da0954711532384064c8a81ec2fd1e75402681e8f4705fa4022a57ca0d024e2962a55c17f06ed52960368244a947388c12c8e36a7e701a49f94e398ae638e2a4dce9b1d5e0fe474a549980d613241fa547786be0b9aa28cfaf17d63f3aa19c62908894e361088444a427018402f83369fc308142ad4fd3a02a4e347144f399fc23ce417e8fd2a3bb050c99547d7a3ba08aa3ccc7990fae484aa02c62908914fce1928246a7bb10d403683f2a7b31ec418e52b580224ad29c9ce3907f640f29c6c3fb202d4df699a855aa6d700bc716536984064c9a9b2d2bd0ab54d761ec84bea69b057c0e88194a693082c993534383d60422962d2c52446353a993c73125ce353a992d26d010511e608e8478a61f10c48f4530b80c649aa96fc0d9057518ce40d88270c654ad600c808ca4d307640f28108a4b308340de5241886248aa91fc06307e548e61068108990b014c3e687d50f9e1e4c3ab8745190948c616685d08fcf086c3f351c983ca4722113d4d3044d481e1da923ea3fb4fe49c651c7a4b64fca3d9c5470f65467e10293648ee308143b84763859a1d8a619c20718653f2e62292689f0301a49b44ef184024daa703c72f2615373e103930e9b5b14849c9455987061562426d4011099330e2da8cc29157047c45543498b2e0d22146c399051936a6069935c9b130e3c9a14d7b82da4c926bac207269135be01892069ac300fca194d5b83fa4d326aac20f26f921161d888449073086441c4d4f8e62467a69fc4a32809336e2a691c6810b021466d4d399a7224dc1be88d49a730dfc1c588c29a674f5c130826f1c6d3456272841899ff010c09d4cf58b6a16dc3914ce1871e0a4c502409f813e02748de4cd78aae1fdc2164cd38e5a4f649d94cd18042004c08281b1018d333e0ba84f6999b01140464cc980d60fc2663c1e303b606fa236c01b029611b2661c5eb0b42164a65fc27b012532962de83f29907019c0fa4c77a7ae30de136827327b930ce16483a52462499a60bc13b037d302e10680d703e92fae244848f1f952f862d8822a97872f0c17d82f91f752f0e7c08311222d2e765ce912106223e125cec2fb05f23f3a520c3ff07f641f2455c1e903ce22a69ab82e690ab154406d81f48fa3086c1dd85c524591e0e45488ab0b251e060fe82070406262a284c4530a123f123b2c6210b251c5696282d110421f2490f435d86220bf4643434987f24ada097c379037903462a5854f0b9204bc1ae80d119320c143528d4e81a303443e88349060a19a61808c92869317241a440d18b920d2406886688693152c2a7812f8f022f5a068c7d104d21e0c38a80cf07f2165c5f38ddf006a529408783cb0faa1d940688349025d03462a5854d030603445f3818f19611f463528c8d0fa2099467f47d18fa200fc2cb80cf07f25294411d32707951f4638a8be7019e0fe402885971bbe00d4a5291fd07951e0e38a80cf07f2165ca698c171bbe00d4a5283cb0faa1e4465593911a291c5606783f90b922f8438a8783293632c23c1c54d286a106c65247158cd209a413286a519fd19a601e80cf07f2165ca5283cb0f9e1d1402885d2810b17243348bd71bbe2fac63b8047010a338417d830d1986332408b8c36810b07bc38d86a5198e0cd417680848cd319a46708c77060a1a946634669a94a033ca548ccd07f21c542cb83cb0fa2208c3c18cd30c962154366866890ab52a46668a410a96153429b885519ad29065208cd7094e33841888c76948352a466688558836382c66847838a9e15341df92391986215424c878290ab153c2a683bf2472330c778878385fa338238ac03f18ed15c614993e88adf1f5c3c744b3805e5142067c0cf02790d7625594a2827b153c2a894c0819f528c09e94b1019e1e0c2e4835d07fe12ca1aec13d2962172417d8311060e15bc1ae8714896715c4256831117ad04f62e488551bbe2f5c25984af0d4a04f438a4855860a1a9438a45718a9e1544a5b413d808e0bfc17685710ade06d408b813c87ab16ac1ea484787e2003c8ec45718a9e15445e140cfa93e033c2c085770a9a15442b881030966104ca038da9083a36222b8c54b0aa2111a067d241193e033c2b788470e2a490466785c90ae20c1c17f8ddf17ae52c46b78d3909651c362a585512955033e92080cf0e2a0bb464f40cfa482327c17c8ccf0b9252d45eb40518b6216bc64180510ade033c17d8d3f0e2901462e485ad0b6216bc028878324821c345eb88470e2a355469984af2961211e9208c328e1b16c42d780510f0616b46678c830ae30be4182856f18161c52067c2ed190501462e48cbf29720ffc028870d0b5e16c40678cf5296115be2a785511739033e35280518b5e16c40f7854f0e3615442e487151aaa52c40288bd7190612bc1768d3307ee0cd4042c79b1985) (ReplayFast.packedGroup 6 0x97c7eb506d84a209ac83656078b6a58162d085e2ac072b441be8a64ac032c0c1658ab8a1c7438c16882c5121d438e47982cb11b539668718e611cb20fe472b50e3a1c60ff41ff90d2abff2ac41658adeab9f087cae755c98cc25722afed0bb217a0fec729520b8e5e482c9784473823a11caafdc20b040628d2afccfc509063eb2afbc72f075957d63978638a41f1c4c38595029eeb483c7ba52e7a5ce487a793c3fb1e4d4b5e39692d68c6b1cbc31a55f38416080c0fe8a00abe31cbc9915565ab16575a233c4670a8147be1c491ef2ac957be73f80ef1e1d1ebe3df87b503a21ebaaf6c5f30862104a0e8c1d106b12cce1698b32abd726744d251ef8a4647baaf4c21d054d579e8fa93d48c7b016c11645218a4218f2af2c6ed1f41578e29786f49617045409b49bb961626eaaf0c041018d4dd60939374abbf48bc3e093c6abbb148c286851f1709067e0fc8127071a148c0cf93c6abb70b4caed4b3385922ccaaedc2c9164957664f382cb1381575e2f5860aabab3e2487b82f92025574e105855aaba318242c9539785464e5a585c2d31615573ead78028ab9b09fca9cc0412a71572e6a3955c933b0b2c4ce55c9824611daae3ce7f07f644daa74c05b29d12736020808c937726ec4e655c587120e1c4d355c385922262adec2cb11112c2e1648b0a93770b2c4dd406f87d601ba9a6c1f9024e4d324e4c9c9059627da595c2d32b7927b6ae289de93872cac4f689c293e7570c4f94b2b85922caaae1c2d32b8d2cae1698b2a93e7570c4f949ed859627b2ae3c2c9165d571616589be931f571416982cb131d57164cb82c91441570e16589c4ab83005401180c6ab7f2c5c16489dca863003ca1855bd85922c62addc1c3095206f2aa7c7130e32553a159c0d3056556e61fc8bc4ab6f0fe45e155b587f23e2a795c41b08423caaad9c395038529a61658a68ab63169c30555af8e421c7c08d94ecab5b0a6405654c382f6530aad5c72f07514df69be84028633050c18c55a985962c8aad3c2cb1661569632b82e488df11bc33155a3871e32daad0c0552b3f00c49064aa38a321404551559d8e421c7c8f545f58bea0a72acdc8550889566610680c30211565e2de83eea687076c9a1414d81ae0534037558b8aee562aacad3492af9564e17a90feab2344ac7c482fd21ed2ce60a2814316712a061bd838707122a02ac7c37b16a60e3453e557daafa2db2535ca8b059629aaac6cb6505962c4a9bac3872aca067e9ba819eab135624553558b8af218aaac4c2cb14dd561e0fe83872aca4dd40ca4a69870e0dec5345585870e0dec53f5583870e0e2453955778e421c4c38f870b2aed56062f98416a31b46341fd917eaaff036c222557d85962c5aabdc06707e555e616c9366aaef49ec1245575804e00949868618aa571724a9555738a16492aab8c517258955660939558a8eb51d41ee556f8a520602aabc5152aad55b60a294eea9431ca4a50556b8dde19da9eec5bd27b91fde1ec87f70ab555a62f5862aaacf16d42f147f78fee4c7aab2c1fd070e0ea2ab1c21b04f955062899540aac3160c2c4862a8333049c1c381f903320ea2914c12904060e2c290924703331f0c3e3876b0ef206621edc05507b648a2aafc729024e557aa50c2050256144ca50555f8a36555aaaec0470269556e10d821f0661556628c955783f2155c40c88170ed648bc0ccc19902bd4aee2ae8f928ecb18943b2415da5760572a6bc3470406535aaaac33b2a01535e093838729ad402680481c888030f0c20055538082024225ec5330de9051e33d81470e261c6440787b10979554681d83fb2069461e10e821b25bd12f625e936708a20b5c3314d339a6609b49eb51699d2e461c1ff9168a5c305d423b4da984161cc428b92e1068a4ff26bdc7290a2e15523f9cd7b0fe636a2aa7c4fb03c61332aa6c12b14b94af610281432579552e069932f828e4cbaaa4c1452645551e111827eaa8b147433386daa65f0f6433d932eaa6f14741e1812b0cce54dc0af55438f620c6aaa0c389258954fe5209076aa7b09941268e428da32094368553b84e2095c1318fdeaa7301840465537892620243b455358e62080c28b855710421f249e352f58a5a4bd2a99c61d088d1ebe3d79532901720644058490aa671ed418c82ab06ad4af695e92a4a707054419b4b9fa7062e7aa98cb9d17860ff40e4552f828e12f2a96c12702562a6aa95c07105014a6e94d8556aa53050c561c1451585549e117827ea01f081410089b4a01309c41319008973b2e74804d009201e413a71ccc5d010507260e48e38a01f0bf4188900eaa4b1e641ee55239c6e548617d8e6ea65f4cbc216551f8a0e101c8b9551d8df24d72a8dc343028653baa8cc5b10b9d545e0838854aa2b083442a5209a412058aa89c51b07164b1260bc02102e2305a749d03504c63a4aa88c1e3066d543e27c84f302f249c2a86c72d0ab5542e3968554a0132e747a74bc397864022a84c3d91f4d541e2048574aa0b0f0c28f81291f59540e2ae86f4aa030e1c9a454ff86f24d22816c3ff07fa40b2a7ec339269153ee0a78248a9f301549928bc4a9ef47940a954f586ce07d2a79c72d0c66156a9c7d38f02bd53c63959322a9df1cc499554d58406049c1c394d502c153b608f81f4a3df47bc3e054eb9c9220e474b54e98b660f9aa73c17f02ee)) (q (ReplayFast.packedGroup 6 0x307420e8e0b1b8507ce03881f30a9607842a88109088d5ad615596ae9bd7153c2a8805300aa37aa6d9c54f0aa20ffc1fd8c232d4636cab59cc2304ca346a5cfc729173d446e087848708c3192c2304f83a2363e1c2418f82a237123c242911aad6316a4a0f56af812e1f5eb5785670aca1f5c14756af844231343c3856b0f3a0a3aa39c59904d635bc9a99472989b3134110566ba94a039484f5223acd6488c3b756ad82ea083c29381c0ad5748f40b992630382011c9bd56a98cea19b42c956a7873a189c39156a5841a030c0e14df59bea381417d8deead4716e41f7569782fa5a5ab44c0412d115a863608593081e13e2b4fc6530caa333ab4ec17f2d371b241b95375868e4dd2b4cc5b9284d5a3e1de85a72d1d5a5e0bc8028a66f4cdc1d45665acca164a98ec1eb09991b160bf931c8d831b043628592ad2b17bcb49c0a908315a4600a8025026d533600894ccad1f17bc2c9568d8a92151404d85e908195a2e2a285470c96116a0dbc1b725655a260508028a85b15242a3942ca5974b2cb43c5450a8e043c22e5685823200a2b41c05507c14d862cf9360ad0300b40415379aa1a4de425f47a981a61ea2b3fc66b0ce21d92aa8c39b0d061c8a98dc5ff263552260559488a34f110406c813f213f01b4b40502d8bba17642c94e478d021aba3bbd1a704911dd6b3f831105f63dfa0ced49d23c206fa0add09f21460ff472340f18402049c05a819d0eea1ddc3b5875f02b607540784ccd9e663c941fe83f91c02333478e4eff9db20bec77f4e379c6e40b4aa856818b8a0fcaa90ce3704ca548271bce371c5a0fe4717567f9e8a0bf480347bba6ae0b8a0cdc169267e1eec0cd5679a3d259e420b46598cba196439146858d0a1c8c32e84cca06311fc818567d8906411ab3dd48d23d259e606e91bcacef127497c56758b76091a328c6530ca21c8ab39c4d50ced59c613a809286af1edc1ab53a18e52144c33386b527421552967c0d3259d499e30b822524cd59be33f867d0b254dfe103834326fe3bc20b7c34b02dd574630095d0a7d7081c9f580f68edf0b4cafb416f80f20b3c0b7876f243d4ede10093b6acdb1dbcafb566b8e5a4f8ab34c411087540f675882fd1d993f8e81e8fe2accf083492c86f3037d59960118418ac830d1ca6a55db8b4a4762aecc9a915760b244db5057abb6576212ed64120ae09a412e8fd0acc70fbcacb95c78b821c8a5a5c389169527b659589eca27f571c89f49a985a60b2c4d456098bca0b043149596a33711f4244919aa53b582494e9450a0d309341309068acc3005400e808eacbf081cb10535b8aee47621d5c20707552d2e1bd8b4a8f53185c9ad87a905615826b049182acbb160cabd5631ac624364879848f1eed590686196411fe5596e86c83ff1cbd2f4e6818bd31a3938661c4872b1c324f1ab2cc5f708254b6616892d883a31f0c3df87b10f6a074418d52e784164b9a981c5dd0bb248b23d4c7bd0f5103460688c22874f1cbc98183a6acaf16e42f1565594aa0b2c5324f2f891612147975653831e064c7b756518b52182ab27cacb06fa2962b26c34b068228a2b25c37f1555580615a96368a2b2bf4582850f14c513fe28a84fe965f2cbcb005649a1e243841fc90d8ac8f2dbc1c58a88ac8b1b3c80050e9a1b63bd420e90e89f03046c7c0531f8c2e4c7a236c68508d94bd635e92f4a9cb1a34a7254a58b8a5292920c5f3248148f61c9923c885715242155643a18642ec1fc90bca0af415c1278ffea9a716fca695607886a329231fc63f2c0d5906129905082bb08140ae563f8026006c048563d8b6a16942f1497b92e625ec2298968ac77005400e8090abff018c6524b19abfe0b441628b189e973d2cb04563982c61dbc1d2563780c25832b1ac50d0a322e0a78dc4871e352c36586837d14d958268cd84851f9d3f1eb0b8ed09e97120c2478f4b04a63f1a945d29d23053d2e241848f1e953dd6b048f75251558ceb1690ceac6358c47bc84891ee158c6246848b21b958be16282d1164958b67fa825320a5421e0fe96269fbb03640844e419c823f741358251210d528e2df82428c6b18d4afb4b2f858a0b445974e61a9463982b15ca170596281ab14caad05962b1ab13cfed2bed18ce39686330aad589672990c304be4142b11d25d15b920f62de84350c5518d641e8634ac433fb4977561f9bee0ffc782561da18642ec1ff8e52ac3701fc0b14dfd9bfa0fe4701561987fe0fec8c84fed907a57d27f4cfef1fd2120c7f65617a046107481252ada55a5232b0ac48908fa3aa2720ce411c6a094c755471f8e421c7c08e9270aa7b3b6c1288ee289ff13fc5304df19be2094c701553b9db6097c7644fdda096097c7ee54a3aa7654f4a515613956a0b2c57956118b36413a955d04304be3f6a7efcf8b1f2e120c7c84e3b84ce38ea711cfdf1c8638dc711825d1c51390e9558269049e390a955d2ab1cf93f7eb08827304b6099c7ef5611ac1e3f5412f901eac1f09ac1289068ac1b16fc12252ab84a638f28a3d2ab091e12148a352aba26e121c8984e6b8c961934735506da0da385470d84831c4141b6836848f090a3aa2836ce95090e3a3a730d2ab1cc241b471252abac1a4aac7e8560d84d6094482b560b9cc209a47125609a516121c24790d6a0db09ac1298e3a9c7f41b47448e2b04a638fa836d06d2052) (q (ReplayFast.packedGroup 6 0x1c439185f9030a0a741b696dd2c5607d40a094ef165e10fc961860a831717043409426830b17e41b1829c80b310040818063294a0f5c0488043067258ac153837900b206147ac8fdb0d4a0c44841418585563fac7b386a5062242a202ccabb0c5e18c410195ab0f8e20743de855b08522ae421f8ab280af1f8c20080e9294a018c84090431b8e0ce404893d1008645d47e093610f1e1d6c02b90a705420c2c8af4057812e0aac3eb80b71576016402b818b031a06146ea95aa8fc752943f18ee32d8941a683494bf2d7d3b8e031842f07e616049e484169d9300ac04847e3a94a040c3f18ec9083a3f62764c06327a136fe27386ca9b533f64b62841d0fc71f8c12696c28fc73b8c1328ec88803110496194070886040c07f810708011f86210841d1b7d100662484d100c6024402193c918924c2ca52949f00e20f5c3038da90fc22ac455c8abd156a100499a8d7a8fc31f8c56e8ae715e24c7c3f084008fc71cc410587e31e5f145c2888af48fc7335c2ab8ad515c620643f184009b535234b628fd9058a36a426484c1083a0f0c5ee8b1b14362c5c0fa872b069651fc797919e9b530b145938da916455ba627684b8adcf546cb145657ac560ce4a7781432c5255441a7938305ce0da41b082a6abff1874aff47758eea595ab72c8f105962362b71c5eb0bda1c8a66bc0d30c2e335ab70c2c915795b7e43082c911b15b7635f83bb26b21c8c2e095d0a8af15dca2b48238b3e208ab6bc6672dad5b4616896d0adb7169c32a867693ef0b3c4fb56d9a4b6164c2f891bcadaf144c5cf54f5865253d2501d52d025a280a4cbc997142d5b5654d8b872a262e2ab69c7070cc5592e2e2821b077618242c987d10cc52d562f585f125c929feb258a7f07162d52b25c37d2c954c569cc95812da526964d282c914e1482633d814524124c52b69d1e9057928ae19d8a2a932f0b3c4cb56d1931a0b4c50b56cf8cd619c42c94823807e208ab66c9e7059e2bcab65d39923d103761ce80dd015207d2515c34714552f465e8898ead931a0c19b56c7858a0b3c4e04fd9ad8e3f6412c9034ad8f09941269076ad8b5b14132824d21015b1682182591fb55b0e12c8eda938f0b4416282cf138d5b0606d80d5082d5afe8348fd504b2407a834c26520d15af632a968ead7752948e192d123fe0fdab5cc6ed2b615ade06c82c0a6974d2ca8656b3acfe19c492153838d1a4e0ab42d0b705f23de2b2bcbb9206d4f8614d86c706ed4ea61c182d927524f849b3445980aa0edc002873f08b2504ab29c1f5020e024aa45c4192a96522ab08c5f709d21062af3c42f213d552ea4492d1082953de0528433082953b62749658a897513c21791d7001e004469a83f284570aac1155419885e0fca9bbc42707c54d7e17d830d06223df2976d2ed05f20c2c88452ed9f4a0bcc7c3525fa5da03ca3b1c1fb016a1d8a906c3430596589a0e5c50f03953f7eaf391fe9f9715e42c48676909309ac4244e3b85a20b4c4dc452f8a5e113a705c4b700011d2e2d0874a9b8706e4a0c4d9f8556531a6ccc0d10ca1362e2a7935e9b0b4d5c1744d6b88f60254b18477d8af6182a0e6c2d32c4105e60bc846909e903e6021968481e703cc0e680f88dff050c3be44938aae124c404881689c71404203855726ee138a1acc6ff06b1352e17e90009a5b014c2cb83ff28dd346e2bb85830ced340e12782511ca5339671d90509973451c7ef4ca78bde106264ac2c51a3531be2ed85df0b2530c67e58be2980353dc0fa4bcd8e2213325dcc77522220be47d84b998b3e166489a4b978b2e58423cfc58d0afe182a3cac58b0afa182a3a1c39b029253b42f3c68306650a3e9b681bc84571d0c11542298042004409a4001992a00041cc839d045233942f8829d0042329c1cc839b05c108a664a837905120a9c0578cb88003340c0868d6b054233946e180011772014c12b82a518022e64b578c948003340c6b580010542370c672810d054a300464a920d006e09346c588390f3e1e743ca8787044215942ce82291b3e512c35183151a9500066818d6b0542370c672810d04462e5c6cc85b104b200041528c01192a09fc5e6803727220ce470587870f1e1e2c02d805900ae1e743c9875b0f56361441c925f0452362c2f3828f0c0e30c416a80b70c6207f40b48c6e986303a4618428f9a060a846e1828f187f10bc4d4d2b52919179e1cc839b0af60b8c16c8d2c851f03a416a862d283d00066b58c3f1a0604346cc82591ad60a846e18ce5051e362c41c879f0f3a1e543c38c9500021fe2147cbcd1a0604346cc82590b620e641ce8405288233946e18aaf192a516401b87f92d5e1e1c3c7878900b6016402b879d0eb61d146c2828f0bce26a407480b7085e07f40b4842b156526a64d485cea41b510464a8037179a04346818e0b00b637ac6c24e0b99ca04346e1824d0fad37ae217930a9bcb1684b2b4dc3821a0aac6724db3a3ca33fa4cac203040e26526cbc36b115534de30b954a9a370d0411290509963594c75a81911dd9307610c80970e7d2f4619f89ba83e707cc658470d8a9e1544b5141f383e61c34a4e8d968e1b30743228c1d0c5a1c345e88db30b3e308cb5980511a6e35ba60ec70d17a236cc6f5859f007e152c2a8844b01d2346c131920c8e1b1c340f9cc1d03e62f446e18d971bbe50241888de49b87) (ReplayFast.packedGroup 6 0x1f2c47f56f1868e228a4b5c4d5004e005cacc81370aba25ac3bf56ef8e72178435756ed8c0e19dab75ce4709ad1dce066877299cb340c67256c38e261bd2852c3ff2149462e0b681691286231cb618d7509ad462634183348daf032436b4953804e005c09b895292d70eec1df896b0912120c8c4496b87760efc8c5847d231d1ade4b5851d0d6e235ab73d1411e15495e1dc83bf21e643b424190d8a2eb1c4437a484fa2fe3c7c20f91748ea34d8c92b884e8d6f13f43a886b692d7148c28f896aadc345d420f917eadbb114ca974f699d223a641fc8eaa9ec308149b24917841a030c7ee48c18c2a184c44c897d1149217e2c7802705ca230491e891683f307e4100885e9e773cec7b082fb1ed156d6ada8f8c8fef185c3fb56c592fa110487156c38a561d428b4c3b907760ef48b4566b819a032cb35554387fa0ffc8b5492987760efc0a2814312511b4636888168f73550c3dc41cd8c260732b5fc7310e562612b59c90b05962602b57c0db08754fae39593eaacd725644be890aacaf10748b055df8716577c9da56538d8a14f2148c0990bd20a42b25d1191e02107488841e983d21c8ab14c683066156b60b9836e88c7151c2a28462aa7b1cac9a489712a9222baa9dd1f709e5547e01b96aeaa3723a41ec88e4aa2f0b9c149938aa97f167c110546f8b3651ba31ec5b30c7925d64be8446925324a49ea897484bb41a412e54ad841a009c00b94ad0a6a030c09d87e2a95b0e4c0b996a4a2f314948bc535f89ae51e426652eda6be4bb29e8c71905794e5e1de83bf12561b144a15235aa7609aca9e521d87760efc0a1814512464f544b851a5a09a0be488f4f35a09a4034178901c9dff3bfc79a50b3a16643cc17d8ffca2f30ef41df9490a2bb0a848de49539192254c4634e1b9e6a3ab407790f29aeb149c3a8497d8c520eec1de80e5087525b60f181db0381219e4b682cf058a219a4b6c8630592236a4b0d14907fe39ea4aac3bb077a187421d49539122007c1dc801710be023403d891d125a3a442428e1c925b120423e8e14923b0ee41df8e1b1d4a122c747490587720efc1e1877f120a25544a9850708a645e2482c3c307720ef41ec951f12d91dfe1dc83bb077e45b48b584811f4d1d460ba939a88570f0c21546b78a3a141c4be442b87720eec8bf8e9102df0ff48b640f581ea080c45340f582de07944b487510d6e259407a81c502ea25840ec8167004e247443d843f12a2101c21580d3120a33fc7ee442b8efe10aa48ec16f02ce05d44b0854503ca25a43a886d70efe075c41d82d32be91d461dd83bd0c1a184c21d89508d6f03d40b7817512c205cc49686b703ca059c1dd83bd0a02082c398891d12d6181c4b484e312a210ec30686290ea20b2c482491d86fe247207ac0c302de21ec07a877f8f6e229a07ac167040e079436b817512c215143bf875f015e03d46ba82d3120a25a415192d28daf0eec1de80cb019a1b5a3dbc3bb077e050c0a287b69e2703948d2491d87720ef42818f1322a210748ae47b7923a4f544af46d792a24694482416f82de25ac1c48027002e1b5c4b2820f0276070236bc58f0afa05bc33b896b2736258428191650e52140c35986d7204e214418387c91a9d05be9cd89610b1e009c00b816f123a0b9491e892d05b2229c09d833f0382083c4b2837b1a9e1edc90e416f8b1e009c0b782e70d7e009c00b813b246905be1dd83bf27aa257c0138017114e04ec0e081db02de179c1a688e6a46b1ccc0e280270dea48d4473834d27a207040ed85e7272e51c29e8c1e302e651c42f352358e661bd445383bb077e4f544af8683004e05bcb5581c128e2078c352833282df0514106820f10f605bc4b2515f8cba11c2821d329295a06fa317d66b23791456137839f2051015e02b862f0a293f6e3db88108c5f469c04945159bca14521abc6b506ad145602b80631fb6024c02b909f25a2534c1ce949f238618bc28a86ab0e4617e435285e5098248d4031966b2aa610fc04880450086054498390432bce594c8af929b0eea2a041cb8efb083a10848ae4feb9fd60c349764feb9fd63d4417b8f3e9fd70bd418790108a2b427c2f291c302a2015c1ce8feb2a2d13fe27f85149fd717948e191ff213e0eeca4f805704364b44317963f0b8a0e741b382e70b1215ec7f5860aa66b0dfc96252c38e4613b4771529b85420712947c5a72db1457e268947f214f1ccc3708722a0871a94b254feb8e665acc7234fdba732329416080d901253cb6217948c80af015c0494ee38cb211da764c2c915613756b7089b88fc70e3c9474631837a05cca33462f8b821a34a13417b82f656b2200c1ff0a0a4a6a1b1c5010a32144454b405788023794317833900ae1f8c0c584010206018cb0394a5293e01c435580912c7e4f440218363054e18c439196e30dc6182c2bb857b2586509c21f9657165d0d8e031809100864f441b1863197ba1074000462f8fc618ba02bc7e300ae18be20094a500e258ac3178c4929ca58a4a8d84d3165d18be3f184012c565294038843f165e18bca7296e68c5f10fc0c5806308530fd42bb85810c16016639986af0ce6135a02bc0631d923b8c02b8ee302063b54031809100863afc35283111e59015e3f1805700b20ce408193c908521aac1b1442987320a84a334363a79208740c5840101fe041c0319607293e))))) (q (q (q (ReplayFast.packedGroup 6 0x50c10092e911de134c21e88e92a3648221f2c443112a050c15794ef11dd078615787f680eb1ab47304073830e0abc1dc83bb121e01cc0f0807507ca44b43228e5c87cb007c2c2824725460f9444c807107420eec22082af07720fec1fe951b226a134c3508a41227d0f9615783b90776419c1fd906480eb007c2c282472546238c48d8c9511fd01ce487801f030e161412383bb0d4a1ab43b8894b11c6228c48d92a300ea01cc47f822507ca41f4138905487cb252c95188ff088224ec0c3891b044a215c1dc8459114a41dc2ca83e4914b061c48d82250b1e009c1de859b07ca4204203939705b20b9482f43e5844a0abc2d785cd04e220ac96780050f4e4f641f24459875e0ee41de83bf2106421484490790812102c2d785970b9a20ac22c87848ee31ab4352801f030e161412382af07720eec1df877108824a8c22188a51132225447288ef11be236c69b88e909a2239c1e1851112564af41fe928a913301fc44c82251139290615788952a3623bc46f84d111ce144424392bc925701c435683bb003e061c2c282470772229410b86a5075e0efc8b4916b22de45c4325825f0b62165447295070b9d2296a9f8a4107fa41ba3b8c8b300fe23ca0c3c3bb077e4f540c3834d114a1ab43b888b311e601fc4a54771921e01c415783b90776110c3b8889511d2238c47781451c6e1cc49b4830b1ec11dc61dd890f00e2110c1dc8e61254e187c3b88e5904c638da487c92b112a243c45148a5830e0d3400b801f012222924aacf571fb209647a548a5914a061c1a683bb077e4f5415786a50d5a238c730831f12aa13544a388a32ada25024aac027002e04ec0e448a5830e0d3400f8017012239dc44a818704060eec1a68017003e02441dc86ad1c6e3964352949b077e4f5415788a506224d240b087670ed620343e183a90df2255466b8a7f1cee23a40a2935c9cef0ee41dd86ad1cb21a94a4d8e61063e548266bc97d0882219a53fc95911ca110c167887692ab061c1a68017003e02441dc83bb0d5a39641df93d512e6438c0a2935d12fa2572495c92b10e601e4471492b80fe01ec43148a587720eec71b830d29351fde39892e6830f22940c381e191e622cc157801f0afa0ee42c280170776252c04885e300fe39f473a4187914a0eec1df93d5030e1fdc8c492a712fa0782487c07d10b51fde0f5895507760efc9ea81e1a5060abc1dd81e10fee225443188e32a36243a3fbc2af07760b3c43f885b10ee29fc43941e1a5060abc1dc83bb2bfa394c43988e300f2228a0c3c8a5003e005c048818703c11dc606c82af128e57ecacc9309118e24ac1be932683c3462495380d925c6187c2f387390d060e6c2c780270ee204240f0872306d20b9a3b8d1890ee24a9a0c3c017003e02441dd8441077e4f540a081eb2686110c0c3877185464b8a0c3c187112a23a447288e311b623bc10187310fed061e00b801f01220abcacc95f319ae228c49d8941128e23fc463873126924d9406981870ee1335e15783b9077657f41d182c500fe53bc4854a7f80fe335a4bdd39b1105243e03d8e76914b0eec1df93d5114a22cc92b8a7f12f6243c4ae497b92f6260415780db2b325404469490f914a22cc4a583bb077e4f544b9925714fe25ec4c0873104061fdc487822f04f925ee1dd83bf27aa25cc15780270772005c26a843f129625a44ae83a107b225ec89e912c94ff25cc0a28203055e0eec1de83bf00e2058c4a58767101a4ba44c084d5087e25741ec935d22721be44bd93230d8a35d48bc8a7ea5d30abca775257914a007c00b888b011a229445983bb077e4f544b98145055e495c4c08731265a252a92bc8b307760efc9ea82af004e0ee400b84d5129625a41d0807b12f639d489ecd75090a11f409b92ba99af0f6473b48a5803e005c86f808d21be01c434193332dde0eec1df93d50b1e15f42c585850882181c33b84d52d7e44f43c18899115e229445b88a30416145c1ec8cd6a27b0eec1df93d5055e24a44c283892a7924a615794ef26920e2449450df8bc20a1a73ece7707f239f272ec2af077623061fd83ff227918ee00f801701190e8615783b907760efc89c913107f639e2157c3a12de20d1c00f83b9002e0eeca8b863b0bc2396404684430882040c45788a504161cc497495d32dea0de440a88990f4a0abc14482a68c770e841a388b3118218ec457820b25ad18ee00f80170c76023408183a107720ef42ae89fe8c77437c35085c9068e22cc460872f074218ec72e883b24ae2074ae988aea4af0e841a383b909aa1574453925708fa11fc86e56c5914e1adc28391791159545e1a383451129437e1d096f107720eec72c4e5d87425bc41dc83bb077e397486f83fb21ad4df60488e5887430e849be8347059e22521d0c3a12d894df6a8b937cad8b0d1c42d537d868e22641d083470592216a1d1c895058a22621d0d6ed068e0e84221889505a222ca1d0d6ed2d8a0e8c1d096f1068e163c2be858b0b0a0eec1df8895114a22bc137826d06824df444e83d92de55bb61d183a12de20d1c19c858f0afa162c2c283bb077e545c19d8899113a0b2c9ea868311661e0cb778441114a1fdc45784d52dd95bd696a8443113e181c45788b70a2e1d42b79d3d50f05545e1a383390b1e009c19d889d045e545cb14477390e6081c398855b0ee6206c49d875f12fa) (ReplayFast.packedGroup 6 0x58b431b457d872a0d62290c21f043a0de494b837b11f10d6606195e886370d6418d450989aa242218ec17f0639115e46c88f111c222e41be8e0688ab0e5494a44538db61bdc36c442b87b21fc4406842d0e064d72205c015003a0232204c5bb04f249fa1f2c4c10bc90f6e348869d0e450f2632086470ca10efe5b78a890a1e2daa1dec59f0b2e3ffa1ddc67f0b8d0ee65b08b4516ce2d7c9d48b36875f46cc86843a39cd639c43278ea8874332c4937431d843e0874364837685635704af442af938e57620fcc4fb09ea1af42a0418987120e1c54e4187ad9a0b4c16889b0825f1e041d240f7ada2265a07ac5a10c1501ce0398e8107fa454a039c3fb07f23a22013c59b0795007e3968f60802f03dc26984d50aba061c0c480f70aba03d400f8017011a061c039872f087e01c426a80270276134c1578905114e1edc097932306f24a520c3c0730c5a45e43ca40f581ee005c26a80270276157426980730c5a061c6ba818901ea4a541ca87948313005c013813b055e0ee41df8941114624fc4a1812b08a63e447d58fc50d4a12247e440f5802e009c09d80730c5a0abc0c481f90f6e03d443d837900f657c20fcc3b9025607e4158807b10fe114c44142b1925a38720fcc3b907760efc48e8fb507f63eaa0c4c58f0afa162c1dc858507760efc4538783115a114c1d0891d0d5a1a94aa1929c830f005c26a802702761574269858f0afa162c2c283bf030e254c1588189114e1e0c0968509115a45e433b8dad116d062626982af03f2049c18e895f0f6e21ec2a3815f00f61b5c3b68e1d03124e3a18ec3b92a090ac626a8953002e009c09d84d3055e0efc4a088a3127e05140fc81270a12057c4a193970ed245e48c58381245e14844a74187802e1354013813b0aba134c1d783b907760efc21f81871282215c451893f118e24ec095851f056238747d68fc51f6e102c20480330792115c22a83da830f10fc00b84d5004e04ec2698187025e229a0c3c43f002e1354013813b09a60abc2c7857d07720efc4829179273619dc0f28cb920da1ab494e83fd12d504be1dc83bb077a25444af88c907b2049c7db8fb308363e9a07bc187128e22bc90e812f01ee0e8c06c831c81ef48744a380730c5a0abc443844d2cd601ec10093b712fa1db4485875f059a03da18ec0730c5a0abc1dc83bb2d66396435695fc825f04bc4b288af243a01cc157801f002e01c4046810702061cbca6b9323119e0de41bd95bb02e624c2097c47b128e01cc013801707760efc18e897127aa1a0449188af027613340a181e303b607ac09783a3110e1cbc169937e874701ccacc872f29ae233a097c8af00e60abc00f801700e20234081872f29aa4c8c09788ce863b11eca3642b1855e0ee41de83bf1f7a3ea47c784830d4a3f0a0c3c0730c5a061c226897d056107861fe912c830f01cc31682af03c24d241658389070e0dec0c3844512fa22f4a5688fa830f244c46b893901b23622039c3a3063a061c1578073124a0f944458ef10ed6206421593e5130110ae1d1801f002e0f94046831d00e6222c03d8027077213542ae813b12d22474496812b1c390f960398187124a163c01382e5055e0f944c093492aaa0e241bd88d3131248f449a43e5863a009c00b84d309aa10fc2ae8973027625a44ae83d907861dfa039c3a3055e007c00b807300e2023422183e50c0e10aa22cc7752b6e2e72039c0730bc2061c00f858508b20924140463b841a56ea22cc31d00e60eec2f084590d4a163c0c3802705ca005c4be863b01b2566409a95308c770eec18e858f030e009c1728017088e135409d953088b301cc2f08607050e0e8c157801f002e01c404683e5088610ae90e89852d7e0e2499143e5874601c40c382af0e624d248ee919f024e24a41bd885e87470e8c45983e5088622ba1f2c187113a163c01382e5055e4d24aaa838906f6224445b923d113d0e8e18e807307720eec31d88b30bc2396442d95c312ea13542ae88a72d8a10aa18ec94b055e163c013857d002e181c4a783892692251c2ae84d5114604ec49f86b70cee04ac3338fcc856346a40f041379e1a0fe47834073803e005c048818700e60f9409b82b1063a007c2c282470afa178c730431d803e1614123831d10d60abc66b886710ee480c09f8549052603240f2886f10b6050c101816329de1d9c443874d0aba05b44bd431d803e161412382af25460b1447b844312161cc48ee83a285631dc409b83e500e6007c0c38585048e0ee400b83bb05620c740478458863b007c2c2824708824a8c221831d03c2248a18ec773044a0c723b9c1e112150c760f0890b055e0eec1df8959259e1e9c3b587b1063a25c434084cd115e0504101816285630abc48d887308824a8c49d88ff01a6185c11282b10f4e1e943d887bf063a20a44a084d3128d1dc62be85850bc6252c00f83b9002e0eec9be413781d20f94039801f030e0ee400b83bb011e04dc48d82cf08b311643568e5888b30abc7294137802e007c074808f07ca01cc0c382af08b20b3c72982cf0d4a005c00f80e9011e0abc01383b9077e1dcc103894709a613544518941127e2ce40b1867b20da1d9c09b880d1aea5b744a14459802e007c074808f07ca061c2c2824700ea005c00f80e9011e0f9415783b907760b3cafe43e580e6061c47988df07ca218c47182af112a)) (q (ReplayFast.packedGroup 6 0x48ca0e3c017038d227600b922c9133005c8e54897802e472244ac0172399224600b91be8053005c0144593802e164a229c38b10224ce4229431b8f861efc3d887b50635223e81e8edc9117005c8f985f92d51221e6a58ff09107086c730824b2c7521fe06586b7072a230a43dc2032c7121de086808503e907a60f381e88ea31cac3a84873843e086cb644457840e115a3d3c7a72dc921be1c8934e90d70de47f54867821a3662432c24d1a05218e01f936090bf0b1c933457d8afa390a42dc07118ed215e01f94be90a3167c5cb4829895650923f8c20b13291dbe103876e8f07005c154819525511dce101937483330d1c0cc46db871a557a113c655044d18de10c92068afb099cb0743598a3e58d2156d2d1246d096e6728fd11fe6096c71240cb8f060d6406581d7832a0b24ade81948197087415380cb032a086c8459053055a15f4444962103ae060c31b457d815e15f439780cb0afe1cc44bf84d52582259c4a483c3218d15f60ca8dcf0197032c1acc35903ad14b629696a481971e0c065445785920eb2065c21f043a032c94b8195055215f4157837b08ae06522bec0cb043e087494b819506f621b449982c9040e18547f695f7067615f222bc86d1266081c30a86db2c4d0ac6046828283af115c3b982b103ad1dce22b877f0ee50ac61588457032a1e0c46882cb05f23fd222bc21f043a032c94b82b106f6230a158c45705611dfe01280150269115e22b87832bd2040c2c544578efe1e0c065821f043a4a5c0ca82a908ae57a410d810305011dfe1c3877e8f6f15fc2c385e28eff1e0c3d3824b0afe086c2c3877e8f4f0b140ca47958c2a0b2cb1047838c0e032a3b8c7830a361dc23c1c8cb0a0623323b8c50f12ed1c1628793b48afb0d5448a41cb8e560eac6ad885c8197032c0e58025002a1c142be88d5070e04d445a81270ee515f6af480af032a15f40618937111a0dec16487710f06434436a89828e0b0e24af4870503061cac19c87830f2a1ad436988510f9218dc9234795abd2030c2be80af032a373c436478383ae065410f821b043a1e52382c33907121c140eb821d032a087c10d87830f2b46cc17d8fe705563f5a3c1c72b23dd1dce0ca821b043a3dbc7b182ab1ea91c161c481d70e560ce4af4834d117e18dc16c924711861f0418e88252ae6232a31bc20704062164061888e86ab087c10d8317869a58a20ebc195043e086c10e9091215e0aac82e41cb8afe163432185e10c15032e0e581950b1a086c06582c503ae57a40618d390e9658ca0ebc0cb0f3e086c3c140cb83960654154821f0436087447a88e10ee61cac3ca96df10c2414c680908b215e032c1038637055a0d543e387bf03ae1c140a083170cf20cdc46e4795abd202bc39580c3117207f49804783acc21914730477f8bc658ca3b9c8f506fe23823b8c731032a030c6e7888c867b1cac9b141cb839623d43b88927043e08741b7817311aa065411282c504360e1c82941cb871206543b9833d044a072a3b9c21f043a0dbc0b983710d621dc418e8195123e237445f82c503fa143c99d433d84361dc40e5833d069e418a0e5c21f043a0dbc0b9831d11d622e439581fd03951dc610f821b043a0dc41b787112a211db6394855a8e9b008c2c684170a02146428b897911a24bd44c346db868a0dec47046d9a46a37c46f746d58b2215fcb3941cd840e073231bc37f0755162e2bf821b0b0e178c2c2c6ad04f906560ca8521a30e086c9cc821d240611221a9c0230b1a005421e9415082e27fa0cac21d06a622ec0fe8521032a2444395838b054e072c0578907063a4c0447c41cb843a0a9c05781ca8a430d4c0ca891111760e5c2c5831d120d065630381948a1348bc3e083a486a70d4c28489090a420e54488851d09aa240a290c58d032a1424484802306a613f421e84170c0e244428e850b1206241c0ba96ad093613d2284c353032a145c303891086a715f447c835306f20e5448885210d6a1cac2c287c1104a1b54333890309aa1b6a1a9c57d11f206541ac8865040e0d4c48487310aae205c412860726c624421a9c0170b2215fc2c68587002a0d4c29885330a4e240c8ec8911120e59941bf88fd0786453c21e840712010d4e47e80e9043e007410e8015112e023403d8e4b1d0e0d4c7364195832a1e7c35b88f90c6e22ec1ca85210a1214841bd86d90a661b6e96289088db3087c36bd165204e0bec8824509832a1e7c31b88bb072a1b5c48185090f3e18dc45d839509fa24341058501120e05d4b52922310c91b5e28885071212241c39b8f5a8c6f18dc09388968c6f1e7c35b863711f11ade10f821d07224a5a31bc38703fa2434397852107521f1c3bc92a10a3224241c381fd121a1cbc29083a90f8e1de495081692b0e060c012857f0046163400a80b50842107c432843f082e475c09a8fa88b1f1af437a458b82d6143caef88968a430d1c44b4195921a06542c8857f0cee142448883890cca148445d857d11f21ad42c287c1104a145c92a4585a78e225a2bec21f043a0e3cad6452192220e2428d8cd2832b1bbc2be88bb043e087494b88f902d22434290872f054e02bc44b81fd024e065491787c1278915f648685210e5e0e542be886505a60eac3e387c50ec2209c2c282d30436087415380af0c6e54ac0794585921a2194169872f07561f14413821b11b2) (q (ReplayFast.packedGroup 6 0x1bc425386a117ae0c141778c870cae30aa29dc53b197a0c24617453b860a0c1c63942eb86721c6c0f78223066a16340f9854b0a9a0bac254853b060e0bfc7228d828a770bac2c681f3197a0c0ca658c9285d70ce42c681f30f3614ec6348c8705d6324a334c66910d2311c17f8c4a90d30c141858d488cd332343348c2e90c328cc51a85031471217e1a283471419217602181348f5f1ebc6c182f31a8921662dd85e28f5f0bec1868d2a8ee315342a7835d1c9e1dc4631464d8c96193465592f3190d023e101808e8eff05147b047719bb20c44655435d86ba31cc61782fb18850d761ae8d4505f232f22c6c58d0a961544222458d8ee215442a6858d0826152c3bf927d1b1d1dfe3b885510a9a16342098d110c8a308c028862d0a9610842cb8c11088e03a40818bc907fe00cc13885d1105e1d5404180cf80a6015406747718c8a106c20f8c230a961544a548c05088e32646838103177a03a43b882a319d11dc601887f910921e1c3b880ce8b1b16042c6858911951dc63c98d9e8e9b16542cc8cbc8e0b19fc33e88ca8dab0e642a587370d7e23f235bc3cf079a003c900467b8a2e497231ac4e92dd1117e2809244881719eca9742c785920b3c55c42b184fe024a097c10f090a117a00ec12f0c8a0072097c2b12cc20074097821b1cc210f447682b10436398443080cb06f20b1c97542b1803a086c2f0840a8117065410f821b0562022c1558fd520d60bec82d457f9d9e3c3c17d8ef887570c447bd41d78676226a047c14529b1022e10f821d211e3f9417d909c80eb05ac382401d8756023c10f821b10b20074b148869067e075c158401d8756007410d80150afe218404580748aff0ce435683ab03ae032c1bc885906aa21a40a1821b050201c443d44019d963ba417d8ef68757075c047801d002a02340ca821b08020eac2bf88b111261854140827d040e172419c86348aff032c10f80250afe005435b90011fe20bf479e8135036a06e47658ffd0daa10847fb46d5819616341ca96508d6f01ec35b9685027611ec41184ad21b91ade03d82fb06223dac09d847b1046475c8584401843e0b321d5c21b1cc21ab420042b1843e43147f982fb2159023e1d5808f032a0ac416288608757023c15882c6811f0ac400e80150756023c44186a308010eae430866501960de435b88f50e560eac3e088250da61acc35a88eb063a238235bc6ef0195161e20c843a89c3143c27042b1803a086c00a86a50d420ac2282c4d307e9100610d825a859b38949d88e508397135409d412f832a072c166812e8397072c09780cb10ba10041ca888c880318b40eb81950c2a3fb49e38858859b0b3430a80cb06f2597a1a9cf791ed60bec79e41cb825e032c1bc8e07032904be0658379032a04bc1a981cb0802141449788cd063a1adc0fd897713061acc16487712675141628280cb06f2065416492888a0b032c1bc8195118621fc18e88d50ee20b2494c440183960d4c097885d110a21b418e88810a0a05ac06583790d6e223439892c5242e0c2420041cb86a20d4c06583970c0e072a1a9c353039604bc06583790b0e4bac442458781961b542c3839513051b5636a874d01960de428b92988e9b032c1bc8195043e086c4ab89210e564e0c1d5896f0f8e1ef498f83d912891b560658379032a161c4ab872b07561f1c3df87610f4a1f2c42f807111da086c2ebc5e10501161e99880ca86a704bc0ca82c90196065444282c5071e0e54430886d111a1ad41a9835510d10d4e0658379032a0cec16c87af1a9d072e097897f01960de40eb874d253104be1a98587025e075c4c388d101960de41cb831d0e56072c4bc87c10d66143c940412f8b0e256c1a988d101960e4449981d702d2222446881fb032a185c065837911620d1c0978c330f8e1d843de8c530f964c7c0a2814300f201ec2eb45878c0e0d4c2c342c7832a0aa416396de8b0f16442bf96730b0d102e20582808b0f087c00e857f0b0e00543bf95c123ae0fcc3ba8bc30aba1b545ce83f910e225344628523016a3bfa36ac58d0e950d4e0ca82a9019600742bf858d0436161c00a83950daa112448f887523ae0fcc4388879037206d43a58353275a398414096de90f3087c3ba8bc307860f6443c84cf10f9247e0ca80cb05920a949fb8352923b169cab5491b8b4619da48ac06b1905244e0bf86c927de11d41b949118a2e4912487c8af037d243646f81be921740ac17e90049213038c01448118a062b6a2b9c0c5017a2252270c16b09c215cc408490786ca0e5a482c36d0301240e3d282b38c2e0aca480c727249523fe38c870b0d5d1e661ca81c48baf1e6431e45d58b7609e42f145658bae15942ea48fd8b7a571a3eec5b300b60aac1f387dd07b9005e00b96d891f7005c94748f9802e5b3a47bc017273903e600b80f891e7005c63748ef802e5aa2474c0172d11239e00b95d091cb005cb5046c1802e1b02471c0172d2d0a3e00b828e91bf005c9b648db802e4c0a46cc0172cdd235e00b932091a7005cb3f48cf802e40b2465c0172635232600b95ce918f005ca6148bf802e4dc23b2c0170ec922f600b8cc29177005c8fe48b7802e4fb245ac017238d22ce00b925a915f005c9c248ad802e4c62453c017255d186600b861890a7005c42947e7802e1f9a41fc017107d229600b92429147005c8d8489f802e) (ReplayFast.packedGroup 6 0x30461ff83fd22d645c423f916c98174d244fa44658cc604742328152980b196425c4c01a7a64b125ffc8f911fd2f9e7948f2107f638125f0c485091e3cc25edc65917af04749384bc99d763b1c2418ec0978b22241f9468b8d163ebc70f83fb1f711a2e34583ff07f2385a345ce1507fa3e9a343c68b0d0e164a2fbc5f707692ef6268887482bb05747f04bb78d261a7c1da4bab8d020ed25d4d015203e0fe480b4ba38eea07241ff8b9c972f17c42c94adb8042054a265c4cb076929fe37186eb0769290634c86ab076928ce32f86ca92bf3c544af8f1093b339cc89183fb2249271e6fb8f0507f63c1a4e2c0a301cd26fe1f8923f099248440fa4997912222dc056499580022edc1ff8d7c82b7056c4ca90a51c9126561fc83fb1c9925ae46c86ae80e701cc4b5914c9317587c78649898b8e22724c3d26924b1261634186ae930306c444f432b84460434391832b1102164a4bec1f90a7125ee84d9097083642624bcc4d10bc925de0f281dd038125d638887070d5d069e0d881a703e90a3614692190a6d112e968844a92e717e41ed497187fa53e24b7c15303e925ae8ac83ff1d0525a689583111f11259e08b89209283180c39a83c90dba25024b2d3530ac9257e1ff8df892bb0e7415a85bb12ad256e16f859292b309941318e8892af23642a649538dca19424a8c4c907e1253e18f9438929b0c24815494ba7ba121a4a3c5ed090d250e2c68248928316342c94929822e00a2443c929110d04b64a0812b025a262a4a0c993024e268249fc20d02e606fa49dc613241524e61828309200124de44a84cc926b02a40fa44f791c613da499c6c109e524c608d8152925f0e5ca33492d858a2712495c71709f124a61889684924f0b244ec41d7868e075a492c9bf058a26ba491cfbd062240fa490c72305c913c627881e8923f1b0427c491586da0a72487d1f50df6393a485c30b061a3de247ec177005123d62d0941e912f14ac44b417d804205f48fb84fa91d70d349c548e1a5da242c7a148d582560d1c39883872aad23462d48016911b223413182651d5d23161da802f2c0d01a6034806503e9230e091866128d104be325812e916316548ea48af8b364ada317d4d30c5e5292454cd7f05f634a2452c04308f103461ce839b01a2043244dc89b114a3f242448faa914b11f423f8fb0913757e47e64893a94a50e41a691fe911b400487a826b1cc5105620b84150bee13da41fc83f01e9222e0fa88df08f100be0178914911300bc47e4885805e243a1e4c02f0791220e017888a87b700bc1ed47bb805e1eea06ec02f01b9220601796e290ff00bc961487d805e3b8a43dc02f214d21e601794f490eb00bc600484d805e4e1a423c02f1b09201601796a68fcf00bc6d94743805e1d0a239c02f08e51a1601786848f5f00bc4544659805e1962328c02f0ca11e6e01796628eef00bc3bb4785805e55423b8c02f18151d360178cf4851b00bc146473f805e5202391c02f26ad1c6e01793c2823b00bc08e470d805e22ba334c02f26b11936017923a8b9b00bc8e2458d805e49ea2a8c02f1099153e01787e68a9b00bc452454b805e47ca250c02f23f1127e017921a890f00bc8f64479805e47aa1fbc02f23c90ed6017872283eb00bc0fa435d867230dc699960a85d73a7c74684211bfd0a2e017865908f108ae01781a123d507ce017891507e507be11287a8827b160c2bd85e281a32cec1128b16819f1e243a28bc4810b0ed410b809b0455014612c81ee805f0d742c681f329b6127c068858d03e61dc40178085197a30bc24386ad18461d34028949719310146028858d03e615441a483f90f9e1d14a4285cc810b034404283110d5a2f5a042c58d03e6152c2a794a701a21ab424f8c23010a09946924085893e1284611802f18e60bac94683490f9e1d141fc805124c100be175849f0a9e1544017866907ee1c34a4f808518462f5c2a6825100a21d34188803b29761284946884507fe3214692402f893e1dc41db835d0b1a07cc2a78551197a193464f813d185e1c34a4f8487021e308c5d4874d04be033c017828b0f9a211464c8805094a15dc423428b80a2085c3c987850e7e2f8414582a118f919a624f8c57062236ea2a6c49f17b60c445d144a1893e368c1888c5086bb0d7424fc6a501a10d7624f8cbd1b060c2c1ae8d4518e6045c2c681f3095250746ef8c28893f127c6498311189616340f98ddf036e2ffa24fc58d03e60c341878c2f1bbe537c5f342eb8b1a07cc228849f09421dc20f7c3ff190a2112068c2eb01a235a40f78d49061a32320f7c2eb191a07bc17580d11ad215342c681f30a960c44a688c4683df163437981f281a30bac1ae8d270b1a07cc0f7871b0d42034411183350f3619a437885a70cae16340f986a3894e19da1aec35d05ea0bcc17582f7197a3234351858d03e6152c2a68bd71bbe12d45d58be686bb0bac3d782fd06ba35243528d8286bb1ebc1ae82eb05fa35a42c681f30de2523a438c4a70a6d0d761ae87ae90d3263c095905686bb049416b835c8f5f0b5c17587af10d2311c1aec6a506b921b600793948f5f21b43d78c9290db0bac3528d488a7712a467f42eb8b1a07cc2a5854d05d614ec4368cbd0606324c0dc94dc90db0bac29d830705fe360c434c58d1c4e07ca175c2eb0d420342175c2eb067219a42c681f30a76)))) (q (q (ReplayFast.packedGroup 6 0x9ec0d481b920aa414a82dc2e108da0b8a82ac0e9049600040c187590e8a5164220862d08b248fc2d685cf1739414e35287bb12a2116281fcb6f16c62d1cafd86b50cce400a69bc41f05d52d465b78a3516c648a45444b4f877630ca59acb3509a22b9e5738adc966b2c1450a8af12452298a587cb47169e2cd45878d3716a140f63959336947b28f451a4feb94de0b145314fdb96de2a247ed8feaa05b29bc0698a92a057231c7de46178c2e4cba802cb4316fa2cc469b8b8ea0071caca2d924688a7294c26c8452912f0e3cacc86cb112e14ac09991ce9fd72a2499f8b4682f718143828739243230cc70483bb02f631227f3caf1058a2c8a6c1cb05071a298a681cb1715ba0b144ff40d181a22b7254ac6c10cc513ae30384ea92b70a6c4ad837289d72a5415192e30c0a030405d80c317c6032c1a783390e721784352869902060a041118d83021a1104a1f8641258229042758c33047222b40bb8c951f020dba275c223021a041407e84790196154c68184eb200a4f2c9e984f1097113ae275853c9a07088c0868105192a01a444a815315023f24962417b81120e640bd8d02952b18141a78be301961ce42f086a50d3211043208fe703e249a45208feb0416400c9848c370d864864a7e93d3254a20543d2902b10da02548e084d106de0fc414483bb04460ace1c49583070e0acc54a502b854e0da4435500595023ed67da8e86a0073fac54094fc9fd719047f392690d321ce45f18553122e0834acc95bb1e320354a334fe78c82110434c834f0bc21ce43028be30196154c19c8275010e0224a0b80ff020e0a9c9518fe51fce13442a093cb200626fc7e880a71fd5400e6bb8fed87322a027f5c4d12796154c2a080950d4a0ce40fa84c52692311c0c44fe78e7231241dd934918662a027f2c5ff019622fc92c81c32b763c64873853a9fb3032c14c837305be2242499c65912653f5e54092c49fa302244488895023a13327c8c2a125c52f8e19c94fe8eb31d643c488571f222f8a7e4c4fd27a605e49e54fbd814e0a72623d293188e4a7c44d4fb986d20a9a7dad163204e51cc8ab4a4b823a21f251fc263209528b651f8a391496288c69b8a2c983300043f08bdc8da31ca436848a79c62301239ac7e118311b4636885568c07180c39a88a7113a362a7d9c96122653ebe1fc91489f57041c07f81f4985330a41da4887824a221a7d3d5af05c13e4663c8f838072518a0a5c4d7012a116490a82e5029613327b5c5d11ec34d4c42b4e3d90ca3fcc71482571fa9339671b868b061601ca432cce510ca098c1308e3c9eb733ec1268c889e970d8417140bf80d2091205cc0b9017e00a2794c3610f5d33a60ba8ce89e4f58c47ba84e70a6d3c7e06981629e330a349314ce983ce07a40b98ce882c705140b1842b0ecd3c56894901304d639ca77fc72b2c813bc611182430b1b04342c64ee399923b8a774d383294a4f52771d4a527ce0fba754c26b04a2420216dc2db069d3a7e20e90ca8a372b8456e851b14b13a2606581c3038a010c46f4e8391c613d2495c1e7125539de8138e8704d6458a735d3df14b939760f180ad1131393601080a912dd392e280851914c137c628b8df09c9318d4a1a4e4782a2332419283ba9c8b0e6c44c802903ea047c19b4e438bde52347138adb03e938c629e84d50a7d389e47196929c3f0084a4646db94b2283457086db15b9385e5068ae1157e2b7456b8143294137fe5678af1266a2bd2562ca1506862b12560c343158125be326896e95cf2b1455c8af71a6e2b9a6fec5190a2229726fdcafd0a1a298a6fcc35d27ad37c62918a629bbf00f475846898d12171a27cc4f909f612549384dd9a91a27fa6e7c6f313fd36ee7fb90dd05f642c26d9c39903e936b69558e30880f1fdc56e41ef880e07ba6d2c5ab23ad368e9758b0492a300bc4a881f49b3325d4723879a8f53101c3d44d8fa19e39541ff90c69b13226438d49719fea433c72a826b12e136160008bad07fe34726c1d1a728712d667b7831121a125c67fa90cf1caa43242cc803112e128f65148a3d143e34dc52447f396b22c5c5a387f316d50efe9e983be9aff22dc91c4d758d0e0cca6b4c99b00f629626add3b9027d353e2468e909a971a1c19b4c058ca2301269ccd3904f9119e233853c9a9330dc1bb4d45814210ea69cc5bb0eed1b1e36186c711e530ce1cc83b5093f127c6194d2b8d860dda694cddb08363712693cdaf08363692692c86d27592ce659c93229a234ac435786830491341e5288127154d340e463889503e933d636494aa99d3220436546778b4e0f2433b49ab82ee07d408d8376867f26ac19f898c99af134404a4adb80322b6a669c4f50d95330e32c927083e3077c0f88108940754b45018a44997b00bc1fa4cb180d20902655c20d037d327e3888361066d32662c68776992b041407e81f499271a1c1da4c8d8e220d841994c87a042400c17e8f4098a7314c6fe83ff1e4d32162a0853d092a1b12641d34915b931f6399878498ef020c936940e98e7187c1548195073a1ce4637c8d9076931a61a18ac898c716341234c5783fe07ec4da4c539e323c7c1fe8dfa98a33144819848d206d3146245848f2099312e245889a988f226c247929298871dd4939889b05f23e0a61bc5ed18671b0c2c94c2f8256226a614cd8b0d12164a611c2052dad) (q (ReplayFast.packedGroup 6 0x88c086867709a212bc2538e43121a05ec9a4933d06f2205415387a505120aca0bdca3d0eb205ec8a081271d6d008e303802292b7032c4ad8374944f047c0fa451b8a364b1456e425595822842127c10d049e095463f434186960d045134a2d9eb60432011c645004523760bb8c9486b74f4c6fd40238e722374065835b0046040c06192d5073203442ff8605054623644b58df9140a1994220864125820ed43588a2d0a7a2cd436d93d31f6523761528022811739ec86082712291008e0118a7d01a237e432386410c0a17fc220835b25aa0e6446e80cb11b225ac90c83b50cca1ac40458a2d958a57cc9e986d11592555453348dd8c8e18142ff839906f20e3c46e88d912d648641da86770d62134456295f327a64b2418ec3471459008e53e80d11bf211041ad8b0f002a008c065831d282a523459d4b0f94fa03446fc86470c8218142ff844106b623644b59219105238240458b0e96770e3c587c53d14122b9e8a0898a94fb0d6c53e80d125aa4ffc12e88dd0c0a17fc46c83990882190453785c714f1237619d88dc95271ce43574a7d81a20d6c96a93ff07321ce453e80cb0bfe181446c84410c8229bc5a74a7d81a20d6c96a93ff04ba0d6c1c7837925aa4ffc1cc80d10bfe1814220864114de0eec53c831d180223b253cc73911b230ca537c7391b323124268867694132964a808adc937f035414e47b5a97258921adc73901a217fc302835b015e030c15282a301964b8c4b5844102064b046fc8a8123e22f7433b84d115ce4d243d4c33b068e28221adc641088218142ff873901a2022c1cb80cb054e23644b591e906b649a40f883b50cee1944253849919a50d6e068808b020e03fc2ff87390c0a0e5c065896b0cca0a9c14493c92c7e47c4a33875305c231cc33b86b109a225bc0b387a915020d6c56289be86b71cc499e8815102e1ed4412835b0da62b4a3d4c7a92c9a26feac783972ba91ea61cb861715024bac28ac2610a29185e5409348811718142ff873901a2185c93481f11bf213ac4b588dd0676022a275c4eb0ced185e0688591841a190422086050bfe1ce4b1d93c92c7e23644b585910e2e194c33b8ce9094e22122c8c3b503d207b423684eb894e12bc655446d98565b6c26b8583247e13321b2c39f00e508966348a1881a3181c06841ef870e0dec53e40d1888603420bdca79152640b45378617153d052e28f852317110346356814b018657cc0a582a5054613ac05780c30c0a4b04081844101a20a0484f817b140a088c08686410672290435883a3130601ca0bdd58f00e62a240fe817a81a31ab40a584410c82040c30292c105464b8c15280c3015e13ac19c95f301a20e645028a410d620e8c1b281ef07162d0c5828b7d16622e4c11282c50f5107be53c8a63152629bc7f581ef15410e8eb23859081a30ce4ac780d114821ac40bd836580e650e47308b051be240f20bdcb6f168e2a24395930081a32654068414b8886190423692d507320d3c0a584410d321a942f0873906ca032c275833924320ed40bd86b1054e0a041b4909f0746260e1c48637870e2aa21d1c53d07463ed426883bf012a4be45d1417b8882178413a810701fe05ea236c34f0296110435285e10e720d94275833908da07c432087bb0c6d22a629189308c6f563c15382810512427c7ed807325f212b4a98446d829613ac1b2834f04ea0a9c95194670042035442e82e10c8209d4951844100e21d64a0b8089010e563c35285e1020e11b438b89bf08b111b63528a411152323a1b2c14b069e1a6439c820d09d60ce41b281f124d2261c32095bb0386478478c8a4109fa4e94358846d0c6e24c45a18b8916a60b641e1837b220124c61018875871240f231bcb6f071240fa236ca2914a628d45218a2f05b20e241e1910086cb18141068441019609d40438089117e0a9c951828f2b763f9467f84d708da18620a5c14b088207c41bc834f09d60ce432286410542191c9718281213e1a9434c8a410d620d941cb921906c20e8c268809525f22e8c5a843a3abe628f42c89531024a4014395903d011e148c54f42eb85d6526c1d1859d0c6d16465b783bf20790d960a581f10c820d3c22086450502427c10d8a410d4a0a8497185ff24d20de412584eb067203a40c1820d071e1ddc2c1889725f240fc629815b1c6e396401b8097016e1d6c3c7885704424e442ce918282971644150834f04ea09ec03884eb072e11043ac887509a2190422086990d4a0e64a0b827b1482041c07f83650d8625440a5487589d601c43ac86990d4a505c30284d7189221d4498885d08b2485425c49318e720094aba8b4e90eb1a6439c8e310c8248623accb6f146a3bfc54445918c820d3c106844120a6134462486990d4a1ce41c782a1282e09d49518089010e09ec0388379049613ac19c862d01d20eec07f8a3d161e080c59d87592756164417081250346126c43a81610e2e1dac33187c31196491c4c14759830606a4254852b08b2382449887bb10ee51645ee80010eb210743a295191b892cee5b78b3b27f62da2829c38f069e0de4275833909ae40fc320820d08821a6439c81830542505c044808704f6092c31680e901fe414c2c8884d19fe51640008759004200942368745291a232c2d685cf1a511646106890d19561644674505381fe0e3c106844120b61a9439c82a1282e) (ReplayFast.packedGroup 6 0x3b62468ced5205e108482046938d26220447748b5a0323b3c20e9014915342fc775841d2175229e0ed81bc912f148446848858a4223ea3acc2030eb10a3e065828e907f17b441f48798a162402429d3f911ed0e1639783848337148c0cd48158a4222d23f9c52110a5093e1278a2c8f4b197c7a5477b807e4f6a2c6c2230b191d6630a920c87270e4cb554637802e11122c8c0170ef5146e1cd8878870b172c96c438387064e820cdc385033514567b68ff306224312275c605002e007446586190b8d052e0a5851d155112869e5814b1531114e9e785190a2e0d2c533444386160c347cb444181ce07d2175c17712b50ace7b88ff705f242c20bed6c713620b2455a416b859e249200bc443002d022e9098e44802f181c00b402382d24ed200bc64500461a0c0458903073603a43168017088219040b580c3018202ec152949d0f2e032c19c8899066e325484f817d150225c4039851a82fb008c341808b0176030415280cb11320cdc30285ff02ee05f453c416b8e72008c32087850882005c2ff86450d06022c48180e9268649a42f38873066e0ce484f816b0b0608f415981832b325b0422983790542225c1c782eb25f240fc3658e371cb2056c62984d7006e025c9ea80b709ce1d6c3c793911fce0f0cb704453802e0accacc80d5041a008c341808b26860cdc0b5823d24d2190439c94672b763c62175c0230116005c9a18be30bcd0ace01186830116005c9a183370882427c2f383390e7219043c286b10c8a240c074862d05d60acc229898312e1114e5318a1511522c12159c2eb0116008c00b93430bce57cc341833702d608f42208223067249a439c864126922a0490c836f27a60a2495288150f4a0aca1adc30d05ee4032175c08b0046005c9a185e70d4a57cc341833702d616b4220909f06721ce432087850d621914481837905420e5c1a892192cb238c460083a32a62478404a849b1cb238dc0ad82eb04c62854582835b126105ae22080230d06022c00b9343066e427c43992690e7219043c2860512060e6c46586c10d0a135c0b58245001e006c3b891d7026a229a0b5c64500461a0c39c88730c0a19043c286c10bfe29e4220808b066e427c2f38339002e240c074862d122e3e44718816b2b1e25c46fd8fb482d74f4c7eb40178c8a008c341808b0e72240c1cd84410c821e140b5801708a6160c2508e471f551286909955319d2241c2758ac088a7005c0b583390046240c04586452c761a0c90995530e7219043c281070882024402193c90c0a501cb1f85ff0736232c91f8a790d8209141e49467066e0de41cb81e32692221427e84590fe5005e0118903011658ec34192132aa603fc9e485ff0882105c04880430c0a501c1cd92a3047a3e4400b83c910d63bec976961682d7008c481808b0c8a58ec34192132aa603fc39c86410f0a1ac49e485ff0882105c083809100861814a03807107362a4c8ff8591066658a453784d70cca089c25381e3044623bc27a8ac908a60de4153828902d61454b2386371b06590c39584a08a2b4f4c87d82f51f2505ae1bc95f314fa4f4c368875902d61454b244453abe62b9c9a48d032c863fac801845316fa2e3c78f8b3095cf57cc53e93d327460d140b54a7d868e0d1450a497192e2256471582712051289628c851715191e5e199955b11310cbe6ba821b065d13ae1b682a6863b1204625917c82fb08fc456408b8116008c05d821f0182226430285ff0d0e0e6c3238641192a365c1da408b8882008c0be86450bfe087c30286871526195c41487390c321e14465860712060e6c51286770932129c27588cf0f2e49a49a184f5066a171418e8a7d01162b9c42f408b81164f4c4c14a7d80e6217c78a431d94fa0c7442f4ae7873e3962275c6570c0e0d849c684eb072d2b2611e813e95834f24a334a7d95ce1b6a467d63f054e0da43d747978c0a008c10f85ff0d0e181c1cd86470c821c8c1da8ce924b23ee465b44a19fd60b14b208a1e82fb1814011821f0bfe1a1c1cd817d119e197c250417d8f2e008c39c831f254617fc303839b0c821c8c3c28a251f7205f20b5cb0114ce2bac398816b09c505f68fa86cb02fa519a3cbc2a11206008c39c831f067218142ff8607043e0e6c18980e90c5a29f493486411cc21c8c3c288cb06c23ca42d6839723ea32dc00988971956475c48e84fd1bfe3d5c793906d00a64f043cb879305561e1c7f48d6f10ae428a53ec7391206008c1cd963f0c823ca43c24a3d8cc2539c8fa490380460d344814a25a91a382401091f69207008c3228643120608dc46586050bfe1a1c1cd83c92ddd240e322827e91af556c46b417ba26644ec1fd8e7a81a346048c783fb1d59008e01180d10bc2190c38296ef0c0e05ec1ce80d925460f2411988fa82f7008c06885e102f6040c143446d868e0cec514436586760d1c512417b804603442f0817b050d0c761b28e5882f717fc01180d10bc2190c38296ef0882021c044817b0c82041c07f846d09a223bc25784a7189224342e395f304460c741a38a3c863b1ce406885e10c861c1408683b50d62022404384411c8617fcb77866512060a9c815896f1f921b4418e490386f20e5c90c93d3173e0c72236c46d03da19da3acc20b267a1b4440a8b5d12062c6a0bdc0230112021c03880d10882041c07f85e10c861c14b77882904fe))) (q (ReplayFast.packedGroup 6 0x256c13288ce89e30e7402c947909ae024c08380ff0566015c481815127aa3eac51e91ff0d5650cc27848cf98a23d1c1fc8f448ceb11646244635973a099412c8f3880b3135402c436d868e58aa0aec39d057e0b044b789050aa10166481815d0ce6391402c86350566240c038836d27fe2cbc83487312c5613441a38ac086db057402c963f2b4a19cc336867512060acc04986350f4e041c07f839d057e0b04459927f0b0213441ed896f06da1b2c7ed88cf072e2a04aea48cf868e3f8c1b3cccf1429057602c80930c6a041c07f82b312064f24b1f815d119e2cbc268869511de25cc1cc839112de0d9c8d54973a8ce0e544b8863f0de629fc12785192c560d1c6ae48ef82ba240c72248cf80b2057420489030bc74e64222415d8c6a58fc02c89030566024c07f805711fe13440ae85e316311d0e38e870f0d5d178e22c921505ca0b8425c857b0cfa0e6443d900282bb016431a84d111fe25d404980ff12060e7415f96b718c649fc39985772005016648180930c6a041c07f839b0e86016433a815d0d3617542f195672c52233c3a6415d80b2024c48182b30c6a1a0c07f807111de2cbc39884a712e641a419a962b0282331c0ae8beb824e25c24b9c9030566015c0498b190d3a1a0c08380ff0e860e6c038963707b625cc467d47106c2233a4b9c333198e25c44b98345175209946ec497397d658aa477c2b30cda19d41cd89030f4e0b04459823d237a25cc477405992060acc02b809301fe4f2422280590d4e18fc7f3843a80b3240c1598635088a1a0c03886af0e4a01648348335273258ac0a08b2f068e4caa02cc9030c6a1a0c26880591aea515c97f4d7581261a0c31a8903056635d400793c9088a03fc02b88ff0876522c7ed81070e86134402c9309072e400c2bd82e723553f8e1cb826f04c22a048144fdb82ea3f6a31ad63f27921ab426886ab0d4a024c15989030c6a0d3a727cfe31fdd18d6222839b00ae18d49cc8b1908b20c847278fab09720d9c1af81a92ade40321b3d46706ce0a9a806c35f03520e5a31ac39b00ae0c7c31a8459163118d69688f1318c618d4aa5500b85f20c448304ccf999e27e2784d1412dce3b5420d8f089ff756d47ca4fe99f564e341534fdb8a5632aa727c32123ea393c0bf8faa9bb33e5480f82f921f9333e505855914312cc69c8826528a5292e11e83ba91573d2482282fd201517de132882285674f2415944138be6104a159c2b32c7e024c083963b149e14ec2fb870d17e23fec00045f78566010cb1f885d0276135448180930bee03fc048806302ea18fc45545f7856658fc42e809301fe010c04885f70276018c26a849b095e14ec481897511fe333c455c445194e10ea2fbc2b3008658fc09d853b10ba024c07f81070122017c38d963b12060d3c34186ab24262cc44558cb703461c4c2c4857b1026182a159d41705650e861cd815129ca47fc7d59471147a0d9c31793d48567292c352963f2c761a743508fe912063c6437686ef0dba07141d08dd92b4a15442fb825d14b20f0c1594dd99e321bb436e88870f0a228c3128dd88bef09542fb42bf857e4b7a525c5151fb60d3a278c4f114953f6e049839b1fd2240c806843f09ae05447d58fdb1a6a329c27793d4a01b520c6ec5005947a3eaa7f4cfe90126134426a86750ce603fc4819003888a515ca0f95d7284e10ea7fdc4211a2d3fa67f485149fd70e2c9754fe9869e13543558903088a3f6c7f3cca7086218d43c24fe590f627fa6d9d5a50cae24e608f811b1b660b8a28ac9390a293f6e3d088fb0622365a7ebc5f308313f267fa8823218d3e469a48a149eb71ccc3574beb8e6259024add45117d6256a2fbcff31eda0be485645f38be617da16ec2dd066d255618f847512a92cc61cd8b30927324e479e83071ef13d2e18790009e4f1bbcad84f1f91de23fa3f1c20d0fc52cc6a5a8b31066d3c667e595b08b9b20149f985cc9e2b016c77fc2ab2a3d318e03096010f0a318a76fc54d14fe032a598c043166253225accb591fe9221e1cd868311011a4e34f869286a7221c1a94ed5a2823c1273dc60912d52abe1658aae9a074e64a414c69807e31a2512cd03144a3f6a723c519151939162bc80f49c8741c483a841f1dbd38c67d190290622459a5f5d45117d6122c8ce4e2b8e6625aa6ffcb6514622c4c3ac8b369a6b10bc69a923e9bbf56c447f4dc98e661bd2649c39b19252cee59d94b69b2f3b2c7fb841d1ff5360e98a8b4692e325c416896548af316042bc85e29aeb4f24a5988d69a073f5c7ed4cd3ac5e584a647c0391bbd31a601b803b1d7531265b282d115ad30063fb8b6c97c7172cb6a4b9f888a52249cc85f508752df60b98fbc96bb13549c04b5380c6581a5a8c44508762d1ea44969d28792d0e9388f7496770b2c5568343140d2cd6587934915e10d061658abc84ab0d0412a44ad8b5212b41e94b31841a1c32587cacf06fe2bd2573caf507162972564c6910d3a2204ad84ac38be256c23d3c5210f4d2b0699591dd158529e62f880f494e3478ca0742c191660b02537c6bf28cd28b6968844492e359541628a7092b7460c246917e924b493c2c642bfa80201849ff80d9057d1df62c4877c855b52942e282ac9207005c0494901863e1c8c27548fba1ba43ac20e8ef691ef165c6e483ca91a3234447b9033083e3b4a47bc41b083a) (q (ReplayFast.packedGroup 6 0x4340008d63191205f443183c312c9111e32284070bfe005c00e87390c0a25ac32087b50cca236430382850cda12bc25384eb088e4e6421789731e12306480782a507b635743588ccf0da23752203c6450e72005c00e828511ee0e6cb1491890d0653940ed81eb02921abc32b8607119613ac44484d7095e129c17391f706c225b4203885f09b2363c4c193d31cbe0ffc87848f78c8a0a1439c8017003a18b430286070bfe25ac1a28cfb218642ec72990512c3a00cc2d888f708f619da203c2850f6a101a6aed12320c639cc89490131a8b16c46b793532979333e1c48b0499730fa426b495586d22552631d69d0a6d31467de829d0032028c62845f38be6489a037c14f00dd31465de94cc98971344602939e98933bd41ff8df2813b02746a244d9a1b2136472b81571ee1311e00b862d0546311c901816a988f42ec82890c31fe60ef42d88f6a8ab326d44cd89b90ab226b2617c0ab1b052ede9a489b4880f5874203406f81c601ba368c5170da12e7e89a81e11ce92e2617e90f8966b07ac72e4ac59cea014c8324ac189521502546c2f7061e3dea51ec131034200bc0144a0b818a02f446b498dac520d124b9c973131905ae0b58a0a944f19642384a21a00e0bc481b429b8536164a505cec9135d25ce1648a0692df01b446b4969801e0fd21a2c3450f511d8e3978762913712d444d854a839b26bc56a81cd15bd25562fc86ca920b427c482493f82ba0b922d5c21d0b55220e00b84468e4f24fc6fb469fa35a1a7c39390d08b57220c2d5493f9e1a09ac7674865a6264eca12dc25b1c7a2194a58491b8d0e0cd2482d4e507de33242e08334920718a407282c291df4d442c948e1a3fe470a467c2032bed229e02a946e8d1f01a497d45ab8d361a3c2a68651123512c62d584b09137194c36f891a90d725a48094727860e3fd2173c15d05cd1a7e8d690b88d2f129c2a046759e76393c17c83112129146e34f86510a350dfe1bf8aca8c6b0e241c38a8c87430e841fa44e195122dac2708b6e87172d9c1c58a828c37220407a45518aa240ca1acc359153115468c082fb2219146e3658bb689e713cc18682f3222113ce81b82f7200d13c643588e088e71cb43938b8888ab064c0c68fac8743493c444436d83c6229a18ec1b3035207d215fc9710252334a02cc09302060162159c8e309f5095606581b52d21089e7a58f3c844b58ac16882c51441057608d8a268123186c2e3408b84360c94445405992060acc3d380590086024c07f810702ba04f49e4963f2966024442e813b00be135438d8cb701161a542229399165e25cc722408b869e1a5c045415d80b2010c0ae963f0395057602c804302ba024c08380ff00b2010cb1f94b30122217402f871b044a462425794031f56068c93a42258566015c02c80430122017c04980ff020e58fc42e871b120652cc9e4834f07363eac0d18175173e0a9a0aed63f02750166a0b8093044a10fc9e4890302ba15e420b813d2c7e016412a834f0aba1a842699271044d09560498225087e4f24481815d0af2105c09e8059020e03fc1cd84d317ae157435686a1044f089c12a825d988e226c246831c84ab28441a38f08844f0d14784415d84aa08942ae8561012658fc9e4963b087e016408380ff0566240c03883a1069e134c2a8825d09e20afc1e18001044e3c642d3948d0dba19ac22a8ed509e605741b642bf844a157404982b3120601c458c847325360afa1d0c255044a15742b080932c7e58ec21f8059020e03fc481807107361a0c26986a5044e0e8431a94710cae24fc9f7851b08e6104c93983c3123a3b5417f83051f3118d635296291e32221c36e858d114511ce5068adf08e6296228dca1115e62974239c72f2c810e8604980ff0736041c12a82b3044a134c11386a50aba58fc9e4843f20d20e84a3886570652146c7f443a18bce078c20a83451bb2099445a4255844a15742b0963f00b20acc02b890304aa0d3c23988ff0e86134c49084590741178e21092ba88e709541a782250ac20acc83492b124fd0956112855d0ac2024c02c82b300ae240c0388313130a09542698473074213c44ad88cf18d2166411087870f26178c23a84588bc7311c44d8f57091a312c31e917089e3334c5088af325be1cbcb20929b14b90e866248a0d074211d4617447392060acc112805700b215844c284d304aa0c7c33a84590743283456f8ad910d61cbc1c1c12b011d0956112855d01264f2402c82b300ae240c2698255070623bc66993151b510e0e62489550c6909561cd810701fe015c18f83250cea3eac4ad826524e623442778472844b016404982b300ae240c26b963f044a1ab4350813d04aa0b941c18cd316320f0c3ba43839206089415980570126016426b86ad04aa10242f14255920a47fa112c0592c7e135c04982b300ae240c27886a5074208946698b1927fe0974b15834702563fea112c059012613c435284d72c7e0e8434e963b0566015c15f8293052e154412e96b70c4e2ffc4b78a3d04aa2b1411283470706282a51ecffb17522cd4095830b1f2125be42f8e168aa3154436e822324fe16fc433c867185513c602c84d70566240c2788b1912060acc02c8cd30126015c22c8905069e4ffc90a825d06da32e2482c39b02a240149ea44f180b251e4049890309e20d3c35788ff0e665adca2b927e91df) (ReplayFast.packedGroup 6 0x2db20e4c2a50d4a4a5c0f784f1054a557404a92b3093612bc08a835b027207225cac2811cc22822562cffd155f0c3441190dc905b28b419c95951c0d0d8e08a811319290d661b18ac506b10df67fa90cf1caa43246b7805510590b164b8837d155e580c1628b10955f0b445574a5786f6295a534ca692b0907262808519150d009e35282a7089e49a401381c9172a3dac355947906f20ce41cb8c7507464fbc37d921918ee507c218958a98ef4b7c97288c30e260dda5dcd16d10923a425cac1c9004e0a9c1bc8339012a0e3c7a348f7ab4e2e520e4c027054e113c9a1926903e203a419c86f327d21b8c3758395012a468447b844525a2135ca3c8e8f099a47d40e48b9d0eea2f0c138805518ed23deb1888f6804f0a9c227926903e23d947b880271ed60de419c8397074633d43648a2d16320a0418f88c30d5629044a186c5003210c4a4640279ee246847b2847b054e113c93481f10d9a182430086f327d21b8c37584b923ea11149688b1904960a0410d858d0b26192432c843111a2009c5dc4f719eca0a9c1bc844f067212a424d8f710f3e35fc1cb93ef07470efc1d14f71854e07c437186eb072a3d5c4368b1905020d344a14f65854e0de4227926906723d945168e071ed748e465580db29053d9623d82a7089e12a424d8f650f3e35fc1cb93ef077e3ff476d882321b13d96153837906720e547ab8e0798021fdc7034f57a5a23d2e06c85909e8f4d2481f4f3da4ee3a8c2c1891e9e771df465b4441886627fa192c069064a11023f9d2d1213e1fccb2e82ba968306245408b4104b90ab61a782ad066d1e863d0830f11f53ce6473889d0cc53c864c486e10cc6239c3b283ba9133506c44c4799845e0a0229ac5350f313c6e124834d048928d60f281dd03790b769e882dc89c3088c08644df85020d343bb43a3abe64b145b784e115122dac51a83a309be577a6bfc131026635fa788d45704893beea2b87769dc7208c7fe4edb9ffa43c41358e5e85bb1fcc15d81eb05ba1e0a664ca0528361062033c39b07de3b8c3cd8cc907e2160c033836a9dab0c84191836b03d207d2764c36b066d3a762d088589c7f529412094a300ca10ea703cb171c0e2a225e4c6db0c6a38fa2cdcfc71df636a420e859b05f6440a5b6d25d16da2f2458b4e95921210ea509c073132a3a3a281ca191426140c50a490981be2422747c881107a0ed2743c70b2d853a066ae895e908f05744234dfb9c9637ea73ec70922e9387e9568e089b7f0fa4344447188e249c470f950e956718543098ab2961b163447349d190fe0c3471b43a78c2a0e9a4bdcb0d2b0a18544e840279046009c4bd4841a2321074780459bacae3c5a013c0270b3621020d2c1af034a07d24e8c9d1070e39f2660c01119811976370865d1b7d39f654d82072c4d27464d0837d13a11d8e5418b6516261d8c4eb4e779f523aec1488f6484a33a74128907e92f725ec76e4c139826120c6124e738b623132735c0cb0c12227437a4da9a046440417d91549313032c304898886d707d41b582e69133226419b49898dea1c4c4c4450f8d7a457a1c5c38b0a1d2cfe428859d0b32460a51ccb1b16e22cfc3ac8a38924b24941224a29945236a26ecc2f3061a39c41359120945328a46ec4abf957e283456f87591561397617087bb05c6057421c95609c2f1854843450f9c2e2d9c541850f16c1393e32c92769c7b3a1c8a883ff22c5385e73b9027104645426ead19b1ba937de28f851d14cd376681890369bab45ec23f9182954b147428f8507154936a6826967d2065360e8ce917f0906465a6bad6151d1e11fc74a4d5d883e10848a74d299cd62bc21acc36306b1311e5188ad700f2275a5a0ca052b920dc41b7865d29cd29365a08b91149a1d645964be184062f2630a9626973f45fc799841d23292b16283851f1541294e0ba84f48daf572450291f486b70d6c36b4a2f940a4eba514c48908fa4122212c7ef084903ce05a80f293073ae420e8f9c92f71074822435b86b64134179911e92c31c4438c871d185124e649c82e491ef2d8ca808a8291df28a45248a53145e4ea452648c19bde09cc76d487fa93658648b883fd230521de36084fa8cdb2f245f08f1b1e4119a6334830905e23df2334cfa505de442214dc669053619b23ebce8101de3c423dac02f03ea07cc06f80288cdb19a44774361822e1eba04dc017003a0d8439e8645013617fc142860512d6236421e8641068a0e6c482865109d51706482834483c30fbc1f88581289105ae26983f0813719141b0843d013605ac4c5855d0ac63c24a4680a9014a078426cc42112c105ae04d83610c8210f43228285002e1574784967b02d6130e85d83c79dd61084860409b8c8a1ed41b08641087a0a14303873d002e0a8ca1f8c47240658744b9855d0ac625ec1e3817d078639d48328ac5225e405403b82ab01361f5a1e3c453287e11ec26783ef19920fc42c185ad0b82019ca188ce903c200bc43b8d29078a0f1c0288bb288a72e7c4608e7c83c3000489a8e7512a20782223c4c310fd101e0778e9086c3005c00e87390c8a101c14286050c0e17fc4b58447068a0e6cb1491890cae076c0f5861918560b9c09f8785095e129c1b0896d08a60d1c4b9445394fa09b413784531d55111e32284070bfe005c00e87390c0a25ac3da8607050a18b42238677073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b742c688f88fa320f4a1c87d119251fce96887f2906f4eec013844f106e2eac7a38efb0546355422493991dc629d27a3c29327753bee540807309a63b0eb0480e101ca0fc25d5c39d003a18243008449273218a44ab823d069d20de2278efb1d860e743be844925a218a407282a3052620546aa924d106e1cec5d54efb804e113c7618efb08913c4614982811502427c0394efba5a24e641498a8100e63b8e26985e49d870e7400e86090c021cdc22493990c5203941198815113a254c37a8c290a4a20da625ca81168228146254e9facb643c23f9c7f3213e15dca7040278d5a009a0fdc2af156a2bcc52e89b10c2a07ecb134e859f8610747634e1d883e45da51ec1ab1479385e2868b929b9f03bc742429b81960a6c0514d7f81fa4f32051d399054e519c0518633ad9650f20f7d5850c6607ba051c0a3087531f6730831f18ef40241a947838f060aea61ecc7d1eed2c5e13882651c692a1e3f994a4950b47a41534a55816a29523b1c76316c2143454147638a0e147c54342dd854a373a032c55d04b9009e01382dd00ca090e26a8f1880cb090c15282dd004e0ce403286cb0ec630f463b47638422515c93481f109bd07365b882cb163501961218379067201941408e61150a4e640e6406585ba515c12182a1004e088c086876306ea0d3c26a831f08924b441228b17001e01941a9820f1099230e13882651c591d8e111810d05ba515c12180271afe27b43b1838f041e07241a981a309bd1d8e4f684d50ec6025458b88c31ee9381e2108ee29aff4ef41214c7d9c3a03bc761466da0da03bc3364b17812a0d4a06ed48d15b603721d7d5b10be20a9a121c24306720ebc15182811cc22c5c96f8a84875f090c0138339075e2c5c3658c76962f0ebc1218339162e31de7308a84962f090c9df43af84860a021c5ceed1d3e431a121c24305ba1e7c111810d0d25090e1c582dd06720ebca2b8243063e2c5a61ec2110212035c7884ab18e360a721d7c38b05ba009c1d78ab101861df41088223021a03f441684f1063e24fa558c2a7087e49a4517855d23d20c7cb5286350b3528be1088223021a28ba1d7c38b0446043416e80271562083c61e82a328ae27b41d781c9063e05cc3bb43afab5a2d2c1d74c3d804e2ac4107838b054e17c4600c55d0dad2ac6125838b05ba27b431a8ff521a23f24188847b012a3dba517d2691df51b5e0e192631f790e2e352838a8d9708447ee438b87160b7401384d5069e0c7c36592d10dae2db2365c29316962db448b8375075d0e2e111810d05ba1e7c3498027045e0b7455884d50d964b441c586d7922e11221c5c09516da1b5c517825d07151b2e013822f0e76088c08682dd0d32220426a82a305260ad43dd8a4116da35543be86ca96db02542784ab18aba009a516d0d721ba11fc86c42dd804e18245168ab1054a0a8437986ef0dc60e541a78c7d09aa02540268b6d1cc20b7456b8b191ad52db61a7831f16da2c641a94b6da5a20ae42c8837506a52ac6516834f0736009c34c86a509a61cdc19c855d0ac637247358e870d7e1ae45b6898917c2019c542843705ce2ac25f0d3992d6e11225b6c34f06720c7c11e8b17950a2ac658c8c7686eb0dd416782d113bd2a1658c8a0d15be2f845584a75a5a252247894a2d804e1cdc3008609145a0a9415086f30dde1b8c1ca82810b1a29d42b184d50502088c086858d069a137c6ff926913da35aa53ac2810446043410d92d112ae0ae42c88448945b1a94013855d050228b4111810d04961cdc73586f51d0e160c2d682370d7e1af461e84d509a60d6c5138dff1baa35d4514859926aa35ba516c281019618240138233113a1a942ae8dc8944b04ec08a81c28a234b4496f8448828f10c44ff4027944a009c10e82a10546113c2888a75028e0ce458c87f718022c5c70b8a888a23009c151844f0a2255fc91c4511944a051c19c95f316321fdc5b1851116d9289601382a3089e07c41448339122e0a4c14a8a2506d3182422293990c52290435e87d1194e3c4a0a3c027089e0da40a38a2d043a0a841518a7508f6092c19c86352b2a3f2253ad2691afe4962516c2890672245c1498a2486d3009c14082a3089e4d0c93482a1069a0da45e486a509ae51e451684cd118613c41b9969d02321b0c23b4369828e009c140844f0be21df4ad882a1122e0a4c04a8c3d09e1051e01382810546113c9a1926903e217c4150821d0672182422280db10aa56640fb8e07069a376433984d106d23a1c3b284fd16da55f4aca92a5070e206453a814715090da6a1c8b5114820da40e44e07889e009c151844501b656643048281268607c42f882a1043a236404a86a509ae37645e484cd118613c26ecc21d04660ad44ab45118a3e14445444c95977245fa63bc3af1bb23fc417b900097930a041a69438972b3fdc86d826b1cad28b6a33944d198213c2342c223021a160ca7d868488971df4a2b85a72d1e575c21d411f85a62cf2013c027023e030c2274375935e0b4c56f41c9863e513208fc027054a0ce40e4811f05022f2208fc1c90efa515c01382a50196088c0868693105a112c278831f28d230f400d811f04920dd438992e48d27515c3498f188897515ca18844b1e3520b6aae836386c6572a0e4c339172a57cc4168027054a0ce451686a50d56072418f944d0d7e1bd427e838714d6) (ReplayFast.packedGroup 6 0x27b4224855d028d13fe0ca82cb1291137e30491d329923ce20c0c01d1a8e23a203bc02700c601dc0c085bd0a09060603b802700c606041d7c43f02d5060603b802700c60604b3886a502d6134c26a8059011a4e64a13834d0026010c2c18b431bfd060602b8275030101de01380632c0e01da1b8c10d0002347463f8d211ec222c203bc02700b2009c222842f089e041c081837104ea0d34b5b86a513fe0b1403b4371889e009c02b82752d6e0d341258733088a040c083842f0d4a01dc38b8001058a1bd44688c190fc20e5441180950936304a162c3990de61d4c01082e10a7613c203bc18b0e66018c30086091d1e01dc53f86bf11a23a2415387bb18a24bb2121c0951831072e379875300ef1bcc065807683032f844f6417f86f2565203bc6e10dd230a44449426804f1ab403b81cb004e39643558d8502fe084421f84d302d60fbc3cd80190036035c01794570daa1af4acc818082ff009c03b8d850d561a6472c81cb06e20a8c15280c30176030408287f30196363c7968bc9294a398474782c528ae2a040bf949904861ed2162ce59088a10d46c2887b0d7a0b121b8c02700ee39641d782a10fe62f24a5286990d56072c0f88e8f06e249a49a184df041a566a26fc3791cc2368c358833909be37c474f44dfabe613f481e442398923bba1d7c1cb00ee009c6c783711cb2111406d842f247227fc6428a8086e3072c0f88077004e1a6472c8445085e10d47f2417f950205fc64282c59bf63a7a121c39911b901de356807683ff02bc5ee8c452aba046479c4077839603a40138077054a0a840f8934324d207fc1218211087e1b2c08494572aca035cabd84df048a314c71b815b06e239846b0809704421e3c3ad80b703060e5c1a78c9f1481090e0ff80770396090c16282a1054a0ce47ab84fe858b0b1414043719c6e1a9459f42c5869a0a94934934303e20a847ab94570efa111412480db0032006c3b882e5072e0ddc67a93e10e26161a121c2a505420ce43f98bc909fd07fe0e58077054a07c415080270e661bbc3718391072a3d5c0ff843f09aa134c3cd8095058a38da0ffc339145e0a041a6858d039209244368ba282ef324c1a74077839603a401382430546030c060810501fa01dca2b877d03fe10fc0bb84d307de01cc71b8fed06e225c4352855d09aa334c5eb83c30a3e2ee46c14371887e0fbc39d92e525be221438c871309aa173458582c590fe0c4434541778e761df40658281069a088c84f810d00e620b449f869315020dbc1b881770e26157462541ff848601dc3be81cb01860a8c0578027088a4b441628b2f12e21cc40ff85190aae205c3f78423080a2cbc4b8851906720ebc71e8c850c2d0ebe1c38970858b111496880fd020a030c140834d1792088c039810d150224fc8f38cc906e21c4c6bf40778396090c06182a301d2009c16284d5075e01dc71b87d112e2334c1e1851f0aba32523e8d2e50d4a483a03bc3af0396090c16284d5087e182439980c30546009c3f98a8712e2334c730855d0786147c352816b1cd642848198e9120ea2cfc112804f0b5a01dc1558c4c875f0b143998281075e08cc352855d1cd50b160138b3304860a8c013844525a20ebc59781cb018625c428c86090196180446c80af107a0894162899510f638f2162cb2f12e207fc9528817245e1f4493282c48fa3059c0938196875f009c5e48b328487072c01388c50486084421f83af0212515cabd8efa848723143e881cb0672090c27fcb2f0e62111406d923912e208941c3955884871f4415381cb24d2009c19c891704862a0403986a5285e3b0c26884c1012a31d427a8e311c7a09745f184fe918b1f4415385f1039649a40f880cb004e182439988d916a20844365810901aa0a7435f88c514261a944e84b51839607c419c844501b648e41b48a2f965e54044b84369852a0da23e8c1cb05020d343e88b510d9628ba5a8c7d105020a9c0e580271a522f240398bc9069a0a0493481f128ae1df422284df0492036c106801b15020b941b9871316a134a62f881cb24d207c401389171e22090c15a8a810c1601cc520842f1d860f9492684d103f11f4614082a70be2072c0f880cb004e18243998dd90fa22cce3528efa89ff13fc6944081a5a21642018c031010120de3f99438855b45cc8ca83f92309090e98482932681072e35681ca83f709dc42c41cb804e2ccc1568e59055e2ccc01382ad1c6e07ec140834d089e515c121824910fe003c00d831103961a2a156cb3303f620dc1508bc905590dae033834e855b1aac34c844f28ae1df422484d30ac6526421a8437069e0ab43c2839b06d52eae74b8ea107f23a32483c1f5120e0ed2599d3bd106d07ee41b82a1004e0ce437786f307220e54227844925a2135404a84d31746072423a82811cc209740fd48378d5a20da4b6d15522b60fec7454837906e113c0138b33055e3964a5285630ac225b42698699069e0e6c0338e8f086e515c3be94991d9125ee0c88e0c92db113c013883716660abc2b0855d0ac63964a528d8f0672112421b84d50d4a0d3c735839b0b061b544bd82e727ce05244b691bb018a04ea4bdcd6b12f52cce41b844f004e2eac7718e5909aa415c352887f0cce272659989c89df727440394ee3906e2f22512ca2503892eae013844f106e1cdc3008609003a0a043e8807313a2)) (q (ReplayFast.packedGroup 6 0xe5a171c51309250ade11888ba83db397c7fe947321c1072e45d824882273a1caeb40a38d5a0092013ca7f28ad009601380590d4a0d340898321071e0094051877d05c5028e013846506420a840898183020603a412581ed014619d45ce8bc30eea503c41788310eb61e4442b8f83111d028e013846502260c841c780ff0206022415b81ed004a0ce405182f317a61c5c39081b906d213541af81ca86d30de4222843b06be134424d86a92692293447788f70a161acc498435f9982502c3548ca685e7009c23281130642068c07f8107010e0d7a051c025004e119415b8a3903da044c1908379037203fc083810304ea092c19c877d06d21c8438b8371014610fc26a84d3198237fc238948d05e50da612583390fce11ec26a83690802381c6dd4369aae255f21afcbbd0fcd0c86089802708ca03fc0838103010e0224744828f0642008429d432181960da44484113804e119407f8107020602240f68025022612f41cb839907460d7c190845886bf0e8c01284bd072e0e6401384650112040c08380ff022607b4209845886430c841af8faa87470d3401284bd072e0e641508379004e11940448103020e03fc08981ed06720e8c209c77d127d0e8e1cc8351049633d41a98675173a2f0c3ba84ff281e231c415883106ee1e743c887110e0e494c42b88ab074610fc20944bd804a009c2328103056e032c15385f120560224081810701fe044c25e82a7019613c428880210ea60572288c89105320b8225ec39b1f560c842784113826a044c23c959d00421c7438780fb0ea5119625e8465004e07b401284390a220d342de838f05c211622dec77d05ca13c2288c0270a0b10e4021813b09f7135422744bd88ca0adc013824b004a27b41a68371147210e425e84390496010c9d6813b09f6017c02e847b1f9206945579645158913ee9d684df835a068c3264465856e009c0f680251a4a0d3421c84df08ca116226fc9ed097b0d4c232c77d05c90ade0138275056e0a8428842b7804e09d415b804105461e0c96f8438875f455c8b183f922a10ade2328027054e0a4c13a93990a420e74012877d17c20ebc22482b70026006c08382e71d1256742784465804e09d46814439802651da1d7c629075e112414a889087772cfc42890370b2a40d21d7d2df28090da63a983f685d30e6461b8a4080ef31a403b42dda1b6208c7ff429b985e0a9a0f6c02716a6009414d81ed004d0a6e14d802700c60ebc0138063004a515c1fa84d107e65264a14879f00b2062c355829b0112040c083842f05ba0ba445f890d1f564dec0e542f380021f8460942e9804e515ca14949900c60fcc21782dd020e040c06d879f00b209d4b5b80fb04860a9c7d5888120550b7629b947f09f61c5c7d542c587320b8214dc02700c60094a2b8505089d0a46471887683ff0a543c141ed80c6515c78c814789a20fd2080c30d05e6592a07dc3970732241a03bd4c50f0e1e7473b82f92216424c1488efc804b009c02c834d0d4a051c13a80fb004a1c84389870b00ee041c07f81ed09aa1574080843f1b9255841ca8095127e11620f6c0ff020e022422281ff07220e547d381ec83ff18a407f810702061c84389870b0e32180430480cb054e1d948158fd910aa17d47d38adb098a3c820f6d59d08b1051e07d802700b2021cb0380258c121a64013805904ea03ec0438025087e05ac2e6800109aa1a9439980770aba26241ca809517ba10846ed83f91b5d009603b81470c121a64013805904ea17340f385c701f6022435287330206111414d86f3072a07b401281ff0971009626f802510b907b60f684d7012a13340ffd42108b105fea1a82a6828f009c02c80fb069a1a940818445085e051c1cc817f0de60e5412184d1284e160c17181cb80021f844688c2505f62fda0bfc717058a37220a3c10300b209d4b5b834d0d32290453f81470d7e519c2648ada828f040c3008fab14fe032c81582a681f701dc013805901f6113c1a686a509a613540a384490ac6157421c8e8707220e5404a8fa708b1051e2de942681f7009c02c827500ee00743008609089e23641a686a509a6135407d85cd073a00045e983c320ad03ee95a80631d86509c4e6808d0b061b5407d801300860ba4938825d20ae0d4a07dc6010c12072a03bc0fb028e01dc3528713004e01641a682750e6610fc080956109a61a9439087130422135407f855d1bfe24fc38f8dc9299e310a080d2df0542540a03bc14701f613540138059069a09d412580770c125adc34c86a50b9a0dc400087170d4a15746ff8dc9072a02545ee895b084232b45988dae81f7051c0138059010e02241a682750e6601dc19c817f0e261a940ff82a5018602ec08080fb0dea4acc46484f083ff07fc19c802700ee051c02c834d097a09d40bf86a50c12180446c8733097a180430484450eca10c41b483792b2a0b721b4c0ff020e1c84389808701120a9c8158fd91f5617d472e802109e2119409d41ff8672009c03b814700b20d3413a817f0e420da496f417f8c12180425e88d904960eecb5b895711f20dc405180c303fd028e1cc844502fe028a25ec195129222843ac8918828f009c00e873300ee01641258275089e185c4f686930e261a940a382a5097a372a349c6090c0223642e686a506e1185e013805904ea4efa2e6c3bb1dbd161e3f381bc828f) (q (ReplayFast.packedGroup 6 0x87416f818b0a9a318a175c10300b2177c2ed8279010e022413d8637273211bc2d582eb189a4c3c16f42eb802e3c2447185f105421df435c866b05d614ec22145ab80022fe4a20841d1aad11be0818059010e09ec125846f021a00045fc8c8919c633ec155841d2a3e355c02d8c4d1aa111be2378695002e1a9c30d446f8c6e016413d85db0bbe040c34a8edf08620a9c3798f0885bf0874b5785ab015617ec9438633291200a446c86c305be11ba631c77d11c518de0428636981b25844a3c94701e92fb626b89378d0224da042c43f00b2005c2ed85df0e760214a4186a1048717c41508e6b0c15021602c827925be177c2ed843f2616476c12580172906135434a80850bde5234a0f862b198204340008bdd084236bc6778d171e2a32b2042c10300b20a9c21f91db0bb6177c39d827925be135434a801729064c2c12588d113fe090c30d879f03ce04340008d270fc222cc01f85b300b62fb4606810b0109090e00b8601072a090c3154c51802e54ca4abc5a112ad31362dc9418989700dc1104c499d863c4a621c55d1106520a035c4c900d530be30380a28d1313043444b158bf216bc2d88aa920f5249e4938b1483372b2c52c89af03362b82612ca1b059226425e6cf13087607940ee81eb179a3262609c8e90d813046752800d1c012fd67658df304d63bd25cec71f182225fa569c5e508752a5e86e8e6307fe43d24a1ce8b22aa0ffc8b347098e125b4a193c3b5064e250a013c6ad004d29be28595dd152d0dc62d480a280d701ac0a94027804e005c051828106e216a4a4a92c1282a2e746e48011046629ba1b8c017014616a4a2b877d11c64b04153402785420a0410d82a524d2005c0518f57004e08dc2d4831f1a920c9c35b8b0d25f208341b88396804f005c05180271547003ca0a4027aaee09242e1802691df1afc47746b7802e13ec05144cb8d6e133c5fa42f38ac2132a14fc29f05e525764ae8aa315a5243e25c84c1121d2e7e2628bd6972b005c05149558e4625541da4ac9ab522e1a48ad3250ba515e62bc87b70b4218fc72288d910f5230e91e8c62911322241fa48b191862e52427c69d0d2222044518ac90c4a1b741ed45f9973e3cac42741e98dda22c2053c0a703d217e448a4be387e20fbc007935a83f311ac0fc4bd3a6922d8a5decd39050d1b9e37386df03d118ae3158ede97734bac5b74b9d819622746e447838f06133249fc15d127d2e5e7618a7497232cfc2a883ff14a92c5e2f296a3050124fe49f95610589240e2298e37060e21fa161c5e50586240cacb4b0d802e2c324d3cb17134d2e164b88519165d2d0e5a18e2e96a7548c7574b51a076464417d9114968739a417d8e9a967f412c8ce82fb22392cce889903905f6463a586d57f02112c2e456934295a714345c84425884a205a562c8ad02112abe29581c49187230c74943bd877a3fdc2cc90da89e713cc6d4492183ee06fcaf942c5858a2482554ce430836108477044f98a6e51fca3e84c109f12a9eb3d85ef286e105a20ac41509e92a86244847d21dd2a5689b8a8585f643e252ace351d5a0bec7364a4d9982105a51fc2c914a9269e51f8eaa9347268c28b89a694971e443fc480591f223644024a39808e04ea517c58d049127c64f895ca905f46dc41742eb80420bac14e4a1386f62b4a028c59700a127de6f889f714cd1a4e34993d31552142c5504a01a4562a12331c66309d523f61b7941b11f927464e889ef0a1627d20a5c4a12796052a3ebc7d7083a373a2e3c3b50b8e1b024fbc519160927c6098854e88cf14f42338a9493a3145c28089f0932f448c2108f02932b08dc1954989a1da120c879498391b22a4a4bfcdd51b052586300895692bb2a8c553494d8dda3c624a4d3cf14012506a6692b90272329a499cb35231124c64c18f98925719bc36e86e5161915d62f485749253140428b8b849233110c65b91aa916318043748e7a8bfb17f4458422b83ce08aa028c03300a1241e93a8442830350c40c046938a321a4a296c1750a5923c63138a4a91df1cdcaf142c18a420b02442c707110923a63128dbe8cbb17b432e47e381861f8a10fc21f1251238e10e8b9691bb007400b897e918b007400b88f09177086c4ae48b38112265a3a1c7431b3122c610d89408657087c195422b83b208aa028c5b100a122861a38930910b1c4c7944321864215ec93b486b888653248d5485d888647048d541918fce064c0c88eb6880f101c78e485191be070a417c5bd0fdd20b666081712b751fbe099813100511f9e7c49127031e3c0a2c7d1b5226d149639b85250b1d04062cd810111a11f4645991bc8f6b474411d871911ad153e111810d0a9d18c694886308887110c3b8c7710f6a25347a147b586060c047a8444390d6110c810830f1e811e0e38489608eeb37dc2504771860a0bfc1838fa48ea710c4223471f9aea4942334c6692b211b567928f331db251cc70046b3846639aa128c0451b5a0944754800c8d27148c70b4617a206458417d90248beb16a41e885348b9b3e84813831122c916f60b880ac8a23160c495893289f716a423244bda34a3f32249d653072d11c604f91bd12ee031a232c4d50799100620080a288270d3414082b52aed10062d484fb07990e8e8e18f131c7d0dc624b8f3886d338ec4fb8b0686bf07b487843219d4605d479e42f3a61a) (ReplayFast.packedGroup 6 0x1d143c387930b3e09341ff94c72462212a14dd49d03f73c0401890612022093414d91110b3e218c420842103f61e2488f80e90e8a1574621844f085e18b432291172b72448214dd0111e0200dc0189061049a16a4a0b949523ae39c497c911f0022014c24b841f2232329c9f786332d6a42520fdcf0100622104210911f05364044018906110c61e2c3d587870f2617bc12686f30542425415583dd05aa445c316944f0c1500c685b803105a607ea018c031224240442cc90b704ca192488888570f121d14adc91170d02183c2f291ff2bce20dc15188408d0300c489090110b3242dc13286492222215c3c487452b72445c03685c50f1e1f4c0fd821b1a8639c407788451e0211ec84f83f52bce10dc88c841b223e1a040518c2f087a150406280bd13011c26a52868d85461fca340c28711c119260fd90b7282e39c4077864883f707ec73880610d0234247804681a02242dc018912104ca07ec73894172222215c3c48745015e2104af3940f222d07ee6a1807103f600c414380272022448485b8849222e35bc3c587ab04ca0a1c34082a917911a0616a862d080107ee8088031224242dc424911700da17141fa8d6f0f161eac0388265294a470ca6982a90fe61a3416a862d0be21a040fd89ae8d031714018912104360ffc88885a92ca20f9479c41fba02242dc018912104ca245c98482a12c9e4422018c7e51ce21d7478090b72022098c01887ad105a44442d280ef23be0f440078f87060a43fc13b81fb25f618b415482d4806320b488890b70eba3c043f28e7101de404413187550d02445c02a803119ba3e1c0ab876e8d0301b42dd882d22220fd484f875d1e02350ca2593dd086e446420f8645107e447c34088932cee0ed43848896905b42dc3ae8f010fca39c4077901104c6215c3c787551082201488b806d1899201602a83fb2d011d76152875c8fcb09e402c475d8c8a168488490b703f61d72067c59904d635bc1fe80ce8ee31a0c7ad476f8d5a43fa3aec39f21fd1cd604280928c6f1914051460f8c6e024c65f901104ea448430790b720c220c43c8886327224444324d49d1e0118de00b818a8c1f183c830861184ea0162307d0b70b6209942cc860f0ba218b40c5460fa82e44441fc911700c6273495a8f2d108108ae436805d001e08ac0d5864c8bf730a4444422796b2242c113406980d259d22facfd7004221f22d5c4af19fd14e6169925f0edd14ce54695931f2d11bea7294a51fbd0db63418a0b23764622161c0cb0ae60db2012c2c3064a0e5406581130c0e00942378533089e22fc0f496a48a670164237c6070226113c089820d01862c321f6c0852b310e4e33588f2864b044c192820d0186021458642c385864be2192c6070226113a161d49d0be9093e1928cb0845b132c84f809a83870f341e7857712d107061618f1282270e5429981c302264a543038448822708b40e185630e6e14cc21e843f003a0e540e281c103ca079c06288df0226007442741138c12044c1f6422d8386158c29985ef23720e540e041c3872614e42f781c3087e29320e1c3930bde46e42b18533038650fcad941c3872617bc8dc85630e6e14cc1168583072a070c735969f286908b61c98431085e109c00e85ef2372478429c85630e6e14cc1ca846f0c12239c0e185ad015e50d4050804719b61af4292811924ee324c61495a5005212ec0868001049e2c2402788570f0e00143c983e7045a354418a8d308aab2e7c0fa453b945a2a844c445398726126c66d9435072a158c299969503850fb673583ed0875138621c8cfe80df01bc224447384fe01621c9c56309aa14cc1c984731b3a19ac33886a128be0e5423780cb0e6e181c30086dd11ce20142c684e10a723a2414145398186273414344e1896e263478480c308920abc67d884e88e7158c26a853307260e5423787371d0e1bd438b8361235511be8f08c2e888b092c02c8df88807009c2708280878b49a445f805887633b5449c4359a42a4fbc9d7435591061112175c2d106960eb216fc145276d0a460a2961a842f0334910842b0eb907e61a38f9283af126c04a418ba82e028a07ccc69191d021602c80890bbe475c175810300b2177c2ed8085049617240388017088a062c07c8431283e1ccc0eb889d054e239c4b083950f0a1924086800106ca28acaf983b1078a11b410b94f326961854307861128e903e602c80170bbe03e40fc95d7128d07e607c818b00b209e404282eb0206177c2ed808904f617240eb8933054e0e54af9801712c2183451594f308d9075e1aa81d681f30bac1cd81d70522005c04284450e425abcb4c80ff0316040c0f380ad00b2000438e88b309a203e40fc853906b21cd207cc10300b2177c2ed80870112599c07c821f0d423ce2148c017010a111439096af2d320f5c000839b05d601642ef85db010e02242e480710f3e13441b28a2b078611cca148403052211b43f28929103615520c5c05904f2005c04284452732041c08185df0bb6021c044821d03161c841cc94412d5e5a6447185f105420a743be801711461c3ca1482df1cd61344148853885bf079c41696668317087402c8279002e0214222939905d6041c07f81030bbe062c310902b05be234c23782a12b76161a237c059011211e4150877085bf005caeb418b80b2022404382790bb6177c00b8085088a)))) (q (q (ReplayFast.packedGroup 6 0xdc430540d78e1217c406b860905420f3c05191d700220a7435f8dc8879f035c38482a101aa17c46e486bf051d0b9615080d70e120214a0b80a31cfa3d6a147c29d0452110a0c8d1af0b2608dc172412183221f9c785818d1f25035e37980d50e12182495994950146110a06ac0250542035406c839d041a08741519599052a016444883f70241035610685f105462df406b80d505421b5c0de860b28ae1df407a83712b320a1cb60855d0a6e26fc1cc80bf11861b148e0811729ca49c206bc5f116fa0a8c150863a81ab0a8c10685f101aa0a8460040d5907a0f3c04282a3041a1c242f884d701ae1f4c147802101aa02ac15080a30dae25d447f877d06aa13e421d428f843a20f446f8059054608342f882a111220a7414781172d3520f62f8801100861f8c14e40d7841a006406b814f15611f4e15082a3041a17c429b86d68e1317c42d3860b0be2087447c86e50dba1f4c042858d282e1c223e9c7d30be2087441e86dd0dca0a8c0f8874d11f120f653c87d38542169c2f8821d054607c43e9828711ca2b0c37686dd0dca00941e681c7012a0ed4987890b19ca10d47a5883c9217217c78448e58b4e17c4339860a9097217c36d47d38542169c2f880a32d7256c41e686dd10251c2605184728c7b20a405144e581b2205223bc229043d1196a4e80a285870ac4142411da85613942c494f708ee334408e4279885e310a041c4651f62020c7e7827907f23eec16180a31ef20ffc710805704fe579c7e1841d08363b1ca238fcc84f318f42328fb11ea200fc2cf82210f121d140418fcf04f2503c7dd427988ca3ec47a880831f9e0b0c05182791c420a1c49487092bce3a1213cc4651f623d4401f859f1ef218f4110878f0fa61dec04182c30146015c13f95e707ca3f0c12e841d288e3b1a041c2791c421684161846501463ec4638858b01060fec7dd8de50b7209f49ee8c0c810709e471082c31ef2020c07480ef08923b1c15192d11655020e2328fb10c7a3d4413c8e21007e167c110878f0eaa0b0c638884b01063d7c0278055107e3eecb038486913b2274243463d9ea23de413182650c79180e217923e88cb2394232860304f24afc2d283cd094a3f341618c711ef2113c1aa9269268654549cc8b85004e09f2472c4650c0616948eb801500224afc76383cd04f20b0c63885bb094a1a9c34a8fcd089e0d5493487351fae242a39ad22511c9119630185a508c9180e30194171c41180e7bc8603293a3b1a301c5a90e6a180c7e147359f9e03bca258fbb10923d42161c6451ea21cd41618e208e6b505c7d88017078224e47dd80632bfe1cd44e68ec68e6b005c00e86470e6924e67a88fb104f23f3c3168f79126b00fc2cc8265298a4d4cadc49338b2e09c41f191e32b711cd66388421083a3f347e1944f0bde10bca7685fa85873f3c31680cf1ade24a47dd878f0fa60b0c2d4944b293a3f0c7638603883e52547e642c38b8a19047e78017003a31c47d8884508f6579c84f85e51f8610dc21e8603083a106c7638fcd0a8206ec16181a68c7b388413c8fce8627092c02c427984f2476c7d842798c8a021439a824b04f209ec7a88f791ebe3e5c43187870f2624cc7dd83dd0c7a0aa41898bd0926702140318deb139a3a12494cf5f12523b1c6a2949d1f6124a67af8d451f6216a4a0a949500223f347bc80ef10923eec796890b883e3f0a47ec2ed006123de217943e91d323a426983548dd317bc2728d152bda008423b887d0af61ba4323941e91c7553ca3d843b0e224c72470c8e10a46145c54448e19c8e2dba457ca2305922662453cc131851225e4e68dcb00ba017c0d34893a1ea439480080cf1cc51a760f281dd037d05fea44817e865747fc19594e48caf169c03685c507ea131c1f9943b04361a7444085930ca6195c6c586291125225632a8b9e910722543c1458f9106163c8a54883910645142419132910746d423f91308eb34b0472c466391fa0384307435b8cc637841ad810d04461ab426a828128be5152331c2a511060e641cd890686b706dc05791e1188a220c584835b1a420bec67b435b854a220c33191e1015e31141ad46638e1e220c38b86f50cc60e7444b875911ee030c29195888eb30e74331870f11061c5c37a88970736145c28c80c3129229ec53987591555225e4f9851713911c760518d668cc7005c441810d04461c5c38e8047112e229c62c8281275a018c7798662914f225c4419402912f178408682230e6a3374356809a9107220c1cd8897068a220c6f086a11ac632240868bb319f618cc705489780b2220e35086a52a8e0432427d4430539210e4e6806108e51406280850b1609210668d92b0905b208c7149017114e40823d6c7ad1c52407c80a8d2d1fa91eb65cc88231cea212c832476f9cfe0bec732475d804e0a1a1d8c72307611a0610d815d065224d40144649824e5532307d3731085161622285bb04b5126e24788ae853703a4456804f2b3d07ee24d9276806342dc018906103f60a6c15582a321290a6e01890610c92183c32290110536444443187870f2609341ee91170b0a3792324c60f202200c4830829b2222218c3c387930f3a07ec12682a3212a0aac1ee8839222e37ac88c460fa02200c4830829b2222218c3c3879303f6093489086331ce2183c151827f212a015c15583dd222d18ce2d888630f12) (q (ReplayFast.packedGroup 6 0xa16a4e800084b301640f8c001293a07c2046d2f90001015e02b8c3918fe02346908c5f05f233da046cc7f00ae0c4461c4057a3c20002027d1db04f9000618a810d009e015c2e4822318fe11cc0278001062a04346a28bac80af028c316804f021a0c542d880010b2e31fc12988570f121d142e7404f8dce0d6402780d500ae013c1cc839d05424ad4a334057862a04342e4822305023782027c3150b920434111839b050a013c140834e809f0a1418a810d04b216c42e4870f18f20aac1ad882b0f3a1e4c41c8ba507ba32840278c9b1a6a10bc02b801106aa0d9c046435b821a0a1418a82590b6200042cb835a8e1f0a1418a810d04b216c4000859710c61e243a2835b8b9e18b405142858e1e0c5408682590b92088c13f828519c62fe4644805705560d6a387c33906b10d6ea8f805b1aa10d6618a85c9021a088c2398285862a17240868223073a0a1404d81f1055d0c560008399073a0c543878359183e10746e2943d054d0d663878359015e0d6c6228c6b05ea3502387c3590e1e1c5c057835b188a30e417a8cf68e2f1c3c0008bf110a21084a358d168e1f1b9c4288359062a00041cc81df03ce0e740e686450786415cadd8a6886b30d64373c0af0dcd0d6618a8d7d000221445fe842128d635da18ac71d0e2e25f45ee80af10a2000420e810d07360e742d0863706b219144dd831528ca51746ab435997ba02bc428800108420d64a358c1886b316841ac94611a750d662f787210e1e0e6c1628021194e0d64379874a8e3b1c5c4be871d17b91c5e4be835b0e2e2fc438ec6450002108420e8d171a1a1bcc47a47178c8a1c5c1ad885118b200041cd839d13761084051810d23f62fda38bc6450e2e0d6c428810d07360e744dd8981062a1c7417d87e11959260662c87e11a75214604281f08fc30e646e1471780021c8442887170b461f843778645283d25f6000898112fa1084a6d8dda930332cc63589811bce317c17c8d40930332cc1888c6a92fb1b9c60f491580a600cc2cb85b107fe245238bcc310dcf0d6c5ee428b83ca05d414546df8aba129c26b8c43086e10d413c855d094e130426484c707d21b9c4be8717063a0f6c06586df0a6e169c43b4717894e1c5c376947c8dcf1b9ca3f496989822ec24b3c0ef2bd525260298c1c928f31744024939802e285a495c0ef016d24a64d6801715a1095e02a85b304ae2e92485cad7059e275a480c4a51f4123961ff92c11f31237e051949d08051bc61a687a5148106ee2ae81bb0de1226e081889686c70d8c8d14899820608aa378c6f10d2d08ae11593ac910f31644b3422b86b608aa442c5972b710bae10182ea838303940e0487b873226aa42ec21b12552146662889a81eb144c07a4833869a016207cc3c101f114b606f9668872b0e5429647e78e2e22121b8c60506e1035600b80d48fa3091c2c1821b0aee1f44120477786f22d02191c3231201022e1cd808a8827104c1434709808e28f236bc39d1bb11a1627e8d368c57032c44c4447888e330a225c79f089518065e4828689ff032c42843d3a8721a12105d5cd050d0736105801707a6073436b957d09aa044cac68a6b0a3e04a427f8095070e1bbcaf244ff8416005c1e981cd0dae55f40898a6b09aa5634094851f09fe2c64304860125f223646178f5b010a176c21f862b03e20d6c2ae8c648daf07341058017004a29ac28c820b002e0f4c1c38347258913e645f9268839b082c00b82b52afa0734a9a83d28807005c06a82a6856b0ad435084030416005c15a80851632176c13e84f904460434042873b0422005c93487770d06186a27cc20b01860304152886a88071ab415ac2b50d4a082c00b8b19056a07341e98389069a0ce4395840309a601c459c43d394360b2c51b4367802e028c1b886a5080613541e942b58e76082c00b8b19050e09fc0438d1128ae56c44438248841727b410582b5059213e215ac9ed06ce082e10595bf0dae0e2439582b513ae134c6128383124d1b5e10584d52b7d1ace293838f122513e63038b1a8417082c15ac2b51849082e4f6820b06cf181c4f0420b841627b41c487390c8255c43c282e58676272a105c9ed04161ac430389e107124bf215ac347040e0b244f6860716360e2439593fd0f822094ab895452b7e135458940f5840a4d1a06bc08508e5035606b87090be2035410882b505420a8c7ee818b0efa03d402c952710b90ad606a87370422035c38482a105463f740c5855d010a0164359847281ab035c27c80d7056a0b94151926901aa182406c839d0e1217c410e859111b222ec43d8e2b0c12028c1e6849709a204e45cb40d58be2594405182e50546035c7ee8293054217c4b2880d50e122a043f38833047a08bcb02844506ce110c95983470dad1f9e06b829305421c2448342e581ae1c242f8808500b20b94b2880a32a4e0a84149890689f34e641aa428fa19a3bb421090c681af17c438480d501ae0a841479651014615745608442851f035c2f880f501ae17c4151828f2ca201649a182a109f20354384844512ea23fc3f391890f0a1f4ca52873b107b01cc42547e781aa0a8c06b82a109f20a3c2f89651068a111436b87d387120e1c53346d7932e449a147c4f90542035438485f1051e13e415080d50e120e6436b80ff020e229422146d781ae1b162f880f5050d13e606b85f1079f) (ReplayFast.packedGroup 6 0x310a14fc095053e110a43cc0d90bbe20542c48017089656c2412c75d0d4a0a1a3e0c0d525c9117e1ca80d901aa0aea1cac3951646254c00b8b250e5e28743e08a6d024e134c22f47c1802e0e545918953164a287410183472b561f04412872f032a044c06184f9164e21e459085271956134c092845f811e2c7a1cac953002e254450e8203164a0d1cad587c7103a5404488845f14da0e54a49495386f20e1c53680c3080525464a8895314da00941c48b2692a70e1c4a8ca1d0406005c59292ef0f8e20744a88b232512244422f8a6d164e0e561ca8b2092a328741018017164a4bbc3e288272bea184c21f8b1c92971cfc0218047021124fe06a92d080470e04011493187c6015471c48058ac62012480cc9305890eae64383ab01060be617c803087570bec1d5428b80f62b72000c00105150476000811c8de30004378489580022252374c0010dd1229e00088a691eb0004a8a468180021a02472c0011c991d76000875c913b000444e44df8002137a2fdc0010bf5093e000824e80d3000403445f5800217d2179c00105e5009e000802691af00044ab4889800222221d8c001076122960008bcc864f00041934579800215e244fc001127d226e0008954912f00045de40bf800202fa2e3c0010b8d222e00089608ea700043a945878002161a384c0010e1122060008e4e834b00040d248478002211a223c001088d0d86000836090fb000451345f3800217ca0d3c001034d1a3e000868e874300041d0461b8002186a28dc0010a350b9e00082e690ab00047eb415d8002057218ec001063921460008bd686470004191484d800229fa41ac0011fa1206e0008faa8cef000433b4817800230a2402c00112a11fd60008cbc8fc3000460247cb80022f123ddc00112a517f600085fc8f5f0004445479b800222920f9c00103e500be000802e879300041e443db80020f6a3afc0010f751d5600088808e9b000443e473f80022132391c0010f5d196600086588ca30004328472180021e6a38ec00110a91c5e000874c8e1f000439f470d80021c8a373c0010e191936000864c8a9b00042a646d38002227a2a5c0010a9511e6000847887ef00041fb43b580020ed20fac00103e91b3e0008bda8aab00042aa425989160962338c307010518e630992db08561fd441a880f2a3a18e21a0c2d10681196e000945f01ce213217bc2f500620c3c7bf8e0f07fe3e1217ac2f505ee020a311d4870b9d183eb118ae10a2e2b72243c001090d127e388849e86c700041b143ed81b20fb2010c01100420ada0ffc01103fd17862cc8e728b630e3c02b45218bfe181430f852105264c1c90181e50466164c619865b1a91155e00085210e0a178439c861f0d5e1944465823304fd14be00086050a421c1430f8739076a0a4c61b8233240513960008a40889719c433584e4884b14ac26b43dd939a0a9a14ac22f27160a5446b41ff804207fa15bc2b710a50e7696883548737188c47c82a51d0d0e6696386d2867b0cf41cc8b6725f2395c1cd8e5f0842106c6f98e5b01423cb4a1f8433087a112c73182a50d9e39521cdc55d067b0e645b3835516c6145c72f85410a6e0cf406d9598867b2d8c394851713ae08242ab8817103620943af833d0f962d146708b1287330e64089936f15060e6c6f980b5083e275c0ef8e5a87374ca472b841b1cb602840ef82a5262225ec72a43998732181c227439986aa2d8c5188205002e2d9406a92d124922c4a0f0c42f03c10d9e000821b18dd0d6e12580591cc10d6609e82c1055d0966244808283cf0fecad041df8bde10fcb60943f0b2106060f38e13282e3e6412c81df1f42108420d8eb91f3a040ca1a81812d5a113a0efc1e71c26505c0ef8c2f0dda110a12cc60703bf079c70994171f323dbc0ef8fa10842106c75c8f9d00820a8c2f788f72482040c238874b1f363e8c1fc81cc83bf3d0c0f38e13282e077c12c8931062b17bc3a542598002079c7098085112d077e0f38e131f46096431694570efa511c7b7826503ce384ca0b8f99019624c4301968f1f36020c1fc81de84b33e8c0f38e13282e3e647b789351f36096413c893084b3079c70981f18002226a0f3c1e70b520f3448081e7293a0a9c2d481f127e218b42f88f431d72107c7ce874b28963e8c0678f9a83e3079c2d483cd04b23e8433981f084b3181c0f3949d080616a429783cc83e3181c0f3949d08063ae420f8f9d089e14940bf41e79ede079c13682711f121ab47d141e780023e647b78f4310ae1e1c3ce81f105463d8c12c801703ce3e7441c82a9055607347aa83ff07f63e8c7cd883f1295079e7b7943f11ee079a142d2d10399096600082a31ec63dbc7a188570f0e1e4c00282591f360fec12b8f55050a3e74a1f9241084e0f8c7d18645107e121a142c79d10720aa40e6425985463dbc3f988f71f3a106c7d094450c8a18147d188e5039907c67b78f991e86215c3c787551d720a9c49880ef100a47a42178f9a83cf3e6c96883fb0399077e0008f99104624c423d84830dd23e7a0cec0b50a321094952410d840259b49db408d917a23fa02bc29306de0794307404f98a2113a000c08d00ae00040868223282e0a04322804e811b07c4a0b8000809f015c000810d044610040274057873a015c12c82af050a0234000839903be079c30394150022519c252819d072d))) (q (ReplayFast.packedGroup 6 0x150c2ae85b3889e013c5b58b690c0a191c27388168b0f120c247847b0b0e16cc2e5c6f3083a175437485cb18c117563798c5b0b9706e463a45b39ae61ba420e8d708b0f0a241bc82a68a234814a1643e787ce016c02a8bf31902144468c84211a0a16a41e883111875144600e8bf3292e341420e8d0f0bde0c442888c3a8abf191c32083710bde045c4438323120210bca764511861a0c1c17d8d0119fa33e41b880a3022e1f9c320864712010f9e02d83e700a912862508ba704e632d2250c26904ce2f521f3c01717e6100c64083e71a1e1284051830719f912862f796c1002e03a4a0b85a928965ac45d792691a161bac37986e31092347c8ef8717259a004400a85910e6a329a1f3c41d083e3414a4b8d1880b7016c6408055054a0f9a02dc05b0546151c250844f08924b4426989c28943016c151854302060e143ae84a106aa4b4459744a182060e143ae80c3054a016c15180af0a9215140e786fd087e52740518d3315ca296c5028525159a4c0457544158912123c633405b80aa016c1528c8107cf0c3468041fb87f250b202dc2a300b60d54968949d0c8e191432080170a8e150c15286050bfe181c0fd8a05042a27ac1648b28842b005c00e8817114e1b042e2809d039a0854062888308d613b474a4215ab1e578403941fb802e15142a189ef05922cb202dc5490a8a151c21e805b09a62de202dc6070c0a0a9421e943f0c8e19143208017003a0a8c0578549039e1bf42a38a0500b6134c5488b4d26022dea02dc0bd0a4e05d4b568415123e14440fd81190a9e1a2202ac055184e0a8c6798cbb00aa309c691949d1b42016c5ec859f04c6117c42b8db90f0e23dc3a0968d1b99015602a8cba81630d54a76855f0f9501561f38dcd0bde016c5ec8215094233cc06a942f291236e42c38da100aa02c44248de90c8a1d2c22782a10a49161e1f38dcd094233cca178db900b62f642cf85ca8943025c10a83e71b9a016c5ec80551b42167c31c805b17b2579c796842f19be00649358d451bd10ece24a86e880ab0f9c6e6805b17b200b48f092f92896020c23d8db9076601542509687021e1d1a1f3c41d1b42478497c808308f632ec20f8de32cee375cb43830b100236043f582a10b0d016e2ea805b0b6637a41f38dcd282e368465d803f054633ccb468d2314961fb22eacc2707ce3734a0b841d1b4116ce04286452d32134c22743e780b60966796842f014a02a4402835480b732ec6dc94171b4215242a382591bd2168432285d519be016c2d983e70fbe1e444318d2284b336e4a0b8da107f250b43ed80050fd61f343bd82591b9a1074b468c27054633ca12cd4171b421b2c6f1842104b2226461346cba82e368423d85450a8e150c621855d0dd210c45b48b6b128a375c29684850106010c49b46399b72172e22f8d228b0f5a34679456f8a92151c02a83fb07c113e613182208943125c6eb42538b5e15242a3825300b608842b783e688bf00fc2a4854704c601541fd82210ade0f82126c5490a8e09343ee444ba7aa22921d6c1c523764a143c143a58bce0d121cdc73325a20a5c9cc88bb12d50e569c99036870b005ca4e82a50186030405186a110d50b4632280850b4217bca0f8449089e10c439b92b511ae329c35e8716853f13d42198414805f00bc1f8418799a6061c154829e856b148c43a42918522020482b86070522020482b89c1143a08041c28b23087a0ad458e807b019a0d1c1684385964e54d450e4291943a0d1c14842eb828a18e2168c16305a10a4604089c1143a080414883a50f861dac175838485230a441c2c7f716450a4614887c30ed602044e08a1d05d72c4c16f82d0852302044e08a1d04020eb490f872b16462c9c089838714d9020600b8081072a0a7c50e8b2519a6080c1a588cf0f861f1c3b5881d16264cf41488b2305a3134c58f429f927e067c0408059072a03642c880af2b320a7c16882eb146227f451d85cb070e24ea175c72f06960bac3e187c70f8a1dac3bc8827070a0e1c9a6429fa6520364acc8095002e29145b2952d069601fc6178e10833f036404080592b320e5400b839b087e1b2c057829f148a2a6c0cf8b8a853f0624168829f0e5e062417587c5104e0e141f6844b0a462dda225c2d126090e165418385151d0fb639787728737036404080592b3202541ca854109420fb4168839b1eee290c0938a9887db005c5228a9b17162e1c1a59512873712841ca82d10736291c7f589fc87370e541a58714872b020400b8ab515e6284406c872f00b2566452e839b15e21b2c057839515ea148c3b9439580b20364acc86cb06c602bc1ca8a5d002e2bcc3978a110c9206041a39587072205a4567439b81b20164acc839514ba2844101801715e61cbc28c924510421f249e24395870e297214fc9fd260a28ea0cac20d032909de0818402832b030c27c858681030e5406c819508be08c4040820d122e0fb406184f9129602243088cab004a09dc47f942300421b4a13bc0171e3102061ca845f0466036400b819501020214308827701aa46f478c88fe84ef02142258f5b0cfa239a040c39508be08c4117823301b2065441285df102a162413b86cb268649a42018081072e4c1c1498d490c52329490a878309ad020606c88bb010109de43c80d90bbe205433e858904ee08c411988ad053e22ec2a6839b25a2) (q (ReplayFast.packedGroup 6 0x10fcad8801d0e6e1b740e383b484f3157401b84b5188610c402885ef04f20f0c1cf44a38a8e150c1e18b7e88c712bc01b43e78946195448e4051806e20a402843b38b4617bca0f869b11461b7438b4051806e01446cd85a307ce19141d943e78152118c1f38d9480a3118c05484cf096e1e340284511805a24aa25bcd950e9200dc2578499189e12dc6c944cf806e118c6ca80a9099e3c6437786dd083e36342f783db08622802267c0370c0e19da25bc4812d0d118e01b85a70dda118cb5c84b1abae12762f683da88c700dc1e486ed0b4e1a8a20bc52d28cd02c62178063016110562938175041e06fa1f3c41f1b190ece2f7941f2d721b7437786e501961c5cb5e968f1c3e10c43dd405180a234120b2d42d01662f52054c03701522f7c0b284b718050446327811108c50e7e01b85450a862dac27483da82cb00dc0548bdf095e05941a4c6771e3105960b280370b4e02a45ef84af0dda1b7437786e51836032c20d847d181e30542f796bd1b6e205c3128417004a53320b2c16501522f7c01b8db70982302425785430d42308426983f916c5059601b80a917be12bc0b28c0f0bde09e41a486dd1c3e10c41ed4349806e169c0548bdf095e19dca0f4279806e169c2a485470a8625342ae86ed0c82191432389630a6e2dcc2258b7e82cb00dc2d380a917be12bc2a485470a86101420d8c1b129a1574376947d0c82191432389630a6e2dcc5bf81398bda112a054c0a908f600dc09c87492d0e126460a41398f1a2f945f981391806167c13c8c0f0bde00dc054886302ca2fa4132885d0e96308213cc0a9006e09e42538c1a84f304e420d8c02827302a42558036815300dc05486a1184102a609c8c1b015230241378c0309160982137c829006d02a609c8c1b006e02a4240848b182a300c32a84c124f23692054c0a9173604e460d803704de20a4601426f87fe09ba054c139183600dca088c03091600dca088c030a92150c20d8c0f1a6a10bc05280a9100a2dca137c54916ae106c2178c0e827300dc09c84b1180504e609c8485182a301c01b4139806e04e460181e118121a84610826187f214441a4421d8bda152a0f0c6df006d04e62588036816715242a39682813315242a394e880b7366c1fe8bba80ab10846e04051a722325a01bc05b006e16a4a038051282a4be40088ca7094a125c02a801724d204e4a0f405580aa016c1f3803700a202642d49407282a4be424b81e101de0044653948d0a8e150c05984d113d507860068bca816710f4267941f0a4a0a8496889c28133478404c4051806e015402d91e100a202665ef831117c9014601b805523c2014462d83111945014601b805507ce4be4a0a85a9280e107c028800d179612745e74051883e16a48f092f908f6014424b94951ba1014604c85490a8a5a2c40388010f221facb46840d0ace0144616826318950146187831119220a8463d4037873e07840598037043a0f9c210841d00a2357c6458d591aca17dc1fc82791aa501461cf80b307ce107421081e1043a01540288ddd1b8e32d413087870ffa5a2c1d98dd280a30e7c05983e7083a108402a826f00a20c1c6518caf04f232721cfc037082a01520f0c0b3006e08741f380550c8a07846a6839f0b42120c64b8d9504c2107c3c38d8d0ffa507cb4583911b260bec8fa8d2e83c30f9c10e8645016600dc02a842103c2120c6af8307195d120e2d086f30c16094e34a86a70ea9078632285450a8e150c0f08c430aba113c34a86a701aa4b4430d8ac909a214a45c641e18196107421086450b42357c6e0941f05a23a1c44e8bcf0b7216cc6d841cf8bda121a059c05500b600dc5fd830717c901461fc8a71285900de10e83e700b60154051862d002e073c32280371806306c610841b181e01445cd8be5126a30fc60440518a9224cc0288c092bce2fa201bc0170a92150c2418d9b1b2a165420f8d8d016600dc5dd80ef07fa361c21781e113ca133c4f140378b2a325c01b8265298a1e1c3fe968b1b2618442c38ccb04a6361a059cd9b0c5a157c07780b31776325c13294c50f0e1e240028745285a17446c385ad0c05157e00b85490a86277421e89d48907108420e8ddd1b8211fc2fb8cae88ff0fe41ff8db1187e2f3a0e7c4fd014617fc617837106721c042a281cf0a8611fc32286470c82005c2ae84fd003a0ce438081cf0a8e150c1aa844b10ea2e3a225c817114e13a436084e7089511fe2ae88751725112e2e2844a843b0f9c02d8055043a300c23f84830146005c322801d1b36172c1508c9719ce00dc3fc87870e825a346c6831105f6313c2af8d2e8b97015402d83e7043a35b41868c9689070f9c02a805b043a105223fc05b00aa0f9c10e8c0308f63654246847f189e364c08c841f1b1a111c05184159a9a0c1c64b439f873e35b2130c59d04c2312a10ec489043a306c24484831ba2105408c847b083a37042e584478c82191c22345cb883a37042c38db10232028c6af85b319fe2f3a2d9c26d01de251c2b745878982078210ec48308f6161c60a855d0dd2303c1e1821d17de5a343f687e90f461f6441c82ab17d20f94604942d0ade30843f28b9a843b15142a38543043a03542f885b28b0f120c247847b0b0e172c1e1841d0baa33b43748cea8bab032c06a85d51b7a05fc987855d09d218e6387844e8bab03542f885450a8e) (ReplayFast.packedGroup 6 0x6340018051006e016c00493f51b0d00261d9800300b636d404c8051006e00246d884a7036e01ba004c00300b6354c64e8009060a3152004c00300b600dc024849901320f0403880511b6e015400e841b1b4e028400440498006016c6da809907fe32746d5847d0091016e05980a90766026403880370a92078402d80b91bba35946e984a1060a11f463684af0836371c21795e705062b8a05cc05b03c202cc05483b3013201c4028854907fe09ac06380b905460a1c68c862f0c66335205cc26b07fe15142a380b908fa21143e687cf0ffa1d1422d856d24c1031e21795e705062b5205cc41b1b79016e0f080b30152026402880370a9215142a38cb5195232bc1ff805b08fa30b402384af16ae24f45af8b6107d610bc74140b381520ecc04c80710a8e02cc65a8c8b09820f941ff8273017102ce04c8071076602cc1f2857c816702a41d9809900e2151c0598d6509820f941ff80b985062b62059c037016612644b440b38232048c18282ed188102a61378c97076635341828c4f0152045c1768d2e815300dc1378c4f095e02a204cc3b3013202cc0018bc103c22f3c028841b11ee2f1a059c0510206210a04cc00300a200dc04c940919e2361a04cc051006e4fd45dd406f98aa016c6038daa80b71214965884480ab046402392b904aa06840d580b9116e053c0fa40498b2e00cc1e587d50f2235ba004c119008e0024014809b00dd010602086ef0092032c45e40418f3e515c02040498dba152a020c8bd0b4608742c940098232153c9884003831a0024137805100aa0a8c0018d0519ce325c12680411995000e01b800309320024603804907f2371c20d8ddc80ab01541fc83fb17a90156137805a8093000c0288037248250d427683da8083014408195388007002413780031b260fe40c68dd2801309bc00180510012364c0208dbd054606346768dd32d1a200c0fd404180a200240018ca904de364c689859f08be2f2c08192b5003a01041eb80370a8e169c2f7943f0546220c9688926801309bc0048049177602cc3ef874f0fb61fac13780370caa014468282a319ce095cb468ccb1b1a086ca1a85ef2d1e13b41cf858c80930024137805102064ad402080370932195406380490ac6273421c92e10c99012602480510082040c95a80c7003a00dc24c85450a8e150c5b18b6f16d20d545b5851d098a11ac6ca8909034d0126028804102064ad40638037093215142a3854302262da45b5844f08d6111c97a4009806e1a8402a810b062632d401b84990a9215142a3885710461e1c002874101320f841ef8261001215ac245840d0091042e02a80370932014435286a11aca05945ea87df0eae12842598c6d008e502a02ac0370b92165c2d781fb000a20ac02a86a50ba6128464594bd176901560fd8005105616bc1899260809301446e3811d1bb9000e02880030092369401b4003800600dc02a8c4f095e042a02ac055000601442a496870ffe1f640c681111b36040c1f18bba8223063404c8ccb00a215246cd83e3177659c442140558006014401b847b021601542408d95037635b41858c968217000c028810b02221ffc3ec8099199607c40e38bba83e300dc2a394130d42366a085c1251a5e045c054c05114720156028803707aa313a001c00308fa121423d805502221ffc3ec80a880ab01542b787df0f22042c0f88d6f185907c60288047036e4dec69e410b80a20f9c0db80370d42377202ac10b00a20154028810308720f12085c051174206dc5e7405583e2319a001c0030f9a00143fe96870151000e01b85450a8e0154b43845d08b6000c085856907960fe41fd840f0d422f52207c3c507cf063463643c58b5600da02ac7ff0fb20154054c1fb013200dc05486a104c301446368cd9038f040c5df40a98ade06345ea83f902c901563ff87d90ade098402a818d17a9015613087ff0fb202640288103031a3364b388cb5060a3592028c0550aba02a40288421195e071c63383b3060a357a1d9c6a5006d0636350803680ab01442a2854300aa2dac1e185450a8601545c180550a8a150c2a384d11719015602a83c5006e1bb434b4055878a01440548543031a005c1f383b300aa2a221f3c0a9002e01442a189dd00ab108402a847f0c8a37721d9c0b5015106361e28051006e151c2a18355031a2a7c54488cd00aa0f0c20784310766169c54c839f2b622174453418d86aa063402880a9006e108402a8d79081e3c9a0c6c1c7015206340c98c66878b150c0e383e7006e071437783c50792014405486650e02151c61584d1171e29242108e18878b1e7c22783c519550f9e01b86ed10e200dc2d3835500a2150c29584a3129a18b4323861d0d42237424e844a838f0f9c1aa846307ce071c02a803700a21bb4a3f8541096e128c0dc80cb0b4e301c43b83e911c512de0e38037096e12d402a44b78a8a150c1f38b8300a20f0c5b5405580a202a420e805487cf071c02880a9083a10842ae8dc084f3044c04a41c7806e12bc01b85ef073e169c13c81c70caa49dc69f83e709da13bc065881708621864ac095d7002200944a041c7806e17bc0e3839f8b4e1b94323860a838f014401b8279096e10c40e384a30bde169c1cf86ef0dba032c40b44a38a8e150c2518b68873f00dc2f785a7073d12de2f785a71c3e0e7e33b860a838f17bc01b85a7087a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b320e1c4c1092e070a10fc4cb06a90876a258ebe842f085c188944b1f7d085ea259040842b477c00784d1281907ee18388fc829b05340a48b0a83f30a9493441f78b420a1a0f3c6c7090d014602c890b00a100fe13285990c4500e60fb8039292e3e2a01ccf6d1e82167c0fc8eb7007e38440778039083a079c7c782591f1907e601f83c11e8207e47ca81fb0c5a026c7b68287126a0a8c3028a871f1907ee7a0803f1c2207e47ca826b07fe167c15280cb1eda0a1c3198f5305460dd4074810501fa0a6c0f3815d2d763e320fcc64503ee13f495d8385089d07de0fb8eb71f2607e47a081f71d6e3db410a8f9527221e1c0028f93282a004420f81fb1f1d08567b681f71d6e3e4c01f85a10c8a0854a0a92f90022005420f8f8f0bde5234b588419086210cc29a88d70d7a160c2dd8717058209f439b8b84842b07dc75b81f91f2507fe020866f0ef907ee01f8e11289652349bb8f8c83f310847c541f7a93a3e2c7c9803f1c223db420d8f8f11ee50fc7c683fb05460a12058c6e5076900fea0b8f8b007e3e540fb81031eda3adc210841d1f263e3c0588f8d16623d020fbc09303ee00fca0b844f1f16082c2f18eb683ef505c7c5801d007e18142ff92b50126082c75b8421083a3e4c7c786470c82584446c83b4813307fc98a403fa82e3e2c042801d0c8a113c95d82d108363e3a01cc26304da3d02019c039006600fc6f7405b80b6005c00e83390c8a1ce42bd8589079225aa02dc7390c8a005c00e8025067219040fd85770b0219fc4b583b500b6129c09c405b867207e400b85570e720074322864103f619fc1da86b10aee16044b58665004a33a404c8009038a06fc1bc805b03ee09fc11b846d042a4bac1a388ae842b1db4394839883f7005c00e88ca81330ce432281f9002e02620fcc73900b20ce43228017003a009430285ff12d620a404d865710be19dc257868b060a38da0f8d189068907be0a2820100f6085a0f0c4ed0be9071e46d848683770b1c49689b4836f1a9c1b041b1870a03460d083550d5a02149a19269034e068430685c9002e18842188629086a1c7447a81f70b42035430593e9036207340688f0909fa120c0f789d881a306c431481cd0d42005c0428431086a069c201848311a20c1c0688be7084238720d8c0170c421684305808524d203549f480db086202b431481a713fe120ca3341ab812a08344a541a78d4206840c68085257e49a400b963d0b4a16d430680272ac6525466e8cab1242247c06a81a7054e23ac1bc85150b92005c0d594f312ba4b1405e8f4d061241320d5c0172b12005c0d5895d0a1a0b2c59641ab802e06ac68381f914a106ae165872f0332287a0d3d5630e161c643aa860b282a09f41aa839b001e55da0d0c385042210fc2da8085002e3f74ab4418d88620d520b2c01912dd053e28b8afc827315746219423027214da0a5c38915c1047635789750d063bc2088c739002e0074474834f18661c8c9c1410b80ba10ea062c3b50d822152026c0c5009903ae70d8c3d06223b640778ffc81c3268c28c852313e9031e02193ad09be04d205ec3050ce102e6169899c81670e1c52b40a99c461eb2050c011182d018613f828700c228ba001c0030dfd027e00180ea813b087c3cb409984fe2efc143405b89aa2472004c0090b4e4b0400486a500b6191400485a70546111402c809b0bfa0a94543809900b2191433b87d309aa20f204cc00900b6016404d801701320f242d382a3150e0a942fe8645088a190406286a30cee11c426a809d19ca217a04ec453039a183a04cc5fd00df12bc33b405b8c8a002400b86a5041501262688ad2806f0d341624009802e007430285ff054a1ce4320864512d600241aa84d5006e10e441984e1058a13c201bc0170e720a8c30285ff003a19144b5800906aa134c62182a5006e13542b1943f0c82181ca4e8049013e4b4c0708efb00b601bc7da405b83ca2d2c31a836f00b625da037c1e5013e026414f876312ee03149bd8663169613cc20d86168093005c39c82a30c0a17fc00e864512d600241aa84d318860a9401b84d50ac65274320860700de092c0248759013214ec5b383891f91026644084750d9e25dc5b6406f802e1ce415186050bfe0074322896b00120d542698c43054a00dc26a8563287e1904a4e834f064601240378b6d064225dc367406f8eb2015629d8051988e0cf201bc3550ac61fcc6788b1706d5002600b86050bfe1ce400e864512d6190415286070546527421e92d1006e33c43008437001252941ad83390c1e089c02a81ab2b9500de1518427002e18143228641054a181c04e803703ca038c4e680510eb20df45a58635044e0dbc02dc0c5043d00de3208427002e18142ff8739003a19144b588d9054a181c21d85f32432171c01b86110eb22d2c1be400985464b4421e80170c82007430285ff11b21ce467888f70c0210dc00482a325a2529400b949d003a073402a81db04260d3c0d583370e1a243c65c88ca80ab00741d88ba3008e1cfcae580bd0e11014615192d1293a0a94024cefb039900de32082a325a210f42728017003a18142ff88d9054a52746178739067210ec2f984ed2432171c01b84d70f0615cc10a8a8102964b1201bd49d13e23922004cc430aba06dc27282a5293a30bc21b80090a7a351c8fb84f0801306c41d884f08007) (ReplayFast.packedGroup 6 0x10c00780d906ea04f412382850aee160c2e185bf016230d209ec0d906ea0abc02580a30086096c09e87f3057a18fc3d48452827b0364157804b014601a414982a123e2241a06cc00f027a036406a87d1057504f61a7834500860734023840300d2012c0ac845301a2168434a813d109a507a0acc0111e5a04f604a8047009612a478440698086012c02380150022003c3f78025027a01a4201934324d206ac48b88f5041a06e40e680a3112e0d140c38e4508a60fc4abd84c1057104f60ac813d0096028c00a8011001e010c0238013050e09f42dd822f03ee1a0c0d282a728ce17c40b98c3703220dca0d2c0150022003c3f79057004a27244c78379184627cc39d861a82b30094021804b008e100c9a1838f01463cec2f3413d804a0054008800f0fde010c0258047027a100c9a19269122e23d4106838f039a028c482815912061a3c8c44159802a004c0078fcb28e20864615413d8096028c00a8011001e1fbc0c3802506d2199c07b83750086012c0ac813d0d420d1c229413d8086012c481913f072a04f417f81fb2b4625b20acc0150022003c3f78187004a0da4333837501ee0abc021804b0026049448287f31d860394314829302a247fc0d2947106c206dc65b866112fe163c38f87250ac20ffc53e815905c501a601280150022003c3f7804300960a0c1a78375068a0abc1b481870cce0a6c3f9806923860a4c9cc8907194a07a4615406985060abc0258043002a004400787ef069e0dd41a28187004a0da4333829b1d8613040dc81a3035a01a49cc81f30573346c2c7429b88a61a8489f4069869e470c034428385060094021804b008e0a9c05186c48507012c05182a1050501a61ba834500d2114a142d6752386240a141c00f00860a1c13e85bb27760922137c2970dad09b634185df0a99098e21880c484c319fc2ec8090806700cc6b08e2d005a3b4a12bc1cd077e42ca126c095041a1cfa122d1a101f2505c11dcc691da600d47a2414d829a462211bcb89226d087ea4b81c48437281c98f8a0e8433160c2bd82451a95085e3aa83ce842b05a49d3407980f2140c03d8add10222b8203cc07900fa2182085c063021505e60bc953a83ff1a8414341e98ca60f6a0e7c5bf2ad102c636e80b0838706c424341a794ea07320cac6f3019607a4370855d090e05560d8804e829322fc07f81030c760652097c33903f63cd2091c3030602020a076c2b90e32086c11d833303b60522020c0410cd61df201dc6a10026477c00d84092cea092c0e185150c8a00e40e78e29202a00ec0aa81231fa620b407480ed288a069c80e90150072408424d87cd0ffa406c25c911b025e137459b82fd0f65048e41b95e7054622d201dc01b081259d412581cf202a38a4810803900760eac22181230f4a406c0ff8fd324d610d424341ff89361f343ea87fd0eae04bc6c884bb281a405a0e7c01b081259d412581c300720c4489b8823227e20dcaf39143083a0a8c78741c38d4211ec00995db0072451c0d3c123075505260a48ac4833b0674af780ef1df20bec767419d8ede38a201ec6451d3900ee01e803b26d5053ea9680950301051e44d86c90e45043e2d291d7002a043c45e8645028e073cb2841478b4a475c00a810f117a0f3432281ff00224afc47385bb0b6e2f84426840328ce23bc227410f8b4a0f3432291d7002a160c33e877d0a9a069c26a804e81d714040a78b0080a73cbc582851d15e1002ea4e94970b524be48eb800f049a043c02985a923ae003c41491e1282e0054126800b021e051c10a821f0c5a0a840e18c11046e004c07585e507ea222472085ad0fce0edc25e8675167e192c10b82190b2a15d42e740eb821e051c21e84c70eaa051c00b837907d2187446585fb0e1a1ac4075819d06721fc412ad03d1815067663b8287075647fc19f400b8b52475c007824d0016043e37586e31112131cb03884c801716a48eb800f049a505c10a81c30782043c0a38017001617941f8835b050210f4a25825527de294c2ac8df114ce2c1462b819c84ab0e841c78692801716a48eb800f021e051c00a800b0022478441484c704aa0fa410f425587e6232c30e870d018a22ac20f888e828f515c30583f5098e1d52087c5a923ae003c97c80538c8e515c0a3400b905247840058083049a08dc2d491d7282e468410a82550542223408783b704ae00340c78053298a1e1c3c7841f0eb60984846894920b109862888097289642a2029d08921ea42ac0298efe84af22347028f371dee3b9c77280530556178212ad09f043a0a1c15092d1129e0be2005c311001508761508a86801708dc8f08255282e093410e8ebf09b637b42ce91a125f211ec75a84f90f0e1d043fe821f08c2109c005840d0bd20a84759421d880a087212ad44b046e093412a88290b52475c006864b23c24be423d841f1ee64e443c3878f0f261ff43ad82a11ece025c6cf85111eb214342f284bb08b5095610a91e12896107c7e0424da3c220a412a8257049a20a48f0825504ae06041888f17083e512c8b0425784c2095c768841f28964092130cedd083e512c8224257861e3ac420f944b1e91095612a90271e9a0c3c82642558b9a0936185830d010508de8f081c3105208dc8cc904706223f1211bc1c3105208dc7988ed723c20c447604237883e47840e188292896248c8c94215842a)) (q (ReplayFast.packedGroup 6 0x11460841d783f62a52052c0a511c9075616583a6836f13f455441ab8c12222a0d2c0af0d0906760f588948323061400e93ad28be12bc0aa8504830b12b43568611275a0064031805d045621b426f801d01460dc415385ff027e0a7446c86ab0c822d3a0bcc2f106123cfa018c08300620bbc1d541558bfe18140aa4159803a0af4968823d119611220aac6451305054e317835a82a3005c00e83db1305051e328968e821b0d1419c836d131a46241c781db03d60b9a073c57f03f6056476e40d980b2245a068c34700f64fac0ea810c816721b400884768097285c4db807b15bd011e5528a6f1539010e9e486e6802b0b14a984011816600ac01b80430096011c00880a3185e1ab400a92b3012a335c0eb84d501a22a5c74f8e59028e1a4c79682fb02f20b346dd83ff216903466b580d10496175c16e85e511c207b2068c3390db622c45fa84211db50056015804b01460054008800f0fde0344269843d291a508c01b804b008e27fa068c0150022003c3f78043008e012c01580b301461ab400b80370026135c06880d906f2536c0d1838f035a054c1a7815103ea110407341538c5a0ce42eb860103923964449835f1b7612245e940d98146034426b86ad0bfe0dc446c8739054e519c06c85d7069a104c30083d324320a341d640d989ae0d3c06c88c3051a0b6c30c40d993fe3cb4a46875327a9034635680a30bfe0dc446c8739185e187c639813906aa4e6406c834f047a034206cc23301a303144ff40b38d4a00ae01b80430096011c01580d10c7e1a5424380d90136096c31f85791c8a009442686bf01660a3a06cc02b007a0346015804304fa437c41f80d1004a070ca71844e81a3010c86f802b04fa20fc2d095d7090d00ae008802b008e012c021803701a203642118e591e5a051c0a990d50dbe0c1c86e4153809600dc02180111cb23cb4023842302a6107472d41538096010c01b80111cb23cb402383ff21d1051e7fb8e2507fe3ffa06cc0110056011c0258043006e03446fc80370096011c06c89ff1b2e0c1c17f88fb07161bbc25a834881b3012c01b8043008e00ac00a801300223cb42f7948d194e109c21880d91d963fdc7128ff91ffe10844988ffd01d25844254855d0c7103661de830705da088417f878706fa001406c8e631ca2169c1cf91f71201036606c90d307c6436a06cc82308f6036487a86ef073e04463288c2a81b30f8c6a290e50dde0e7c43340d19bf2394c7f990c3298a1e1c45480051e5a52349bb90bc80df135c034c73b130900de034803700960054009806f185e0dc432085ff0c8e1a1c06880d9076a356c0a3920281b3073401b806900de010c06885d7002a17fc1b886870c8e1904322804b002e004c008800f0d4a044406c843d0ac615740b584d501ce1b3c5ce817c81b301bc02180d10bae19141ad8017009601a461783390376135c09987d32691034603786450c5a01a401b8043009600ac007831f069a03440e68f1b294a16b471b803f0d4a2d4c5a8887f07f60bec88740d180d200dc1a6831f00de190400a85ff06e21a1c32383b500961914617862d0086011c0158011001e0aa411e86a5018a0eec06887ef027217e4468803f04ca08842d787870f161e24080879d0f561d14150821d29d60b542b280ef18a50346025806900de191c1b88641002200542ff80370d0e08f406282e90d4a0c7c6178047072e4acc080406f80d2012c051406981a200dc021801500d2168432288591bca46240a681eb06b101a601b868300de01a404a84d5006e1a0c06c806f9526181c03740d981b2035422740d980d2034406c844d25a20aba06cc0370086011c9a191891a660344025862f23e21dc4481884a81a3010c143864500d2538c068804304a60a1a068c037008609f40fb82870b76191400780110026005402380d911e603441538069072e055413640d1845e0054009800f0322034469540d9845e0a842f894670d8e06441b980d183c6179a01bc185033a034406c824b0086012c023802b0026004400781a50502028c2ff862d087a427ca4686a509aa134c1dd809502a6083c01b82a90a5e0b842ae85f911a200fc11085af0f161e243d5874505aa159462980ef168500de008800f006e0a744e2871a834b06140258636830b034406c8043050e191403494e281a3034435680d101b206141ce803780860a0441b80470096028c39c8607002a1c1431682a7049600ac0098011001e3c6cabb81cd0b5a00dc71b8c5302b61a94a6d803f012e0eec43f85f90442329c3c792190eb60e5c0c182fb0a2239ba0c2c04301b20a04068804b008e00ac00a80130022003c20981a51e36213c30085770b0216b40c886ab09ca1afc0c280a30c5a07345a38e37007e17e42548138834b0364007804308260a04068804b0466069404a80a3002a004438286050e720d5426880c518910696009829305c2010c06c828104660a5c00784130096011c00a80110fde00940d280690e0a181439c8c730542031409c8100834b1a94068419d80962e520acc2f11d99034602180d9050e1914007827d0b760924023815925a2113406887c082b3036402182870bbe003c13e85bb049209bc32293f0827b00fc46840d9869e003c025804301b2026c12385832382470cb3a8345008634cc00b86070096011c22989af00de067206cc04b0146) (q (ReplayFast.packedGroup 6 0x59e7628ebb07f2106c75e82591d7d04b635d86b911e625d203fc095025a00e203ecc4702ce01fc03e899282cf26c403d8a1082cb18142ff860700120d54039842f0c82191c6c780170196257c6ae8e3d0a7a112c36f8ac1190a17944a1835b01361f5c2ac834d03021d7c883910120ba0864733413382660024320843d0e7a17fc00b80cb054e28047e38289071625640e682930336175c119879911961d7c1e4859a826710f400b84d30265058e0e68ae115ba0394983837f2ae1055e38387e71f721c8a0a7ca812b8a1ddc0c48913054621f43364133988638f4039825907e23574a18895e825339548678d8f07fa002c86441238456168409481132bae048a094c08500b20644115804104f6168400e91db02461c2c2da95d709aa134c0ca824308920b440e08515017207344c7950520ad048e02c822b010a007406dc73b0bb61a540d5861a8097036c0918af3142e04a49e387c30ed60d1c095804b02c104a6583814f0722010c583802514ca2b440918a1715e604a41a388d51606053c1bc80db136e04cc04f814509a62be20a7cb07004a299450b8123070e053a099ca1702462bcc583802514ca04a406d89b704022b44b0185092541048e26a844f01b7048c581804301b6299439881991271036e012816315a223140ab8af301b6083406193ab00b249a4acc81bf026622da06dcb070d6a1cac0ab8af31272080c298852b16062bfc0b684e315d2036c02c959882c7055c579816309521f8a0b1c173071e5a920abc15702462c0a0abc939068e058c49c412382461354269805915f22bcc56f8939087e157457483d900860f0c0b294b7120a3a648b6815723c23eda0b2d13b17c644ca0b1c8d52a8229940128b068247016419c8939040610fc2698af902462b7c49c814500862ba40b18a650252057c3b38769085648bc06481d3032e02bc2c8416392720094a9b8b068247135457940b98172269208dc9bd16220b244e9410d89aa1cec78c86ae81a750240ff40c78872031a017c01717d60892001c01701aa1fcc1eb811b142e2aec101810d087e08444828ae9158e034c98f87fb0006059c269802e821b005c06a87f30236285c02c94a51bca2c0c3988fe11032203c0218123296e2b1c086800b160e06547d94123802e285c6f283d729ca2be40a284bf0cf20594214411b81aa1fcc0b183d701aa1fcc091820300b2529400b87a7059605d448294e501b610fc55b8b2f028a4de433c833502ca0cc40ed811b158905d616583d701aa1fcc0918059002e2cec556814302ea2cbc99e801f26922064092880f262e2adc26882bf01860de44c34175802e379421f84d30e760fbc3a187210dba515a0b1c3d70246080ca528163087e2acc48283452c4d058e091816304062ae430a8a7d2c4d058e101933d24921fdc96b881906861c0c4078aad231253940a084bf156d048e00b8a07044a1854afa883b103a1ef410d843f142a010ca85410d8086005c50b80e90ea2544c33d92bd125225c409287e2808f577402340f3a82e1d72075c64311cd0366460826904ce380a068c1950de900c61d58031060e05e2029c1230cd1010e0408025010213f402180d900a603ac068851d1372286410380f306d210f402d8ae115d601ec066816309a62bea079ca19137205d4107904315c2024c1e180f281a303ac04080d900a6010c57a872b136228442698aed15ae051403d80d1030e1acc02d8b0f2645034656b84d315da26c450881ef15c610f40688af281e701ec72b40eb81b203ac57a8507160103ae28e850b15dd036626a80d90a2e333c021872b136a134456e8a1514fa2bdc03d954881b31354021808101d626e458280d9068e286206cc2090e62156c41087c92692115c55e8ce11425010e04084fd021a03ac0ba8043002e2c1c07980d91b45010e08680eb00a6020427e8517008605d40794043802e2c0c4768175041a030c7ed93ab14fa010c0ea89171571043626a84fd0102083400b819f00b2134c57a8ae115f610fc28383c315d62c041ec8175208600bc3be94570146245c05f810d2259067e21f84d309aa005c28e819f04de2bca06cc0d9068103ce1bc96a4810303cc0408df714ba148c57a40f3810213544fb40818386081428f808115e20e1c50a81f9136a181c58182d325e21f1c3b0828b01e507e600b8b030e5e28542688af7028a535a040c2050a1a147c27e826d00b2005c0408aff15e6077c0fc4081887e005c26a84d3010209be56b818715c6284457680d305d507e6a4892dd093207e4292426d840a147c30384d5136202d45798ad7142201ec1a38538840b070c531820514ba141c530809513f2192435e8a5d0e6e29641e1805904da35a421f84d325f2296c390950914bd09b697c8e14840b070c26a8a62838713f428c8e4b1bfa181c4fc82050d7a2994136950d10421f24399867310260de40e1826f0d5e0ce4ad5426f91721c6433f81aa84db154c227425f966615441fd8a5484a7030c004840080ab396402a4247839a0a841ce418185ea0bf40c0423b80e638dc17f8452846300a41188852842b0e0410a4075871a01d2115c085089d088600787b480030764000421d8e0e127a10cc25f1229048e091853281f303e411d4165801e05920cfc19f0521067624c819c83e7160c23341ed98fa37e20f4c0cb105d078e1678a3e808b) (ReplayFast.packedGroup 6 0x7438283b50036171c360852b1e5a16b44ff80270c8a028a00dc0270c3a191c00b801d0002004c38283b5071e006421c87230c8a505c00785ff0542005496880250a36493c26883f5009211640e64019804e187400782a125a2191c00085d7064e004c1c78371002a009400b801d0036475c00c8f1b249e14ac23486a50971006e013800f05424b4432380010bae004c1c781c9002a191402686010956006ca9881cc80370004013801305424b440078647002a0e3c2eb81c906a500661938909005216f4208924f1e350056968838f0c3a009400b801d00224eb40dc81a3035a175c193801502621fbc48485bd0116104492781ca802b3304a05873f053e493c1a68248801f009c00b801d06e201ac39c870500aa006c007837123ae005400c948d188627fa02ac641004d00560138641004e005c00e806b06e21c1439c80150037038c0364015801e0004013864500aa01ac00b801d0032006c11881cd00ba1ce4352835509aa04ec00a406d8032009c00b801d0002191421d8ca704c608e42e3406b804e000402a806d0bad017e4af87d704a901760138055000208d42eb405595460174013800104ea018c02f8019002e0614033800104ea018c0138019002e007413087050e720dc402a864101890156013864100a9019e013813f0026191421e820f291a18c418e85f9162a019c4ff405582160d52009c0270c0e0dc400983d100aa004400b821308f20d540728437026a046408a80950452532469286a509520a7c12b869304bd0156a71801380aa135401386410c8e01543038371002e0074000864506aa1c141a686a50426004ca0b8275087201f49cc84eb00d6018c21b81f501f6029c1ee4013804e190427286b1002e00043c086a500aa007438283550c8e181c1b88339002618d4470807900fa232c03d81cd10ea2ee203cc0270c8a525c005835f048e1732009c0270c82015430386a509ca004c03c86c90a7a02d425c4079804e181c322839700f102d6009802700021a941a68645242a2e8a009c02700021a941a686410c8e1914a0a800b00260052051c0670bf1024600b801d0d0e08bc6ad407d876a197c0f987e080f708cc9cc40799502059202ac055004e181c33b86410c8e4be400b801d0c8a1c141da8c751ad6256c12e865903c2232c2d68067804e002431682450279015601386410c8e181c00b801d00020ce40048705069a1e041da86b100aa27a415a89a080ab009c3038189002e1e040138607067201545418a9d13fa29dc395807b2981015619c82b5004e02d497c86070c8a0ce45b38a4700f6049c0b380f0804f100431e80010316009a024c6a506a5011e4ad887f0d16123c246816f10fe353c345400181461004356807900921cf431680a3003a0dc42ff82a1054a10f4320817700ce2a1c049834f09a60c7c023820f09aa157435292f9014200cca46800102b2196402a85f911a2099401f80430b5e2cca02ac09300a90006049824f0002068c12e807d02fa0b32023c6b10e22190415282a10c0e1cf41cb92190d8605642ae80930122049426a80468123010c1af86d512e6078c0c04067869e01e41509203014600741b886ad0c82012439e85ff02ee1c4421e82a50c0e15742b184d300ce02445a78323103e0e5c19b8b350022331a03cc6450296181c02c807900921cf40518641087a1574269909f0d4a135497c80950266053c72c863480f301e40a5c049041e157426a8009144a00440e240798c0e0164024835b0fa613ec09940498092028c227404f80c62222024c64701460d5402785ff0c0e0dc4356801d0672024c024949d07a2475c009834f1926055c03c800b10520d4ca98816280f3028c1b88049069e1ab4352809307a207b2024c0a30126191c1aa804f0bfe0dc4356801d00920d6c1b38711069e002403c8125029648643608173047a171420b414b8d5a0d6c18f86070a6e12a42538c7680f3028c00486ad00920d6c1a7831f012622c4303814b13a201e435284211be9052e051800906aa0d3c02783710c8e17fc356804906b60d9c3888607003a4864360823d0b8a08fc2969467072e0d6c1a7831f012600743528c7700221fbc7798bec824b269c76d40498146181c02180490126191c1aa804f0bfe0dc4356801d06720d3c3f88c9300121ac40bc83790fa6052c66781c51d3e04940bf8973254a20643b5816100f6060645089b882ff0d3c9cc831f0d4a2e420bcc179258a4b4456e82a11c7905e69628add03763a7a024c64701460d5402785ff0c0e0dc4356801d067201241bc82a102ee4b440b9853d071e06e40d481b30cba493c28d8a33069e3ba43fa8459190505ce051801d06e2013c2ff864702ee139c27483550d5a112c30384250925012632380a306aa013c2ff83710d5a00740b980490a5605d622584d68093028c323817300120a9c1b8801d0bfe0d3c343809306aa013c303817f0a6e226c0ba829902f2013451a80490c5505e600881af026224246c4417586e2028c00e85ff069e1a1c3038647009e0024153889b0a6e146c25484f082e7028c04986070d5a0ce436d87d302c9028e35b8017014611941b8805901aa0ce497c91d7001e1ab4a4b8829092e1a64355821702f20de44268f57031a58340b9804b00864b140ba4179802e237a0bac1d5157105ce72086d9083e09420b6c0591cb1)))) (q (q (ReplayFast.packedGroup 6 0xc2011c02501720abc3b38769101a48bc404840b004612444dd811b0cca0d341c8805280bb009405c905711aa263a02ac5130cce202c07a40458022502a016c029032a0c52014cf090bde00b4019801d008a00a4322874b064a113c2248737086210bc46b89c702f616dc38b8421109a1af473a89d9032629d44b384c280530114016802909b2262a022c045006600740168f090bde130c0fb8055089e1124305843108661cdc0e691bd013208cc0a3824280ab00b486f8045806600b478484c300aa00a41ba862d0136579c02240558c8a0dd2019c4c31e1217bcb6080d5002e00b42c881df1eae48e4218842f039a114c0bd85a10e962e142c585db113900b678485ef005a005c06a810701fe021402c8643010e02240198431085e4b4426181cd00ba015430588d901623d6a02ac5770b4e44dc13f8ba904921a045424033805a3c242f78059010e021432180891c4e206c083825900aa02141aa8e09291a17bc02c80870c860224713881b01fe041c00b803300be019c35e95b128ae405413f8aa70d02075a033c56105e60ed456d832d01ad017e00b87132ac213dc26a85548067382406a803280ab382432180d5078e01740e680338f824e2c38980dd098a13da016cf0913523c242178033024600b402a805d826e10847d7913a80ab00cc7848123005a10cc2188055078e45740e640559e1217bc95a84190066048c016844f1aaa0f1c0c88121009b2a2c169899e806719143168f09085e00cc022c03508423b3c7758f07126a3c3201ad0c1203a44ec49a91488067064401c8f090c8a18b42178f05225a42ec89a80350b5e00fc80a402d935210cc2189133089e158c2b092b50bde106402c801d1e0a42ec0c88039082a063c05c80992a4e4e241198847028e08da014cf091e0a39d401680450052026c32090bb2bce03bc22980332cf60732022cf051cea00b478485ef01d25b042c880339cea44d4213842f225a114c4988271217500a673a9135089200a43ef87911ade4052014c427085e0f8c896400da92e00cca0b949d0002043c97c9415092e01140268029001a3a9c71982691cf10136087805480674be40878033282e478400084a500ba407442d804c80bb000402f8309209a0174827405f80023d3c7a6805d84e60132019c10f0002216c01992f8809300041434033a82e00040198043021e0a1a019c4a500660004024810f229101268f080bc80674784000805d25f21294019804880bb09ac2e4941700ab0004026c287008501268a58305010500ce1888307007100a606c8726804f0a4c67a4021868e0cec4fd401b872e14ac3f7869c80331e5414840158ebe00c2009c015000200640094015948a00545b289e7004a2e2c39593c7068e1f0c3e3876b103a0b7c9f18b8109a62e1a00ac015171629149e387c700362e0440e80151716134c6bd8b86803700545c58a45278e1f0c3b587bf07121cac101801916ca051404792f7140601c410680c302122c3421f80c908562dd200cc34714890056522834700020094009c095140600e2007c169068e07f41c3814305b20c6c1d486f70df21ee410a4001802a0d5427d80270c8e000400c85210c8200542ff96790042004c1aa820f1886005c1b8802503060074322862d04960ce400d8253002206143528ef306c2003c529809109fe1fbc15084d302d600cc1dd804918a6056c04b802880930ee44bf8a2912ca531200cc013004e00541aa820f1886005c00c801b04a6004426a80a10cb500a60198e5918a638dc625878f0eb602dc2888bab034a1074203401b804e00240098027002a0d541078c43002e0074000800f198e1a740df890d02e2013413a816b00cd006600a84fb06a9005600a8009004d005601380010026009400b801d0496003c00a86a5054e012400c801b08f600a47e4822716960a643f7401b802a0a9c00780270026005c00e8019003602aca4487ef155d006e00c84d1004e005415385ff0026312400d8b7d155e14ac27a80111de500a60138009002600540148049a3c2087a014c0270c8e0054007861d002617fc1b88025002e007400c8029275a0a9c0e28aaf11b2226c25383528053009c32280191cb210bc00a812913fe12a425387a08037006400d81cd034e1344761401b8032005401380130bfe0dc4323861d001e009400b801d00364eb415381c511b2226c25384f08037005401380130bfe0dc43238645087a18740078025002e0ce400d8029004e005c0098025001e187432383710bfe005400c801d0d4a12a446c81e911360402014c0270c3a00043238013002a17fc1b8800f002e007451a843b0bf600a410e85c50bad00a601386470c3a003c1b88017003a17fc00a8013146a10ec2fd8019038a129c322802514660bda00dc01d00e617ec35887f10035006600a8027002617fc1b886470c8a10f430e8025002e007433b8019038a46ec0088ef319824dec26b87831e5a040200dce8100bd00660ba8536802b009c00985ff06e2191c0008645087a18740078025002e0074150838f25a2005400c92f90cee0d3437884e509ae04e4663869d003609d495a8439114e1d34653825d0522012433a88d10556402c0db8f5c8037005c00e87050c3a19142eb8601049210ec26684ed249d006601386470c3a004c00b8019256a505c0008275001e0dc415080150c8a) (q (ReplayFast.packedGroup 6 0xb9430982d92b561f0c3e387b10f7a55e400f814306320c6ca9281d3085900b6101801e801f0054144802d003e272c4e78203001e015c020402d839a00544e7837b13be1cbc1ba822f069a462400f814104fa0d1c0389322802b0dd40e6820705a600dc022803906f600b41448297007608bc1a69189003e050400a827d068e2dc403894f080772cf419d805700762dc202bc2d906760dec1ab93fc805b011401c837b05a6081c1ba824b039a0aa496888eb16b62cf4066833b05b200b4545802516e21ad49fe93fb0f861f1c0e887b10f7a1c0c00f83192a4a10b2023c0010ae20e4435f81d903ca015c9a28db301a100ee012803a806f00dc1ba81cd008e045c15b871900be01149d2405f869a0a52023c375039a011c1178316808f277c0e6805f008a00e459e82d9008d017e1bc837b00ae2d22023c001167a0cec4ef90f7008e2a2c0da80c71df203bc7324047808a2cf419d802c808b3d1c0e6404193c200944cf403b805a013200ac001002900b600f800f007200b40a1811e80730b4c5a4400f9396003c4e74015802a073400e827d050e08bc1c9844300620e4417083650075005601981cd003a000400a886f0722189c4518442802b0074091952704fe08cc5ff873311f20052019c1cd0002155a017c0010bfe18141978995123500b60938381013d007e51b82d31321000e00f80010066558c00181b1070a100c2ed80670356079c1cb401f800616840008033002e1edc6f28859003e05341a2401f8006005c2d088591bca1edc0328033000206c401680410f8200bc26886a1227e57f40a68b2f044a096c7e9804b2a520c4400f402f800606c43e080170b422164b028de50f6e00cc000814d0b0a2afa001c001008200cc01780c3050e111400180451411000e01780c1054a00cc0008287088a030c07e810508f2019442f800319c900be016800100ca00cc9a1806b0072217c1a283a503e2011c43980670166017c345802f0f822d544788f1e80bf0354317403981aa00cc02f8f570071017e0358045005a11ec0008065006603a4054403980d601140008041002e019c02f804b141a2b74a57872d00721dfc008886d29922b648ff824080bf0004222404581aa0004032803308a6054c022404792f23962022c00100ca00cc036402d8082005ca3c80450d4e186c02084d7008a005c35080330b1606c424387c10002019409686bd0d7e0d542378de52d5e0d14a1a802c808b0104a3c8001008a3d6c304866b0dde02c41aa80cb0ec901160008047008a1c1c0888974808f000400b85eb1bbd011603583db0f82010426b800100ca00cc00b844500de11bca7294a527aa01143f18c7510961dd4023805e80df00040328033002e0d1455f806d8006114a035c00100660a1a033c20d008200cc586405f95e2061c57392988083000401980170082558c02f81a101b5017e0198049008301041a2801700be00cc21f800100d61cec0d087850f6e20fc0a6405f8082000402f843f0066005c26984d500ce0d14341806f2ab601b405881cf0299019e21f80010b8101060008041087e13ec033406d9c8a0432032c8290019017e020821100663f72020c00100be10fc01980c300ca01042228073000601b2039c0170096296456a861310be421a020c065002e0104152869e80cb030ca4e805f002e01ccb028e4500821cec26984d50e2e143c032407380be1114039868d00060732039c05f088a010c00b804b01865274057803300e6114c52c83ed141901ce02f8345054a030405d949d01fa0844019807304760732039c0d50f824b7c11088c901d901b6a4e8e5880d7134cb514065830e0d8c032405f800200cc1c2828680ab1a5430d40538c7e0a8c2d082bd00122162019c00101aa015402c80870112040c07f8107010a190c02983f70e7e1ebc3cd8a4f09521fbc26881490b7a2b6c13f86810065014e02a808500b203cc07f808500b2190c083801700a600940a4838f00da1df4173405380aa021402f805900a63d6c33e867f01d5014e02a808509a2014c4ba80590c86021c04480ff020e01b40ae889100e6029403584b900f247d2035c49500d614f2039c05900aa02144ba864300e60e5c221406b856610441aa405f80a6015404280590c865bac399806b0a82135ca3c80d500b2021c044810301fe041c45f8149063a1b4c05684c900be14da036c055006101ae13b80590112040c04380850c86041c486805300aa5bac39980d501fe23fc8de8975072e231c1bb881b1f0201b2029c0ff01aa015404288ff237a25d402c80890206041c00b843f16ba135439d855d049a1e1444f8053006701ac019407980b20214321805512ea0354463837710360ca4239407381aa016408180ff020e231c43d88b280db0004239406b83f6000401880e70f3606e409784211441019e621803280bf016407f81071886508c208883480ab005c02a805d8b4e12c4305405582061bbc201402380aa272401280b9055e008c35280d32a0a0732011c47b0046003412e405588f61b3409586670106346c7e5801d1145008e02a89f309a6008a02ac45110d2415c4c7805500ba2722011c023008a21a482b82af1392199c04186a10d4a2ec421c82868047415c01280b90a3e01744f980250f020114228886920ae263c26989c308ea0514011815f06722f442f381db033a) (ReplayFast.packedGroup 5 0x23641da800900ca000400580070876077407180df03d607947898059013602fc1d1800f191a249400d8840801f001c00f800100ca016404d80090c3a002c21d81dd03ca3c4c21e86470c8a06f400786970239003e004801f0c3a002c003843b03ba07940de805900ca10f43228017001e05b401380e1059e0202007c00f13fd001e016800121be00043228647003e005c00e85ef005a4ad420c861d0c0a2364105921904c601ec00a801f00ca00b42f786470c8a1874213800b002e007431680010c0a001422992b504162364014961107690016125800f2176430c85e8885105620c40028791000e53147f9402d80b2002c322802d00ca0004229805b001619140168065003e00046fc8043004e18142f7843d0c8e005c00e869712d500b62f7801f087a191430e8017000218140a889750d6219946fc89af15c22b7410486d0805717e401583f9055a1074792402b8bf2108420d83f91e45009e7b4918d07fe05ba00fc01f004e003c005862d0002191486f8df90086310c7fe8e5f21e2033c870402780ca000400f90df001618b432283551c6e114c1ae855d00863da48c683ff019e45b200fc645282e005c000801f188626a442189fe803f191c3208645282e002c00b801d0c5a007c0c88c4301f226a446885f9007e16b42d788cb0e1a0f245e1401f8c8a000400b8842802b005c95a805b125d002e00b8001002a427c005809b26160ac200ac61d002a191c013801f00b21714a4c801700c64eb400e80010c0a00bc465821d0ebe19440184027876a131c027401f802a0164322801700020b0a00ac0150c8a012200ac001002a5294032809a802b18740008ec327320fa48e186470c0a0caa007c0030002007c3f8800f0066024c0e6861f003a1ce40138607002a17fc302815112d61ac43328df90da22b72013c1cd001e007c30f8033003a17642ee8487038e087400a802700b600d4015802c806b26bc1a58990805b0b3c56e402b801e00cc1678a5910ca2b2a013c00f039a187c243801d0bba176436081c7003e00cc01384d1172e0d52013d2f90a6e014c014401f801e00cc04981cd0c3e007439e84d309aa014497c801f0bb2177435084870d2a071c360887d004e15742c740278c3e016c839853f23a2097401594cd0139007e42f862d087a08b42ae8065088a010c01a9132802b003c0198ae1059e2782007c01f002a00b41ba81cd001e0a4c47582e5008e27849fe87c70f7a1de43e187b113964e24125803705ae16c4013804d00ea276a01bc9df13aa184c15493670632088ca9282bb019210b2007c015005a277c1ba824b039a0aa44e7837b001e4b4447589d51396))) (q (ReplayFast.packedGroup 4 0x1a4006800b27320014239828104b6003c1a2961d157d007e269873b09aa0074005800500021df4008802712ea01a4a118563003e03945cb930710a21aa448c401f92ea018408e401d800a0172008c00500a9003e000800e80170014005400f8022001400e8445001d0046002801d00b200f412d800f868e012c00e82d3001e00940108389003e012c39782d309a613540088383030d003e015800f09aa0e1c00f40038006008a015c00300fd0026004812c8053000c3c0402780120232010c00306d1007e0018bb6803b000c07b401b8012234a00bc00320ad0056001898e8023000c4d9400f8006266a005c00308910026001801c800f000c22780058c0e007c30e800b000e10ec0f5843d0c8e191400b801d000218142ff80050022242408c935f095e25aa002c01f0c3a191c00b801d087a17fc302800900ca000400580070876077407180df03d607947898645001e00bc00281bd12d61a5c78494670df60d940108693199a00ac22a83ae800b007c0328009001e0004322800b000e3c4c30e843b03d60a8400b80e305860074323802f0492181406f843d084e18b40aa82870872160c161824b03ba0794ad286a3108206fc24c8397053e0d44349801506ca001200acccd055a10742fc807711a1003e00f861d0c8e005c00e85ff0c0a) (q (ReplayFast.packedGroup 2 0x4be43778379022600140048029000635ac00c800e8007000c005400589aa09e2001c0050005003e00280128017001400b400985424b4400540018002003c00a87330012004437a400f801e0054012800709aa025411340158d22002c00d80b08007000c00a401180020652006c007003e1cec00e80110002) (ReplayFast.packedGroup 0 0xe00342ae800109aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36494 : (runProg 6 (evenMask 217) (s36494,get4 s36494 0) p36494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h118 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R (R Z7214 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4917 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6062,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6727,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨Z162,Z4030,Z7374,Z162⟩,⟨(R (R Z1019 u82 82) u88 88),Z5137,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2143,(R (R Z6179 u82 82) u88 88),Z2143,Z2143⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6829,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z390,Z4338,Z7578,Z390⟩,⟨(R u26 Z1300 26),Z5306,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u38 Z2350 38),(R Z6359 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3239 63),Z6970,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,Z4712,Z7765,Z669⟩,⟨(R u26 Z1506 26),Z5840,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),Z6531,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,Z7098,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7237 u82 82),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),(R Z4963 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1942 38),Z6091,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),Z6747,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4082 u76 76) u100 100),Z7449,(R u65 Z227 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5183,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2169,(R Z6202 u82 82),Z2169,Z2169⟩,⟨(R u124 (R u108 Z3111 108) 124),Z6860,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4454,Z7631,(R u65 Z450 65)⟩,⟨Z1370,Z5489,Z1370,Z1370⟩,⟨Z2367,(R Z6398 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z7000,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,Z4761,Z702,Z702⟩,⟨(R u32 Z1623 32),Z5959,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6567,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R Z7268 u82 82),(R u65 Z62 65)⟩,⟨Z964,(R Z5037 u76 76),Z964,Z964⟩,⟨(R u104 Z2066 104),Z6119,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6775,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u86 Z285 86),Z4140,(R Z7508 u88 88),(R u86 Z285 86)⟩,⟨(R Z1180 u88 88),Z5240,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2217 108),Z6242,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z6895,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4568 u100 100),Z7663,Z512⟩,⟨(R u32 Z1399 32),Z5643,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2400 u102 102),Z6438,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3318,(R Z7041 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z720,Z4806,Z720,Z720⟩,⟨Z1712,Z5995,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6615,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,Z7149,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,Z7331,(R u65 Z117 65)⟩,⟨Z981,Z5068,Z981,Z981⟩,⟨Z2108,Z6147,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6803 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4206,(R Z7535 u88 88),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5276 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6292,Z2318,Z2318⟩,⟨(R u118 Z3211 118),Z6924,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z589 u44 44),Z4656,Z7711,(R Z589 u44 44)⟩,⟨Z1480,(R Z5769 u100 100),Z1480,Z1480⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6480,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3397,Z7069,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R Z4867 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,Z6032,Z1787,Z1787⟩,⟨(R u124 Z2691 124),Z6698,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3652,(R Z7187 u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R Z7218 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z4924 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1874 38),Z6067,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6732,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z179,Z4038,Z7396,Z179⟩,⟨Z1023,(R Z5153 u100 100),Z1023,Z1023⟩,⟨Z2153,(R Z6186 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6836,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4354,Z7587,(R Z400 u88 88)⟩,⟨(R u26 Z1304 26),Z5436,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2355,(R Z6366 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3249 127),Z6974,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z680,Z4728,Z7783,Z680⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5849,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2534 113),Z6536,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z7107,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7245 u82 82),(R u65 Z34 65)⟩,⟨Z939,(R Z4987 u76 76),Z939,Z939⟩,⟨(R Z1998 u40 40),Z6100,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6752 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4098 u76 76),Z7467,(R u65 Z238 65)⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨(R u108 Z2175 108),(R Z6211 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3115 124),Z6873,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z472,Z4468,Z7640,Z472⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨Z2380,Z6406,Z2380,Z2380⟩,⟨(R u63 Z3267 63),Z7008,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z707,Z4769,Z707,Z707⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5964 u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6572,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3542,Z7129,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7282 u82 82),(R u65 Z68 65)⟩,⟨Z969,(R Z5043 u76 76),Z969,Z969⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6126,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2912,Z6784,Z2912,Z2912⟩⟩,⟨⟨Z300,Z4164,(R Z7513 u88 88),Z300⟩,⟨(R u32 Z1190 32),Z5246,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2224 108),Z6252,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),(R Z6901 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4578 u100 100),Z7682,(R u79 Z550 79)⟩,⟨(R u26 Z1408 26),(R Z5669 u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6452,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z7045 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4812,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1729 38),Z6000,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2647,Z6620,Z2647,Z2647⟩,⟨Z3619,Z7162,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,Z7340,(R u65 Z128 65)⟩,⟨Z985,Z5090,Z985,Z985⟩,⟨Z2116,Z6156,Z2116,Z2116⟩,⟨(R Z2986 u60 60),Z6809,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z353,Z4232,(R Z7543 u88 88),Z353⟩,⟨Z1287,Z5289,Z1287,Z1287⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨(R u118 Z3217 118),(R Z6946 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4664,Z7733,(R u15 Z621 15)⟩,⟨Z1491,(R Z5775 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6492,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,Z7081,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),Z4888,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z6039,Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6707,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R Z7192 u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7226 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4930 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,Z6072,Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z6736,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4052 u76 76),Z7412,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),Z5166,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2159 u44 44),(R Z6191 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3100 108) 124),Z6844,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4366,Z7596,(R u1 Z426 1)⟩,⟨(R u26 Z1308 26),Z5451,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2359 38),(R Z6372 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3253 127),Z6982,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R (R Z4741 u76 76) u100 100),Z7795,Z690⟩,⟨(R u86 Z1535 86),Z5863,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),Z6546,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,Z7112,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R Z7251 u82 82),(R u1 Z38 1)⟩,⟨Z949,(R (R Z5014 u76 76) u100 100),Z949,Z949⟩,⟨(R u104 Z2006 104),Z6106,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2877,(R Z6756 u82 82),Z2877,Z2877⟩⟩,⟨⟨(R u38 Z251 38),(R Z4110 u76 76),(R Z7491 u88 88),(R u38 Z251 38)⟩,⟨(R Z1154 u31 31),(R Z5212 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2179,(R Z6220 u82 82),Z2179,Z2179⟩,⟨Z3124,(R Z6884 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z492,Z4500,Z7646,Z492⟩,⟨Z1389,Z5505,Z1389,Z1389⟩,⟨Z2387,Z6414,Z2387,Z2387⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7026,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z712,Z4777,Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5978,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6587,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3575,Z7136,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z7308 u88 88),(R u1 Z90 1)⟩,⟨Z973,(R Z5051 u76 76),Z973,Z973⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6793 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4178,(R Z7521 u88 88),(R u15 Z318 15)⟩,⟨(R u32 Z1200 32),Z5255,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6264,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R Z3198 u54 54),(R Z6906 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),Z4624,Z7693,(R u79 Z557 79)⟩,⟨Z1447,Z5694,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6458,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3335,(R Z7052 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z731 15),Z4842,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6016,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2670,Z6659,Z2670,Z2670⟩,⟨Z3637,(R (R Z7174 u82 82) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u100 100),Z7354,Z141⟩,⟨Z989,Z5099,Z989,Z989⟩,⟨Z2130,Z6166,Z2130,Z2130⟩,⟨(R u124 Z3002 124),Z6817,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z375 u40 40),Z4242,(R Z7561 u88 88),(R Z375 u40 40)⟩,⟨(R u26 Z1292 26),Z5294,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2340,Z6346,Z2340,Z2340⟩,⟨Z3222,(R Z6951 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),Z4680,Z7740,(R u79 Z646 79)⟩,⟨Z1495,(R Z5787 u100 100),Z1495,Z1495⟩,⟨(R u49 Z2517 49),Z6503,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3451,(R Z7085 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),Z4897,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R Z6046 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6715,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3680,(R (R Z7202 u82 82) u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7230 u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z6086,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z6740,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4064 u76 76),Z7426,(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z5174,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2165 108),(R Z6196 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 (R u108 Z3107 108) 124),Z6852,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4430 u100 100),Z7611,(R u65 Z441 65)⟩,⟨(R Z1362 u31 31),(R Z5470 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u38 Z2363 38),(R Z6387 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3257 127),Z6992,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4750 u76 76),Z7839,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5954,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6558,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,Z7118,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R Z7261 u82 82),(R u1 Z42 1)⟩,⟨Z953,(R (R Z5020 u76 76) u100 100),Z953,Z953⟩,⟨(R u104 Z2013 104),(R Z6114 u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6763 u82 82),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨Z275,Z4122,(R Z7501 u88 88),Z275⟩,⟨Z1174,Z5218,Z1174,Z1174⟩,⟨Z2187,(R Z6230 u82 82),Z2187,Z2187⟩,⟨(R u127 Z3151 127),Z6890,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4512,Z7654,(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,(R Z5611 u100 100),Z1394,Z1394⟩,⟨(R Z2396 u102 102),Z6428,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7037 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z716,Z4783,Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6599,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3593,Z7142,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3974 u76 76),(R Z7319 u88 88),(R u1 Z102 1)⟩,⟨Z977,(R Z5063 u100 100),Z977,Z977⟩,⟨Z2099,Z6138,Z2099,Z2099⟩,⟨(R u113 Z2952 113),(R Z6797 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4194,(R Z7527 u88 88),(R u79 Z334 79)⟩,⟨(R u26 Z1236 26),(R Z5271 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2295,Z6283,Z2295,Z2295⟩,⟨(R Z3202 u54 54),(R Z6913 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z582,Z4636,Z7702,Z582⟩,⟨(R Z1470 u31 31),(R Z5764 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2478 u40 40),Z6463,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z742 79),(R Z4862 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z6027,Z1770,Z1770⟩,⟨(R u124 Z2678 124),Z6672,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3644,(R Z7178 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z158,Z4022,Z7361,Z158⟩,⟨Z1006,Z5123,Z1006,Z1006⟩,⟨Z2135,(R Z6174 u82 82),Z2135,Z2135⟩,⟨Z3018,Z6823,Z3018,Z3018⟩⟩,⟨⟨(R Z379 u40 40),Z4322,Z7568,(R Z379 u40 40)⟩,⟨(R u26 Z1296 26),Z5300,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2345,(R Z6351 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z6959,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4698,Z7755,(R u79 Z657 79)⟩,⟨Z1500,Z5823,Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6519,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R Z7094 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4904 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,Z6054,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6720,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R (R Z7206 u82 82) u88 88),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R Z7215 u82 82),(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4918 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6063,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u118 Z2790 118),Z6728,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z164,Z4032,Z7376,Z164⟩,⟨(R Z1020 u82 82),(R Z5150 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2144,(R (R Z6180 u82 82) u88 88),Z2144,Z2144⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6830,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4342,Z7580,(R u104 Z392 104)⟩,⟨(R u26 Z1301 26),Z5307,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2351,(R Z6362 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3241 63),Z6971,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4718,Z7767,Z671⟩,⟨(R u26 Z1507 26),Z5843,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),Z6532,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z7101,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7238 u82 82),(R u65 Z29 65)⟩,⟨Z917,(R Z4965 u76 76),Z917,Z917⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),Z6092,(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u127 Z2847 127),(R Z6748 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4084 u76 76) u100 100),Z7450,(R u65 Z232 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5184,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2172,(R Z6203 u82 82),Z2172,Z2172⟩,⟨(R u124 Z3112 124),Z6862,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4456,Z7633,(R u65 Z452 65)⟩,⟨Z1371,Z5490,Z1371,Z1371⟩,⟨(R u38 Z2368 38),(R Z6399 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),Z7001,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,Z4764,Z703,Z703⟩,⟨(R u32 Z1624 32),Z5960,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2569 113),Z6568,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3525,Z7125,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7269 u82 82),(R u65 Z63 65)⟩,⟨Z965,(R Z5038 u76 76),Z965,Z965⟩,⟨(R u104 Z2076 104),Z6120,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u118 Z2896 118),Z6776,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u86 Z287 86),Z4142,(R Z7509 u88 88),(R u86 Z287 86)⟩,⟨Z1181,Z5241,Z1181,Z1181⟩,⟨(R u108 Z2218 108),Z6244,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),Z6897,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4572 u100 100),Z7666,(R u15 Z518 15)⟩,⟨(R u32 Z1400 32),Z5649,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6446,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R Z7042 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z721,Z4807,Z721,Z721⟩,⟨(R u38 Z1723 38),Z5996,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2635 113),Z6616,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,Z7151,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,Z7332,(R u65 Z118 65)⟩,⟨Z982,Z5069,Z982,Z982⟩,⟨Z2109,Z6148,Z2109,Z2109⟩,⟨Z2961,(R Z6805 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),(R Z4216 u100 100),(R Z7536 u88 88),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),Z5285,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨(R u118 Z3212 118),Z6929,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z590 u44 44),Z4658,Z7727,(R Z590 u44 44)⟩,⟨Z1482,(R Z5770 u100 100),Z1482,Z1482⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6482,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3399,Z7071,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),Z4876,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R Z6034 u82 82),Z1788,Z1788⟩,⟨(R Z2696 u100 100),Z6699,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3654,(R Z7189 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7219 u82 82),(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4925 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1875 38),Z6068,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6733,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z188 u76 76),Z4040,(R Z7400 u88 88),(R Z188 u76 76)⟩,⟨Z1039,(R Z5154 u100 100),Z1039,Z1039⟩,⟨Z2154,(R Z6187 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6838,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4356,Z7589,Z406⟩,⟨(R u26 Z1305 26),Z5440,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2356 38),(R Z6367 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3250 127),Z6978,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z682,(R Z4733 u76 76),Z7786,Z682⟩,⟨(R u32 Z1516 32),Z5851,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2535 113),Z6538,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z7108,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R Z7247 u82 82),Z35⟩,⟨Z940,(R Z4988 u76 76),Z940,Z940⟩,⟨(R Z2001 u40 40),(R Z6102 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,(R Z6753 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R Z4100 u76 76),Z7487,(R u65 Z239 65)⟩,⟨Z1130,Z5191,Z1130,Z1130⟩,⟨(R u108 Z2176 108),(R Z6212 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6878,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4476 u100 100),Z7642,(R u26 Z475 26)⟩,⟨Z1382,Z5496,Z1382,Z1382⟩,⟨Z2381,Z6408,Z2381,Z2381⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7013,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z708,Z4771,Z708,Z708⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5968,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2575 113),Z6579,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,Z7131,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7287 u82 82),(R u65 Z70 65)⟩,⟨Z970,(R Z5046 u76 76),Z970,Z970⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6128,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2920 49),Z6789,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4170,(R Z7514 u88 88),(R u15 Z308 15)⟩,⟨(R u32 Z1191 32),(R Z5248 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2225 108),Z6255,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3175,(R (R Z6903 u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R Z4580 u100 100),Z7684,(R u79 Z551 79)⟩,⟨(R u32 Z1411 32),(R Z5671 u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6454,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R Z7047 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R Z4828 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,Z6007,Z1736,Z1736⟩,⟨Z2666,Z6626,Z2666,Z2666⟩,⟨Z3620,Z7167,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,Z7342,(R u65 Z129 65)⟩,⟨Z986,(R Z5092 u100 100),Z986,Z986⟩,⟨Z2122,Z6158,Z2122,Z2122⟩,⟨(R u124 Z2992 124),Z6812,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z356,Z4234,(R Z7545 u88 88),Z356⟩,⟨(R u26 Z1289 26),Z5291,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2331,Z6319,Z2331,Z2331⟩,⟨(R u118 Z3218 118),(R Z6947 u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4672,Z7735,(R u15 Z622 15)⟩,⟨Z1492,(R Z5779 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2514 49),Z6494,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z7082 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),Z4890,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z6040,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6708,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3665,(R Z7194 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7227 u82 82),(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4932 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1918 u102 102),Z6078,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6737,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4054 u76 76),Z7413,(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),Z5168,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2162 u44 44),(R Z6192 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3101 124),Z6845,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,Z7601,(R u65 Z434 65)⟩,⟨Z1341,(R Z5466 u100 100),Z1341,Z1341⟩,⟨Z2360,(R Z6379 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3254 127),Z6988,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4744 u76 76),Z7807,Z691⟩,⟨Z1536,Z5865,Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z6547,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z7114,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7253 u82 82),(R u1 Z39 1)⟩,⟨Z950,(R (R Z5016 u76 76) u100 100),Z950,Z950⟩,⟨(R u104 Z2007 104),Z6108,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6758 u82 82),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4112 u76 76),(R Z7497 u88 88),(R u38 Z260 38)⟩,⟨(R Z1155 u31 31),Z5214,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2180,(R Z6222 u82 82),Z2180,Z2180⟩,⟨(R u63 Z3127 63),Z6886,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z503,Z4502,Z7648,Z503⟩,⟨Z1390,Z5507,Z1390,Z1390⟩,⟨Z2390,Z6416,Z2390,Z2390⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7031,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z713,Z4778,Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5982,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6588,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,Z7137,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7309 u88 88),(R u1 Z91 1)⟩,⟨Z974,(R Z5053 u76 76),Z974,Z974⟩,⟨Z2084,Z6134,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z6794 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4180,(R Z7522 u88 88),(R u15 Z320 15)⟩,⟨(R u32 Z1202 32),Z5257,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6272,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R Z3199 u54 54),(R Z6907 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z562 u76 76),Z4628,Z7694,(R Z562 u76 76)⟩,⟨Z1452,Z5704,Z1452,Z1452⟩,⟨Z2454,Z6459,Z2454,Z2454⟩,⟨Z3352,Z7056,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4846,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),Z6018,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2671 u60 60),Z6663,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3639,(R Z7175 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z149,(R Z4012 u100 100),Z7356,Z149⟩,⟨Z990,Z5101,Z990,Z990⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨(R u124 Z3003 124),Z6818,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R Z376 u40 40),Z4244,(R Z7563 u88 88),(R Z376 u40 40)⟩,⟨(R u26 Z1293 26),Z5295,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2342,Z6347,Z2342,Z2342⟩,⟨(R u118 Z3223 118),(R Z6955 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4684,Z7744,(R u79 Z647 79)⟩,⟨Z1496,Z5819,Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z6511,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R Z7087 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z755 79),Z4898,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),(R Z6047 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6717 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,(R (R Z7203 u82 82) u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7232 u82 82),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4956 u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),Z6087,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2837 127),Z6742,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4070 u76 76),Z7430,(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),Z5175,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2166 108),(R Z6198 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3108 124),Z6855,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4432 u100 100),Z7622,(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),(R Z5472 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2364,(R Z6388 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z6995,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,Z4751,Z7841,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5955,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6559,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7119,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R Z7262 u82 82),(R u1 Z43 1)⟩,⟨Z960,(R Z5029 u76 76),Z960,Z960⟩,⟨Z2029,(R Z6115 u88 88),Z2029,Z2029⟩,⟨(R Z2884 u40 40),(R Z6765 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u86 Z276 86),Z4130,(R Z7502 u88 88),(R u86 Z276 86)⟩,⟨(R Z1176 u88 88),Z5219,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R Z6231 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4560 u100 100),Z7656,(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5613 u100 100),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2397,Z6434,Z2397,Z2397⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7038 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z717,Z4800,Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6600,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,Z7144,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u76 76),Z7320,(R u1 Z104 1)⟩,⟨Z978,Z5065,Z978,Z978⟩,⟨Z2104,Z6139,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6798 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4196,(R Z7528 u88 88),(R u79 Z335 79)⟩,⟨Z1274,(R Z5272 u100 100),Z1274,Z1274⟩,⟨Z2300,Z6284,Z2300,Z2300⟩,⟨(R Z3203 u54 54),(R Z6914 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z586,Z4638,Z7704,Z586⟩,⟨(R Z1471 u31 31),(R Z5765 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6472,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3378,Z7062,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),(R Z4863 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z6028,Z1782,Z1782⟩,⟨(R u124 Z2682 124),Z6690,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3645,(R Z7180 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,Z4024,Z7366,Z159⟩,⟨Z1016,Z5126,Z1016,Z1016⟩,⟨Z2136,(R Z6175 u82 82),Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z6825,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z380,Z4324,Z7574,Z380⟩,⟨(R u26 Z1297 26),Z5302,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2347,(R Z6354 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z6960,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4700,Z7756,(R u79 Z658 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5827,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2527 113),Z6520,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z7095,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R Z4908 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z6055,Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6721,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R (R Z7207 u82 82) u88 88),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3704,(R Z7216 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z4920 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6730,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z165,Z4034,Z7387,Z165⟩,⟨(R Z1021 u88 88),(R Z5151 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2145,(R Z6182 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6831,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4344,Z7584,(R u104 Z394 104)⟩,⟨(R u26 Z1302 26),Z5309,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2352,(R Z6363 u88 88),Z2352,Z2352⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6972,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z676,Z4720,Z7772,Z676⟩,⟨Z1510,Z5846,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6534,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,Z7104,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R Z7240 u82 82),(R u65 Z31 65)⟩,⟨Z922,(R (R Z4981 u76 76) u100 100),Z922,Z922⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z6098,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u127 Z2849 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4092 u76 76),Z7458,(R u65 Z233 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5186,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 Z2173 108),(R Z6204 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3113 108) 124),Z6870,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨Z459,Z4460,Z7634,Z459⟩,⟨Z1375,Z5491,Z1375,Z1375⟩,⟨Z2377,(R Z6400 u88 88),Z2377,Z2377⟩,⟨Z3264,Z7005,Z3264,Z3264⟩⟩,⟨⟨Z704,Z4765,Z704,Z704⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5962 u82 82),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2570 113),Z6570,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,Z7127,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7271 u82 82),(R u65 Z65 65)⟩,⟨Z966,(R Z5039 u76 76),Z966,Z966⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6122,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6778,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4150 u100 100),(R Z7511 u88 88),(R u86 Z290 86)⟩,⟨(R u32 Z1187 32),Z5243,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2219 108),Z6246,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),Z6898,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4574 u100 100),Z7674,(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5665 u100 100),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6448,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7043 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z722,Z4809,Z722,Z722⟩,⟨(R u38 Z1724 38),Z5998,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2636 113),Z6618,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,Z7159,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,Z7333,(R u65 Z126 65)⟩,⟨Z983,Z5070,Z983,Z983⟩,⟨Z2112,Z6154,Z2112,Z2112⟩,⟨Z2965,Z6806,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4224,(R Z7538 u88 88),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),Z5287,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨(R u118 Z3214 118),Z6931,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z591 u44 44),Z4660,Z7729,(R Z591 u44 44)⟩,⟨Z1483,(R Z5771 u100 100),Z1483,Z1483⟩,⟨(R u49 Z2509 49),Z6483,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z7072,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),Z4879,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R Z6035 u82 82),Z1789,Z1789⟩,⟨Z2700,Z6700,Z2700,Z2700⟩,⟨Z3656,(R Z7190 u82 82),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7223 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z4927 u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6070,Z1897,Z1897⟩,⟨Z2806,(R Z6734 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4046,(R Z7410 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1044 u22 22),(R Z5156 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2155,(R Z6188 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6840,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4358,Z7593,(R u1 Z414 1)⟩,⟨(R u26 Z1306 26),Z5447,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u38 Z2357 38),(R Z6370 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3251 127),Z6979,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z4734 u76 76),Z7791,Z688⟩,⟨(R u26 Z1519 26),Z5853,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2536 113),Z6539,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z7109,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7248 u82 82),(R u1 Z36 1)⟩,⟨Z941,(R Z4990 u76 76),Z941,Z941⟩,⟨(R Z2002 u40 40),(R Z6103 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,(R Z6754 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4104 u76 76),(R Z7489 u88 88),Z244⟩,⟨Z1142,Z5209,Z1142,Z1142⟩,⟨(R u108 Z2177 108),(R Z6218 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6880,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4488,Z7643,(R u26 Z478 26)⟩,⟨Z1387,Z5499,Z1387,Z1387⟩,⟨Z2384,Z6410,Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z7015,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,Z4772,Z709,Z709⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5974 u88 88),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2594,Z6580,Z2594,Z2594⟩,⟨Z3550,Z7133,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,(R Z7289 u82 82),(R Z87 u82 82)⟩,⟨Z971,(R Z5047 u76 76),Z971,Z971⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6130,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2921 49),Z6790,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4174,(R Z7518 u88 88),(R u15 Z309 15)⟩,⟨Z1192,Z5250,Z1192,Z1192⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨Z3177,(R Z6904 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R Z4586 u100 100),Z7688,(R u79 Z555 79)⟩,⟨(R u124 Z1429 124),Z5681,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6455,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R Z7049 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4835,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6014,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2668 u60 60),Z6627,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3632,Z7169,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,Z7350,(R u65 Z130 65)⟩,⟨Z987,Z5095,Z987,Z987⟩,⟨Z2125,Z6159,Z2125,Z2125⟩,⟨(R u124 Z2994 124),Z6814,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z359,Z4238,(R Z7553 u88 88),Z359⟩,⟨(R u26 Z1290 26),Z5292,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2338,Z6327,Z2338,Z2338⟩,⟨(R u118 Z3220 118),(R Z6948 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4676,Z7737,(R u15 Z634 15)⟩,⟨Z1493,(R Z5783 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6495,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3436,(R Z7083 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z752 79),Z4891,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1810,Z6042,Z1810,Z1810⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6713,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3670,(R Z7196 u82 82),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7228 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4933 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z6079,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6738,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4056 u76 76),Z7422,(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),Z5171,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2163 108),(R Z6194 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6847,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4422,Z7602,(R u65 Z437 65)⟩,⟨Z1343,(R Z5467 u100 100),Z1343,Z1343⟩,⟨Z2361,(R Z6380 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3255 127),Z6989,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R Z4747 u76 76),Z7812,Z692⟩,⟨(R u86 Z1546 86),Z5870,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2543 49),Z6555,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,Z7115,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R Z7254 u82 82),(R u1 Z40 1)⟩,⟨Z951,(R (R Z5017 u76 76) u100 100),Z951,Z951⟩,⟨(R u104 Z2009 104),Z6110,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2881 u54 54),(R Z6760 u82 82),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4118 u76 76),(R Z7498 u88 88),(R u38 Z262 38)⟩,⟨Z1168,Z5215,Z1168,Z1168⟩,⟨Z2181,(R Z6223 u82 82),Z2181,Z2181⟩,⟨(R u63 Z3128 63),(R Z6887 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4504,Z7649,(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,Z5594,Z1392,Z1392⟩,⟨Z2393,Z6418,Z2393,Z2393⟩,⟨(R u127 Z3292 127),Z7033,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z714,Z4780,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5983,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6591,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,Z7139,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7311 u88 88),(R u1 Z92 1)⟩,⟨Z975,Z5058,Z975,Z975⟩,⟨Z2086,Z6135,Z2086,Z2086⟩,⟨(R u113 Z2946 113),(R Z6795 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4186,(R Z7523 u88 88),(R u79 Z328 79)⟩,⟨(R Z1205 u22 22),(R Z5269 u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6279,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3200,(R Z6909 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z576,Z4632,Z7696,Z576⟩,⟨Z1464,Z5706,Z1464,Z1464⟩,⟨(R (R Z2475 u40 40) u44 44),Z6460,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R Z4860 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1763 u102 102),Z6019,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2672 u60 60),Z6670,(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3641,(R Z7176 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z155,Z4018,Z7358,Z155⟩,⟨Z1004,(R Z5117 u100 100),Z1004,Z1004⟩,⟨Z2133,(R Z6170 u82 82),Z2133,Z2133⟩,⟨(R u124 Z3005 124),Z6819,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R Z377 u40 40),Z4250,(R Z7565 u88 88),(R Z377 u40 40)⟩,⟨(R u26 Z1294 26),Z5297,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2343,Z6348,Z2343,Z2343⟩,⟨Z3226,(R Z6956 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z648 79),Z4692,Z7745,(R u79 Z648 79)⟩,⟨Z1497,Z5820,Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7089 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z757 79),Z4900,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),(R Z6048 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6718,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3683,(R (R Z7204 u82 82) u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7234 u82 82),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4959 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1931 38),Z6088,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2840 127),Z6744,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4072 u76 76),Z7433,(R u65 Z221 65)⟩,⟨Z1075,Z5177,Z1075,Z1075⟩,⟨Z2167,(R Z6199 u82 82),Z2167,Z2167⟩,⟨(R u124 (R u108 Z3109 108) 124),Z6857,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4444,Z7627,(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),Z5481,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2365 38),(R Z6390 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3259 127),Z6997,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,Z4753,Z7850,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5956,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6560,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7120,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R Z7264 u82 82),(R u1 Z44 1)⟩,⟨Z961,(R Z5032 u76 76),Z961,Z961⟩,⟨(R u104 Z2064 104),(R Z6116 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2885 u40 40) u54 54),Z6767,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R u86 Z281 86),Z4132,(R Z7503 u88 88),(R u86 Z281 86)⟩,⟨(R Z1177 u88 88),Z5221,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6232 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z6892,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4562 u100 100),Z7657,(R Z510 u90 90)⟩,⟨(R u26 Z1396 26),(R Z5614 u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2398 u102 102),Z6435,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3298 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z718,Z4801,Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6607,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,Z7146,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,Z7321,(R u65 Z115 65)⟩,⟨Z979,Z5066,Z979,Z979⟩,⟨Z2105,Z6140,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6800 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4202,(R Z7530 u88 88),(R u79 Z340 79)⟩,⟨Z1277,(R Z5273 u100 100),Z1277,Z1277⟩,⟨Z2302,Z6290,Z2302,Z2302⟩,⟨(R u118 Z3208 118),(R Z6916 u82 82),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z587 u44 44),Z4640,Z7708,(R Z587 u44 44)⟩,⟨Z1478,(R Z5767 u100 100),Z1478,Z1478⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6478,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3392,Z7064,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R Z4864 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z6030,Z1785,Z1785⟩,⟨(R u124 Z2684 124),Z6691,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3649,(R Z7184 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z160,Z4026,Z7367,Z160⟩,⟨(R (R Z1017 u82 82) u88 88),Z5134,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2141,(R Z6176 u82 82),Z2141,Z2141⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6826,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4330 u100 100),Z7575,(R u104 Z383 104)⟩,⟨(R u26 Z1298 26),Z5303,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2348,(R Z6355 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6961,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4708,Z7758,(R u79 Z659 79)⟩,⟨(R u32 Z1503 32),Z5834,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2528 113),Z6522,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z7096,Z3460,Z3460⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4914 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1828,Z6058,Z1828,Z1828⟩,⟨(R u118 Z2781 118),Z6722,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3697,(R (R Z7211 u82 82) u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3706,(R Z7217 u82 82),(R u1 Z7 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4922 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1873 38),Z6066,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6731 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z173,Z4036,Z7392,Z173⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5152 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2146,(R Z6184 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6835,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4350,Z7585,(R u104 Z397 104)⟩,⟨(R u26 Z1303 26),Z5311,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2353 38),(R Z6364 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),Z6973,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z677,Z4726,Z7773,Z677⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5847,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2533 113),Z6535,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7106,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7244 u82 82),(R u65 Z32 65)⟩,⟨Z927,(R Z4984 u76 76),Z927,Z927⟩,⟨Z1977,Z6099,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6751 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4096 u76 76),Z7465,(R u65 Z237 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5187,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2174 108),(R Z6210 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6871,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4466,Z7639,(R u26 Z471 26)⟩,⟨Z1376,Z5493,Z1376,Z1376⟩,⟨Z2378,Z6404,Z2378,Z2378⟩,⟨(R u63 Z3266 63),Z7006,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,Z4767,Z706,Z706⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5963 u82 82),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6571,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3539,Z7128,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7279 u82 82),(R u65 Z66 65)⟩,⟨Z967,(R Z5041 u76 76),Z967,Z967⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6124,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6783,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4152 u100 100),(R Z7512 u88 88),(R Z295 u102 102)⟩,⟨Z1188,Z5244,Z1188,Z1188⟩,⟨(R u108 Z2223 108),Z6248,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),Z6900,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4576 u100 100),Z7677,(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5668 u100 100),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6450,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,(R Z7044 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z723,Z4810,Z723,Z723⟩,⟨(R u38 Z1725 38),Z5999,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2645,Z6619,Z2645,Z2645⟩,⟨Z3618,Z7160,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,Z7334,(R u65 Z127 65)⟩,⟨Z984,Z5072,Z984,Z984⟩,⟨Z2115,Z6155,Z2115,Z2115⟩,⟨(R u26 Z2984 26),Z6807,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z349,Z4228,(R Z7542 u88 88),Z349⟩,⟨(R Z1286 u90 90),Z5288,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,Z6311,Z2327,Z2327⟩,⟨Z3215,Z6945,Z3215,Z3215⟩⟩,⟨⟨Z618,Z4662,Z7731,Z618⟩,⟨Z1490,(R Z5773 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6490,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,Z7074,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z749 79),Z4886,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z6036 u82 82),Z1791,Z1791⟩,⟨(R u49 Z2713 49),Z6706,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3661,(R Z7191 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7224 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R Z4929 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z6071,Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z6735,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4050 u76 76),Z7411,(R Z190 u100 100)⟩,⟨(R Z1046 u22 22),Z5165,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2156,(R Z6190 u82 82),Z2156,Z2156⟩,⟨(R u124 Z3099 124),Z6842,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4360,Z7594,(R u1 Z415 1)⟩,⟨(R u26 Z1307 26),Z5450,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2358,(R Z6371 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3252 127),Z6981,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z4736 u76 76),Z7793,Z689⟩,⟨(R u86 Z1534 86),Z5859,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),Z6540,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z7110,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R Z7249 u82 82),(R u1 Z37 1)⟩,⟨Z948,(R Z4998 u76 76),Z948,Z948⟩,⟨(R u104 Z2004 104),(R Z6104 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2866,(R Z6755 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z247,(R Z4108 u76 76),(R Z7490 u88 88),Z247⟩,⟨(R Z1153 u31 31),Z5210,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2178 108),(R Z6219 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3119 124),Z6882,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z481,Z4498,Z7644,Z481⟩,⟨Z1388,Z5503,Z1388,Z1388⟩,⟨Z2386,Z6411,Z2386,Z2386⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7023,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z710,(R Z4774 u100 100),Z710,Z710⟩,⟨Z1659,(R Z5975 u88 88),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6586,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7134,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7291 u82 82),Z88⟩,⟨Z972,(R Z5050 u76 76),Z972,Z972⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6131,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6792,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4176,(R Z7519 u88 88),(R u15 Z315 15)⟩,⟨(R u32 Z1199 32),Z5251,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2269 108),Z6260,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3196,(R Z6905 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),(R Z4588 u100 100),Z7689,(R u79 Z556 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5683,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6456,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,(R Z7050 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),(R Z4839 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6015,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2669 u60 60),Z6628,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3633,Z7171,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z4004,Z7353,Z139⟩,⟨Z988,Z5098,Z988,Z988⟩,⟨Z2128,Z6160,Z2128,Z2128⟩,⟨Z2997,Z6815,Z2997,Z2997⟩⟩,⟨⟨Z365,Z4240,(R Z7556 u88 88),Z365⟩,⟨(R u26 Z1291 26),Z5293,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2339,Z6334,Z2339,Z2339⟩,⟨(R u118 Z3221 118),(R Z6949 u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4678,Z7738,(R u79 Z645 79)⟩,⟨Z1494,(R Z5785 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2516 49),Z6500,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3437,(R Z7084 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),Z4894,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z6043,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6714 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3672,(R Z7201 u82 82),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7229 u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4934 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z6080,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z6739,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4062 u76 76),Z7424,(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z5173,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2164 108),(R Z6195 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3106 124),Z6848,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4424,Z7604,(R u65 Z440 65)⟩,⟨Z1357,(R Z5469 u100 100),Z1357,Z1357⟩,⟨(R u38 Z2362 38),(R Z6386 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3256 127),Z6991,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4748 u76 76),Z7837,Z693⟩,⟨(R (R Z1549 u90 90) u96 96),Z5915,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6556,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,Z7117,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7256 u82 82),(R u1 Z41 1)⟩,⟨Z952,(R (R Z5018 u76 76) u100 100),Z952,Z952⟩,⟨(R u104 Z2010 104),Z6112,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2882 u40 40) u54 54),(R Z6761 u82 82),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4120 u76 76),(R Z7500 u88 88),(R Z268 u22 22)⟩,⟨Z1171,Z5216,Z1171,Z1171⟩,⟨Z2182,(R Z6224 u82 82),Z2182,Z2182⟩,⟨(R u63 Z3140 63),Z6889,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4510,Z7651,(R Z507 u76 76)⟩,⟨Z1393,(R Z5610 u100 100),Z1393,Z1393⟩,⟨(R Z2395 u102 102),Z6426,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3293 127),Z7035,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z715,Z4781,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5986,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6598,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,Z7141,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3934 u100 100),(R Z7317 u88 88),(R u1 Z100 1)⟩,⟨Z976,Z5061,Z976,Z976⟩,⟨Z2087,Z6136,Z2087,Z2087⟩,⟨(R u113 Z2947 113),(R Z6796 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4188,(R Z7525 u88 88),(R u79 Z331 79)⟩,⟨Z1235,(R Z5270 u100 100),Z1235,Z1235⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6280,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3201 u54 54),(R Z6911 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z579,Z4634,Z7701,Z579⟩,⟨(R Z1469 u31 31),(R Z5761 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2477 u44 44),Z6462,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4861 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1765,Z6026,Z1765,Z1765⟩,⟨(R Z2673 u60 60),Z6671,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3642,(R Z7177 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z156,Z4020,Z7359,Z156⟩,⟨Z1005,Z5120,Z1005,Z1005⟩,⟨Z2134,(R Z6172 u82 82),Z2134,Z2134⟩,⟨(R Z3016 u90 90),Z6820,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z378 u40 40),Z4320,Z7567,(R Z378 u40 40)⟩,⟨(R u26 Z1295 26),Z5299,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2344,(R Z6350 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z6958 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4694,Z7747,(R u79 Z656 79)⟩,⟨Z1499,Z5822,Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z6518,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,(R Z7091 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z758,Z4902,Z758,Z758⟩,⟨Z1817,Z6050,Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6719,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R (R Z7205 u82 82) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7235 u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4962 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1933 38),Z6090,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2841 127),Z6745,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4076 u76 76),Z7444,(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z5179,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2168,(R Z6200 u82 82),Z2168,Z2168⟩,⟨(R u124 Z3110 124),Z6859,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4450,Z7629,(R u65 Z449 65)⟩,⟨Z1369,Z5488,Z1369,Z1369⟩,⟨(R u38 Z2366 38),(R Z6391 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),Z6998,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R Z4758 u100 100),Z697,Z697⟩,⟨(R u32 Z1617 32),Z5958,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2551 49),Z6566,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,Z7122,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z7266 u82 82),(R u1 Z45 1)⟩,⟨Z963,(R Z5035 u76 76),Z963,Z963⟩,⟨(R u104 Z2065 104),Z6118,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u118 Z2886 118),Z6768,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z284,Z4138,(R Z7504 u88 88),Z284⟩,⟨(R Z1179 u88 88),(R Z5237 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6240 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z6893,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4564 u100 100),Z7659,(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z5616 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2399 u102 102),Z6436,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3317,(R Z7040 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z719,(R Z4803 u100 100),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6614,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,Z7148,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,Z7329,(R u65 Z116 65)⟩,⟨Z980,Z5067,Z980,Z980⟩,⟨Z2107,Z6146,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6802 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4204,(R Z7533 u88 88),(R u79 Z341 79)⟩,⟨Z1280,(R Z5274 u100 100),Z1280,Z1280⟩,⟨Z2314,Z6291,Z2314,Z2314⟩,⟨Z3209,Z6922,Z3209,Z3209⟩⟩,⟨⟨(R Z588 u44 44),Z4652,Z7709,(R Z588 u44 44)⟩,⟨Z1479,(R Z5768 u100 100),Z1479,Z1479⟩,⟨(R u104 Z2494 104),Z6479,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3395,Z7067,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R Z4865 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,Z6031,Z1786,Z1786⟩,⟨(R u124 Z2688 124),Z6692,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3651,(R Z7185 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,Z4028,Z7371,Z161⟩,⟨(R (R Z1018 u82 82) u88 88),Z5135,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2142,(R (R Z6178 u82 82) u88 88),Z2142,Z2142⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6828,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4332 u100 100),Z7577,(R u104 Z386 104)⟩,⟨(R u26 Z1299 26),Z5304,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2349,(R Z6356 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z6967,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4710,Z7763,(R u79 Z660 79)⟩,⟨(R u32 Z1504 32),Z5839,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2529 113),Z6530,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z7097,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),(R Z4916 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1834,Z6060,Z1834,Z1834⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6723,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3699,(R (R Z7212 u82 82) u88 88),Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36494 ok36494)
