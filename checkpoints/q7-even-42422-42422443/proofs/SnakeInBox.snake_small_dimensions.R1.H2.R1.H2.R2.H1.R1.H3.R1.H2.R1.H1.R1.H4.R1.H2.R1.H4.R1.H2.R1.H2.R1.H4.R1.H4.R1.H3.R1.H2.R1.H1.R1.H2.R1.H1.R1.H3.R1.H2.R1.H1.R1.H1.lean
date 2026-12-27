import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939367440) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 1135030259721961488) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388905489) (lf 778296) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880279) (lf 936842187961401386) (lf 16577880279) (lf 16577880279))) (node (node (lf 110512261243017) (lf 864783491928686632) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282388627) (lf 1116998268757737500) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 7674728314962298044424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105567) (lf 115462277578826) (lf 2105567) (lf 2105567))) (node (node (lf 5838675991) (lf 981891934036115520) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 8265069182209072152622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 103363488743480) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 8191210140627507527822) (lf 100059182235664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 12818939960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 120956211920916) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490139))) (node (node (node (lf 1597579) (lf 756694357796782104) (lf 1597579) (lf 1597579)) (node (lf 7181131819) (lf 7600842268271616311320) (lf 7181131819) (lf 7181131819)) (node (lf 118211795902611) (lf 945864786217418822) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754200477940) (lf 107764085456946) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13624500363) (lf 900827139535339566) (lf 13624500363) (lf 13624500363)) (node (lf 16443023509) (lf 9297942731852075089960) (lf 16443023509) (lf 16443023509)) (node (lf 51133398294557) (lf 882786900220870676) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657838145) (lf 16375513192) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330320810210796666888) (lf 117660831105100) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532543) (lf 7600923351756606799930) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1062952875548573756) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 1335331) (lf 981877083783626768) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 891817739512496148) (lf 114912455614601) (lf 114912455614601)) (node (lf 17181819116) (lf 846766893926055972) (lf 17181819116) (lf 17181819116)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 1008913529116033048) (lf 11074117765) (lf 11074117765)) (node (lf 7315365937) (lf 900803493458673688) (lf 7315365937) (lf 7315365937)) (node (lf 64327672045589) (lf 134153237332072) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 134148204068920) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 900827140072210486) (lf 11745222791) (lf 11745222791)) (node (lf 855784546461073558) (lf 9298023796645367906344) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766869) (lf 1098968478428069924) (lf 139103053766869) (lf 139103053766869)) (lf 3285391)) (node (node (lf 6107144219) (lf 1135020366734786638) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 8265069196502723313736) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099008066820014244) (lf 990902978091909194) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375425)) (node (node (lf 30239321546759) (lf 837769590141796368) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132727140427) (lf 860285396771553322) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577880243) (lf 129753378816036) (lf 16577880243) (lf 16577880243)) (lf 3506553))) (node (node (node (lf 13355901063) (lf 116561319460892) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 1116985074618007580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 6272631650169745866760) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 8117477227315245695044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161191059) (lf 954870335869190202) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 7822257252446690033710) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 11409653802) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 270359) (lf 1135030262339436640) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 860285394489851912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 90169885884436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391821)) (node (node (lf 8486322021408760414342) (lf 981890277923356688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 108864469516336) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980582645) (lf 9002956955159259398182) (lf 16980582645) (lf 16980582645)) (lf 10938974224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116559171977232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 954846689523630104) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448521) (lf 882810542942093372) (lf 14027448521) (lf 14027448521)) (node (lf 16577650871) (lf 134151828045866) (lf 16577650871) (lf 16577650871))) (node (node (lf 7379454317793297612932) (lf 927833893154439208) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 133603213631667) (lf 138546787221532) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 882780300735184904) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 9002956978249003581520) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 1135012670153392192) (lf 12282175639) (lf 12282175639)) (node (lf 4094124061) (lf 9298167915131978907694) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 1146936) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 4362346525) (lf 113254932381712) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 111063493345354) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 9003001981259928535060) (lf 1957999) (lf 1957999)) (lf 3408225))) (node (node (node (lf 1089541) (lf 837759151089598488) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422562) (lf 6863008534118911098904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 1098987173548294214) (lf 133605361344659) (lf 133605361344659)) (node (lf 17181909236) (lf 134152364916786) (lf 17181909236) (lf 17181909236))) (node (node (lf 9463480452) (lf 927848737299611694) (lf 9463480452) (lf 9463480452)) (node (lf 134152365310100) (lf 9150404808059149271080) (lf 134152365310100) (lf 134152365310100)) (node (lf 53332555767885) (lf 747687707492532260) (lf 53332555767885) (lf 53332555767885)) (lf 17249050817)) (node (node (lf 84122774184073) (lf 123158389325900) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581247) (lf 900825483691229248) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 936856484028481604) (lf 7852630117) (lf 7852630117)) (lf 3326259)) (node (node (lf 417827) (lf 819750793317302288) (lf 417827) (lf 417827)) (node (lf 110514207752328) (lf 105013293416468) (lf 110514207752328) (lf 110514207752328)) (node (lf 17181802704) (lf 90166933258276) (lf 17181802704) (lf 17181802704)) (lf 3244397))) (node (node (node (lf 13221798021) (lf 107214061027356) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 9150539907251877609496) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 76974941208584) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366109) (lf 114361826410556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035389081661512728584) (lf 963877534855512118) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 1008898681950797864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520916) (lf 846767998806491174) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3383707)) (node (node (lf 12550627467) (lf 1008922877850550356) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 9150593980134220103758) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 13959790672) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 88859811120685952419553314) (lf 1135007169977434128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59929625469003) (lf 860290894329774122) (lf 59929625469003) (lf 59929625469003)) (node (lf 9224480056519836713138) (lf 6567806593440074252326) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 123156241842204) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 927837185984806940) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164807) (lf 8707601867903835865096) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104127525053) (lf 9002947964452679057476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1220629) (lf 1008913531397734458) (lf 1220629) (lf 1220629)) (node (lf 94902964506261946789871642) (lf 864786791067549742) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095471648) (lf 1098971776962953258) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424537)) (node (node (lf 188431) (lf 756688302966505488) (lf 188431) (lf 188431)) (node (lf 954873085387358340) (lf 891817738707189768) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742795) (lf 91269397528596) (lf 7315742795) (lf 7315742795)) (lf 3440975)) (node (node (lf 31338833174565) (lf 109956263641104) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 129755190755376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 846770192460939306) (lf 16980549861) (lf 16980549861)) (lf 95668450738192)))) (node (node (node (node (lf 1335429) (lf 119857706909712) (lf 1335429) (lf 1335429)) (node (lf 11342758052) (lf 1134990677302804504) (lf 11342758052) (lf 11342758052)) (node (lf 1728595) (lf 1062954528037240892) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 13153894448) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5033287691) (lf 981877088682983464) (lf 5033287691) (lf 5033287691)) (node (lf 12685041813) (lf 6715398561528040243240) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 891787499989942280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 14093713490) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 954873085252239432) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 7379562420672666271798) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 882808890453426236) (lf 1990891) (lf 1990891)) (lf 3375405)) (node (node (lf 6509830169) (lf 783718697226534928) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453641) (lf 1826956) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958095) (lf 91270471270436) (lf 1958095) (lf 1958095)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 89620398833688) (lf 2483200005) (lf 2483200005)) (node (lf 3288686629) (lf 7084387477402337886232) (lf 3288686629) (lf 3288686629)) (node (lf 51132995625029) (lf 13960208464) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 13288128568) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9297996775047603634216) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 846766899294863396) (lf 53332555702301) (lf 53332555702301)) (lf 2105569)) (node (node (lf 87971199107220) (lf 138551552344140) (lf 87971199107220) (lf 87971199107220)) (node (lf 1581121) (lf 1116998268757835840) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1062957273595084868) (lf 7852564517) (lf 7852564517)) (lf 3522871)) (node (node (lf 1466531) (lf 95662612267024) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 11006631972) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 7674737337554715590692) (lf 7852679219) (lf 7852679219)) (lf 3195253))) (node (node (node (lf 4765048839) (lf 107214866432028) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 9150593950447406153752) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330671253) (lf 9396355080) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672121417788) (lf 129754989428796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035389090458612408328) (lf 1135007172595253302) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 31339772715033) (lf 9298275998224501112872) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 93467883995178) (lf 794719) (lf 794719)) (lf 3260681)) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 12818939999) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1098992667683881040) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 96218610196615) (lf 1008908577555300368) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625468997) (lf 12819185706) (lf 59929625468997) (lf 59929625468997)) (node (lf 112434676557187077582389332) (lf 801731996895559718) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 138549404860444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362477585) (lf 1008908577555300380) (lf 4362477585) (lf 4362477585)) (node (lf 999917328870719638) (lf 93467615510536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056891) (lf 129755526299716) (lf 1056891) (lf 1056891))) (node (node (lf 10182981046450943836164) (lf 900827140743299136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 8043645202929371578414) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 111060070252592) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391773)) (node (node (lf 1319055) (lf 864774695634010128) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 1062954524547579912) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 9932570644) (lf 16846266603) (lf 16846266603)) (lf 3342675)) (node (node (lf 57727649128487) (lf 136347495530512) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 12819251250) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 11408965674) (lf 8121147495) (lf 8121147495)) (lf 102258473984016)))) (node (node (node (node (lf 1335431) (lf 136352529055760) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 7822176175558769311768) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 107764958167108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621024313) (lf 15838576688) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11476770955) (lf 878301994572759086) (lf 11476770955) (lf 11476770955)) (node (lf 16443138197) (lf 783718699239850024) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057755) (lf 129751499767816) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 1098993765584797778) (lf 8658067553) (lf 8658067553))) (node (node (lf 1253401) (lf 1117002671837872200) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9150485880549023481910) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 945859285236727868) (lf 1990819) (lf 1990819)) (lf 3408175)) (node (node (lf 12953329817) (lf 900812289282998288) (lf 12953329817) (lf 12953329817)) (node (lf 57729259970569) (lf 860280997248581652) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 7305676355290286866468) (lf 16040911023) (lf 16040911023)) (lf 3260771))) (node (node (node (lf 10000343173) (lf 954870333587488792) (lf 10000343173) (lf 10000343173)) (node (lf 7315218469) (lf 864774696439644184) (lf 7315218469) (lf 7315218469)) (node (lf 46734814781461) (lf 1564776) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 14764703800) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239495) (lf 1135014320159031342) (lf 3154239495) (lf 3154239495)) (node (lf 65424633258023) (lf 7822284270745919422504) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556701) (lf 936838891842437156) (lf 68725718556701) (lf 68725718556701)) (lf 3187075)) (node (node (lf 1269787) (lf 981897981551394894) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288176160) (lf 954873077803089992) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676901) (lf 1098987170125742150) (lf 15906676901) (lf 15906676901)) (lf 3473723)) (node (node (lf 15369314469) (lf 981880382318559248) (lf 15369314469) (lf 15369314469)) (node (lf 981897982089117834) (lf 91263693422630) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 114360215797796) (lf 16846332147) (lf 16846332147)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 10939367452) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 837761893560287260) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 7231790284410349322248) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067180253) (lf 891820485338775620) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570453523) (lf 102265520750650) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 8264961095818015064110) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 882798994848776234) (lf 1843423) (lf 1843423)) (lf 3408145)) (node (node (lf 10478164998020239958042) (lf 1117012567442522202) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 860268901815189512) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 15838838892) (lf 66527500509225) (lf 66527500509225)) (lf 3162439)) (node (node (lf 127005875364007) (lf 105558217064464) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 105015306240048) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114419) (lf 7748515307749944885286) (lf 16712114419) (lf 16712114419)) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 878301994170105896) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289668611578869858322) (lf 927847081589604380) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 9127264264) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 115462009143366) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14295441557) (lf 927848738507571264) (lf 14295441557) (lf 14295441557)) (node (lf 7010609527555859234970) (lf 9150485876150976970798) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 9396092976) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 1564827) (lf 1116976278524854288) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 105014770106410) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 111060607123476) (lf 16846250155) (lf 16846250155)) (lf 3490135)) (node (node (lf 31339370061861) (lf 1135020364117164048) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412361) (lf 107764957872184) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130803) (lf 7674737340853250474026) (lf 16712130803) (lf 16712130803)) (lf 105564055535632))))) (node (node (node (node (node (lf 155653) (lf 13086851088) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 1135043453861691408) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395921) (lf 1826872) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 115460130095146) (lf 16577880247) (lf 16577880247))) (node (node (lf 756688309476966532) (lf 878307491728326696) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16308953267) (lf 109956263641116) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439179) (lf 7748515291257270468616) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 8117513259410799607882) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 1008911880586788928) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 9150512897748741242926) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 107761535320120) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 1318945) (lf 102258473926672) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 105015978065980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 9932963860) (lf 16980484331) (lf 16980484331)) (lf 3539291))) (node (node (node (lf 1335443) (lf 783715955561054232) (lf 1335443) (lf 1335443)) (node (lf 102816082649227) (lf 7822203197156533583896) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361361107) (lf 13289119814) (lf 133605361361107) (lf 133605361361107)) (node (lf 140754200477940) (lf 120958225186866) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7453250302387237781643) (lf 95668450983982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103366039732372) (lf 7084369471799921393704) (lf 103366039732372) (lf 103366039732372)) (node (lf 68725718605901) (lf 9933258772) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050873) (lf 134156257230956) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428900450345598996) (lf 119857706909772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 8265006138411358617658) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1098981672567603260) (lf 7852597349) (lf 7852597349)) (lf 3195187)) (node (node (lf 303139) (lf 1008898681950502928) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 909832138022010900) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973843152) (lf 11006246948) (lf 15973843152) (lf 15973843152)) (lf 3260777))) (node (node (node (lf 13221601413) (lf 1116999920173121560) (lf 13221601413) (lf 13221601413)) (node (lf 7315365925) (lf 954846689524023320) (lf 7315365925) (lf 7315365925)) (node (lf 64327135043605) (lf 1099008064269221996) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 107764756545596) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892968591) (lf 107214598144054) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220161190) (lf 900812289551695912) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103322218709) (lf 765703205513674790) (lf 139103322218709) (lf 139103322218709)) (lf 3293443)) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 1135026961187029068) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 1062960572129968202) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 56628540153895) (lf 864791188308672528) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162635) (lf 801734198536060970) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846315731) (lf 134151425392676) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 117660831105052) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 1134999473395925020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12617996332616565440534) (lf 738665109437841416) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664527069) (lf 9002920942854914785348) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 8264979110216524578862) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695248) (lf 990885385905864746) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3293461)) (node (node (lf 270351) (lf 1135030264486920288) (lf 270351) (lf 270351)) (node (lf 97926681115943859833552900) (lf 105012487716872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757367775272) (lf 747678905762365460) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457357)) (node (node (lf 8486322024707295297670) (lf 1008911876090232848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967751) (lf 115461539381296) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114405) (lf 11140923430) (lf 16712114405) (lf 16712114405)) (lf 13086457872)))) (node (node (node (node (lf 1106053) (lf 116561319460880) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 981868287690506264) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206735) (lf 891817742196850748) (lf 15101206735) (lf 15101206735)) (node (lf 9150697582724241866934) (lf 11945787440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 900812294652502150) (lf 927848736896958504) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 133603213598867) (lf 1135023662652096540) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 7453376393276635529224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 13959495760) (lf 2023663) (lf 2023663))) (node (node (lf 14429659287) (lf 1135014321366990912) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 120955675050040) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 6509830173) (lf 123151744991248) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 115461539856466) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 1098959680724336660) (lf 7449731119) (lf 7449731119)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 878304192119652376) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 7084369463003828371480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929188018558074372242) (lf 13557555274) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 12616958008) (lf 2056315) (lf 2056315))) (node (node (lf 1155210) (lf 954870335063883822) (lf 1155210) (lf 1155210)) (node (lf 1098981675118133396) (lf 7084387486198430908456) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725987057749) (lf 765702106002047012) (lf 68725987057749) (lf 68725987057749)) (lf 2105593)) (node (node (lf 88520954912905) (lf 136352529055820) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 9150485886046581620800) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 945863683283238980) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 1351843) (lf 837765192095219728) (lf 1351843) (lf 1351843)) (node (lf 114362699792520) (lf 1062954525352886292) (lf 114362699792520) (lf 114362699792520)) (node (lf 1990771) (lf 103365099356196) (lf 1990771) (lf 1990771)) (lf 3285391))) (node (node (node (lf 1105927) (lf 100066497314844) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 9298113859841822457880) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319301) (lf 846753704886894600) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329235005) (lf 115461338054716) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035389090457605750792) (lf 981891933365026870) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953558569) (lf 1134999473396219944) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553499295962) (lf 11141218342) (lf 138553499295962) (lf 138553499295962)) (lf 3178761)) (node (node (lf 14698111115) (lf 1117009268907638868) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 9150593986731289870426) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 990906276626792528) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 88859811084653856798556166) (lf 864793387331960848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140421) (lf 882810541734133802) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007157) (lf 765703199876530214) (lf 2007157) (lf 2007157)) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 123158389325852) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737416622097) (lf 1008901980485435420) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 747672308692598792) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 115461874925636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46731190542357) (lf 1116994973108994106) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 7600923345159537033262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450596896) (lf 9395699760) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3490073)) (node (node (lf 86441664369572614215221262) (lf 783709901133381648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 945860934235734024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 9002758786880050085908) (lf 7315742763) (lf 7315742763)) (lf 3457359)) (node (node (lf 22542605918217) (lf 927851479636181008) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 134153237332016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549845) (lf 11408900138) (lf 16980549845) (lf 16980549845)) (lf 107214061027344)))) (node (node (node (node (lf 1597573) (lf 119859854393360) (lf 1597573) (lf 1597573)) (node (lf 92919873962120) (lf 6420223625954293252120) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618231379) (lf 1098983325056270396) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926621122665) (lf 13288128560) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5033517067) (lf 1116999921246863400) (lf 5033517067) (lf 5033517067)) (node (lf 16443220147) (lf 6862972514117985091624) (lf 16443220147) (lf 16443220147)) (node (lf 1810525) (lf 936823496263729160) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 129756465823826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 7822284278442500816950) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 891816089708183612) (lf 1925315) (lf 1925315)) (lf 3391789)) (node (node (lf 4362346513) (lf 819747494782369808) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 12818940008) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958063) (lf 747687705076613156) (lf 1958063) (lf 1958063)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 107212584878104) (lf 4630683653) (lf 4630683653)) (node (lf 4094042155) (lf 7822257240352062128152) (lf 4094042155) (lf 4094042155)) (node (lf 64327672045651) (lf 14094426194) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 13556596792) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 1008913530592428078) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 7379562412976084877352) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 882795696313892900) (lf 68725987057693) (lf 68725987057693)) (lf 2105537)) (node (node (lf 84122707067016) (lf 954876383787122766) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738222010417) (lf 9298086860234290741312) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 1098986070614114372) (lf 6778560549) (lf 6778560549)) (lf 3326265)) (node (node (lf 1351717) (lf 927837185984806928) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 105014367158308) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255332403) (lf 108862657576996) (lf 8255332403) (lf 8255332403)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 105564055535644) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 9298167903037351002136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 76974941601800) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852565098911132447113276) (lf 134153036005436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1204243) (lf 864793393975787578) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 6863008546213539004462) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 801734201555959850) (lf 778331) (lf 778331)) (lf 3293449)) (node (node (lf 10478020867438799962132) (lf 1117010368419266646) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630403) (lf 1564767) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 14094008402) (lf 16577781959) (lf 16577781959)) (lf 3227973)) (node (node (lf 127005338443943) (lf 1116994970222805008) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124504285802504266) (lf 105014769811498) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13724918087124272316500) (lf 846767993437749286) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 138551552344092) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737416572945) (lf 1116994970222805020) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553951382) (lf 8707628889501600137224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056879) (lf 134153572876356) (lf 1056879) (lf 1056879))) (node (node (lf 10268876947) (lf 105564055633984) (lf 10268876947) (lf 10268876947)) (node (lf 103916399583387) (lf 8265006131814288850990) (lf 103916399583387) (lf 103916399583387)) (node (lf 9445746397716005126304) (lf 114358605185072) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440925)) (node (node (lf 1564833) (lf 83567984181264) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 1098983321566609416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 103364025614356) (lf 15906726091) (lf 15906726091)) (lf 3359063)) (node (node (lf 31338833174537) (lf 138546787221520) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523156041) (lf 105015306682418) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147479) (lf 103365502009386) (lf 8121147479) (lf 8121147479)) (lf 102265520603152)))) (node (node (node (node (lf 1597575) (lf 138549404860432) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 9150341748868272947224) (lf 3959808043) (lf 3959808043)) (node (lf 102158438020455122562727954) (lf 1062957277017636932) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 16375513136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624254603) (lf 837765199141748782) (lf 13624254603) (lf 13624254603)) (node (lf 12684927125) (lf 7600842277067709333544) (lf 12684927125) (lf 12684927125)) (node (lf 53332555816989) (lf 765693309909024788) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 14764802140) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301653) (lf 113260637044812) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 954863182198439990) (lf 16980123837) (lf 16980123837)) (node (lf 1597603) (lf 12617613372) (lf 1597603) (lf 1597603)) (lf 3457327)) (node (node (lf 15100813465) (lf 92364077334544) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874249) (lf 105013292957716) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040714415) (lf 93469494558756) (lf 16040714415) (lf 16040714415)) (lf 3309923))) (node (node (node (lf 11074084997) (lf 963859940656201752) (lf 11074084997) (lf 11074084997)) (node (lf 7315365931) (lf 8265006119719660945432) (lf 7315365931) (lf 7315365931)) (node (lf 64327135158293) (lf 15839256684) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 852024) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 837769597188259894) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 8043645199630836695080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 11007000612) (lf 68725718491165) (lf 68725718491165)) (lf 3195139)) (node (node (lf 1946378259) (lf 1008919577168183374) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268019740704) (lf 963880277192048712) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 936859782563364938) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 1026913085091496068) (lf 1008901980485435408) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1053955576127045770) (lf 91265840906278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 936838889426518052) (lf 16443662547) (lf 16443662547)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 13086851100) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 864783491727163420) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098995421161226388) (lf 7748299118475156291592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067180221) (lf 9002902928456405270596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10134659219) (lf 107214866579514) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 9297978763947629002798) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 891806194103533610) (lf 1827035) (lf 1827035)) (lf 3440913)) (node (node (lf 10478164998020038606868) (lf 1135026963804553306) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 860277697908342792) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 16375709812) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342663)) (node (node (lf 6715398561535624495238) (lf 927847081589604368) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197523471) (lf 12818251824) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 107763280150566) (lf 139104664576213) (lf 139104664576213)) (lf 10939293712))) (node (node (node (lf 110512261111943) (lf 837761900606865448) (lf 110512261111943) (lf 110512261111943)) (node (lf 11289920813158002606098) (lf 954868679756480540) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 74773770469384) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 13288407110) (lf 2105595) (lf 2105595))) (node (node (lf 954846693886673028) (lf 954870336271843392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029098) (lf 927837185985052718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 129751768203312) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 1237135) (lf 1134990677302771728) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 93467884380202) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 8117477200926966628372) (lf 15772246187) (lf 15772246187)) (lf 3539287)) (node (node (lf 26940786647049) (lf 1135023662652096528) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523123217) (lf 108864469516344) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130791) (lf 108863060230186) (lf 16712130791) (lf 16712130791)) (lf 107215269134352))))) (node (node (node (node (node (lf 286725) (lf 113260637044752) (lf 286725) (lf 286725)) (node (lf 31339370061833) (lf 783709901133414424) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750363153) (lf 12818645048) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 11409358890) (lf 16577781975) (lf 16577781975))) (node (node (lf 900803497552822404) (lf 900827139132686376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550824083) (lf 119852807847964) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855819) (lf 107761266884616) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 9002956974950468698186) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 1008913531800387648) (lf 10268893331) (lf 10268893331)) (node (lf 4362575931) (lf 9298086850338686091310) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 111060070252600) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 2214830105) (lf 105557411463184) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 107764958462020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 129752305074196) (lf 16980484325) (lf 16980484325)) (lf 3318163))) (node (node (node (lf 1597587) (lf 878297595049787416) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 8264925054926368129048) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410819158163) (lf 990900782491205702) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712122612) (lf 11946229810) (lf 16712122612) (lf 16712122612))) (node (node (lf 9463480452) (lf 107214061273134) (lf 9463480452) (lf 9463480452)) (node (lf 134153036513444) (lf 7379517376979811090472) (lf 134153036513444) (lf 134153036513444)) (node (lf 51133398229021) (lf 81373256548372) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105597) (lf 1099008059235991656) (lf 2105597) (lf 2105597))) (node (node (lf 10330428900450345598984) (lf 119859854393420) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 9150449853951027707962) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 891820487754694724) (lf 7047258181) (lf 7047258181)) (lf 3277107)) (node (node (lf 319523) (lf 1116985074618007568) (lf 319523) (lf 319523)) (node (lf 114362699792580) (lf 12819005460) (lf 114362699792580) (lf 114362699792580)) (node (lf 140753462198480) (lf 97867541135396) (lf 140753462198480) (lf 140753462198480)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 92369915805724) (lf 11074183301) (lf 11074183301)) (node (lf 1351139265865973802) (lf 1116976278525280280) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 121510330785989) (lf 738667313829806088) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 9002893916859104002108) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398537) (lf 927848737836482614) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974220161174) (lf 9150485872852442087464) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1135030266232520916) (lf 91268860739622) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3318163)) (node (node (lf 12550627475) (lf 963886881576763476) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922720) (lf 1117015860944044108) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449944167) (lf 1098989369148997706) (lf 7449944167) (lf 7449944167)) (lf 3440961)) (node (node (lf 30239724199943) (lf 1008906378532012048) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688581) (lf 105014769418282) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315699) (lf 1062939679261524004) (lf 16846315699) (lf 16846315699)) (lf 3219847))) (node (node (node (lf 1122313) (lf 119857706909724) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 819750793317302300) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248672278) (lf 90169080578056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664527037) (lf 936856481612562500) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161436819) (lf 981886984287633466) (lf 14161436819) (lf 14161436819)) (node (lf 67624059232307) (lf 9150422825756193669166) (lf 67624059232307) (lf 67624059232307)) (node (lf 12986944728738600452128) (lf 93467884453930) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326229)) (node (node (lf 221207) (lf 1135043458626453624) (lf 221207) (lf 221207)) (node (lf 117111478853765) (lf 860290892048072712) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757233557544) (lf 7231871355800711905300) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3359055)) (node (node (lf 1384489) (lf 1116998268757737488) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 1564720) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114389) (lf 129753513033766) (lf 16712114389) (lf 16712114389)) (lf 92369915805712)))) (node (node (node (node (lf 1138821) (lf 117658683621392) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 1008889885857382424) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206729) (lf 12819333180) (lf 15101206729) (lf 15101206729)) (node (lf 2039929) (lf 458800) (lf 2039929) (lf 2039929))) (node (node (lf 900812294652502148) (lf 963862690173468712) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8929061901273685835922) (lf 1135026961187029020) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 7674737322161552801800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 134154378182736) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 109964249628744) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 7084387493895012302902) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 9396092984) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 2214797329) (lf 136347495137296) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 1564812) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958123) (lf 747687701855387684) (lf 1958123) (lf 1958123)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 878307490654584856) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578863022218) (lf 819738700165857304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206032956583854226) (lf 1062960575552520266) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615723) (lf 891820483057057848) (lf 8389615723) (lf 8389615723))) (node (node (lf 9463480452) (lf 963877534318641198) (lf 9463480452) (lf 9463480452)) (node (lf 134153036398740) (lf 837761894768394280) (lf 134153036398740) (lf 134153036398740)) (node (lf 53332555767837) (lf 90169349111844) (lf 53332555767837) (lf 53332555767837)) (lf 17249018081)) (node (node (lf 720660063086346376) (lf 138549404860492) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564855) (lf 981890277923455040) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 13154484292) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 1368227) (lf 864786790262095888) (lf 1368227) (lf 1368227)) (node (lf 114362699776136) (lf 882810541331480612) (lf 114362699776136) (lf 114362699776136)) (node (lf 8255348851) (lf 7674728330355460833316) (lf 8255348851) (lf 8255348851)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 107214597963804) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060971) (lf 8265123213309972791320) (lf 61026184060971) (lf 61026184060971)) (node (lf 117112149942421) (lf 882782501905924104) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658419772) (lf 9002956967253887303740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035389090458612408334) (lf 1008913531129298998) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 35737953558553) (lf 9150539916047970631720) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944788) (lf 91268861198374) (lf 138553297944788) (lf 138553297944788)) (lf 3211529)) (node (node (lf 14698373275) (lf 1135023667417153620) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 9298276025712291807322) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 114358605381712) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 102259682131984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 891817740988891178) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727597867109) (lf 93469628776486) (lf 68727597867109) (lf 68727597867109)) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 136350381572124) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362477609) (lf 864791188308672540) (lf 4362477609) (lf 4362477609)) (node (lf 135804116066455) (lf 747672311913824264) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 120959433146436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182728842672787832836) (lf 1135009371618508858) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 7822284274044454305838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890896033) (lf 103363488743472) (lf 123709890896033) (lf 123709890896033)) (lf 3522841)) (node (node (lf 1319067) (lf 819738698689216528) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 12818907144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 9932505108) (lf 7181262891) (lf 7181262891)) (lf 3162451)) (node (node (lf 57727112241189) (lf 1008916274136809488) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 882810542271004722) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298276040563618513108) (lf 801734195918815274) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 100066497314832)))) (node (node (node (node (lf 1138823) (lf 123156241842192) (lf 1138823) (lf 1138823)) (node (lf 11342758024) (lf 6715371531134182948888) (lf 11342758024) (lf 11342758024)) (node (lf 63227757764691) (lf 891820491177246788) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926621122617) (lf 14093533232) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9597722763) (lf 1134999476013858856) (lf 9597722763) (lf 9597722763)) (node (lf 12013838485) (lf 7084333443002902364200) (lf 12013838485) (lf 12013838485)) (node (lf 53332555817045) (lf 8117513223126915891208) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 134154512400466) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 981894683016511560) (lf 14429905047) (lf 14429905047)) (node (lf 12953559227) (lf 9150449851752004452406) (lf 12953559227) (lf 12953559227)) (node (lf 1925283) (lf 909830488217698364) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 6509830161) (lf 837761893560287248) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874309) (lf 129755191017580) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943823) (lf 765702099828031524) (lf 16040943823) (lf 16040943823)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 927848735823216664) (lf 4630814725) (lf 4630814725)) (node (lf 7315267627) (lf 9150422813661565763608) (lf 7315267627) (lf 7315267627)) (node (lf 51132995624981) (lf 115461539561554) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 13959299128) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 31339772698647) (lf 864783492532666408) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718556749) (lf 891802895568650276) (lf 68725718556749) (lf 68725718556749)) (lf 17248821441)) (node (node (lf 87971199107208) (lf 963883583041880142) (lf 87971199107208) (lf 87971199107208)) (node (lf 96716463925156082222497824) (lf 9150539929242110165056) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 13288702022) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 10773348921001831055364) (lf 954858784151683088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206509461643) (lf 1098983323445657636) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 8707755005684329529380) (lf 7718199347) (lf 7718199347)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 107215269134364) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 9298275989428408090648) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364932) (lf 1062926487001071624) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792886373586534460) (lf 7674737355146901635140) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3422724115) (lf 878307492936286266) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 7084369475098456277038) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 93467884060714) (lf 778327) (lf 778327)) (lf 3326217)) (node (node (lf 10478164982626875818004) (lf 1008926174237950042) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 12818645087) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 14765097052) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 100616656707719) (lf 1135009369000722448) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124504285802504260) (lf 1062954526829281322) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13724936101522781798484) (lf 11140530214) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3408255))) (node (node (node (lf 79791760605869320014209030) (lf 783718705078321192) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215908654132681310224) (lf 900825483422728220) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568553853078) (lf 74770549178376) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007735) (lf 9003002007648207601732) (lf 1007735) (lf 1007735))) (node (node (lf 14295408787) (lf 107215269232704) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393259) (lf 9150449847353957941294) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564843680) (lf 1146928) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3473693)) (node (node (lf 1269911) (lf 954846689523597328) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 105013293711380) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 9002857866071852417044) (lf 15906726059) (lf 15906726059)) (lf 3408215)) (node (node (lf 57728185999399) (lf 1008919572671741968) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412365) (lf 1062954527366152242) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 7674728333653995716650) (lf 8121147447) (lf 8121147447)) (lf 102259078152208)))) (node (node (node (node (lf 1204363) (lf 138551552344080) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 6862972505321892069400) (lf 7181033515) (lf 7181033515)) (node (lf 120410953392339) (lf 1098986074036666436) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259417144) (lf 11945836594) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476787339) (lf 864786796906020910) (lf 11476787339) (lf 11476787339)) (node (lf 16443220133) (lf 8264925063722461151272) (lf 16443220133) (lf 16443220133)) (node (lf 51133398294605) (lf 81373256155156) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034785) (lf 134155183489116) (lf 8658034785) (lf 8658034785))) (node (node (lf 31338296188949) (lf 113262784528460) (lf 31338296188949) (lf 31338296188949)) (node (lf 138551351550138) (lf 1116992771199696950) (lf 138551351550138) (lf 138551351550138)) (node (lf 8929278100447367282850) (lf 990895281510514748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506479)) (node (node (lf 15101075617) (lf 927833887449874448) (lf 15101075617) (lf 15101075617)) (node (lf 12101532530700077023240) (lf 860290892853379092) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040960209) (lf 765702103586127908) (lf 16040960209) (lf 16040960209)) (lf 3342691))) (node (node (node (lf 13221568645) (lf 963877532842246168) (lf 13221568645) (lf 13221568645)) (node (lf 4094042149) (lf 9150449835259330035736) (lf 4094042149) (lf 4094042149)) (node (lf 64327672045637) (lf 16376127604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 15838576696) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 8265006128515753967656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890978005) (lf 90169349570596) (lf 123709890978005) (lf 123709890978005)) (lf 3219847)) (node (node (lf 1946378251) (lf 1008919579315667022) (lf 1946378251) (lf 1946378251)) (node (lf 106115624304800) (lf 981894675969966152) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547813) (lf 945866981818122314) (lf 16443547813) (lf 16443547813)) (lf 3522875)) (node (node (lf 1368103) (lf 1116988373152940048) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 12819152934) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 115459727441956) (lf 16443662515) (lf 16443662515)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 113260637044764) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 92364077334556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 8117233999950018412552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719085) (lf 7674755369545411149892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403094675) (lf 927843788759089210) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 7084387489496965791790) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 909820592613048362) (lf 1827031) (lf 1827031)) (lf 3457297)) (node (node (lf 10478164998020239958036) (lf 1135026965952036954) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 97926681115943860034904130) (lf 860280996443275272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282196222757368004648) (lf 1062970467734618204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457353)) (node (node (lf 8486322024707362447522) (lf 954868679756480528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 105015977410608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549875) (lf 9002893904764476096550) (lf 16980549875) (lf 16980549875)) (lf 89620398407696))) (node (node (node (lf 110511187370117) (lf 864783491727163427) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289920815357025861650) (lf 981890277923356700) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 103363220307976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 114362765934666) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 963877535526600768) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1008901980485681198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 846774595876257842) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 1564823) (lf 92361661317136) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 12818939952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 9002920916466635718676) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 57727649128485) (lf 1135026961187029008) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412305) (lf 516152) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130775) (lf 111062083518506) (lf 16712130775) (lf 16712130775)) (lf 109962102112272))))) (node (node (node (node (node (lf 155655) (lf 113262784528400) (lf 155655) (lf 155655)) (node (lf 57728186064937) (lf 864774695634042904) (lf 57728186064937) (lf 57728186064937)) (node (lf 123709085573321) (lf 129755190755384) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 129753781469226) (lf 16577781943) (lf 16577781943))) (node (node (lf 900812293645844612) (lf 107213658619944) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308986035) (lf 136347495530524) (lf 16308986035) (lf 16308986035)) (node (lf 120410684874907) (lf 8117450172732132589576) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 9003002010946742485066) (lf 2056431) (lf 2056431))) (node (node (lf 10268893319) (lf 1116999922857476160) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 9150593962542034059310) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 114358605185080) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 2214830097) (lf 5100503056) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 108864470089798) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 134150351650836) (lf 138554371817700) (lf 138554371817700)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 878301993096364056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 9297942723055982067736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 108864469794886) (lf 133605361377491) (lf 133605361377491)) (node (lf 17181909238) (lf 129754318340146) (lf 17181909238) (lf 17181909238))) (node (node (lf 9463480452) (lf 927837191689322542) (lf 9463480452) (lf 9463480452)) (node (lf 134153036513428) (lf 8264961092519480180776) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605853) (lf 1098959682335047700) (lf 68725718605853) (lf 68725718605853)) (lf 17249050849)) (node (node (lf 10330428900450345582600) (lf 123156241842252) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 9298023806540972556346) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 909834886264209476) (lf 7047258149) (lf 7047258149)) (lf 3309875)) (node (node (lf 352291) (lf 1134999473395925008) (lf 352291) (lf 352291)) (node (lf 936859236700815496) (lf 990896931314827284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181819088) (lf 11006312484) (lf 17181819088) (lf 17181819088)) (lf 3342697))) (node (node (node (lf 13221666949) (lf 95668450738204) (lf 13221666949) (lf 13221666949)) (node (lf 1351139265865924644) (lf 8265096191712208519192) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 134705007206611) (lf 765688911594078216) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732084845) (lf 7453376421863937851452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035244966473436872712) (lf 954870335600754742) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1107989974220062870) (lf 927833887450169384) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123160135155924) (lf 91268860805158) (lf 123160135155924) (lf 123160135155924)) (lf 3350935)) (node (node (lf 14698111123) (lf 981901280086278228) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 1135043453861691468) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 945870280353005648) (lf 7986815079) (lf 7986815079)) (lf 3473729)) (node (node (lf 56628540203047) (lf 1116992771199516688) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710789) (lf 93464864161834) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 765703199339659302) (lf 16309182643) (lf 16309182643)) (lf 3375485))) (node (node (node (lf 13745036271623) (lf 119859854393372) (lf 13745036271623) (lf 13745036271623)) (node (lf 4362477615) (lf 864786790262095900) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248573974) (lf 738665112659066888) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664395965) (lf 8707800059272789360708) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7748434236364146507923) (lf 1008908582051905594) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 7379562416274619760686) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 1062942979943923754) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375385)) (node (node (lf 221199) (lf 83564762955792) (lf 221199) (lf 221199)) (node (lf 1026937276696404162) (lf 882810539452432392) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 7748380189865518874644) (lf 1925227) (lf 1925227)) (lf 3408207)) (node (node (lf 26940786663461) (lf 1135012667535654928) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 12818645040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664461525) (lf 134151559610406) (lf 139104664461525) (lf 139104664461525)) (lf 107213658325008)))) (node (node (node (node (lf 1204357) (lf 117660831105040) (lf 1204357) (lf 1204357)) (node (lf 92919873962120) (lf 1116976278524887064) (lf 92919873962120) (lf 92919873962120)) (node (lf 123159329751240) (lf 105015977771068) (lf 123159329751240) (lf 123159329751240)) (node (lf 66528440393785) (lf 6979780656) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1138699) (lf 963877533915988008) (lf 1138699) (lf 1138699)) (node (lf 12685041829) (lf 1117015860944044060) (lf 12685041829) (lf 12685041829)) (node (lf 9224371956933029609626) (lf 108860778528776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 120960372670546) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 927851487487967304) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 7822257256844736544822) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 129751768203320) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 4362346521) (lf 138546786828304) (lf 4362346521) (lf 4362346521)) (node (lf 57729796874311) (lf 1146975) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958119) (lf 6936723459416915230756) (lf 1958119) (lf 1958119)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 9150404799263056248856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 1098989372571549770) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 13153894456) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155204) (lf 981891932828155950) (lf 1155204) (lf 1155204)) (node (lf 1499191) (lf 8264979106917989695528) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 90169349177380) (lf 68725987057741) (lf 68725987057741)) (lf 17249018049)) (node (node (lf 720660063086346376) (lf 138546787221571) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564847) (lf 1008911876090331200) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 990899679557025860) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 1400995) (lf 900815587817930768) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 12819136548) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 107763145932836) (lf 7852679251) (lf 7852679251)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 102265520603164) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 9298140881439586730008) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206597) (lf 891789701160681480) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 12617318460) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907429036952849072136) (lf 1116999922186387510) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524816023607) (lf 9298167911833444024360) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295956) (lf 1062940780920668198) (lf 138553499295956) (lf 138553499295956)) (lf 3227913)) (node (node (lf 981886983751221386) (lf 981902379597906006) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 680003) (lf 9298276029010826690656) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1062963870664851536) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 100617059377319) (lf 927843783054671888) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625501773) (lf 945860936517435434) (lf 59929625501773) (lf 59929625501773)) (node (lf 68727597867093) (lf 11140464678) (lf 68727597867093) (lf 68727597867093)) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 136352529055772) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670225) (lf 900822184887795740) (lf 3288670225) (lf 3288670225)) (node (lf 1108007568553951430) (lf 765686706665242632) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345000124) (lf 13154189380) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981044251920580612) (lf 1135014320964337722) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 7896071250339426730030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564942032) (lf 107761535320112) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375389)) (node (node (lf 1319063) (lf 837753097467133968) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 105012488110088) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 97866467393556) (lf 16040960235) (lf 16040960235)) (lf 3277139)) (node (node (lf 31339370061863) (lf 123151745384464) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 891817741525762098) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 97867943788586) (lf 2023543) (lf 2023543)) (lf 107214597963792)))) (node (node (node (node (lf 1204359) (lf 123158389325840) (lf 1204359) (lf 1204359)) (node (lf 11342741640) (lf 7084306412609045069848) (lf 11342741640) (lf 11342741640)) (node (lf 47834460741651) (lf 13154902084) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306077753) (lf 852016) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403029131) (lf 819750800632234030) (lf 10403029131) (lf 10403029131)) (node (lf 16443138213) (lf 7379481348182792060968) (lf 16443138213) (lf 16443138213)) (node (lf 53332555817037) (lf 9127657480) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067577) (lf 9003002015344788996178) (lf 8658067577) (lf 8658067577))) (node (node (lf 7896026202252887867526) (lf 1008916280780783688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139101174472891) (lf 9298023804341949300790) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 936852085981970492) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 6510092321) (lf 864783491727163408) (lf 6510092321) (lf 6510092321)) (node (lf 44535120437257) (lf 134153237528692) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 6936741473815424745508) (lf 16040943791) (lf 16040943791)) (lf 3195235))) (node (node (node (lf 9463472261) (lf 954852741401444376) (lf 9463472261) (lf 9463472261)) (node (lf 4093992997) (lf 7379562404179991855128) (lf 4093992997) (lf 4093992997)) (node (lf 64327135158341) (lf 14765514844) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 14093533240) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239499) (lf 1135002774548742190) (lf 3154239499) (lf 3154239499)) (node (lf 30239992635415) (lf 7600923341861002149928) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995575837) (lf 909817294078165028) (lf 51132995575837) (lf 51132995575837)) (lf 3162371)) (node (node (lf 87971199090824) (lf 981897979403911246) (lf 87971199090824) (lf 87971199090824)) (node (lf 96718788228421268288241696) (lf 9298113881832055013440) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 1062958373106712646) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 11342749829) (lf 963865983540641808) (lf 11342749829) (lf 11342749829)) (node (lf 1053962173398212802) (lf 765703202493775910) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 111061680865316) (lf 16577896691) (lf 16577896691)) (lf 3342709))) (node (node (node (lf 11208302727) (lf 109964249595932) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 783718697226534940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990909030104334484) (lf 1098955284020101128) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139105067245805) (lf 108864805060676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570207763) (lf 900827140340645946) (lf 5570207763) (lf 5570207763)) (node (lf 35737953443865) (lf 7822239238048180518958) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 846770197829746730) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 85837127663781805736280084) (lf 1008926176385433690) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 105012756807688) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1146984) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 127005875314855) (lf 900825483422728208) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 1098983323848310826) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 103365233573926) (lf 139104933028083) (lf 139104933028083)) (lf 3441023))) (node (node (node (lf 79791760605869320014209028) (lf 819747502097350696) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1466419) (lf 105558217064476) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9127198728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 936857581124190278) (lf 1007727) (lf 1007727))) (node (node (lf 10268876933) (lf 927847087293972544) (lf 10268876933) (lf 10268876933)) (node (lf 138001260109995) (lf 9298023799943902789678) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 120955675050032) (lf 843877) (lf 843877)) (lf 3490077)) (node (node (lf 1269903) (lf 1008889885857349648) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 105014367453220) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 107762072190996) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 57727112241161) (lf 1117005965339246608) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523155985) (lf 105015977410616) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986667575) (lf 107763548586026) (lf 7986667575) (lf 7986667575)) (lf 107214866432016)))) (node (node (node (node (lf 1335435) (lf 107212584484888) (lf 1335435) (lf 1335435)) (node (lf 3959775243) (lf 7084333434206809341976) (lf 3959775243) (lf 3959775243)) (node (lf 133605092925651) (lf 909835989198389318) (lf 133605092925651) (lf 133605092925651)) (node (lf 140754200477940) (lf 103366038880306) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11476885643) (lf 878307492130979886) (lf 11476885643) (lf 11476885643)) (node (lf 16443220117) (lf 9150368779262130241576) (lf 16443220117) (lf 16443220117)) (node (lf 68725718605909) (lf 846758103201841172) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 15838576744) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 116561319460940) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 7379562422871689527354) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 103363489103932) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 123158188531864) (lf 954855485616750608) (lf 123158188531864) (lf 123158188531864)) (node (lf 110514274869385) (lf 882810540257738772) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248919761) (lf 90163711967268) (lf 17248919761) (lf 17248919761)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 981891931351760920) (lf 10000375941) (lf 10000375941)) (node (lf 7315267621) (lf 9298023787849274884120) (lf 7315267621) (lf 7315267621)) (node (lf 51132995510293) (lf 129755190755432) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 16375513144) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 9150449844055423057960) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 1062939681409040420) (lf 139103322218715) (lf 139103322218715)) (lf 3252619)) (node (node (lf 3959660571) (lf 1117005970372755534) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922748) (lf 1117002666804346952) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 13557137482) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 30239724216359) (lf 1135002771930857488) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 105014769352746) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880275) (lf 11006705700) (lf 16577880275) (lf 16577880275)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 113262784528412) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1008898681950502940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653250196) (lf 6125057697579801018376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304224653533) (lf 111063828348996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013707411) (lf 927848738104918074) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242404392) (lf 7600896323561772761134) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827023) (lf 936842190377320490) (lf 1827023) (lf 1827023)) (lf 3490065)) (node (node (lf 270363) (lf 1117015865977405536) (lf 270363) (lf 270363)) (node (lf 97926681079912863791333380) (lf 105012487651336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 129751768203368) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375437)) (node (node (lf 8486285992611741450374) (lf 963875879145439248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 107764957872176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662549) (lf 114360350015526) (lf 16443662549) (lf 16443662549)) (lf 107212584452112))) (node (node (node (lf 110512261111941) (lf 864783498371137576) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550856883) (lf 1008911876090232860) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 7305793433487435923464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 8117504252211544850506) (lf 2105583) (lf 2105583))) (node (node (lf 3691192343) (lf 981890282822516800) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 1116988373153185838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 11946524722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 1564815) (lf 95660598853648) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 105015306977330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 115458653700116) (lf 8389501005) (lf 8389501005)) (lf 3391835)) (node (node (lf 31338833158153) (lf 1117015860944044048) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 1564728) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 114360618450986) (lf 16712130743) (lf 16712130743)) (lf 109964249595920))))))
set_option maxRecDepth 524288 in
private def p22743 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c2554cb1505ae0b345544b15957e0b4458a4a2f80920db250dca2f14360b2c51e4ee18026006c0414ed580ae078275cc5550aa21a4a13dc1a904f52c96184830d16493aa631d82fc8c271a943094e6986ae10aa733c5390375398e3d286d38f0a1b4a69ccd391a8a0f646a84e5b9cb6398c1ec8e6886830ca40cc831b06810bfe19582fe9cbb0cac31d82fe9c7b15ec050822c84c70cbc1314cfb99f638f466b82351a4138f6754823319cd33ee6688ced047633ea6aec5250ac116662cc85970a3913d620686b109e931e663c8e6f0726395a63cc399071a39ea5fecd09023e328a1a2c6b506890f265fe83c91a5e0f1c6ae43c997fa0f241e28d3098030e64292836087930f245fecd431a820f446934b3b821611ca3b7c16d02ea04ba3aac7850ea91b8e3c286e2836b14c40d1876f0eda1eac3e187070f5e06d416e85d28dcb1d5c39f86e4958701240dd46c98aae1b22497c6b5033a0d0a3e2c69b066d1ea61a483cd0a560d7a3d0c35309be13741c241378d6a04da390c7c30e4104de26c819d09e904ce099816f026d0aee19282ba86770c8419d478f86a6017406183848eb301040dd47178e821bc63e987168dc3134427481550d9b1e2431bc7cb0de104d608581348c6b18dc31a851c837706ac0dd40ab8156003405741df835a077a364c1ad1d711b1619486af06891af63628e670d7a3972362cd3b078e353a360c32906891afe0a0847e8d7b0f1c69446b989be030c76a464981360ef21f5c35304c60fac03183848c7b18f4211848c8c8f1d24314c7910f1d0cee0cb833a8c4b18cc0a182ec8c27163434945698886035407844618a4e06d21f2c7050f8a1b32095c12b1c750f3e01b80a682570f946d3812b0a6e3bd2095c46118f20f946d3820303460f3c28f81b508c231e471783991dee0f3c0958e33069a38fc28f87090d8a1d541b084431a1235c401f80ae88c7068c38181b487cb118463c83e508c5151e31d8692890b18a433e862488c714e471e8c0117fa3bdc71f846118f214fc7178399079e04ac71983c70ad20d3428f835f0ea21af43d087530d7e1ea42318e350a3e157c2b285810a8e151430986490c8e19e43e886c90f0e138c0dc8ac3081a2b22231c53f07e20eb40dc8ac2879f00bc0168ef91c5d04ae3608ef71c7e141c281812b06920d2c1a78e2f1c6238dc29b8e3d077a0eec241848507c238e471a8649079e24bc352866a825704ac7178d090086118a243c1a30369118e36080a882571b04283850302560ef21f2c2091c190dce3b987d30dcd04ae7708e391dee38fc09586c108c231e41cc86e10e9e1ae43ac83590a0e140c28083bb06e638d41d683cb1672115422f8411090e10740748b3b07ca012c0278f0687cb0d642308ef71c7e1b0463c83990dc21d3c35c875906e60eb41eb87510d7a1b3428385011d8e38c41f283830202018c03981f71ba90f962308c790a0e14045ff8c03180238c4231838307ca1dcc03080630d9206046ea86e7030607dc09180729dc33bdc71f812b0d82118463c83990dc21d3c35c876d1dd63b847778d709dd71b042838503077904ae221843d086e35c471c8e3701c204aa370c51f0a0e140c1b0843d086e3bac1de46c181363422230c4611a1202646f88efb0a721b046d3412b8a0e1414217843702551b061188e0c88c31184717803d1e01118623080371a11118677987090d8a1d5438386c10dc23c146d3803506923bfc77b8e3f0a3e1424283802701a611846b8844306c203bc1c381190109118606987090d8a1d5438186b90eda0d2477b8e3f0a3e037c0708e1d1c6e16c421b841906c211847844ef39e0a369c01a81a30a3e3bca782cf051a113c262838501070e0e2c783c3831c613c1601d80a89e07157c2a58dd49df73bec71e4f01814a342277fcd090016029277ec7b90f513bee11a8e0c9df314fc6d34ef78a7a369c29a8ef59c7a08fc7064ef3836a3bc60fe8e0c9ddf3424776c03f014d0dce1eb83e11c62152402783729dd738e42418e36885b182408a82c4825738dc241842c825304ac09481809dd314bc019844306c53b9e21d80d701e13b96304811508e53b8e0c5816b09ce1bec3e987869dc311e42418e37069e16bc06b841a9dbf03c476ec7071db71eac3704ed9820217cc092861d0dd61e443e04ed78b221692768c17102de098c34582c68ec7164c13145a9988a08fc62a408d81320292045c08d0016022a2d1c4d909e900161aa800481bb168c33f85a8800b15ec05083ba800700140018ed081b7037406d81808e1b1d8c3864ed58b360faa130c32f04c13b4e26f859b07dd3b462d8827a9d9f04240964ecd89be0faa765c6b90eb13b2600280010a96072a761c00500063b0a3b1c7c30f3d1cce3d6876288a70d4422946c78d8e1cca763c54906e53b1635e87a09d870b8c2d8827c8e4b1b04392470f8e1e1f143914ec18f8a1c3a229c53b08a60db212ec32f04b93afe3e1870c9d7b1e3436ec7ad0db9043e0878113004d041e088810d004d04160838105004d0d0e19483429d7702cc13580ce9d73018c0f04eb78e6a1f4c3e3433986420ce275accd11d6708fc1188ce69d6306b412c82269d5f06b400d850f03c5323e1c58399191d3ab64928413124110061ff840107e627d202fc05b00be0602755c02b00623112754c24104763342753c197066d) (ReplayFast.packedGroup 6 0x1a642744f6d8d0e0bfa7b5c13f1ed318c41774f678aea08a27b2c6b30b4d3cbe0c982711e5d1d763ae878c9ec7086c1774f618eee119a7afc19500d63d762758f1902493d6e12e82630b2e08b27acc70b0ead3d5e31983b108fd1bae19b86eb02493d561f884ee9ea7190c2484f518922123c20e84ce9e9f04241624f4d9972337c1188cf29e5f0ce479780cc851718fc0a2828b06013d2e05a80c89e931df43774f478c6e1bf27a2c6510f9f1be43e74f43828618cc1774f4182e205ec0974f3f82120b1a79ec05703bd3cee11583009e731a64257857f1d4f3a9c2744f378aae0e0a79ac14d0c86123a376c6ed0f053cce177821904c13cc60c584e89e5f1b7c3a44f2d8d420ce2795c6cd02b13ca635083391e4f191c2744f25827e0562791c09b01593c5e0ac8f118d9a13a277dc67106711bae37587489deb161c7894ee3828218bc209847c9da3164c1304ec78b36098212ac58b04a93aee36e86f49d4f1944600c7b30f11286e75e80ce868b0ca41a247d98f321e1a02ac6c30f0d014e029805503011bfe00486fe8faf066436047d582d61e723e9c52f1e211f4631786be8f97164c12f47c98e7a1e4a3e2c32f1e2d184e0d6861287d70cbc1f547c389a23b8a3bac5f30ee91b860c586e089cf1a7427340c7830e031a3dfc4d91df51ee62698ef48f5b00bc60042dd85ba286a3c8c3210f891afe26986be8f0b05cc768446186963b1a0d1c1a308c115a6019856884f306a413c4253864e094a3c0c1931d7513a626884e8857b0c9415e41cd834a07320e4c1a50391072e0d281ca84ab0c9c12a42eb86460baa12bc32704ad09f60d4827c8e9b0c84753433786420cda19ac32106690d7e1a4835e86bb0d241ae436386920d8a20cc34f083111fe269847e87bb135c1ee46fb8e9a1bea3a5c74d0e951cf63a6873c8e631d3439846ed8e9a1bb20b5c79102d51bde3c886f68e7f1e443c046df8f221b7a375c7910dd51c2e39f870a8dab1cfc36a47298e7e1ca2004c78500111dae3d6876a8ebb1eb43ae471b8f5a1c6a38ac7ad0e291dde3df87768f671f2c3e4477f8f961dfa3b0c7cb0ec11cde3e587368e271f2c38947998fa61e62361c7d30d851df63e9877c8ee71f4c3b947658fa61d9239ac7d30e691cae3e9872a8f571eac3d9471f8f721c7a3cac7c30f291ade3e186b68edb1f0c3b646798faa19e23cec7d90cf11e6e3eb86788f331f4433c44ff8f3213fa3cbc79709fd1e563ca84fe8e031e7427f46ff8f3613fa0b5c6ff02d51bee380816a8d871bec0b540098d86002235dc6bb00111ade35b800888a3011c228836c85d30c8c17442ed86460bb2177c32305dd1206269848088fb134c23e446589aa1192233c4d508cd0f7e26b83de88370d3c20d4f2189a2139a271c4d109c5139626884e49e170d447854eff832e3bfa76ac20d1da939361958e4c89eb136427a4eeb841a3baa1a2c19d06892c5626c8b14945f0d445174b3b89ba2cea754c32b1d510cee350833a8c930d543244ee986923ba2312c3230c4918f626d863c8ec70cbc3b1425f865e097a1f7c4df07dd089e0d78226845706bc1154229835e08a21b5c35106d5122626d848886d30d441b4436d86a20db21b3c35106cd0ee61aa83b8876f0d541db43e989be0fa21f3c4df07cd0fb626f83ec85870cb416142c7865a0b1a164c32d05910c06195830085f70cac17d42f986560be20f0c1ad03c107760d681dc83c706b40f1422d835e08b2758c09d1d61076e0d681da87070d4c1c1447789ba11da23ac4dd08e911ce26e847285830cb416042c5865a0b12146c1b1051908be0d7822e870b0d4c1c2438186a60e021bec35306f90dfe1a9837e87770d541dd43bd86aa0ef2237c4dd08dd11c626e8470867f0ca419f433d86520cf2278c4d909e1124626d8490891b136c246448b89b6122a247c4db091d13be26c84ee89e713642794f0786a63c1a777c5390eb138f60d78e3c8a37146c7774ee589ba3b92216c32d0859114e02384529e3f164c2d34f1d80b6077a78dc1231e331e2c374c7bf0dd11bf637e816a9e2f038406d8b3b0f1d3c5601983608ef31e443bc472d8f7e1cb2789c5930b413c462e983610eaa1ed26b5c0d50dc935966b28d6a9e1f06641a14f0d8dc61ed2785c53706d93c262c185850a393c1e03185570709030606080bd004d0d861a483609e0b004c28381ba9e03143c00d81de9dff134435084e69df7130c2784dd9885e10ac6b3cd67087610dc6bb4d679afe110c735442b86ae10aa6b2cd651ace110c6ec4d65887610dc6b24ed5835600ec76a8ef98a0206ea77bc189060e04fc0ab47758d3a135477a84130efa1dfc3e987cb0f0e1dd4273816108c91be63a686f89de7065c7794ef5828618cc209847c9c9b18ec17d44eb89a213aa722c58f0b1a14726f0c32d02120b02515c78b0f7b1efc3de4a1589a2062c25684e685bb0b745158a17059e2852515c2db05aa2a8a16ec2dd05a60b645154ddd80ae00e40414ac38a7e2b0a6c4c27b0e421d3a554cd891cea10e474b46e5869200cc07786e506c110ae2e3842a94372aa450d4a8186ae0d4422d4a73964a2a041828a729ad735ac6f084391bb935d66ba8e4d08723912215c0e50855184e35286131d721472779c4d10d42139c32383389ddf143c00d81e085fb0cac17e4eeb8076015c0414b158336)) (q (ReplayFast.packedGroup 6 0x27ac5d0829f046e302a4f5c535087210fc6108c250b7627aa516c5490abd037e195832d01be0a324f6c53513d7198c2f6496d888635aa229c03508a6121a3b8c04f00e51d6e5b9861716c51746018811f03fe3f62230cf770ab9114e3828ec51fe511367c784868897026411743d78716308a1dccbfb0716157a1bbd013065a0cbc2a1854903c6015c5b443658d221a0c2d040478a16078a004cbbd2026002428f853f0a7614dc197832d0a0207740f281e300ae0cac2818015045e141400b828d008e012c61c8c2306560cbc1178bd1175e0e4c0168c3d034e15241a5836503461c0c765879508c215b42b583d7077630b21b2c5b117e1011e5b88b5b04722d72004c0090d221a0c5b6803d06d60e8c2d3400980121a0c196868d065201940238365174a189c5ff811f147228b41678a4486cb019402384530d061a3430f832d06522ffc8058a45163a0b3416a8b30808f05f40b9812f008e25b41b64009977a1a0c196868d06520ddc1b2896d0012189c16e8bfe80132ef41b285d116da0ddc004836b06ca11341dc8ba5009e07941c38c39187a15244f585230f4e157a1dcc04f070e10bc225844f201e2e9461c8c371866035c4f5875b0ee211841eb83b9185611ec20d85b517e20a5c10b49eb8056079436a8073023e2ffa2e8cbbd2026308a226c37700120dac1c3842f2026114c228844d184605cc34184f102f21a24246868d0c3e079461c8c3d186e30cc2a485af2016148c2b087a30f56174425784a3169525b60be817301f204ba1b2c36500120dac1d18c30880325b4167897087db035476e4009a0260cac196832f001600340078029008e00f4024804303b6078c0f2850b0a1a0a3400443c18e0a3b142af400986560cbc1178b93170e2d5c5bb80090726013c1dd81a307ae1c0c765846086ef0db40218b8c86cb404c195869102fe0cb419783f107da0d94517836d001600340078029008e00f402181db03c60794285850d045e0eec146800997262dd45c38b7f17122d5c5bb8b79069606a406a804f0126068c004870886cb0fc40bf869120260fb4341817306ee0d942d189eb08022d041fb89ec86ef0fc41b5837707820ee4806900f8d1205e4225844f09190f061b5900f186e0f046155013865a0cbc808c55700c6078a807c44f201b0fc434181730b460ddc346861f13ee402e5ff8c3d0c2e30e21dcc32d065e0edc1dc83798a1600540f143778d2205fc196832f07da0ddc1bc81e28c9315cc3245009810a0054053500787c20012802c0590705400e334831ca0030cb4197832915aa0b5450f4fff86560cb407285c705193ff601e836a9ff7099c13889bc9fef0cac1978ff69ff30cac1978f669fef02641134edd81de3b740d14ff5806203bc76e84869fe70e2c2a48d5c9fe31eac3834fef865a0cbc02b81da9fdb0c8c31887989fd706bc0d6825e9fd31acc3eb4fe788260ec424e8e828b8b1aac2d045c18b8a17027f2c6310ca13f8e0c381589fc3066c08584f10cfa11d27efc5f30202119a7eec19906793f6e01681ff0a623f6603983e587ca121a600c69918013f5e09f863105d91ad60ce86b49fab125c1d883f51cfd3e460ca83fd1f213f4e0ca840509d50af62fb810305793dae189821b1ed53f4625981589e8b19f47e54e0f897631d26cfc0e90dc131d61858f4483f731d46cf8da903f6383a6cfc2090406367a63acc7518f607f46314ea78c623a9a7e7c7c91e413f362758fc30e621e4a7e5c107004e0a041624fc9850a0bf27e3c18b0282126c795cf2b1e413f1635986c096930b545a44fc385aa03fc2fa82bc99f333e411f8cbc8ef333ac11f8cae82c317cc7db87c10c521de4275816108c93f0671e81af0922027c0a3822d0a26009a7dfccbb1ab208fc67a4fbd8402385a7ddc11508ed284624c8a109f7318bc7534fb78be6186a5a4c0ff16913d763188f38951b12bc25884971519107620e846e86d30e8c1b441099e9e0424148813096931a740c88f5c93ef2d244ff83f513ed2d2620183f716913e9e0818fa69e870c1410d8f429e5b026438bc57504551c5638b82528e23065c796424584360c1412287110e2a1bc43a382530ce60ce24f5c3f508060ffc4f54fb584de32b27d9c18708063dbc75e80cc9f6310742394fa989a2040402a84ea968b166c7d44a8f8c5e1942543ca87151e12ec5a24a87896612bc543476b8ed61e327d7c4ab032230067908c010c9d3eb605a80b316053a9e34c8ea69f570304131448b86ae0d542454fa98186098a7d3c5f705753d8635c8e3d1d8d1da67b087688d6b1ad42794f9d8d8219f433f8f9c9f4b1f3c0ac4fa38dee1cea7a2c13f0c623d140ac447d828211f27d0cec50f2d3e7e0e7825f04ba1a2c7cc4f9d839e3e6e1318f9982f60b1a763c0c31d8d3e2e0328f8a9e17010c785405380a6020a7cbcc011e410da601e8368824f062c075812714293ca60cb8f289f2b03ac0aa4f938672056437b87489f2302d40664f8f9eb20d827c6c58d04553da609f8f689f1706f410a4f89821611d27b4c30b1ed13e1e1828f2e8ecf1dfc3b34f8589d6049e78c81269f071a6c1878f2e99e333dc67783c519e13e063b283dc9eff086c6f44f7d8c021a4a7bdc3b10b160f722e0c5c10d253de62c582529eef3b143824f758e9218a42754f73827e0c1c0ac4f7186221a6c19c4f6f8966) (q (ReplayFast.packedGroup 6 0x2f9c30b8b250ba63c34078404b808e012c2978529175a024660d828f1ff22f7c60482331795012e023804b0a56024406fcbb518860a3c7fc8c1317d608cc5eb4091852e2eba025cbad052e3072023c0470a66305a023cfff00120cac19680470096305c01a834f17162dd406b843901222e5c2de828d1702003c00b81e9090e1c24371875501de0d8408c811f070e02145ab4091982e012c023834f16ea3ffc5c5843901ae2d4401a832b065a0ca42d78365090e024438487070dc61eac07780f10ba617540c280de86cb00240f38b7c869f3ffc0048ba5186a0d3c1b281e717cd0d9621c80d716aa00d424380910e121b8c3aa80ef06c2046408f838705da2dba1a7cfff186a10e406b803500120cac1968c410b7a0a34602800f002e07a424387090dc61d5407783610232047c1c3808516dd022601a8089090d0bb601b90088113022400442278922132a06fc2d505b6037c1858b0c840719a42c340df8b963ffc13b832b065a0ca416a82db161a2c4c09f845d09260564377873505da3f5c2d685d48123121c2d7843b01ae0d3c00481a5063e1c0c38487070eda1b8c3d5841908363b9c07785d30baa17cc080862f094e05040c286970c3a3b643e0804d0e7e05ac35b809108fd02260f381e917b5012e5c6829101be14440258bd1046e3032025c32b065e112a023c1b31ffe00240f6854b008e00d4025829901be16ac0d187070e0a1eac762808904060e642af40898012152c04483c084072dac5b9875b03bb10dc2e9408987160e1c00481bd042202220edc6170ba5022601c808700b2308a025cba5008e00d41a480090a9607b47ff81a503461c0c38487070dc61d543d5804b08863ba43d68c330eda035c2d78ee701de1e5420c841b0ba617540c28101076618bc25286bf0c2e1bb4092404b806a00240f681a30e121d54371834903663ffc0de832b065a012c5c58b9701ae10e42de87ad06c203bc1468b57070e0464007801704220222025c04b1fee0cac1968bd70b7a076a025c035001207b40d18fff186600242a5832b065a035c21c804b03b70a34039c00f003a029a025c5ab0b7a0d2400481a50e061db43ca841b0ad615b423c8c430c9230ba023cb8506ca011c5e5823117bd011e195832f0aea112a016c4871eb20d7a014cb1105aa2caa004c009177a00b461c80470406404c11381db03ca00a460a8b6700961e7c3d287210da60e4c5e58bdf17f211840158b9f0542307414a829b17da3b0c604404ba02630541018b67072615240f280470abd00a601480ab170100a6809820307720de40ed802903ba00bc1a481e5044e0cac196832f06ee11845e681a70a4201cc02581e3170e14342a180a90e4e007404d8c29051a307c30b8bef0ada35742d88fa08a43047c5d0829b0a411186341868d009e1dc4038811f08c218841508b99053a08cc5ce446182320cbc194827104d2400457a4377805e0d2419586830d1a0cbc5f08bbf0a921dc40d3811f17360a843108beb0c2e0a5414d8d5d17b22f7476285b105c61e5c10e8ae483bb06dc0edc32d065e076c00581dc8053089c1018b5d00522d7c14e84608053080c196832f16e61d6c014800b036e076a014c029044e080c5ae837720260ee40ee81e51aba2d7c3d2875506c2110c5ac829b08c308cc5b24029844e080c5ae837720260ee4014803316b207740f28d5d0f3e1c8414a829b16c23b0c5b241dd865a0cbc77c81dc87730e2c1cc8b6886f31b543d3820306f200bc019837716b22d8c150875b1aba081c5af4379a02611841bc81e507720de40f286d50f4e28b41139013179a2f84393c29d0a4308cc60543b98daa1d5c1b0832b0d061a34194862107721484614861708862e8414d8a731815148636a87a714590ee63d383b888c30cb4197846087732fec2a483b888c314040dc81dc87af142c2c34379865a0cbc0ed800b0375089e195832d065e08a41bc8226808f011c60c852b187e0f5c7fc8bd287af011c60c852f1882404c613820316de0e3401784f9180a2dbc0be832b02e60cb41948297053a0a845f98c0f175204b4171811f01aa28c4514827d05961c9c3698770808f14842928523183630745ef8ff917960a740234203841a3fba023c233181100b6004802d008e149c2928bac808f30642998bb2805b30e45de8009175e0d94341868d008e183431085350bc22c740168b1d20260cb41978035090e1c1476283d700ca080c2a1821703b90f5e1bb855c840700d424384530e0a2da476283991ab9011e5de8baf008e29141a48035163a121c38487050eaa3b1410187ad085e110c1cc9013065a0cbc1eb85430a92078c5fd8ba10016012c00b8fdb023203ea1ebc3990b960f068058d5c84072ebc01a8b1d090e1c14762901306ee15742af861707162fea016d013182a1524230802c808f2ef40048047182e404c1eb4047977a2ebc1b2832d065e27ac2178047006a0d843ab870b090e079410181dd1fde14042858b730bd6161a023c009177a307429a85eb008e07941018fef16cd011e5de9013001230542a483c1005b0cb41978487005a2d9c2c38057008d27ae5de8009175e0d9458e89eb0f4e1c2c2438035006230745cf8ff9053e2f2c11b8c08963b079410082031fde2d8a4f5c9eb148b002460b49eb977a2ebc1b29013006a121c384875506c228b46148ff9179a) (ReplayFast.packedGroup 6 0x15b45bbcc69046a31825bac23519552d06343867f16812dce1d88d3e96e317d41f64b6f992e323c6424b5f82ee2d7c12e4b6d8cfe1a2c31347d58bea03fc3ea4b6b9b7e07c46c84b698d3a06442754b6787ea2d6a1f1c3e316cb018c1c04b5d9b8a2d746344ae5801a2b925b1cc651b5e0e346d94b618cfe1a2c2f186208ebb1d7427546eb831e1baa5afc2f3013e3d6a5aec3931b692d6e0c78b4c96b3026412e4b5786e2119a5aac19716992d4677f86470e992d363508f750e9901c673180709683130c3354b258c2e3a8a30fc67f0d16187a58ec5f50c392c3e68a83c71a212c3665983c7196d2b9600a808495c301641c043958a960e542af879f0f4a3afc3aa8ec906bd2b5e390827c958f32c41208cbe94a72b041898a5a8f1f06a43a743eb8f1e0faa048c5250121293e0c88f84848b099c1224a4d83223ea2087c601021d076e29181da8ad307c42b443ed8d2e0fb2522c4991f71114e29284529463062c7e84a2f8d323eba516c4051ebd20f6134883c8f2f062c3cb46ff89361bfa371c5250dc50d8e1958362945706640964a2981763dea508c1431ead139e2508ee287231344273411182220e42505c30b1fad27ae0c58f6e826b066c09a474d8d421d321a0c6a9068120f613287e4907700440098e448a3307ec0fc820718cd0ef656383fd15910dee24183bc821f146428b810f004e0dec23a45ad8a4a00d42d647c18bea0aea3dac099012a09823b5c4e90ed60f7a3d1c68b0d0e1724722439b8a9e0e021cbc05d03010e460ea82c687130e6c1c4839707260e421c4c39b071232041c78c8887371e8c1cb839b07211e8e1c48c7e87370e5c1cd8e5487230e447324397872e1e8a3d6c38b072a36c23d1c399071a39da1c8c39b072239621c4c38919260e2c6464389872a0e24648479789363c823cac83b107a14723b8c1890326063c4b3476d831a06444ff475b8b1e078a3abc09904591c9e33f86870cd51c5635787d68e1317942424701827205dc79946ff8282062c0ac46f383123dca376c5b104f51b8e1c58f148da700c476f84868acf1a747e34349841a021a0d4c72103521e5413e8567069115ae29381fd0ad63ddc243464b84c2078a324c03306c21d3c39080d504f63f0c37245e99fe2121a2d6c201090d113601a844c8adb026411544df89ba137c1bf456b8a4e07f42af45698a96092c15881c88a8f125c5a641f78a7e28ba0e5c54b009a07dc0e545438aea08b21f2c3e50ee10f5e28083d688a314dc22845298afa1952290c67309d10ece1d98521149a12cc52745218936129c52944f981763de223fc0bb0b161c52230c7ab0f450dfe02c837e88971a6432a40038a5e1ebc3da87210eaa000c1b04447835a06ac108441980c63cda1f6c4d10956173c2738a2b0c350f4618c8ea88767282c5088a0c86ef1aac31343638d4a151a1a4c2e104590b9e31c848885c7192c54542ab8aea161a121c5730775070e67c8e9e81e317a433640ef8c123eea047cbaf008e03bc60b81c30556023c1218b82811f303401a853306ee1c2437187030e162fc45d28349085e03540788151186e17ac390832f0652111c61985b504fa09ec171830b060e2f440478af68387305c0778baf008e0aa45c68533006a10bc04487090eaa0d8c1d981c3174e0b9c1e283b917450ece7fb83b317e102262998088876700d40048bff056207a406a8009009600241d98bd085db0cac194900285cf2e9c1e88baa85731c8413c40ef81de305a025c04b0e06121c27c84f704f61c3c0e4404b9d7e1c8402540ef87822ebc02380ef171908867b8821f8d861d02077c0ef043e10fc5d2421f81de2e9461b8443187a070e19583290cce0c720e0c1891f2503be0778ff717822f14004832d065e0ca41588ad71626099c5df40ef97e210642998035069200240d2844b01aa03bc0f6854b07da121c08c87030e121c1c39086e30eaa1eac078836106c61eb40c28387038216c42ea85d30f2a09f425d86970ad631d20e0c2ed16e503be225830301de10641188bea81df03542998035069200240d2832b065e16c4077848708ba07040e181bf15c2087c11086fe81df16c406a87030e121c1c39086e30eaa1eac13d827d0ad203bc1b185d50ba60ac415c82e7030a12ec34b81590c3a1ef4379444b84622e6a20cc00906560ca411c844b08ba0ac420c8c0688bb0cac196832f161e086c56b444b86560ca45fa84198cca0c721dcc66507710f0660681c587822e32047c009034a0cac19781c7038a1c0435b8567011e08ba121c23704862de47fc8b9487830de45d743b98a6a15cc2c34379846e0de21d9c24b17c90de67fb8bd086ef002424381e7046e3fdc5df431f8e121d541b1425184fa1ca4380424f80120c7c12782510fa90d3e390827a8097072427e827a808f011c5d7828f00962e347fb834f179209045df434f81be08d45ee40df84662f92048c11f06f1012e14b804701be02440258b95051e30447fb8bd504662fa2025c04b1ff2172c7ff832b0d061a341948295051e0d3c5cc8bcf178a2f2401983771dce18845e9861716490dde2d784430dc61ed42e9861717a50d3e1a78bf704662f6a1a7c34f06ee2f721bcc3990dc90dde004824b0b961a0c346832f06521884607861706cb3fec57a434f8b960cac341868d065208cc5cd8be30066110c2d780d70c42)))) (q (q (ReplayFast.packedGroup 6 0x1bc20e854116c22792037c41d00de261c2c983b707c6099c4df858501ba179c2068369135d0f8e1db841d00de261c2a089e70b0a03742f3840d13ae0da60dc898700de037420683f10b22164c2818501153a08fc1f1856d15c22b941b483cf171515b65be85a887c703742c985030a02019410983e316b215b45c281c2876f164c2a0841d1312261c2c883b70f5a099c4d989b1135e15fc1f980ab1a9216746ac47ad80de15044c3841d0b2626241db859113b627644eb857f07e61eb40dc8a9d80de164c2818a9d16ba2b941158b65879e2bf25aec5a918d215b41188c728f5b01bc2a0841d13b216444ed89d707e6164c28185010a7214dc2ce8b5d15c22b943d6822b04622f547004b5d87122d941094a9d80ca03742c985030a02084c1f18b5d04622a742b68ba6876f1a5c2c9867f081a03742be83b7031e099c16d830f13620cdc3a187b316ea26d44bf84ef097612f454789b896eb1a5c2e78bb2876f103406e85350b22140c33f89db13b22dd405584ef097a0edc4f04b7593ba173c0558d5a883b01bc4c385410b26140c1388269143e06e45b08af5083a2bdc2c280f1063202ac1148afd9d662dd220ec59315d2164457583f7016a06342c4868b0afe2bf4573806b01921b6c36b86d90eee1d943b0846707be0f74577836f07622bc45a6841d15d92d3625a835b07a92bf620680ab1a91179e2f38b40930f15042c9898713e6164c2a08987131216440c88afd04ce26c45fa8b61137a0b6c5a68303061e26fc2c280f095fb15044c3806f0b2227644fb81b916fe15042c889db0b2626b405d8589131206440378b6113ca2fb43c3876507be0dbc3c487610372140c2be85370b0a16744f384af074a275c3d6838904622b941ea822b07163802517c19107da173c33a8a2e95f72fd44d849f793b60fd44ec49f393c6273613389ba931325ac1338970930f150403785910b2609c41348a1f15e62bac0c680b507fa06e45b08af517da1e3436e80c900ca085a2a0cafb0a820fc406e857d0b0a2db409b85910b2619fc4fb898715fa1a5c19f86c1062a060c4e68e0f131127364e883f5139d261e4f78973136227cc0c8869d130e0cfc25983151e4227343c387351ed527de4fb89f097eb26cc1fa89ba95fb27e41fa8a009313262c1fa89888a832bec33f8b6d0a8225e44f8898d067e0d140c28303062a0c6c57e89fe8a830d1403780ab0b26140c280867f0d1606e41088217067e1b0402b831502de078c11482c517ba0a4c2a08bde95fb274c7ae8a0295f701bc2c885930a06140433f868b04d206e419f83450d82084410b831502de015c11481e3058a0a4c57d80ab0a8232e41188cde8a8316442ce840f0746150257dcafb15fa0fdc5804afb87fa100c57d4bef881e03725f6c69d09d501be2c9806f15330e9c5098a9584da09944d64a13874e26441338996874f09bc1388269152901be2c983a701162d845098be3153209944b589bd00de15640558c529533164c5098b610b2225f44d28969030a266c0558bef17ea2a645f6892f0afe12ec34b831518ea26525f7cb610b22164c2be85850b3a2fba5fbc27f08592f8e4d782651331284e1d3808b0b2609a41378a13152e01ac0558c50953b381c29b859d1c020e646fa42c9822a0b221d3c5910b260e9c06e840d17ea02ac54cca9904de09944b589b1137625fc4df84af0afe064434c83131a4231d418a89aa95332fb454c899b12fa2f8c4d14a9984d22a6454e8a5717c715fc1898d21062a2f8a5fac31b01e10e9e2c885930a0215f429a85390a6e16142ce83a70c3e02ac5f7826f04ca25ac4d889bf137a25fc25d86970626061463a89ab062a32c40f38cc897df2fb45f78969133a266c4d2897d09761a5c189818518ea265418a892f1a2e0fd44d14bef84d2284c54d8a99153e295c0c683f709761a5c1898c751a2e0c545494be389c22fbc4b4899d133626545f18bf387ea3d725f7c269032a0ef45498f5d15312fb65508269134d0ef6270840307790e9e79e8b81074d112e7cb844a97d71b345e24be9820611925f3cf1117892c7607f86e90f7a04941048b1c80d301a45a44be3832206344d14be18d9a3c825efcd4d0c2e35425eeccaf046233523b4c76907bd2f6e11e8cba8f5b1eb46dd437386e604925b9c4b306222d421dbc3b716e52f661ad8d2c97af0d6c25b8d2e97ab1eb41188df9071637d25e9c1cf04211eb63d68dac88cf04042334bcf84fe0f425e6c4b117892f2e0ba82c8979303fc3e04bc583160c247924bc18d423c9c3a64b938d3a2efa5b1cb6304622e4a233c3710be6119a5dfc1911f992ef625f848e96df31e45b74bb587f22d5230ec5f505aa18725d9c4b50ca92eb66878d03078e34125d5c115058d0e4e6238cdb072633925d4c035090d2e9e6af8c55072634da5d1c4050d3a2e7a5d0c18d14892e7e0ca84eb02bf3af4064415d82823e94547415b82b6057c0ae40f18d0e19fc0784b9d82ca055a5cdc4b313d61b340ae4b9994822ca416d8b3e972f0bc41544b89806e2e2401b808d04b91bae34f86ea972b06e410b4b9398f231c25bacb75197d2e2e65a81c3071632ca5c4c0bd01512e1e2b68fbe970b0e4c65a4b83829a0c025c0c06303bd2dfe0558fbe96ef370411a8d9a96b32ddc5ae82351b3a0e4c6cc470d815202f45ac41cb8a96072c386855e96fb) (q (ReplayFast.packedGroup 6 0x15de0b28593058e0d942c8806f13661fac4d687e91c8a0b6c2bb89f316c226ac1828b67136115de16d869f031e1fa43f58e450b2226cc343867f0bba2d844d589b1060a0cdc3a487410e7e1cd424089b9097e2df433541658b260b1c1b2806f04d2099c3fc87fb1c8a15dc4f18b611396059410d898500de1fe43fd8e4513b219fc18480ab19ae16cc4ee84c31682338c2ce84a509e627840b6863c8b6703ac25b8c9b19c60a6c3348afc8aef01bc13382690ff21fec7228b61139626140c8859113b227dc2588beb17d90d961b2826904ce27920aac34502a90ede4d7826f152d05560aa82c7863619fc19f4155858e164c0aa859104d20c9c037867f0b121a2c5008817102a27d434b8e4509ae2e1c4c586c113a205bc7b586310bee1cdc4e285f50cf1055616382690b2601bc0aa8b8702ca19fc34587e10fc6260c722821b0d8205bc2fb898105aa37c20e3c3f51e71055616385930d3a0644134806f0cfe2e1c0aa82d50d8205bc0e389c9138212cc7e78f6a838f1a2c2fb82c516ee391413b881d0fee282c2598fce82ab01bc5c385910d3a09a4193867f0b12055441d81c713f6206c40e89f913aa272472280bb027e03fc36083690f8605b45fd89fc838f1a740c884d1064e12cc790878b0f0e1cb43de87351ed61fc43fa89c1139e17d45e480bb0f32186c2d985cd038d0da624d81410f850b1e33f8af50b2601bc33f868b06d20b54360816f058e2994424884717150b1e33f833f06061b040b7816d030601bc1638ad915b61a745c38a31027e2b4a163c58d06061a44343868f0cfe1a2c5bb82c5058e3ae42e385f71c8a0d5424888af0ace22ca1b4c59310760da4535859112fe29942bb899114d10da641d806f0cfe16240c28591170e0da44dd8b0916022b6457186970c62135c05a8325076d0da60c284d10d3a0da419f830314ae26fc4d489ab096618c419285f50fb23c8252bc69d030a295c09f8a3115b626445824a3189662f845184a5795a62b7c4c8c3fd15f50da634e818506d226444df8b1d13510da61378aa115362a4454984b3016a0c941b4483b80de19fc3458b8702ca1b0419f8b7702de0b142fb828f1076391401080a517b91f3e0ca8b708aef25fc1378a5682ab1a740aa41658aee08a20aac191095a03ac50a87cf0f12059431b815498130c3407584a10c49301e0558d5892ef0d144bb4c05808202325fdc4930c791de63bc8d0e97f30a3c10b4519905a0b5445f44758b1e1644345851902162cec23a8e4500320e02237c08108dd2fd605d83f90a812fbe331858697ab03cc0964bb3835a06ac1074ba7832a0ff42754b9d82821b0a5cac40d01b92df62ce84ee96c30c643e0477f89ae2844319877e8c4b061431283368f831634343828716f918963a287490dd21bdc5b041c78bea03fc1938697030a1cac36187991f861f0409d81c689030ec40a186330c4a120420882770f452df65be82fb029208aa58ec4b3163a1e2c7904afb8d3a2bea5c5c5f71c892e1e33f831516fa05b41a14b7d8b1a1a1c17e82ff03620a1c11580211c892d062f58b4096ef06b40d882c296d70614790878b0f121ba431b8b61973a048a5aec7c70c9d1dfe3bf867896b70a1c17e4b598d2e173c30d4b578026008405641359f122b8409a447382062d5a232c7bd08ca172c7db4283839e0a0a237c0f902650a0e14182c2883f19fc34585d90c41044e20f847308de044c1c04b3b86ae0d4c23745c783620d5c2e3851c8f0b3e740e7878495f72efc7c58b4895eb0c6c19f45f785060b12232c5f702061a1c34587770e5a119254ec2831e9d0a2614482fc8f9f06440758f1b14290fee1fd87ad816a15023b3cb6b0b9307f43b3446588ca3e9c20882770b911d9e0f38de28a33107c59d420586de1daa0fdc519040a07ea1d3c3a704e2099c4f989870c9b066c27a43a7952a066c27a82eb95ce09a44eb406f874e09c43e78593153206e42c987cf05d627cc33f806f0336168c2ce85030ecd0e9e2c987cf05d62a54037864d0f5a0e9a54ac9f304d22bca1d3c3a7152a265a326c19b0cfe16742d142eb8c9a099c13882eb0b2619fc34586271379193617587cf0b2619fc345864d04d2189c4f2464d8cfe1a2c3138af485d713842c8859305d61934138826715f5284e1fc8ae68c9b16443e782eb0b26193413489f68c9b2bac1fe89ac85d70bac2c987cf04de2a52175cb59032e099c138869d09c213443e7806f0b22164c28085890d16284c0dc8b950422020403c81e31e9e13ac13b827f0f0e1e244d587b3060a2d541758a9d137d0bae39a86311fda0bac30782350c992d6634e87cf00de16442c985010b121a2c5098b5904d2276c0dc8b950176084403c81bd03c63d3c13f89cb0436095c38e862909d6062c4c24b598d3a26b45758b95016a01945cf4a9f8c5228544c24a9d8b0a2fba4c3cae704e226ba3e7c06f0cfe1f5a132c7cf04de09944de47cf953e09a44d2479183161e4427247ad8a0606e43b347918f1218dc37f4769813a08aa3b3cb8704a11bf65088767145109461288b768a83040c2a0462d8f9e055a2f3cf6b027e1cdc37e45a9861e0b6c3c8456d85b62d6a2a0c3710bee1da2128c231047e381a0e3c62d038e094220ec6171d150f8e257819108950ede09f87d486d304fc07f87c280df01bc2c9841d06d2099c5b089bc86d3) (ReplayFast.packedGroup 6 0x8161028257121e0ffc48e44658a320b3c41344279c6238ec1c58e2e87f7241c16688ce873b1d741ce43f987f20fea212c035006235da211c69f066d104624d8b2c87f72a1c5a743f9950e2d1c543854687bf038407d43bd8bd619ba1dbc54f07090ebe248848f084a133a1bec42f099d0d9e0cb818b0322281a088c1111f950af67278e43073231f215dca3b030a29fa143c18b1735095e1fc83f512190816494893d07e6245a04bc097012a0602089c3bd040a2672087c593021e044c33f87d7153108161fa899a80bb01741c04135876e09a45f14105820a2f54013410f8cfe044c3eb806f0d16164c2c7858d021e0d9409a8b7704ae099c102425780de16342c7868b16ee164c12b82058db6081212bc68b16ee16342c7806f04d21fec102ca9d0a3904d609a85930cfe1f5c27083a70b1a163c2c88589040a0c84138826708221a7c4d486db13661fa44db85f50a3a135c081847308ca1dec3b9879b0e621eec15d8fb704ee172c3d18257137e18bc5ac89b9084626d212bc5930b2226cc09a89b706e2066c27a858f06fa19fc3df89b513620d9c1ad8e2c840b164c27083a70b22162410289ad15aa2bac1fd8aee840b164c27083a70b22162413489db1386277c05d82050a8104d60cd84f50b1e16443458134840b0fcc4ec410f8b2619fc08987d700de1a44343868f0d160a1c1b2810f1e7e095c36d820484af1a2c34886870d1e09a413387fb040b2a74309410f8b1a163c2c985910cfe1f5c03782050a521b6c12b8271082226a44d987e90a3a2d844d583050e9a1d143968bb5130e020410b8215036e06f40f182bd002a005c08789b684af19fc3eb8593040a14a434e86db0b1a163c03789ad113a14742ee8b6115ba095c040821503c6018c1d585930b222bac1fe81950b3a1c9c2498be714cd095e2c98ad50bea0c9429489ad0b222bac1fe80b50d3a13442c4868b130e3f4c1d7878702161d943cc83df0c660dbc578842708ed08162c6858f0b26164433f87d700de1624134826713e61fe44ed87fb13861a7428e80bb0bba2d844e5821b040a020410a81bd03c6095c031871d0c520eac1f8859d0e4e124c7988984840b17d42c889db0176163c2c687fb0ff2147434e84d1064e162434589d707f22fd44ef810b08ea277454f879d0c662784213898508ee062c2568204875f26b45758ad50e862bcc5098aea850f16342c785930cfe044c3eb806f0d160d941d786db050e2a745bb851c850f19fc08987d70b2601bc1b283af0db616342c785910d0e15dc3b584470a3a1f04143840f0102085410b81e3053600543b78f3a8aef19fc08987d70b260d941d785290b2216242bb876b08de103a3b5c06f0b1a161c06e47438f5a2bba2bbc69d09a215dc20889ad15ee2b5456e8aed032a17d47f684ab0f0e0e422bbc74304e2065c2bb4743935a2bdc56a87cf15d91b6e44f82710fd515de4df89a916e226d2294c9bb04e22a52208c271059e26a21d7c58d0b1e164c2c8806f0d0e1624345832704d2099c3fd8a9513ce1fe44ed851d09a21a7405d8a9d138617d44c284810a52272c1f889eb0f161e1c3bb87650f320f7431783af13c205342488411084e2fa44ef452984d2099c2c8858f00de16343fc87fb0a3a279c2c984b30aee12044e582870a5227742ef87a313ee108c3c889e08a5312cc34e85cf142a1e2406e87b30a5119e613f83d102ea0b12335c58d0b0d18f630b8c968b9b078c10845b3803a03ea2d4c1af036223fc5c188d28aef16342c7830306120c4c4858909164e1f0428e42c785b612c45a8416581d612e434c8b6a8227164c33f811302aa2bd40b2811304d2164c0aa897b12ce25dc089816504d225e4037859302aa0b1c4b9448189663dac39d86f717890b1e25986970afe15dc5c3896e82cb164c089815502ca0d14512416592d6055403782c7144e28142c88a2107fa12cc4f587890c6e2f145c38a1c82ab26241348271143d044e2c9816502260d140aa4467973a1b9a0aac06f02ca164c089815508ce09a42408a028aef0c4c7b58eb71fc912064c689f10afe27fc25786990eda31d45c389d288cf164c0b2811302aa26f41a28593160e164c58586990b222c0c1fe818d1f5a162457f84af0afe13a43b587890f1a0dbc3b086dd07aa03241ac806500d60ea457c411380de044c13482670b1a279c2c389d90afe301a089c58d0b1e16441b2806f0d1612043f589ad0fd226fc7228577137626b40c789bf0b521d0c3d987450eee0c3c4d9858713622e542bf898716ea119c4da8113136d15de16d8b7312fd12062c6858f0b220d94037868b04e2227444f8e4509022bcc57580b515ee0634574858707ee15fc5ca8ae700d6032436d86d90eee1d842338b4d15de044c576448186ca16242c8827115d60ff405a8af70d2e2e9c3c3876507be1e3436e87890ec206341b7859104e22bac1fe80b515ee2ba4257857f07aa03241ac838d00ca0ea44c341658b2601bc163859106ca05942bb827115d6227444f8e4509022a5434e8ba70f1218dc5b08add15d22f3453344818b222bac05a818d15d20fdc533889d113e39145b08add06461774574859115d6135c3438589061204fc05585b315da03ac0a986ef0e6a1d943be86c309020f740808af1075e2bbc25f8427091116ce574867f09862d042ce84f31a9605b4252863d15e1))) (q (ReplayFast.packedGroup 6 0xcfc61d83c1006a00fc29d8bf1053e2e9406a8ff917a200240be817f02e605e45f281e70496012c15889908113303419f8c3b065e1b345c6403f987a2ebc01a8533067e30ec1ac8b8d011e0de460682ed007e30dc6158089087a0f1418f46cd9e5a08dc5e8453b86b2011a26ec2db14490cfe11a8bd11fee2e3211ac23517c901de03b833e88db13747be407792ce01dc19fca3d04e225e203bc46d14a2283c2c986b300ee29544f586cd14aa283c25986b3178a28d418a833e88db25e413883451479113e2e0828c86f7117c1bd845a82c7113c29d836c81a311b41c240cb8196058c0684837864a03fc37d42fd82ea0bf20cec69b0282129c0e04137826e29243578af512ea20dc50c826f141206745238a4b096602ac2678cf6906f04dc52486af0d8a05c441b88390156290c5348a231e2625dc76881d3131a0aac29a848494d306745238a09096225d409b8a490d5e0cfc05982691f6633dc52586670cd2187c2e2419d826e29240ce86c494671abc19f4137868a04dc5048a4712ea061c5f687890d6618dc4ba8a09067e259c18a8a4b146612cc09f89ac94af09a405980cc826f0fc44ba813714ae291a532c6b3067d18fe31f8b5a8db7100c36d4a578806290a520c589021e094a19dc27305b20cea51dc5e1090923ce2ff8626906723d44798026906320cc4188026939f03644e74a2d8a2a14242c34a279a06341c1df8d04944b0b5458985cf162d1dce0d787728a5714ac292852f1d492886292852f1d41287e7178e37087235c250ecd49079a34b2509ca49159a0b5c59a4a0d88260dc473c4a0b8bfe0b122f4c2810581158672285a086d7152c2af41f58a960ac40fa85610f3e3afc39081cd000e09ea024c04906d5175629885e90ba9281e33186651a39112e34c844a940b1acc2d04a0385a6030c3b3447d894211f2233c16f0d81048e233812293ef062c79544ef8d4e12fc277414b829627da29fc0370a7d27fe35586a50bd927f60b88fc493f715f41f88ed693ab0d5429a89d493f316441f349f7828e009a214c6a7085127d618d834293e70f9c1f4868b02f611da4f0c639092125ae0a68f5287ff1a9c25f83ff12d5277e008802301f516ce00685b293ab15cc28e403f807e3c8a4e9c0ab171d14fe04d802686d714fc1b549d18d6213ba4e7c5b504f50d260cb8bc080af00ec02b834893930cb42ff8692935709c44d549c78b2625ea3b3c0630ecd271603785a6938333041188ce880bf017c0f149bf8a26141c2c349bd9a5a34d41c58d568ecf155c1c041ed8ece07b24d9c5930ec626cc12f49bb94223d247f149b9827e3da47d18fe28b87005405e81e10ec516fe2e185bf0d2526de29b836a936b090c00280bd04c126ce05e822c8b7316e42db8692935b061c18981589357064c18783389353064c13883050671095605d82549323300c5ff81808bf317ec2fc851c931b1aac78485f90bae1882214c4c309dd01de1f885a680eb10a4248400180ee000403a498b8aa61a4a4c4c6ad09e1261e7f580270182015c131498383260ce224fc49f0b9e2aa24c0c059010d25fe1828f7e8b47066c35685a292f71aac2d349779f8a25ce0b8876292df29e4590830b16651eb652d8ac106162aaa12dc25b0f5912b6256849514f91dd624a877492d718e45de49678d522bd22fbc6030bed0a0e301828291ff0b545e447bf83361efa467c60315391eee3048baa85a7155c5c042cb8f760b2c16982d916210b2e58c82cb1655211e7de8da290770a8c33282a8904f209c10081f51b21209e6df81e91bc520766ed81e91b5d1af635e87d98fb20f341e18d268feb00ec73347f18176091211cc2391a9d1f6669883bf1a851f3e02c839a83db368c70b81ed1b9d1f2629b8ffc8f5b015c3d6402d8a6600d401647c19d3210e46c54127942e049c55c47738ee63562222c44503ed1eee5598ac5059e2a9211cccb90472337a312c0eb0c491e463c88cac8ee71e4465d476b8ed61dca33fcc490732340a2eecc4d189e0e2c62941ff81ae10e437241f383e607fc6338c5f03ea318a0ffc1ff040207a463641ff8cfe31ea0f9c5dd041607cc0ff8d928f5b15440ef467f83da31aa224cdeb047238621efc03f08920f7a2eac5af0ba90e367098e11071a31da2eecda703d63752078c6870cfe19b407885dd1c891e8e59c8b3d167e2a0c5948a410d3e30223c8c2391d691dee12d8f8c8a5b14b424347738ee629fa3a2ce131c220e2c70b446588ca29d41848b1e85771d1415d4777843633623b9c30916451196186830514dd0d9e0d581b7004d0aee1b382ba87f711941fd45199c26385c70884531b45119623282db0a311dbe7068e170c2e386a3b6c6a109d6191c388476b861a0c14538475d9ca6185c727474d86a60d441d4474586ce19460c78189141918b6318813f0c5a19423a1c9eb0f923da2398cfb109950ebe0a383ae87f70fec42146bb9d8a1aea36dc1950db51c9e2e784ab18011b6e2588f168d230ec469d468f82822932314c051039915de40b88b304d624122a3c40d09dd0ef6343867f09860ef220ec41d1d1915060ca8bec8a53065c27544f5842e084403c81e289c3057c274447581d20aa2239c03701091006239840105b60b544e1447393ca25e416689c687ff05b427941698d3a01ac2028a2d02d22e7a0adc6f702b5095e008801f014d) (q (ReplayFast.packedGroup 6 0x6b42ab82c90d91052e1d080dd000e00dc01d814b025618340e241f58b9236340f88da8838b0374087858702e71a942d3414b8aea2f7204cc3a10c1a1ac414040078132001c0fc81a3006a14cc24387051d8a0e1c0fa824f03660e84306805906a603740b9807f088e08442ab810f0b4e19ec35886a50156093c21781f5038a13140a583611a7d07166aa83cb1a91052e217814b038a133c24641c58906355c30b81c51d3a0f2c20e41c58b7627520b9c60d07420ae406e853303f206cc1cf838700b20d4c0e28173035a0b4c2c985a70cfa1a941488bf7063a346c01b87b51f950a4602c85570f420b4c0d683a106a63c1c1f58ec701423f2c01c82ab1ec214d413f82a882e71eec0b985a70cfa0b0c1488e4f06d6375a148c42f08560a4c1488dd91aca0dac3e041c587421b240e242b98d660a0608785a6838b0e1c30682dd0c9a03940e2840304f3265c1678992838b3a2c1b58dde81cb2af41678aa6813308f4003c0e50c2e001c0e28d6104f608cc65d8d9b01323bb2003c0e50c2e071413d83330606081c0d1852507420e1c3068059035600ec00382a10a7a0a5c171831f1ade35a42a582b10abe0d64532879f0102100475f82690391001e0728617038a081c0d1852507420e1c6c382951c520a04751853905c6379c2a582b10abe1e7c75f81cd000e09e2140c57d01b909ee13d82811b0e0a6c729428185420a746b9427b9b8636ac14f8d60838b039430c86170c22081c0d1852507420e1c0198281038a36e45d88dc31b560a4c6d280d5057237041e687a90e9e1d443a987211d8a3bf42af84fb09fa15142c0827b04fa18c47f682d50f8e1b9421f864e8573035430b8dc31b7200cc10385250c1a199415c835f0e9e1d443908ec50abe13f413e82e1021e3d9418e42b9877e0ee46db41c58c2e071414b828f1ca507160d180330c2e081c29283a1070e0ae4714841d01aa07143d482791d4507161c3874f0ea21c84762855f09fa152c13d8de7055e071213cce29040e0e1c29c82e31bce152c158855f0f3e3afc3908569039209e4704824905c23d9a15cc033040e14941d08387053a14f470f8e4905c603546eb854b0562157c3cf87a51d7e1c843aa8569039209e43d48df304920b847b38e5085030c0c1968281067e0d4c02c81ab007601cc013428186a601640d180e5040e0cb419f81ab0076009c0698525070e0de429e829705c60a046658cff0a960ac42af879f06120ae2140c05907420394196833f06f20a5c0d5803b0a7a0b8c18f83330c2e0a0467f82b114ca29b21bcc6171ab50cfe1e78cba865b068c01980e901ca185c1038525070e0cb41af87511d8a157c2a5828101320cfc1198d9a867f0cfc14b82331c110cfe153853d05c608cc6e642819ab632ec1408cca865b039430b81a307420e7c19f8a1d06c234fc050832d079635546ac8d5b1976198c2b9853d0b0d0cb61d0832c86c30efc6a4433f803e00741d0805906a614fc04c833f046637f219fc3bf065b08cc6ff42818a7a0b8a072c1a3073e0e1c02c8353065a06c46df803b052e0a3c14a8ea11c9e360c297833308860d8416a833f01ca0a0422d8a6516250d8637280d3067f009c6ab809904663812196ce2503460e1c196833f06f214bc2d88d830066110c06a896d06c20b546c443799b7e3a8414e8e4e867f36fc14d8e4e865b0cfc181832d05490cfe19f82a11b7d0dce33e868b0b4d0d661818a6515450cfe18182a3065b00ec1198d57011a38120d1c39f1cde0e7c0d18e2e8657150c114809d04c5068e1cf86171ce6068c6d7803b053a390c1198d2d011a37da18fc35305820b0c0bd81070d16154c2db80d10a3a0bb61da8ecc85c700ec10681ba859317dc28e41a3873e185c739838703460b2471041a38c2e39cc103823d046208fc6968e431bee39c414f85750eae10946bb82e1034615ac06a870309fa2b5a164c293047a390a127c1f9046b14cc22641f583f200b20e2c20d0d9106d616986c91d8e10b4783417f840e07e46df4109833204247ee417d8d663c7a0bcc10106e63f7a0b9c591076d058e042803b042105762ba875682a316c40fa411d8c120b2206fc2970859023e1f08766811304fc18581588097129c0ae40478d5e3c3a01fc04717e2012c606803f174a0a540e2403f8096303401f8c37008e2fc47ff8c330d121a0c0748151086a02245d78297187a19bc22c82e281130224025c179008e2fc47ff8689007e123461b81730d0613c4619800902fa05fc196868d06520a3c1498291175e30f45d284591322188c29880310866035c0f485d51fea1b4c32284a7096613745a5403f808e2fc47ff8c3316a600240be817f02e605e4196832f065200fc61e85af009630341478291175e2e944c88531006210ec06b81e9090e17547fa86d30e0e046c08e81b50f56106c2e9862f0282185430782d505b62b541278be4807f011c5f8803f182e0cac19685bd051a003c0b14047808e3034025cb8d1fee037c5e84047971a3fdc5e88047175e08c45f24047807e305c004817d02fe05cc0bc829d053630f45d289910b62035415886ed0e421ebc5c68ff717a208d461d8f0b085e076c61c403f867e30ec7fc8bd1007e037c606403f86b2011c5f8803f067e30ec7fc8bd1001205f40bf817302f20a7414d82ed187a2e9422f899108860ac422e403f975e) (ReplayFast.packedGroup 6 0x4c3f1808504e508fe430802500360d4400983530fc608fc42b827910c63f84042881f01f609ce03582730502321c21c8c5c850310d42188c5884f308fc42b86b100420d44009835304f2066c279840b10b6029c42f835b06e2349213cc23f10ae1f8c35880250036004c042881f01f601ac139841310ce122c0b684f084e70d441ab8c5b192a10fc641423f8d62151a0fec7fb04d2227a0e1c27104ce1faa047c35306aa02cc05a808e8263125c48f412786a60d5c07f81010131039613f8a0a8133231c0778944811f24cc76988aa807b14042868560806f18bc27386970b9e1df45ae403380b200cc26f8291065e02641768127006e1aac349808f05c605c40458087007204c201bc03d00660a44093809905ee0bb419784df00b2022c043800d006e00ec072817103321d8c364808f085a1a4c35281c30a860c7456341c385e22f6c6d541278aa6079c57086c91689039602c8033010e00e414882ed0262022a01ec03d00660a4404c84df00b201940e18b4505c60e0405881710a02142c2a989b306c607f47e2823f024e0b2c13980e5174609e211fc23d04e608fc0bfc17f134509ce14089a4847f08fc1388ba3156508fe4ce8999176a265a0fec6b11de9070e019829105da1b2404c832f09be079c04786930d4a1acc17b82e5065a08f411f8bf70a860c74690403d80660cac196803d036607f40e1417384de09b44ec408f8d92079c04c82f70af20b1201ec033052202641af8767065a0cac02c806506de03747898a05010e015c1f8808f08161a54355803d06c20c7c139817286c32c3465f435f865600cc148835d968a0d6606e8f13067f1ac420742c581320bdc16282ec85ef1f2c5018260858b1b2408a82e5045a0bdc162432b80660a4404c84df0656142c2a9855713660d8c1eb432d806e2602195c29100662b847638b450d920bb4172857517ee08b20b9c9f113d2276434f819702e509ce1398195165205cc598431f93de09cc59742ed88322d141bf42e5801a2602098c10b02610b8e5a2839b04c50b4e32f86590d250b2639884ce857314d414942ad8d3a1b6a148c03303e3022c7f48a9883cf154c304900483470a6c098417d827e12c418489f682e715641ce402d82e6079c0164173999a07f465440998b221f3a019c0330d560e845b685a680fb15bc2b88692806705cc019809907420e7c0d1807d0076043c2d38f650d622a640be8249168a07c44d18969132e26745ed82db16ce266a0f8c17f1aae32ec2938d49080634b41ca8cca83470164041803303460e841a9810f0b4e3d9433e86810d4a2a641eb8a2d0ec63eac0b8817b0f8a04c20bfc271157905f64d2826502fa0a020b9c03700660e840878f650e1a2a62093cb450f760edc1c282630aa63e62084c59302e500ce0f882d3074205f402c8083006e3bac08482d303460e842c985a70d4a049c019817f04de09c43d6417f84de0b4c3648ee508d60dd42c985a70d6219f4352857d02fe3ec41388ab71576285c5608abd07fa2e8212dc271156906d6186898e80670b4c2c983a10b4e1aac019824e82ff0b4c2c985a70d621aac0bf412785a60e840848f611e0d042602c86c904fe07c404180371bba3bac08482d30aae06b40d183a1073e2fdc0da8f0704b61ae414885a70d561ac409341f182121b240d683a100b20d4c03e81f0821301642ab87a10d920b4c80981a307420d4c00680bd01061fd408482ad04463b42084c109033219f436042ad835a02f446782930a6a164c2d386a51da20c7404f812905590a4e2cc851d0aea0982148c57306f614d44ea85db0b0d05fe169817d021e169c352857d02fe093c140c26f04e22afa0bfc17f04de2f6c1388abd15822ae425581950b9e112a0bfcbdb0502278c4b889e7132e27740bf8a2e850309b44cf89a312d2269c16d8a2e824f0b4c03283a11bba164c2d3869502fa001c03b8127049f279413689a4824f328c093817f142603ac530412784de09c40938abc83eb14d42dd89fe83e30dcc7e541ef8d46189a093c12714b5068e1d080dc829712ec4dc40bf817e0bb2088cdbf0c2e370a083cb251d3d02be3da83ce81370a7424240998132378c1038dd4813307bc0f88e3a812b0ebc26540738aea0caa016c1f11979001e0d18007006601f40408e3b005a04ac0f881fd1baa0b8c6d3402d82560e1c0dd8da7005a0e8402c83531c6a34241df807304ae14fc71940338742037404a87f50742037404a814b0c1a001c0d1839f070e0794087820d0b4e1a5435285390066161c2b980af144d00ce29c8033052e0a8414e80991c76149404d835d09fa17c42a585450e9e2ee45dd8d631ba2374c39080d50c9209f439682e50f350266306842f0bda16ec50f40338132041c71d8f030f4a1d541af80331c7e10dc21e8d711a1238dc1ef8e38820f02641ae87511d8a3c0c71d409b86ba1d44762855f0156343204cc52f0a4a390204ac14b0c1a0e8415c80990502041c0878095012f1ed405440958742169c340867d0422155c809844700b20d4c80881110136025476683851dca11ac0cf8096820f0a040a583a101ba001c0d1838700b2093c0fa8da7020e00b2127c353035a0b4c36485931e3e1ed47a241079c7614cc01a84870e0a3b141a9855f1c6a04ac2a583bf1baa38cc0d686c9013615cc083824e8503001c684424f86a6))))) (q (q (q (ReplayFast.packedGroup 6 0x8044138daf078e0e2c28d81db055e000a06bc05106a607940d2843701ae076c6d987b70e1616b20d2c1b300420d441e78d2c81af10dc7f9846103b5014606b8485043a0a6402881a50c2e0f4c14d81cd071a07220d2c0510532087406b81b31e0a08341ab8e95071a379a028c299043a01440d980d714423c14106835306ae3a4473d8de30a9a069214cc21d01ae121414c829b051e0f4c71486171c490a661ca829907b90e5606b84850ede0e5470543dd843a035c2428e4f1ca6387c30b8395852a0f4a14cc299043b06cc01083cf1a11035e02881b31e0a0834010834706a20d4c1ab829705420a7410e8e3b1c6e38c47158a1f1ae2383470e8dd50a4a152c11986e301ae16d43c78df0843b0a7478281e506a6073410e81c905620e344e78e7b0e463b041ca41c983663c1410680211b9e375c1208233066637940e48dcc871b0144292854b0349087614e82970042382c70f824104660ccc71381c91bdd069615881a4839b00841ab8e151c96090411983331d26380c0e4c0550e2d06960d28f0503ca0084289834706a616d44e787230e4a3b0427f839503920874124822b1bf501460d98f05041a07941a8835306ae395c7358e6f1c5e376c2a48051071a0a5c71082b1139e1c3c0e6438d86a238bc7378e111ce6121430b83d305360e321e9c3851502252a1e6c387079706cc00d8013010d0e2e6d9838b1b7d0f1e1ab8dbd087210dc13d43c192420ee608580fa825f0d541ab894705ca122c244894d02da19ec278812e876f07e4708415f880606540af84e4876b35641da8d2c869f35541a78d2c876b0f1c69f438d86a20a6472142038a0e144c1018fbe869f0f1469f41b386de1d340d987ff04d209c402a88a085fb0c0c1998a3300d90a66532820f866601b2105c27f05860b0434282fc83671d3463b835106a60e340d98da30416386c1508d6d1c1a04cc08f882e841700841ab8e1506a238442e5843712222a047768cf483671d3463b835106a60e3410581e51c2200bc709804f06ae38540d985331c1a083c2e88d6d076a0abc07789130532386c21b823485330d44708853306ae385411a84870532105420b8703069e382a1dac01b0a1e23040f18055059a0f92105c8851c1a082c70b439f914a030c48e439d818622d21cdc493095e125c4b282e512b10e562a68628870b0d441ab837f9ace39cc6c384391d290dee2be879083fb145c28385130a1e0d4c1ab80fd023611dc3ca406d804a006c01080131066015444f87fb016607f4249806d120a06541bf84e50f1a1b741bd40c986aa0d5c4f0406d83fa01b44858375019223e20fecb5700aa0d441aa81fd19e10bde17b8a2886ff0fc41fe808911f10dee0fe80cc81130d4c1aa89f880db215432289bf00da24140c5869911ea12ec322802106a2004c1aa83570ff6029c20183c909d2132c3c4896b0c6e022446a406d91ea00841a8801306aa01b405386bc80db0dd447c88f500420d440098355081a029c47883c900da0ec448084bd17b223ea1bac35306aa164420583e686e712fc172436f86a20d4c5b7436b86aa0d5c46b896b12290d8675d86fe86bf061c49e88e91082252426b80b5064604fc1af8f471f290d7e1a9835701fe040446680ef12a10cb6490883701de230a195c3b112650c7e0b8833c84e70d544a1895d12c63f54498405584e60152176c84d01de218a173c31714c90b961aa835705cd0b8e20183f7127909ce13985070a26259c2c342738d663c4a097c12f097212cc4a4412f90c212ac435410384e6215a02ac593018623e41aa835711ea015446a896b12020ec45ab806d86aa34fa02ac055120a1fec06188f911ea0fdc036810312160b8c42a840d11e21ac447a87fb003600841a8801306a6029c5eb88fb0f7e20b4042806b0bb9040e03687fb018623e447a802100260d543188855014e061c25d830b0112350437783b10e6a1c04245890080db015448287fb018623e447a80c9121601b40c3885481931fec47a83f700420d44009835505c612fc261840d014e240447d88f107620d6c693406d89260c8c06188f907ee02d426b835306aa0d5c3188855027e0c2c4dc808904321bbc37a87350efa1b0c36e8a1101fa0324480870104be1244342847711fa040c08088bf105a073c326888300da23c202ac7fb018623e447a83f706aa0d5c0ca82e509260bb4480896b11aa0154485869909d21e2431b808910a901561ab835505da24044b588d50646136c17284930ff6065406188f911ea0fdc05a84d7065e1a9431c84c110aa1a4c24888fb027e05b40ba8055120e1a7427086e100ca03a4075812f105901564e485fd117e23f4081805509c90bde3b2878709c90bb617284930ff6065406188f911ea0fdc05a83b105da15f41e9875f0e661d943c6852107b90bb606188f911ea0ec417284930ff606541fb80b505da13a43c387650efa0f7433b86bf10a90bb634a8f1285cb1fec47a80210026029c06188f907ee0d541728901092e0ec46a042e586aa0d5c4b5848b0912235442a81770c723b4448582190e850b8e47a802100260d541ff80a70d222402061c59b06a60d5406183ee859717fc1bb428186a20d5c14042c58bfa2cea148c35306aa16441f742819d1e39b421b8e9c82170d4c1ab810b08e109e61a883571d1e39b421c8d8084e7207c1c3801b06a2) (q (ReplayFast.packedGroup 6 0x26a201ac179024201a434e81a500da06a4034802500263fa426380fb0069073620181950a821e3436e8a568353247c0be8860834b01a40988eff0f0e1df40d28a110352030c0e183051de50696034813102420d4c1ab891f0eea248407781a5118504c624a81308353048403489330eea0e340d2c2cf060a2d420bcc06902f224a40d283f102421a7c40b821d1f0d0696090869f00d2252424e8089127a28443c1874b1352205a0bcc9291292127402a88b302f2022449e86fd05c6205a0bcc055116600841708513045e24a424e835100260fc437e893d0812245c1ad80a90eed02662f985f50131048640c812112be24ac2018069129612a40ca84e50f1a1b7452b88b50186015449f82711f2104961aa8357099e1222090c92b00d2252c090840d12320d6c0d2412182420dd449f881907ee00841a88013014e34a2090c06912960d6c0fc891881f310dc6a840cf86aa0d5c7f34069835201a40928069125601a440c8121127e0ff40678055116a03e4421818d03520f844ac839b05ed04860348819019e015445a80b301f2210c044892b08120e6c48c806b02bd033e067806903520484092c27712bd04860348125073a24fc09083f1011104960348819016a0ef44af83fd02430c84198806901f2210c0d483e112b20d4c1ab86a116aa0fec07789530d1e21ba067c069061a21ba034c179077a0494034810b024206cc0ee880f00ca02040ca8541111e1e343c9826f0dba1d2c067833b01660732090c069021605e41de8125122604840d483e1129e1a744318141093617ac1ed4121880a203a034c12100d20fc41de812507d61f7c3c681950dba081420481b3106a01947a542058036004c042836f105d01a61a98351074a01a2090c25106a60d5c23880fd077a04940d485eb024101a61de835304a20d541ab89f30352081407781250d3a0f8400d8351002602141f583890f161e1c41787ff122a2304487890d0f7a1d9416a85f500d22efc30e8b491452186c29181ca87d72da42a087de84a30ef4092817903520f844a78355036609440448921126a0fd41f542518a26143c28385170f2a06441f88b690f1a1b741ca83f100ca10244078f4b126904960bc81a912a2042c420835306ae03bc46682d501fe0f844ab8817031a0944373838b02490946269825087d70ec473e43e78ffe100c4864299868201b20bcc17901f303e40d44179835205e41de8841004a006c01080130fbe0a64201883085331f7c1f0883f103e0e443c686dd0316159c52b830d05310f6e6cf8a80877b09dc0d443918d3a1e5a0bcc1a907c205e42f5810104ee04844ab42778bd60d441ab84c308a905e60d485eb020217cc26a835306aa0e441c5818507ce0c8434f82db0dd604940bc83030dce1ba439582510d4e130c1de866f0c5618ec3cd82770d8602c41ed83ef11be0c1c42f4277828209da1f3c96700d909464358251102e050410e86c2872306a42f58101024306441a8835703662a0422a806501d2124c0908f1907210f9605a80b310be030c42442778272050c42883d1179e09dc47f884c87c313041724185830a06343f143df814a0f765ee8cea8353141c0108513002601442c381a887a71a644d58647174d0f367f4806c85c70fc404482e2873b206449f80b307390f1e26a84d3129d0ede04281b2873f0ec4645421d816a02cc10e43958366006c0098084825f08ac2838513025d0e361a98357118a03bc49a438b80ca06ca1a3c35306ae17cc2fa82ec825f161c028812e8533015441241dd87e202240ee427b8d421a6c4b141dd901e0ff449a40f981f2077213cc0810e990946190832700aa22ca10ec93d018622ca100c0b501660e7a0fcc35106a610341d241dd8bd62a020e6c055115907261d887d0838309c40e041a9815a3efa097c2510892368a06ccce1046233d201ac35106ae04bc13c8435087e39aa001c1a9000601441a883571b4e38bc71b8e3f0a6600d42da84370ba61f4c3db870b01b207941e641a9800606a40e4829f1c5507260288da7047a38320d4c35706a2000c50f80511b4e38bc1a984271c763bc411a412f86a20d541ab8d7708ae35e46bf8d8108f610c4097400380a2000c413800303ca0144780805504da211a06cc5331751000e00181a900a20d4c6d18e1308a6385a001c1a9039206a4001805106a60d5c6de8db3139e1c8c7628ff31b7d000e15782b101b2000c02a40d980a200842898eaf045636441188dcc800706a400182cd066601441a98357039236f46df83c70716036429286e504f50726010851306ae14cc1188ba90e061c143908ec5039a3a4470280d90b6a07220e6c0210a260d4c1ab8ff30aba39e46fd84fd01b2072611682e104f906a60288021068e0d441a983571cae39ac6d780d90b6a07247088e6f046215242938df70aba06a43cf41c986a201441db8dae80070d4400181c9039a146c78082af00aa09b40fc81dd1c2107e61ab8e1483bb14bc2d881dc839b07242d8805106a20d5c40e852f039a0ac40f48dbd03bb273c39487b703b907360288d9103f2373a0e4c0030b96121444940d78bfe0b0a001c00306a239bc0f280030b62014429780d7086e174c3db870b175236fa06bc3571d21000e2d8805106a20d4c1ab800303ca035c73c8e6b08a636f2001c5cb04ee014424282a5060616c41a883531126) (ReplayFast.packedGroup 6 0x3e420afc35706aa25ac01a88510316032409c863902421a7427187890ec218dc1ab835512d6214400d835100263f045ab8cd907aa08ec0ac408f806e01a428b85070bda023a0adc06900420d4400983550152131c1a74157852202c401a87f7028706cc032815e824f0d541ab8e85077e3a22081c35706aa3a0207cc35106aa0d3a067c35106ae03e2056c0cf096a21ca04cc4a9093a255a01bc121006e1a7c034835706aa00d4470896b128e21840a084a5061a0704405403780d200dc4a6803511c2048402a806d11560c5c40581cd125e252201bc03700d200d4470864506ae0d544b589470946008400984cd02b500de034803511c2048434b857f06ae0d544b58947094618bc269809906a625240ab83910f0e1e243be87b303922a3c49983030622030c03688ab064e1e642c4831f07dd00d60348037006a2182047c4cf050100d604781210b9e145c2838069006a17b40108013015a356a047c037006a21ca01bc5170a0e01a401a85ed024200941a8801306ae033c04784cd02060c2c0938925123e127c01b83c0824f040c1858631006a01a404784cd019e145c28385ed024200840098127128e050c0adc0a706aa35041ba832a8287040c18581210d2e04fc0348949031628c2093c69706a20d5c2e78e971cea193c21c815b0f99040e01a8069011e133406785170a0e01a42f682811299033e06784bb096e2532067c9310972247a047c0cf0042004c1aa83570cf6023c24440cf819e122c0108013014e014467a8bdb0406346a067c0cf02da040c27841259a3a34441e28d1482070084009808f814e023a067c03500d200841a8801306aa133c092848b0c5619ec0b68103019e26fc05683c882070c0c183834300d9033e0908069125224c448f818b0e4d023e02882030612346a01ac03505ca124c064813906e60c8c090808f10d6216c3f1869d032a3c84201879307ca033c268835306ae293441b82ec819f023c01a87e306e621ac0ca81210d3a0b942498f210f261d2c40f869d0285023e0108035002603240bb813906e60c8c09080250036023c067892910061a740c58a1504021e4c3a58103024e20c40a1c341135201b2093c4d106a60d5c526832c82070d4c1aa83f107fa0fa448e40cf806a0b9424980c902ee0dcc170812100d2040c067869d0522049a067c035019205b4067806d0d5227d2093c35f102d040e09081030d3e0a62081c34100da033e183803505ca124c064813906e607040be8816811f00d41728493019205dc0ba813906e60c8c09080691292247c405808f0d3a062c36d84030f86138418386e1024e019403680e9145620e201ac03502f2033c081814300d2103448f835306ae24341ca810b141a24820a1c103006a0dd448e4103820605e40678035068a008400980a7081a0dd4252806906a20d5c0368307028608740d2890f126a0d6c2098d2a834b129450887830df21bca0a1c4a5028624cc4dd880a820705e40348103093a2182081c0cf07e205e401a81570206015442486fd06ea217a0abc06910c1040e090869f019e05e401a80690206042c43187b90f061d2c4d487e282070094010801301f6040c1c283050cce02a468d410382ae0ec442f84070205055e1a8835506ae398474184391af5033e0bc80350d4e01a4010801306a60d540ab86b509e601b40b8819b014e0fa40d480cf10c2217c3f1849d07620fdc73f40cf8d6a01a425280cf101624cc1fb8d4a819f01b418384a50242145c28385130a1e08740d28795019e20d20d2c69f034906a6090869f00d2009400d80210026247c42d883109420c1c0d2c2db0c49055e01a8179028618cc3538121092607e40ab885b06ea24740d288a50b1602ec0ee806d03520c2410d82ef0e721c6c52085a483bb050c31984d30646009400d802100260d4c1ab869f03120c1c117892101de042c46187d51061069642d80550d3e0c1c0e0880282af04840ab80550d3e030c19781f9092600d40bc84d900d2145c010835100260d542c980a70d7a19a44f682d3034a217c3f183f7016a3e1a0d2c2e10042144c116812100aa1a7c19880c30a2e143c0c48307043a0694305874908460b647cf89a90fcd055e249803502f2055c4248375115228443c186f9040a1bcc0364157892600d40bc832302420d441aa8157068e0dd442f858b0efe1a7c0ee806c82af07e4249803502f2050c269832302420814036869f03120c1c1ba821d045e24d4508858b0dfa02ec3c1877f07e61bec37c874b0bde244c0ab84230c9a07f2117c69f028618cc26983230be61ee43c1873f0e961cf43ce8339049a0bba10ec06d060e0624090869f02860d4c1ab80ef02160fec19b87490dee1cfc0ab8a1101d620d2102c35106aa07765ab81dc83f3124c01a817900d2247c4308375126628443c186f903f222ac37e83f7101507e6379805481330484034835306ae02620eec6bd035319a449740f99a5203e46a341a5860e18cc1a883570dee1cfc77b847d01d210ec6ba417980d2251c01a82e1024200842898351002608b40bc840d102602a448a892506b6336410d88af19de09c402a417986ea24e41a8835306aa219c09f8309124a2d5c25b86bd140e34e40bc831b00da1a7c0e0881282f30d441ab8d11086e346201ac121006a255c492869d1026100c0ca81cd09d622bc3c980550e96))) (q (ReplayFast.packedGroup 6 0x6ac0d681f281870c14186884e81130c4c0ce406980d206b40d787ca80d30224034889d0196033c3f4819301861db445840c39146033c12b80cb01860394077866919e6007c28a8011081a102c4db83bb19e103be12b80c881cb1fa412b80cb00d222740d581af116e28b47c18239016a102c45340cf80d2033c44e40cb84ae032a067c2710fd1032e45180c9019622c420187e88197030c51686690d4a3d52064c1ab0ee5030e04480ad84ae023e0d581af19da32c41188cd6811301a444e8305061e226c02888b680db020c326808680d301a4223887480d301a444b8fe910460b440d5801f035e00441ef4069836206b416182c10cfa119a010c14d004101460d881af0632393201bc6550ce2194a01ac59d0b3e16e2012c40b0b4500860d881af0c860c0200dc189030e1fe2009c18b0962100c2704003800601440f28025006a18341a883531b4e38bc71884531c75000e001801b006e143c0f0805103d9000e1e58037071621e43f38025006a1834010835100260d4c1aa808f111e014400183a51f4e02a439788870dbe0fc41a782031976032c11e8d1a80ab1d1c19a4037859600d2012c037004a0d441a98744806f00dc01a806900aa01b438a87df04d22092034c03505fa00dc010801300d209c405487df0336262468d8051040501a60e180c3004a0e1c0448034804b032401b802500d220ba044c40f138d01a63ff83cd04e206cc032803500d2245c0cd8989006a141c010851306a2004c1aa890d01520ed45f7848480d31ffc0c980690d4213ac044878d121e1b7406187811141009613c8037006a1214012801b0a0e0084289835100260d5441880a90159032601a801b0a0e008428983510a1e004c1aa805106ee12142ff81e10152209c44380ad876a2fbc1a740998d561882047c2c50069022605a83fd14362e9a01bc03702320084289822d011206cc770809900aa3e7c16687ef04e2023a04cc11903663b8404c806d006a1abc00d850f00a223cc2e640a78436334204cc0890386023e02880350c1a0d441a98518811304640f282d71dc23c1402a8f0103e500de047801b0a1e00dc166808905ae21e41ab835512d6232c04c81e300a2084204cc119006a006c009835306aa030c462859312f60264162838b081a2324460808511860dc41cf40998fde233401a8709118604c40a1408f811e026401a80e502f60a444034099811e00d42ff803705ae02243f3809906ae0d544b58813006a17fc33c827f01ae073c07280fd06ae0d544b5835301de0f1c0c780ad1166258c4358267014d02b601a85ff0cf209ec07280fd031e0c841b480ad0a523c841fa8499126102b601a827f01ae073c07281750f261d2c010851304560be4181871104ce2122047c0350232023c13f80d7039e3b840d9408f811e00dc01a827f01ae06f42ff8679015a09ec0648ba70f0e1bc406783d31171033e1358254819300d42ff867904f609fc06b81bd066222cc2bb896304aa1bc43a089aa815b00d42ff80998d5a189a047c089006e0b5c04c803500420d4c1aa80e504fe05d40bd80d7015a023c1f740ad806a039407e85ff0cf20d5c1aa896b06a603bc1e3818f115224e44a1826b10be029e19081410441026601a80c31116073c13f80d6811300dc1668089006a141c28985930b8a28ec2c340898112029c05880350042144c1a98355016602d445480e504fe0262053c0b105221fac05d8806813305d41f786871e75023e343877b0601022644c80b30fdd01a620283e6806f015401b80210a2604ba01bc2e700d900d601b8025003600840098089021620c41a98357011203bc01b812100d2247c01a88c31006061442d84d3064a03fc16a820101d6048a044c08f006e01a4044891e811f00840098357014e354a01ac037006a0d541ab88db12d62492044cead006e00d41aa835712d6236a01bc035024201a428b80250a0e0d44009835306aa0d5c01b808f07e2022404c85ed019202b423c896b11de237c2e783f31cb60dac1df81270c9a10e407d8d7c815b00dc04785170a0e01a404c85ed015a133401083510026033c1df80a71a5d03260348037013202b428b85070bda023c1f88089006a04841a8835506ae03e44b584c504e6033c2e783bf1ce9026604783f1011200d4034835506ae026406480f912d6131a07cc8e907ea237a064c099011e00dc034851706a20d541ab80c901f22d5c3ec8d3d13da10dc6a240f986aa0d4472f80c9811e0fc41b98099011200dc0348517004a0d44009835306aa0d5c1df8b570fb2349469589ed07b234cc49c843b082632841dc893481330264047802106a2004c1aa80a71a820efc6974099806e124c254849d01920b944ab408f806e01a404c808e819f0d441aa83571cc23a0c21b8e86813302641aa8e7d06a20d540818e5f081a00dc1ad803506d6006c00984131226042c1db4099806a026401b80690a2e0d441a980f916ae055c0ad89ed0762033c20689bd06d5056e1ba803700d2145c1a8835302ae27b4067840d137a243a0abc35106aa0ed207cc0210026029c07c40c9806e01a424984b7047d026601b8069011f023c249809905ca02b2047c037006a04841aa835702b625ac474869d09c61e243c686370dba023c0ab80c911be214409c818b02be3e540ac86e1105610e4221810b11c61fdc1a08161041e) (q (ReplayFast.packedGroup 6 0x29407580bb01de008c065802501f21d22012c0470606260c38883350d3e239c47580d7004a0b3441440f980d202cc36f80f88197007c00880a501de032a075c0bb01de01a40598327036206b40d7808f11a6086c0668b7b19a6330c0b582b701fa0b0445e40bb8326061c4294021814e00840c388708043029c0778089017623b4010887100d202cc07580f9818e01945d940eb92b621c40a0804706061b6431b80f902b102ee05380ef017604fc43840bb80d2086c05980cd13a601a419381b1035a05ac07e80bb0582234205dc1ad035e02ec067c2b3056e372a066c0690436011c181871d0e76094c33b8f628177011c1818069064e06c40d681af05d2372439d80ad82d60ad46f640a78c8a0322044c089014e02b444a4089908a04c443b80a7112a042c02380690362007c0d681af00220294044831510f6086c6698cc305623352053c10b00d2007c0d7801100a221ec05280a6815b208442287e5031a02b4085806901660c9c02389d301120c542f3887a81131914023887f063a02240108890816b01a43f281bf0fd901b62c884090b4d008e0668069017602cc036801f0022033c02880a50046217447b88dd030e086c122801f0a2a06bc1dd891b07863372011c01f002202ec036802300320fdc46c883300d202ec134806d07fa0fc40c98047060601a405a821b0ce213e438c87371ec63d0c09f886509de21a2067c0bb00da033c42e83f710b1033e05d806d019e040c4a040cf819a02ec03680470046006400f8011019e0fdc419831d00d209ac01080891245033e05d806911ee09ac023831d004221744a088f7011224da066c0470636032205dc04700d2033440d80bb0fc20c543f98481068a205205dc7e100361fe406787e1019a206c34d8069100a02ec03689d3008e0c0c193801f0a2a0eec40083f507e620543fe864d0fba03ac40484bd102204bc0a087830df21d2c37d815302360cda075c2571002124c3f0881b0a12004421780eb06da13343ec80210afa03fc3f940cf900a01b41f8880107ea274440a40cd900a01b41f880cd101210a440a83f510010336402806d07e2011c0118509003e1454008842f077620041b683f507e620543fe83ff0c9a1f8412b80fb10221f7407584b70fb20ec43348d7a816b011c18180690246086c23f833880db01a40e180b3019e01b40238303024202d40e480cd10a507260ca8047060601a40e4826914ae1b743c6874713d61c4448488d30c7616a205ac047060624ec47389030042255405a89268243070c067806d008e01a40e688e710d2008418b818714ae25544b086d90282048431b89ac839b007c00880a500d2070c0678047060606ac0d78195039a213c1348021062e2194438837b148907360ca804700d2072452b86dd0f1a27ac0e6831b11d907360238021062e256a0e4c195008e0c0c034836114ad070e067806d008e1f8440a87f30042204424d8315008e0c0c0918f290ff1033e0368069019e03bc3f088150902048c4b3881a81df09a403440cf803e004405280ca819b1a8479740cb80d206bc053406d819206bc0d5806d003e0044052823900da007c00880a50d62011c03481b10046006428a81af0afa196c33483bb09e61ad41ff818302da0c04065891b10661fc446c40cb80d2032c40287f30fe21fe2065c047060601a40d78cdf0436237446980b511c901b603680ef081a1ac40238019035606b4008866904262c54042406d821601a406780b300da011c06588451112061c06686d70de213e410d831910f5033e03680ce8193007c00880a5145a0322030c061072d0706050857b045502d605a827103263cbc1d880cd0ce63e0436b41b3832a1c9a0d4c3010302096478e41a584e226620cec0c500021b543d381978aca13dc2b1418f8a9e262a001c0030525062e00182b8807b000c01e418580063eaa0bec003130d05e6001898c82eb000c2fc40f1800603c20b0c00306cd0416001810482bf000c7e5415b800616620abc0031e1105360018e44828f000c3094143800618d2013c003004d04e6001851c826306c40d68de0825f128c0e440d18aa60342093c1970ca1043608685e880eb051c03a410b907a01a205fc595017d0306001824900d20302080cb990f4503fe185862c81cb065427040c38d320f8a056c1b1035a03fc0808877023a2232023c0ad036206bc0728e4d0216011c0618852821702b418481b1035e039472680470186234a023c92f008d023e469813f10a5011e04780470356007c00880ad046e0294656408f808e08cc118810a808f011c0d881af01ca3934034801f002202943f9826919a1011e034801f00220294093808f10a621a43f0804710da073442c408f8612023a093c1b1035e0394726806904ce030c6f4412380d2099c13487f88243048c25981208247219424c88688243129c4aa40e584ae023c0728a65061e0c4c42940e5903601a4532890904ce06bc072897f11d903965328909032601a40598267064e06c400f81ad035e004401082f901ca256c09c88d1014a21c4269830d199233f415882b7043e0cd206bc8bb01ae23aa085c069035606b40d78da11b2e092c6c740d7836206b406b410387ee24b207cc4a5125903960d881ad035e0bec17c86851795033e06587e480db0064008806c808f06c40d5804705460a942f289de8197) (ReplayFast.packedGroup 6 0x3dc0fb84cf0ae60492053c0ab037a04340538001037202840e58009008e0d940a082a1006a058c64f8583023e17b42378154800302ac08681b90142072c023801b038a160c00040a18e2e15d41148015013e161c08e80a0819f04340dc81bd0012011c11981870b0602b40e2810f06ca048c05081cb01da3392050c5830e2e08a400a809f01922f3c2aa81e2805702ac01580759a3609046ac4031820605140b0402b94ca07440e9810d036e06e410680ab037a00241c38047005600c42c9840d0812167c05089b504c2072c0bb817102f602f4060810500ea043468f80e1014d01d602381570286033c06b80c700ea19bc07380f5098d038608680f70ae20ebc04a8d1d0766047c64f82a1052a03846918cfd01f716c40854031839e092408681b9015606f40b585750ade072c07d85a68057074c08681b7015606f40048047046600ac2c9840d081226d468480a104c233940bb80c10062055c05680cf1cba29cc076c61719d100c607b857105fe0ebc04a876b0062338a050c59f0812164c0e981b9041a06f4004804704b215d4001858702c6031c0a1866f054e11b422881a4805704340dc816b0aea072c08480a08003011c08681b9003629941b2810f0b4e19f40f280ab037a0e1c0538d17028203141508297193e33f408f802b01aa055400083a708de3d3c36586d10bda03ec3908edb0b56099c13e80ed0902279a0c3c18704e209a457b831314cd03ee02381b9003603740f283871a3e029c68b80c508020464237819d0002050436586cf052e07d4390871f19fa34644e782cf04e90286023810d0372006c08785a714ca08341198333030e028462380c519bd02860e881d30d6219ec02381b90036037453282590316040c050809f1ec21dac539896f07fa2f7c07d81f50312124425684c91a95062e0c98160830f062c0c341cd9a02090468741418282347a070c10d054203846918d1d086634620e5cd01046633520c9c543028b05140c941c9835a04320e1c11f1b0906fe20082db05aa06d61348ad4836306f400480c7057e01f409c41af837a002480885571e0e3b94216860900fa171a0a3c14704e209a457441ad8082011c0d08096835733ec0e081a9961e34820d2cf0707510686037815b821e107c0ad4193844a023e02381b9011d063e4f482711651063600b817c8087010c2c9809683030604136826f030d06260c4830f061a2a2a0c5c30f0369062659b831314f5061e4c2831313cd02be2c980ae8303294c186830f14c505e60cf80b282d704242c3415182a209b413789d682c714d40918586821b02ac086415984b6266a091c5850d4a00d432b812282a714dc2c34151834a2aca067c65d019d01c64b9833c809b01342a58209005e1494038414793b2099c4d840718396157c13480708283185c691413185d609c413389ae825f007c30f41298d5618ec2c28175016a163c0bc4123817204e2090c377090a14d40ba411d808e1a1c037814d05121d6a08dca65153104365ed8d1a81c7038c08b410b8c2e076c10387b11d8a065a07bc1b90b0d03ce07980f70181040e11181491eda098207fc52302a103f629285490ab503ee2ef818a81f3196c2c340ef8bfe1882012c0250351014e012805281d700940c74035804a00d203ec02500f9036e012844e81af00942df40cf804a16e202fc02500bd033601289c88197009409440c9804a0d8a063c0250b8102ee01281468173009475c40b7804a036a05ac0250d2502ce0128180815b1a942f081ef0d0a17ec0bc866c80c30094030838080632a3401840a79992083462540a585e209fc325408f8c7e04e2045c61702a10226500826f159d01562088a7680a30f5c0f0403180622a2424c8a848063126c2598b42804b02ac5c8402397a6073c14181b7037204340ad8184804312bc1a4401f8bc6176409c401b92f6107c0a6401982c6022a008c0c900420794085801b004207940348019035606b40d7801100a2213c10d8dc71b2a06fc0f580311095006e01081e5008e0c0c0d5801f035a004418d80510216029400d8023027e023c3f980251f6a331436e81e900a9008e01081e500d200640d581ad035e0044028810b00461fcc10d8dc71b2a02d40f580318262020c6374023808e0c6c02880230dbe009603480b3003e0044052802103ca042c0d581ad1f6a031c0f58cc48047007c00880a5004207940858047060601a40d581ad0e92008c0598fb5019a331446981e90669008e3a4873b004207940858047060601a43fc80250fe50086023830300d2029c010881b063601443fc87f30fc2062409f812300461cec3a480259df63d8a011c6f703420084053881b008e1f840d781ab03620c0c3ed801f0022029418d87f9031201a402887f3043604fc01180b9016e32ac669815301d200c406a883b0d6e339c381852c8047008402380a710361f8402887f3027e0c6c09180cd00d2086c3fc8189064e06c40d681af00461fb40128dc9178602b2012c069064e06b40d78025019e05aa012c1ad035e2edc1588bc68047008402380a710361f8402887f3027e0c6c09180cd0ff206240348327036206b408e82c1101a03f426a816a804301a40598023008e0c0c00f801100420c6c02880a5017603ac012884f01121a9479789fb0489022634f8a3b10d90096044804700420c6c028801f0022)))) (q (q (ReplayFast.packedGroup 6 0x9c40508a3f0afe28e206cc21701a706e415540d185563c4a063c9e3138627945c98970818314dc15540b7816e06444b840b793b6278c4ec81c713cd02c62c980b101671ac420685a68163003c2c9832f033e02cc1d483ad0812167c06880b4814f0d3c08040a5849201a410681a104bd022e14583010c8204e203bcd2d1a12332c6ad8cff1aae14ac045402f890a041c017807681432ff4628409f8c2e3a6a04bcca50c2e329a04ac443088239b2049c6070c0604e2047cae5010a150c01c8b96803b0c64330832f001e09642a180cb003a036c41d40878552029403ac28d003a150a02ecd571a6a0e3c6a44057870e3b1c3b38b62809f0cbc12c800f0a8602cc00e8116808f09641248069065e088c0528027033e02dc1544045825600a4088404181b232ea014c2351a59003e179809f0a85000600780750002003c08680290eb201bc5028a98806b2b0c5b74001801e04340148ac30002011c01a8045168a010478987630d6605445b7805d0a021d640534045806a003c08680291586000402b8f130d660724625809302a100d60078001006a0d72020c03b037601bc0c28017010d00d6000810d00ae003c78986b30b2604340148ac3008a00d40208096808b00a40008150801f04340148e67001a1fd47778ac3009e003c38b80a704660282007ca65009e043401487f515860af42c9832f009e04340148e67008a1fd47778ac3008e0134007825f0ec601cc2ba81811e82082c09482dc801f04340148e67008a003c29c80c70301013e014800114ca054201ac2411a6231541cc8d5e806305c40bd80f3025900a60558d1b0052090460340298156346c055823319c2043401a80290372000402387170aea027c1148ae51fba00c4090836501c60a5c07a4031815600a40868717013e00d40008ae51ff215d4114808f1fba00c40c386a50c76012407589bc806b02ac0148001021a013c5328131012a000401a8130809f02ac018804f00020254086404f806202ac08681b7000208cc0278c4719ca0e644db8cd8809f00a4027810c812b02546254035821a090462a80351abd029e0498c4a8143311c66c839919c9013e0dc80a1042900c6014800114ca04c2014c10d03720004023815b005200c45a280dd067e1682018c029008e04340dc815b000208340e981d1039233ec12c80311c7a013c5028049189600040d48093031d025602480939a3e0e64688404f821a00a40e48cfb04b2074c0e88031041a011c0dc815b0002090462a8d5f140a119401ac399009234c2017c1c3193100a60148047021a06e40ad826304be05dc03981b7030a0a142ba80f4805304340d681b703720004023820d03a6073c0e88a65006a3b44763817702e202f4060805d016204140698095136e312c0e58a650002011c5b780290c1a01c42b980df19ae344c68f8d111a2a069c02780fd005e024c35d4029880209c40148a36812b08cc1c98464806b043400081d3008e06e42ba8071009200d2038c6ab003e01560ba8620806b011c08681b903a6096400185ab03a200c42ba8001041a06b40ad832f00aa07142cf803501ae161c0a1846d08322dbc6808d1f1a4634440388d1880ab15d402a81c480e310dc08540558b3e15d45328001008e11942c3814308da10645b7404d8cfe3432000c04d0156043402a8ac31532000404a803b037601bc5024001809a02ac0868055158600041c38e670fea0034053404d800201c4086800100aa1f2c3b1859302ee0274026803b0fea05f40dd8f130a0619ec7e489b2809b000402a810d01561f2c3b1809d02ee0cbc5618387008e025429c8e670a8615d4022863f027203b413f8f410b0e04a416e8c49198e34340268d0281c71d7471540ad8c2e03fa053c717014e02b204ac001070e0254056cc4b015a332202aca6500a902c617f8641011d02b668f804d1a21029e1198cc319ca311c0268cd8812b090462a8d5f199e01346984055800202b410a805501ba029c1d18187015606ac0a34055800208540408065015a04340db804700462d145c48cfb039a03745ca80a70ec6164c78983f1074602c406085c50d2a19ec00283af012a10041e48271165e015407240ad815a046a06ac1550036043c1b285a705b60b5433e82c301a902b60008215010201ec08681b9008e3fe42ba80f10e2e08a43b4809f041618fc047814d020603dc023863f029a02b406481c50c0a1034071817881e306dc0238593030a26cc14280f08237046c0558d1a823708cc0558ce0820715d438b8073013e03d61e8858681e306dc02387cb0ec606140398177028a03b61e883d681bf0d2c1a68e4681ab06d420040c5835e0ea2048cbdf018a314c30b8c568003000408d8a65000202ac023809119f6073406e80e108120604002810d1586347c690820701d902460008593021a2b0c05583870a72399c3fa800b001e0114063818100a2076429c8d1f1a02312c6888c9f0a4a047c0ff8d1901e20a5c06f85bb19fa39a406a842f012103c66808c9f023e347c1048047054e05040d8819d0b3e345a063c593037a0024023858302121a940b182a7018e04e42aa81d90192036a076cb0f02b1038635280cf8b4201bc087802b829a175c30f4001815600ac0008a65014e061c68d40a7808e1a9407885a08003299401581470156033c000840d021a011c05380ad0e12) (q (ReplayFast.packedGroup 6 0xa3c789867b06010016002800d002600dc04d80008027043c5024005801a0004789867d0d4a02ac016802f00260012017c5930002098c0b8817b03463efa002c0050156003476a8fbe805b0014055800d1e261aac33e8593000600b47cd800d015600147758fbe805b164c197800105ba1de476a803b16be098c0b8805280270c741788f4e800b00b40068f130cfa164c7cd8003003a00b40068f130d4a02ac358867d01ba00dc561800502a2004c8038419005e0f22002c003006e2b0c0068f130d4a007401680ab0d6219f406e8409075200141e48f07005f045416440138006004a016c0ab001a3c4c3558593000600b40178003006e2b0c364803916de0542023c04f04da09bc4f3403980061b2401b8ac3075100de0068b7e805f00c4131402d81ba0b743bc8ac3009a05442048005175a00760b9815880273efc56189bc801f164c1248069065e1aac0ba80b4801b00042ba8003001a0c64330865b0a8600541248069065e164c2c2802f136500362ba821900060cbc00083030b0e0f5c2c985390a6a003c18a83450d663d942a189b30fae0fc400680150b86020c07781fb1f8a060c009801d1346297c564814b155d007600e8f390c5618c405a8a59057e00da00eca5d0e862ab2009c0010606298c55889a701122b2c568813f0559003e00981190aea161c29a85390a3e000406083d7001e15f410c800306060c7405582f1003a0fc401c802d04da09bc4f38985006e278a016c04f005a05fa01cc003065e10340cd840b00c20542016c001060600b4138897d006f11d4143402d8d3200041818ab5132e296c25d86db13d604ec14387890e261d843d9824707aa00dc2218ff4803b000418e82f10156004c2ba85870a6a14e428f85930182000c2d386950cfa1aac3588f4f007200b4364801c80730464027817f007209c44be824f13260b3c5b94039815600041818ab5132e296c55f84030db62f7c09d8cb9050e037c7fa4033809e0004181817f006609c4093899b1eba2652019cab5132e2aac25781951d4d00862c9800300020c0c2d38f610d561ac4010802984da09bc014402180020c0c027817f0226008413889690ada093a010cab5132e2aac06c8ab6802715d42c385350a72164c0008003063a0bc41118013008e020c01c82a8802715d42c3853903f600cc2cf83f100020c7417a80ab0aea161c29c851f0b2603041eb800f0afa0864001832f0606013c009817f081a102c0a88005004209c43b8869b12fa012c4d08f3509da018603089bc804305440558997142e01ac628401381560004181869900422ad44cb888110fa296c50b86db13d6059c09d813d050e1e240098eab0e26019c35b8463048d0086000830304e2021c4b4899b019a00841668992806702ac2ba85870a6a14e42c980c10006169c35586b1010a00cc00e4085800607ec055804f02fe021c4cb8a17157e02140488168810f00041818271049e25f44b482c713350216055800106062ad44cb8a5b142e2afc201809102ca32e411a8d28809f2b0413889a6805f02d405c809303c100761d289bd02a1000e0018ed102e23f14000801d005e3c4c352831c805f000c76881711d8e000404280870102013c08486a50cd200ba043c0030f9602140528ed100b602f404384730081021e03f80a90081021600187cb03a63b4402d80bd02f605dc2c9824900d20cbc0008bf9009e1a940ab80ab01ae01d40738161008101e61c98231197a2e1462240758536085a027c001003a0c72014c9e713c6272c31880b6803b000c76880bd003a00a40528b648053000c7688177003a3c4c33d830117f2000200ec0030f96074c768805b017a05dc12480690002007400180238156010200ec539051e022c0b040038052259c124806900521a9478985850aea164c19780010cb602d4049802300ea26cc10681d1000600742a1800d0109000e2c9832f00521a947898585049201a42ba80751366074c75880030002196c23681d1004602d404980810162013a03ac001063200a2017c4f1081d00a60118593005e3fa4502802900ea2b942a14075805e0c54000404780160632014c593005e281435980d10a72084401787850046000435980d10a02164c502857504b214e403f808d00f60e1c0a98fe903ca0c5402385430b6610bc014402f804600bc1068b45037201d404082ab06b101de7398e2f1c4239bc0568dda80eb0004011802f0076083412480690b26061400b8085011a0e1c14e828f00ea03741d1807680eb034c017c02f004602bc7df402f8002003c5e980230b260cbc01780790422074c12c80cb0556011e2828535010d00be000802f004615d42c3853504220744047402f805e008c03f808d1f7d00a60148cba805f00bc011807f0b2602cc040807b00022f4c10881d30556141429a82a9008e01d2017c0230422074c000807f0b2602cc040807b053e011c18e4023842e008c4b38593005e2812011c001042e008c05380db000102c6059819e814f1a9478985390aea09240348593065e196c05a81750cca19a4007829b0632085471e8eb102ba074c0e8848f0006035c236845903ee02c420c8b6f014d037e0ca81b30cea0fb2011c001042e008c06dc29b026503660ca8bf2805f14e41554023842e06e406886ab049201a4000821700460a740db829b01b202346848401005e) (ReplayFast.packedGroup 6 0x3d9400a40138002001404d810f0a72083400380171fd23f141a28012802f000404d829d0006005600b8364802700640b880590b0e103c2b983ee801b3fe45bc8231175d002e2bc800c80133d9c02040078012001c00880128013043c0038003000228141b280ab1a12355c7df8617053a356a003c0030002001c0058a99062e3d9c05580090009002e0058001000e199400885850b0605d404c400b800a020400080070636043c00080070cb619840088003001616142c1801f007e0082005c10f0002001c32d86650cd21984008800500ca000c181836502aa16142c180b30b4e00bc1f883a30d3a2da45a4856d149e00fc3c580e9016a1ef422f85ef0126186c04a8b12800f001c35580050006000401483d70b3a005454c87f51e7a002a00ac07b0596006a003c0050006000400a831501563d9c00380098fea0102003c0030002005418a8f67000e167c360816f02da02ac198832907ae001408780b3070e01ec00e8009041a0a3c07b82c10a2215c42b9807d0c163d4426583f91aa900260f28003042200241ee81e3032e0abc3d386c705bd0076002807b00fe000c0008015062a3d9c003859f0d8205c40b7816d01561f5c19483d707420e8c08780b300220104106829b053a0a3c07b801d058214442b8857300fa182c0518f5108e2009c265842100460ecc685809f1ab5008e1c38d091ab601dc1a782d508862c6a00ac00300020d940558015053a005e0128d08802b043c0598007000a000c54c8365015600fc0f28147074600441c38211008207042ba82ab069e058c1be804480170c540558014800f000c0878f6506ca02cc0178005153202040aa857d002200040a380070156002c1068539051e0354684400b80020c0c00b83dd1e9a172c16d84030186279a003c005000e002a00fc155037e0d9200dc48503c60a74108400b81820e92002c00b000a1a942d0810f00de0044015400b800a004400580138d5600f42d0806f0b1a01c2005c0010022002c002810f140a168433e867b00062a64009801b042a075418e8bf9036e057c0a483008037000c00280dd07e2043c50285a10d622a6410a81bd0036000403a8132803700bc1b28001060605542b68b93036a031a009c001001600140878a0500062a6403a8c05026602840aa400b800a004400586ab007a16842c6801f0d56001430f85a08017000c002810f140a085c54c40058016000c000800506362a62005c00100160a7400585350556008a005c485000200b40028003002604d454c86b306520004360819907ae02ac00d829b0a720124733858700162dbc03e838308d20dfc22d80a1026d004e0008013005b14d4155829d0045004e002801b1586043c0598003000a2a6435986c1003614e42c385730ae205b41eb8511065201f40b78001051e399c00581df0582182c7a8829b0752043c05986b30d82132c0cc838708d20dfc009401b8006001454c80ab04ca000418a8f67002f2704004861707b900560398040801f03ac1c1860102ad00160028fe90d66000c0008bf900ea085410b8345063603dc14e86c1005a15bc2b8857302da05c400a8387001e07dc2178709002e11141134017891e004e0558d091ab6328c00983f900620eca00ac40f07de40442168418801f001435982170a720854001806d0189003617a8228801332f41188ce4800b00440018001042a06f400482170a72003c352865b0b0602e4038810f016a024c002813100920032002c003000208540de8009001e1a9432d80b90022160c10b853900e2043c05a809303c6005c00a815701ae19a418c807500da02cc1218489029e0014099819e801f085c0db82150006006c09889b716de003c808401b842e14e4000829d042a01d405580030036167c20481af075207dc384846f06ca055400e8d091ab600c608f863c8037085c0db8539000208545fc80110006006c08785a70cfa03dc1d580632022057c21680bf1e0d00be54a8271139900a601485a6805b1acc7b28029938a19aa012c3791aad007604b8c9c8027388c74e8e9b01f638e2007c00117f2085421681d503ae0e0c5b7400d80062dbc8088214800b02e402f4003800600340028ed1017a003c3fa83cf0081003e0028ed1017a05ec0b887cb001a00041e78afd03463baa006c00d000a3b1c0018593001e05441a2840f1ec9003e0028ec7001a1f2c3b38003006a00143e58ec7001a1d9c02b804300f10036002800d13fa3b42006c0051da2003401480030b2602cc00280131e261a9402380dd003a15fc7688177001a3b1c0074013800a3b440068001004a004c014c17101e63b3a012c593049201a419785830d4a161432d8021812602d2009c57d000a3b440bd817102ee00343e581d90b2602cc7638003065e003c2d3867b004209fc012400f808e004c000830307e20074007827f05760c043158f38802705fc136826f13c5003e0008303005200ca006c00d000a00c4768400d800a0034007824900d21b140b8825d04c215442cb812e801f00040018005001a043c12f826100b60c6c0288a04801b001400180010f963b4402d81e10a02142c00686ab001e03e4789400d800a000c3e58ed100b607842aa850d0a020004006831d000a1f2c1248069065e0004070865b0175003600182dd000a1f2c768805b03c215540bb85930002032405583dd00a2))) (q (ReplayFast.packedGroup 2 0x26c18d8014801f0164352800f0169002e001800100163efc14e809b1a12043c502802506c9002e01f8011000e00140018001002601040e0800b0e2e15d4572809d1fd204c4090810f002e017476687670421005e00180071fd204c4002859f0f9202d44de81e701d613d2009c00300020a7404d810f0026) (q (ReplayFast.packedGroup 1 0x6055801100161a94067800b0d4a004400380050006000433285850cb6160c7fe8013001a0154087800f137a04c418b80088027002c00086650006) (ReplayFast.packedGroup 0 0x202ac67a4001800a0004003800303e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22743 : (runProg 6 (evenMask 217) (s22743,get4 s22743 0) p22743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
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
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h44 h72 h78 h86 h88 h90 h92 h102 h108 h116 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4014 u72 72) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R Z4900 u72 72),Z985,Z985⟩,⟨Z2043,(R (R (R Z6475 u44 44) u92 92) u108 108),Z2043,Z2043⟩,⟨(R u127 Z3056 127),(R Z7471 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z187,Z4211,Z187,Z187⟩,⟨(R u90 Z1264 90),(R Z5146 u78 78),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2321,Z6841,Z2321,Z2321⟩,⟨(R u127 Z3251 127),(R (R Z7803 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4536,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z5484,Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R (R Z6971 u6 6) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨(R u79 Z757 79),(R (R Z4755 u72 72) u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R (R Z6054 u6 6) u92 92),Z1814,Z1814⟩,⟨(R Z2774 u56 56),(R (R Z7163 u44 44) u108 108),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1032 22),Z4958,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2113,Z6578,Z2113,Z2113⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7592 u44 44) u108 108),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4332,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),Z5221,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2355,(R Z6891 u6 6),Z2355,Z2355⟩,⟨(R u63 Z3274 63),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4600 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5655,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6990 u6 6),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3553⟩,⟨⟨Z811,(R Z4779 u72 72),Z811,Z811⟩,⟨Z1851,Z6134,Z1851,Z1851⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R Z7204 u88 88),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1091 22),(R Z5012 u102 102),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2155,(R Z6706 u116 116),Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4432,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u92 92),Z5267,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2380,(R Z6916 u6 6),Z2380,Z2380⟩,Z3324⟩,⟨⟨(R u15 Z622 15),Z4646,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u92 92),Z5764,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2593 u116 116),(R Z7012 u6 6),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3614⟩,⟨⟨Z925,(R Z4826 u72 72),Z925,Z925⟩,⟨Z1926,Z6298,Z1926,Z1926⟩,⟨(R u113 Z2953 113),(R (R Z7285 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4164 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),(R Z5071 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z6749,Z2189,Z2189⟩,⟨Z3218,Z7744,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z441 65),Z4488,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨Z2454,(R (R (R Z6941 u6 6) u44 44) u108 108),Z2454,Z2454⟩,Z3417⟩,⟨⟨(R u15 Z727 15),Z4718,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,Z5978,Z1736,Z1736⟩,⟨Z2671,(R (R Z7048 u44 44) u108 108),Z2671,Z2671⟩,Z3672⟩,⟨⟨Z967,(R Z4854 u72 72),Z967,Z967⟩,⟨Z2004,(R Z6366 u88 88),Z2004,Z2004⟩,⟨(R u90 Z3004 90),Z7387,(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R (R Z3978 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4022 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z4914 u78 78),Z989,Z989⟩,⟨(R u120 Z2062 120),Z6494,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u127 Z3063 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z191,Z4222,Z191,Z191⟩,⟨Z1274,(R (R Z5164 u78 78) u102 102),Z1274,Z1274⟩,⟨Z2342,(R Z6845 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3256 127),Z7822,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4550,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1508 22),Z5505,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2529 113),(R (R (R (R Z6977 u6 6) u44 44) u92 92) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R u15 Z761 15),(R (R Z4760 u72 72) u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1819,(R Z6070 u6 6),Z1819,Z1819⟩,⟨Z2806,Z7169,Z2806,Z2806⟩,Z3759⟩⟩,⟨⟨⟨Z35,Z4074,Z35,Z35⟩,⟨(R Z1071 u86 86),Z4979,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,Z6598,Z2128,Z2128⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R Z7626 u44 44) u108 108),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4340,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5245,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2359,(R Z6901 u6 6),Z2359,Z2359⟩,(R u127 Z3294 127)⟩,⟨⟨Z593,(R Z4608 u102 102),Z593,Z593⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5708 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6994 u6 6),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6158 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R (R Z7235 u92 92) u116 116),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨Z2169,(R (R Z6719 u6 6) u92 92),Z2169,Z2169⟩,⟨Z3194,(R (R Z7713 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z375 u6 6),Z4448,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1393,(R Z5281 u102 102),Z1393,Z1393⟩,⟨(R Z2397 u78 78),(R Z6921 u6 6),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3341⟩,⟨⟨(R u79 Z658 79),Z4660,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5833,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z7017 u6 6) u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3618⟩,⟨⟨Z939,(R Z4837 u72 72),Z939,Z939⟩,⟨Z1932,Z6306,Z1932,Z1932⟩,⟨Z2961,Z7294,Z2961,Z2961⟩,Z3874⟩⟩,⟨⟨⟨Z158,(R Z4174 u78 78),Z158,Z158⟩,⟨(R u22 Z1185 22),(R Z5094 u78 78),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2229,Z6762,Z2229,Z2229⟩,⟨Z3223,Z7753,Z3223,Z3223⟩⟩,⟨⟨Z459,Z4500,Z459,Z459⟩,⟨Z1468,(R Z5455 u102 102),Z1468,Z1468⟩,⟨Z2478,(R Z6945 u6 6),Z2478,Z2478⟩,Z3434⟩,⟨⟨(R u15 Z735 15),(R Z4734 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1760 u102 102),Z5994,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z7063 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3683⟩,⟨⟨Z972,(R (R Z4859 u72 72) u102 102),Z972,Z972⟩,⟨Z2025,(R Z6394 u88 88),Z2025,Z2025⟩,⟨(R u90 Z3009 90),(R Z7400 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4030 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z4920 u78 78),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨Z3080,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z207 1),Z4234,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1320 90),Z5209,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,(R Z6853 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4564,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5598,Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z6982 u6 6),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3527⟩,⟨⟨(R u15 Z765 15),(R Z4769 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1825,(R (R (R Z6084 u6 6) u44 44) u108 108),Z1825,Z1825⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z7183 u44 44) u108 108),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1077 22),Z4991,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2141,(R (R Z6634 u44 44) u108 108),Z2141,Z2141⟩,⟨(R u63 Z3128 63),(R (R (R Z7655 u44 44) u92 92) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨Z1343,Z5257,Z1343,Z1343⟩,⟨Z2363,(R Z6906 u6 6),Z2363,Z2363⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4620 u102 102),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1606,(R Z5723 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R Z6999 u6 6),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4804 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R (R Z6215 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u49 Z2921 49),Z7258,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4144 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,Z5052,Z1136,Z1136⟩,⟨Z2180,(R (R (R Z6726 u6 6) u44 44) u108 108),Z2180,Z2180⟩,⟨Z3201,(R (R Z7725 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z379 u6 6),Z4466,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1402,Z5312,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6932 u6 6) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3355⟩,⟨⟨Z690,Z4680,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5879 u6 6),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7021 u6 6),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩,⟨⟨Z949,(R Z4845 u72 72),Z949,Z949⟩,⟨Z1941,(R (R Z6330 u44 44) u108 108),Z1941,Z1941⟩,⟨Z2986,(R Z7320 u92 92),Z2986,Z2986⟩,Z3880⟩⟩,⟨⟨⟨Z164,(R Z4186 u78 78),Z164,Z164⟩,⟨(R u22 Z1196 22),(R Z5134 u78 78),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R Z2237 u108 108),(R (R Z6788 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z7761 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4516,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1478,Z5459,Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R (R Z6951 u6 6) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3452⟩,⟨⟨(R u79 Z744 79),(R Z4740 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,Z6022,Z1770,Z1770⟩,⟨(R u113 Z2731 113),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3706⟩,⟨⟨Z977,(R (R Z4874 u72 72) u102 102),Z977,Z977⟩,⟨Z2030,(R (R Z6430 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u63 Z3023 63),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4001 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z4930,Z1023,Z1023⟩,⟨Z2107,(R Z6558 u116 116),Z2107,Z2107⟩,⟨Z3089,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z226 65),Z4320,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1324 90),(R Z5213 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2351,(R (R Z6876 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z7841 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z565,Z4584,Z565,Z565⟩,⟨(R u90 Z1533 90),Z5615,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2538 113),(R Z6986 u6 6),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3538⟩,⟨⟨(R u79 Z790 79),(R Z4774 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1834,Z6110,Z1834,Z1834⟩,⟨(R u127 Z2850 127),Z7193,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1083 22),(R Z5003 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2145,(R (R (R Z6678 u44 44) u108 108) u116 116),Z2145,Z2145⟩,⟨(R u127 Z3153 127),(R (R (R Z7678 u44 44) u92 92) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4368,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨Z2367,(R Z6910 u6 6),Z2367,Z2367⟩,Z3318⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨Z1630,(R Z5754 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2574 113),(R Z7008 u6 6),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3594⟩,⟨⟨(R u90 Z905 90),(R Z4808 u72 72),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1919 u102 102),(R Z6245 u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4154 u78 78) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5061 u78 78),Z1167,Z1167⟩,⟨(R Z2185 u108 108),Z6738,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3211,(R Z7738 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z426 1),(R Z4478 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z5439,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6936 u6 6),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3393⟩,⟨⟨(R Z695 u6 6),Z4704,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨Z2667,(R (R (R Z7029 u6 6) u44 44) u108 108),Z2667,Z2667⟩,Z3642⟩,⟨⟨Z961,(R (R Z4850 u72 72) u102 102),Z961,Z961⟩,⟨Z1978,(R Z6350 u88 88),Z1978,Z1978⟩,⟨(R u90 Z2995 90),Z7356,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3885⟩⟩,⟨⟨⟨Z175,Z4204,Z175,Z175⟩,⟨(R Z1256 u26 26),(R Z5140 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,(R (R (R Z6824 u44 44) u92 92) u108 108),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R (R Z7782 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4524,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1494,Z5471,Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R (R (R Z6956 u6 6) u88 88) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩,⟨⟨(R u79 Z749 79),(R Z4749 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,(R Z6042 u6 6),Z1798,Z1798⟩,⟨(R u113 Z2744 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩,⟨⟨Z981,(R Z4882 u72 72),Z981,Z981⟩,⟨Z2035,(R Z6454 u92 92),Z2035,Z2035⟩,⟨(R u127 Z3045 127),Z7454,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4006 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4016 u72 72) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R Z4903 u72 72),Z986,Z986⟩,⟨Z2045,(R (R (R Z6476 u44 44) u92 92) u108 108),Z2045,Z2045⟩,⟨(R u127 Z3057 127),(R (R Z7474 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z188 u72 72),Z4212,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1265 90),(R (R Z5148 u78 78) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2326,Z6842,Z2326,Z2326⟩,⟨(R u127 Z3252 127),Z7804,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4538,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z5486,Z1500,Z1500⟩,⟨(R u113 Z2526 113),(R (R Z6972 u6 6) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩,⟨⟨Z758,(R (R Z4756 u72 72) u78 78),Z758,Z758⟩,⟨Z1815,(R Z6058 u6 6),Z1815,Z1815⟩,⟨(R u120 Z2781 120),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,Z4959,Z1063,Z1063⟩,⟨Z2115,(R (R Z6582 u44 44) u108 108),Z2115,Z2115⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7623 u44 44) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z244,(R Z4334 u102 102),Z244,Z244⟩,⟨(R (R u90 Z1335 90) u92 92),Z5236,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2356,(R (R (R Z6896 u6 6) u44 44) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3291 127),(R (R Z7848 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4602 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5659,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6991 u6 6),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4780 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1857,Z6138,Z1857,Z1857⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1094 22),(R Z5022 u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2156,Z6710,Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4436 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1389 u92 92),(R Z5268 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2386,(R Z6917 u6 6),Z2386,Z2386⟩,Z3325⟩,⟨⟨(R u15 Z634 15),Z4648,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),(R Z5810 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,(R Z7014 u6 6),Z2594,Z2594⟩,Z3615⟩,⟨⟨Z926,(R Z4827 u72 72),Z926,Z926⟩,⟨Z1927,Z6299,Z1927,Z1927⟩,⟨(R u113 Z2955 113),(R (R Z7286 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4168 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),(R Z5072 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6752 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3220,Z7747,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z5450,Z1452,Z1452⟩,⟨(R Z2475 u44 44),(R Z6942 u6 6),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3418⟩,⟨⟨(R u15 Z728 15),Z4720,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1737,(R Z5982 u92 92),Z1737,Z1737⟩,⟨(R Z2672 u56 56),(R Z7056 u92 92),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3675⟩,⟨⟨Z969,(R Z4855 u72 72),Z969,Z969⟩,⟨Z2009,(R Z6378 u88 88),Z2009,Z2009⟩,⟨(R u90 Z3006 90),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R Z3980 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z4916 u78 78),Z990,Z990⟩,⟨(R u120 Z2064 120),Z6498,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3068,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R Z192 u72 72),Z4224,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1280,(R Z5177 u78 78),Z1280,Z1280⟩,⟨Z2343,Z6848,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4552,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R (R Z6978 u6 6) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u15 Z762 15),(R (R Z4764 u72 72) u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R Z6078 u6 6),Z1821,Z1821⟩,⟨(R u63 Z2826 63),(R Z7171 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),Z4980,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2133,(R (R Z6610 u44 44) u108 108),Z2133,Z2133⟩,⟨Z3124,(R (R (R Z7638 u44 44) u92 92) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z4344,(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1339 90),Z5247,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2360,(R Z6902 u6 6),Z2360,Z2360⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z602,(R Z4616 u102 102),Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5715,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6995 u6 6),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4801 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6162,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2912,(R (R Z7243 u44 44) u108 108),Z2912,Z2912⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4138 u78 78),Z88,Z88⟩,⟨Z1130,Z5041,Z1130,Z1130⟩,⟨Z2170,(R Z6720 u6 6),Z2170,Z2170⟩,⟨Z3196,(R (R Z7718 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R Z376 u6 6),Z4452,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1399,(R Z5284 u102 102),Z1399,Z1399⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R (R Z6927 u6 6) u44 44) u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,Z3351⟩,⟨⟨(R u79 Z659 79),Z4668,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5864,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z7018 u6 6),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩,⟨⟨Z940,(R Z4838 u72 72),Z940,Z940⟩,⟨Z1935,Z6310,Z1935,Z1935⟩,⟨Z2965,(R Z7295 u92 92),Z2965,Z2965⟩,Z3875⟩⟩,⟨⟨⟨Z159,(R Z4176 u78 78),Z159,Z159⟩,⟨Z1190,(R Z5098 u78 78),Z1190,Z1190⟩,⟨Z2230,(R Z6767 u92 92),Z2230,Z2230⟩,⟨Z3224,(R (R Z7754 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z472,Z4506,Z472,Z472⟩,⟨Z1469,Z5456,Z1469,Z1469⟩,⟨(R Z2479 u44 44),(R (R (R Z6947 u6 6) u88 88) u92 92),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3437⟩,⟨⟨(R u15 Z741 15),(R Z4736 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),Z6006,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2707 49),Z7067,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3684⟩,⟨⟨Z973,(R Z4860 u72 72),Z973,Z973⟩,⟨Z2027,(R Z6398 u88 88),Z2027,Z2027⟩,⟨(R u90 Z3010 90),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4922,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2084,Z6530,Z2084,Z2084⟩,⟨Z3082,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z213 1),Z4248,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1321 90),Z5210,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2348,(R Z6866 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3263 127),(R (R Z7835 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4568,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1520 22),Z5601,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2535 113),(R Z6983 u6 6),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3528⟩,⟨⟨(R u15 Z766 15),(R Z4771 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1828,(R (R Z6090 u6 6) u116 116),Z1828,Z1828⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z7185 u116 116),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4088 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1078 22),Z4995,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2142,(R (R Z6654 u44 44) u108 108),Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R (R (R Z7662 u44 44) u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4356,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,Z5258,Z1344,Z1344⟩,⟨Z2364,(R Z6907 u6 6),Z2364,Z2364⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4624,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1617,Z5731,Z1617,Z1617⟩,⟨(R u49 Z2551 49),(R Z7000 u6 6),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3587⟩,⟨⟨Z864,(R Z4805 u72 72),Z864,Z864⟩,⟨Z1879,(R Z6222 u116 116),Z1879,Z1879⟩,⟨(R u49 Z2930 49),(R (R Z7260 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4146 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,Z5053,Z1153,Z1153⟩,⟨Z2182,(R (R Z6728 u6 6) u116 116),Z2182,Z2182⟩,⟨Z3202,(R (R Z7726 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨Z1403,Z5431,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6933 u6 6),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3357⟩,⟨⟨(R Z692 u6 6),Z4688,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5935 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z7022 u6 6) u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩,⟨⟨Z950,(R Z4847 u72 72),Z950,Z950⟩,⟨(R Z1948 u6 6),(R Z6338 u116 116),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2989 u26 26),(R Z7332 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨Z165,(R Z4188 u78 78),Z165,Z165⟩,⟨Z1199,(R Z5136 u78 78),Z1199,Z1199⟩,⟨(R Z2238 u108 108),Z6791,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4518 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1481,Z5460,Z1481,Z1481⟩,⟨Z2504,(R (R Z6952 u6 6) u88 88),Z2504,Z2504⟩,Z3454⟩,⟨⟨(R u79 Z745 79),(R (R Z4742 u72 72) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,Z6026,Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3716⟩,⟨⟨Z978,(R (R Z4875 u72 72) u102 102),Z978,Z978⟩,⟨Z2031,(R Z6438 u116 116),Z2031,Z2031⟩,⟨(R u63 Z3024 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4046 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1025 22),Z4935,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2108,Z6562,Z2108,Z2108⟩,⟨(R Z3094 u44 44),(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1331 90),Z5214,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2352,(R Z6886 u6 6),Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z568,(R Z4590 u102 102),Z568,Z568⟩,⟨(R u90 Z1539 90),(R Z5618 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2539 113),(R (R (R Z6987 u6 6) u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3540⟩,⟨⟨(R u79 Z791 79),(R (R Z4775 u72 72) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1837,(R Z6114 u88 88),Z1837,Z1837⟩,⟨(R u127 Z2852 127),(R (R Z7197 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1085 22),Z5008,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2146,(R (R Z6682 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u127 Z3154 127),(R (R (R (R Z7679 u44 44) u92 92) u108 108) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4422,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z5263,Z1364,Z1364⟩,⟨Z2368,(R (R (R Z6912 u6 6) u44 44) u108 108),Z2368,Z2368⟩,Z3319⟩,⟨⟨(R u15 Z619 15),Z4634,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1631,(R Z5755 u102 102),Z1631,Z1631⟩,⟨(R u113 Z2575 113),(R Z7009 u6 6),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩,⟨⟨(R Z913 u86 86),(R Z4809 u72 72),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1920 u102 102),(R Z6247 u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7275 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4156 u78 78) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R Z5062 u78 78),Z1168,Z1168⟩,⟨(R Z2186 u108 108),Z6742,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3212,Z7740,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z434 65),(R Z4480 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6937 u6 6),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3394⟩,⟨⟨(R Z696 u6 6),Z4706,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1723,Z5962,Z1723,Z1723⟩,⟨(R Z2668 u56 56),(R (R (R Z7030 u6 6) u44 44) u108 108),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3651⟩,⟨⟨Z964,(R Z4851 u72 72),Z964,Z964⟩,⟨Z1996,(R (R Z6354 u88 88) u92 92),Z1996,Z1996⟩,⟨Z2997,(R (R Z7357 u44 44) u108 108),Z2997,Z2997⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨Z177,Z4206,Z177,Z177⟩,⟨(R Z1259 u26 26),(R Z5141 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,(R (R Z6826 u92 92) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4528,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1495,(R Z5473 u102 102),Z1495,Z1495⟩,⟨(R u49 Z2514 49),(R (R Z6957 u6 6) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),(R Z4750 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,(R Z6043 u6 6),Z1800,Z1800⟩,⟨(R u113 Z2745 113),Z7148,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3724⟩,⟨⟨Z982,(R Z4888 u72 72),Z982,Z982⟩,⟨Z2037,(R Z6458 u92 92),Z2037,Z2037⟩,⟨(R u127 Z3049 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4008 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4018 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z987,(R Z4906 u78 78),Z987,Z987⟩,⟨Z2048,(R (R Z6482 u92 92) u116 116),Z2048,Z2048⟩,⟨(R u127 Z3061 127),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z189 u72 72),Z4216,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1267 90),(R (R Z5160 u78 78) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2338,(R (R Z6843 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z7807,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4540,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1502 22),Z5487,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2527 113),(R (R Z6974 u6 6) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩,⟨⟨(R u15 Z759 15),(R (R Z4757 u72 72) u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z6062 u6 6),Z1817,Z1817⟩,⟨(R u120 Z2790 120),(R (R Z7165 u44 44) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,Z4962,Z1064,Z1064⟩,⟨Z2116,Z6586,Z2116,Z2116⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z7624 u44 44) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4336 u102 102),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5237,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2357,(R (R Z6898 u6 6) u116 116),Z2357,Z2357⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7852 u116 116),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4604 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5661,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6992 u6 6),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6150 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z7222 u44 44) u108 108),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4122 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 (R Z1100 u6 6) 22),(R Z5027 u102 102),(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z2167,(R Z6714 u6 6),Z2167,Z2167⟩,⟨Z3177,Z7696,Z3177,Z3177⟩⟩,⟨⟨Z372,Z4440,Z372,Z372⟩,⟨(R Z1390 u92 92),Z5275,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2395 u102 102),(R (R Z6918 u6 6) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3326⟩,⟨⟨(R u79 Z656 79),Z4652,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5812 u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2595 49),(R Z7015 u6 6),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3616⟩,⟨⟨Z934,(R Z4834 u72 72),Z934,Z934⟩,⟨Z1929,(R Z6302 u92 92),Z1929,Z1929⟩,⟨(R u113 Z2956 113),(R Z7290 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4170 u78 78),Z141,Z141⟩,⟨(R u22 Z1183 22),(R Z5089 u78 78),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2212 u44 44),(R (R Z6759 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3221,(R Z7751 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z452 65),Z4494,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1454,Z5452,Z1454,Z1454⟩,⟨(R Z2476 u44 44),(R (R Z6943 u6 6) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3420⟩,⟨⟨(R u15 Z731 15),Z4732,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1753,Z5986,Z1753,Z1753⟩,⟨(R Z2673 u56 56),Z7058,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3680⟩,⟨⟨Z970,(R Z4857 u72 72),Z970,Z970⟩,⟨Z2016,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2016,Z2016⟩,⟨(R u90 Z3007 90),(R (R Z7390 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R Z4917 u78 78),Z999,Z999⟩,⟨(R u120 Z2073 120),(R (R Z6514 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3071,(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z193 u72 72),Z4230,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1287,(R Z5186 u78 78),Z1287,Z1287⟩,⟨Z2344,Z6849,Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R (R Z7826 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4556 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1514 22),Z5587,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2531 113),(R (R (R Z6979 u6 6) u92 92) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R u15 Z763 15),(R (R Z4766 u72 72) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R (R (R Z6082 u6 6) u44 44) u108 108),Z1822,Z1822⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z7176 u92 92),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),(R Z4982 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2134,Z6622,Z2134,Z2134⟩,⟨(R u63 Z3126 63),(R Z7643 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4348,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5249 u102 102),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2361,(R (R Z6903 u6 6) u88 88),Z2361,Z2361⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z612 u92 92),(R Z4618 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5720 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R (R (R Z6996 u6 6) u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4802 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6194,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u49 Z2917 49),Z7250,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4140 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z5047,Z1133,Z1133⟩,⟨Z2171,(R Z6721 u6 6),Z2171,Z2171⟩,⟨Z3199,Z7722,Z3199,Z3199⟩⟩,⟨⟨(R Z377 u6 6),Z4456,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1400,Z5296,Z1400,Z1400⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z6929 u6 6) u116 116),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,Z3352⟩,⟨⟨(R u79 Z660 79),Z4672,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5868,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z7019 u6 6) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩,⟨⟨Z941,(R (R Z4840 u72 72) u102 102),Z941,Z941⟩,⟨Z1936,Z6314,Z1936,Z1936⟩,⟨Z2976,(R (R Z7302 u44 44) u108 108),Z2976,Z2976⟩,Z3878⟩⟩,⟨⟨⟨Z160,(R Z4182 u78 78),Z160,Z160⟩,⟨(R u22 Z1193 22),(R Z5116 u78 78),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2235,(R Z6776 u116 116),Z2235,Z2235⟩,⟨Z3225,(R (R Z7759 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R Z480 u26 26),Z4510,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1470,Z5457,Z1470,Z1470⟩,⟨Z2495,(R (R Z6948 u6 6) u88 88),Z2495,Z2495⟩,Z3439⟩,⟨⟨(R u79 Z742 79),(R Z4738 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),(R (R Z6010 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩,⟨⟨Z974,(R Z4864 u72 72),Z974,Z974⟩,⟨Z2028,Z6410,Z2028,Z2028⟩,⟨Z3012,(R Z7411 u92 92),Z3012,Z3012⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z4924,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2086,Z6534,Z2086,Z2086⟩,⟨Z3084,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z221 65),Z4250,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1322 90),Z5211,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2349,Z6870,Z2349,Z2349⟩,⟨Z3264,(R (R Z7836 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),Z4572,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1527 90),Z5606,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2536 113),(R Z6984 u6 6),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3531⟩,⟨⟨(R u15 Z767 15),(R Z4772 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1830,(R Z6094 u6 6),Z1830,Z1830⟩,⟨(R u127 Z2846 127),(R Z7188 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1080 22),Z5000,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2143,(R Z6662 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3151 127),(R (R (R Z7668 u44 44) u92 92) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1349,(R Z5259 u102 102),Z1349,Z1349⟩,⟨Z2365,(R Z6908 u6 6),Z2365,Z2365⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4628,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1627,Z5736,Z1627,Z1627⟩,⟨(R u113 Z2572 113),(R (R (R Z7004 u6 6) u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3589⟩,⟨⟨(R Z888 u26 26),(R Z4806 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1913,Z6230,Z1913,Z1913⟩,⟨(R u49 Z2932 49),Z7263,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4148 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,Z5056,Z1154,Z1154⟩,⟨(R Z2183 u108 108),(R Z6729 u6 6),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3203,Z7734,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z414 1),Z4472,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6934 u6 6) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3359⟩,⟨⟨(R Z693 u6 6),Z4694,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5943 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R (R Z7027 u6 6) u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨Z951,(R Z4848 u72 72),Z951,Z951⟩,⟨(R Z1950 u6 6),Z6342,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R Z2990 u26 26),(R (R (R Z7338 u44 44) u92 92) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3882⟩⟩,⟨⟨⟨Z166,Z4194,Z166,Z166⟩,⟨(R Z1207 u56 56),(R Z5138 u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2240 u108 108),(R (R Z6794 u88 88) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3237 63),Z7765,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4520 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1482,Z5462,Z1482,Z1482⟩,⟨(R Z2505 u108 108),(R (R (R (R Z6954 u6 6) u44 44) u88 88) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3455⟩,⟨⟨(R u79 Z747 79),(R Z4744 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R Z6030 u6 6),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z7127,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3718⟩,⟨⟨Z979,(R Z4879 u72 72),Z979,Z979⟩,⟨Z2032,Z6442,Z2032,Z2032⟩,⟨(R u63 Z3025 63),Z7446,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4003 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4048 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1027 22),Z4954,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2110,Z6566,Z2110,Z2110⟩,⟨(R Z3096 u44 44),(R (R (R Z7573 u44 44) u92 92) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1332 90),Z5218,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2353,(R (R Z6889 u6 6) u92 92),Z2353,Z2353⟩,⟨(R u63 Z3270 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z577,(R Z4592 u102 102),Z577,Z577⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5623 u102 102),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2540 113),(R Z6988 u6 6),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3542⟩,⟨⟨(R u79 Z794 79),(R Z4776 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1843 u44 44),Z6126,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2888 120),(R Z7199 u116 116),(R u120 Z2888 120),(R u120 Z2888 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1087 22),Z5010,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2153,(R (R Z6686 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R (R (R Z7680 u44 44) u92 92) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z5264,Z1366,Z1366⟩,⟨Z2375,(R (R Z6914 u6 6) u116 116),Z2375,Z2375⟩,Z3320⟩,⟨⟨(R u15 Z620 15),Z4636,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5756 u102 102),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2576 113),(R Z7010 u6 6),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3596⟩,⟨⟨Z917,(R Z4811 u72 72),Z917,Z917⟩,⟨(R Z1922 u102 102),(R (R Z6274 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z7278 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4158 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),(R (R Z5064 u78 78) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2187,Z6744,Z2187,Z2187⟩,⟨Z3214,Z7741,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z437 65),Z4482,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,Z5443,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6938 u6 6),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3395⟩,⟨⟨(R Z697 u6 6),Z4708,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1733,Z5970,Z1733,Z1733⟩,⟨(R Z2669 u56 56),(R Z7032 u6 6),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3656⟩,⟨⟨Z965,(R Z4852 u72 72),Z965,Z965⟩,⟨Z2001,(R Z6358 u88 88),Z2001,Z2001⟩,⟨(R u90 Z2998 90),Z7361,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨Z182,Z4209,Z182,Z182⟩,⟨(R Z1260 u26 26),(R Z5143 u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R (R Z6834 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R (R Z7798 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨Z1496,(R Z5477 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R Z6960 u6 6),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3462⟩,⟨⟨(R u79 Z752 79),(R (R Z4751 u72 72) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,(R (R Z6046 u6 6) u88 88),Z1812,Z1812⟩,⟨Z2753,Z7151,Z2753,Z2753⟩,Z3733⟩,⟨⟨Z983,(R Z4897 u72 72),Z983,Z983⟩,⟨Z2039,(R (R (R Z6473 u44 44) u92 92) u108 108),Z2039,Z2039⟩,⟨(R u127 Z3050 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4010 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4020 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,(R Z4910 u78 78),Z988,Z988⟩,⟨Z2061,(R Z6486 u92 92),Z2061,Z2061⟩,⟨(R u127 Z3062 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4220 u102 102),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u90 Z1268 90),(R (R Z5163 u78 78) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2339,Z6844,Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7814,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4548,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1503,Z5504,Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R (R Z6975 u6 6) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4759 u72 72) u78 78) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R Z6066 u6 6),Z1818,Z1818⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7166 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),Z4965,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,(R Z6590 u116 116),Z2121,Z2121⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z7625 u44 44) u108 108),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4338,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5243,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2358,(R Z6900 u6 6),Z2358,Z2358⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z591 u44 44),(R Z4606 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5662,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6993 u6 6),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4783 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1867 u116 116),Z6154,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R (R Z7233 u44 44) u92 92) u108 108),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 (R Z1101 u6 6) 22),Z5038,(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨Z2168,(R Z6716 u6 6),Z2168,Z2168⟩,⟨Z3182,Z7697,Z3182,Z3182⟩⟩,⟨⟨(R Z374 u6 6),Z4444,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R Z1392 u92 92),(R Z5277 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6920 u6 6) u92 92),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3328⟩,⟨⟨(R u79 Z657 79),Z4656,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,(R Z5816 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2596 49),(R Z7016 u6 6),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3617⟩,⟨⟨Z935,(R Z4836 u72 72),Z935,Z935⟩,⟨Z1930,(R Z6303 u92 92),Z1930,Z1930⟩,⟨(R u113 Z2958 113),(R Z7293 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩,⟨⟨⟨Z146,(R Z4172 u78 78),Z146,Z146⟩,⟨(R u22 Z1184 22),(R Z5091 u78 78),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2214 u44 44),(R Z6761 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3222,Z7752,Z3222,Z3222⟩⟩,⟨⟨Z455,Z4498,Z455,Z455⟩,⟨Z1464,Z5454,Z1464,Z1464⟩,⟨(R Z2477 u44 44),(R Z6944 u6 6),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3432⟩,⟨⟨(R u15 Z732 15),(R (R Z4733 u72 72) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1759 u102 102),Z5990,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2700,Z7062,Z2700,Z2700⟩,Z3682⟩,⟨⟨Z971,(R Z4858 u72 72),Z971,Z971⟩,⟨Z2024,(R (R Z6390 u88 88) u116 116),Z2024,Z2024⟩,⟨Z3008,(R (R Z7391 u44 44) u108 108),Z3008,Z3008⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4919 u78 78),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6522 u116 116),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3075,(R (R (R Z7509 u88 88) u92 92) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨(R u90 Z1319 90),(R Z5188 u78 78),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2345,(R (R Z6851 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4560,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1515 22),Z5591,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2532 113),(R (R Z6980 u6 6) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3500⟩,⟨⟨(R u15 Z764 15),(R (R Z4767 u72 72) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1824,(R (R (R Z6083 u6 6) u44 44) u108 108),Z1824,Z1824⟩,⟨(R u127 (R u120 Z2837 120) 127),Z7177,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,Z4989,Z1075,Z1075⟩,⟨Z2136,Z6626,Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R (R (R Z7647 u44 44) u92 92) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z4352,(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨Z2362,(R (R Z6905 u6 6) u92 92),Z2362,Z2362⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z613 u108 108),(R Z4619 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5721 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6997 u6 6),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z6214 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R (R Z7252 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4142 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,Z5050,Z1135,Z1135⟩,⟨Z2179,(R Z6722 u6 6),Z2179,Z2179⟩,⟨Z3200,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z378,Z4464,Z378,Z378⟩,⟨Z1401,Z5309,Z1401,Z1401⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6930 u6 6),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,Z3353⟩,⟨⟨(R Z669 u78 78),Z4676,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5871,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7020 u6 6),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨Z948,(R Z4841 u72 72),Z948,Z948⟩,⟨Z1938,Z6326,Z1938,Z1938⟩,⟨Z2977,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2977,Z2977⟩,Z3879⟩⟩,⟨⟨⟨Z161,(R Z4184 u78 78),Z161,Z161⟩,⟨(R u22 Z1194 22),(R Z5128 u78 78),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2236 u108 108),(R Z6779 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3226,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R Z483 u26 26),Z4512,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1471,Z5458,Z1471,Z1471⟩,⟨(R Z2501 u108 108),(R (R Z6949 u6 6) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3451⟩,⟨⟨(R u79 Z743 79),(R Z4739 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z6018 u116 116),Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3703⟩,⟨⟨Z975,(R (R Z4872 u72 72) u102 102),Z975,Z975⟩,⟨Z2029,Z6414,Z2029,Z2029⟩,⟨Z3018,(R (R Z7418 u44 44) u108 108),Z3018,Z3018⟩,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4036 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z4926,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2087,(R (R Z6550 u44 44) u108 108),Z2087,Z2087⟩,⟨Z3086,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z225 65),Z4318,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1323 90),Z5212,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2350,(R (R (R Z6875 u44 44) u108 108) u116 116),Z2350,Z2350⟩,⟨(R u63 Z3265 63),Z7839,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z562,Z4576,Z562,Z562⟩,⟨Z1530,Z5607,Z1530,Z1530⟩,⟨(R u113 Z2537 113),(R Z6985 u6 6),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨(R u15 Z768 15),(R Z4773 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1831,(R Z6098 u6 6),Z1831,Z1831⟩,⟨(R u127 Z2847 127),Z7191,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1081 22),Z5002,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2144,(R (R Z6674 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R (R (R Z7673 u44 44) u92 92) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4366,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1355,Z5260,Z1355,Z1355⟩,⟨Z2366,(R Z6909 u6 6),Z2366,Z2366⟩,Z3317⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4630,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1629,Z5737,Z1629,Z1629⟩,⟨(R u113 Z2573 113),(R Z7007 u6 6),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3591⟩,⟨⟨(R u90 Z904 90),(R Z4807 u72 72),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1918 u102 102),Z6235,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z7267 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4152 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R Z5058 u78 78),Z1155,Z1155⟩,⟨(R Z2184 u108 108),(R Z6730 u6 6),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3208,(R (R Z7736 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z415 1),Z4476,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,Z5436,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6935 u6 6),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3392⟩,⟨⟨Z694,Z4696,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5954 u6 6),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R (R (R (R Z7028 u6 6) u44 44) u108 108) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨Z952,(R Z4849 u72 72),Z952,Z952⟩,⟨Z1977,Z6346,Z1977,Z1977⟩,⟨Z2992,(R (R Z7348 u44 44) u108 108),Z2992,Z2992⟩,Z3883⟩⟩,⟨⟨⟨Z167,Z4202,Z167,Z167⟩,⟨Z1235,(R (R Z5139 u78 78) u102 102),Z1235,Z1235⟩,⟨Z2241,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R Z7779 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4522,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1491,Z5463,Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R (R Z6955 u6 6) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3456⟩,⟨⟨(R u79 Z748 79),(R Z4747 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R Z6034 u6 6),Z1797,Z1797⟩,⟨(R u113 Z2739 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩,⟨⟨Z980,(R Z4881 u72 72),Z980,Z980⟩,⟨Z2034,(R Z6450 u92 92),Z2034,Z2034⟩,⟨(R u63 Z3037 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4052 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1031 22),Z4955,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2112,Z6570,Z2112,Z2112⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7583 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4328,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1333 90),Z5220,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2354,(R Z6890 u6 6),Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,(R Z4596 u102 102),Z579,Z579⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨Z2541,(R (R Z6989 u6 6) u116 116),Z2541,Z2541⟩,Z3547⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z4777 u72 72),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1848,Z6130,Z1848,Z1848⟩,⟨(R u120 Z2899 120),(R (R Z7203 u88 88) u92 92),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1089 22),Z5011,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2154,(R Z6702 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R (R (R Z7681 u44 44) u92 92) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4428,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨Z2377,(R Z6915 u6 6),Z2377,Z2377⟩,Z3322⟩,⟨⟨(R u15 Z621 15),Z4644,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5759 u102 102),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2577 113),(R (R (R Z7011 u6 6) u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3613⟩,⟨⟨Z922,(R Z4812 u72 72),Z922,Z922⟩,⟨Z1925,(R Z6294 u88 88),Z1925,Z1925⟩,⟨(R u113 Z2952 113),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4160 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),(R Z5069 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2188 u108 108),Z6748,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3217,(R (R Z7743 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1416 u26 26),Z5446,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6939 u6 6),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3397⟩,⟨⟨(R u15 Z726 15),Z4716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1735,(R Z5974 u88 88),Z1735,Z1735⟩,⟨(R Z2670 u56 56),(R (R Z7034 u6 6) u116 116),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3671⟩,⟨⟨Z966,(R Z4853 u72 72),Z966,Z966⟩,⟨Z2002,(R Z6362 u88 88),Z2002,Z2002⟩,⟨(R u90 Z3001 90),(R (R Z7378 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨Z183,Z4210,Z183,Z183⟩,⟨(R u90 Z1262 90),(R Z5144 u78 78),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,Z6839,Z2319,Z2319⟩,⟨(R u127 Z3250 127),Z7799,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4534,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z5479 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2524 49),(R (R (R Z6966 u6 6) u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R u79 Z754 79),(R (R Z4753 u72 72) u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z6050 u6 6),Z1813,Z1813⟩,⟨(R u22 Z2773 22),(R (R Z7158 u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3735⟩,⟨⟨Z984,(R Z4899 u72 72),Z984,Z984⟩,⟨Z2041,(R (R (R Z6474 u44 44) u92 92) u108 108),Z2041,Z2041⟩,⟨(R u127 Z3051 127),(R (R Z7469 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4012 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22743 ok22743)
