import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 115454224236580) (lf 57349)) (node (lf 8486322024707295297670) (lf 138549404860536) (lf 8707908141265799938108) (lf 8486322024707295297670)) (node (lf 1513262256791076880) (lf 138550143057966) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135039063399416036) (lf 909828284765167672) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 92368171745412) (lf 3424633) (lf 134148203970596) (lf 92368171745412)) (node (lf 131403384938639) (lf 117657408552976) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 119861129461846) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576213) (lf 134155384815696) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946361877) (lf 138551552344088) (lf 828760191729549360) (lf 1946361877)) (node (lf 1107986125593821334) (lf 14630469656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492374438441861204) (lf 122604673597448) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606975676) (lf 8707691939896383438856) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805813397) (lf 1135007172595253302) (lf 1099005860212703280) (lf 10805813397)) (node (lf 1613893) (lf 8265123215508996046876) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 129757338239012) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 828743701471100948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3178841) (lf 101160438923300) (lf 1204363)) (node (lf 57728185999397) (lf 6198808649475800924176) (lf 1044953867785797712) (lf 57728185999397)) (node (lf 120410819158163) (lf 8855419035764380090414) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946281) (lf 1062952873400983612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286283) (lf 3506559) (lf 1098969576328527910) (lf 1286283)) (node (lf 102816619585683) (lf 8265123208911926280208) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 8265096221399022469198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1099000919121363032) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 89620667629596) (lf 101161244229680) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 1135026961187029016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313305) (lf 1062924286098661384) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105567) (lf 846758097832935444) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 14362894422) (lf 8707709980683172020280) (lf 1319063)) (node (lf 12027736550504384708614) (lf 9297942731852075089960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 1062972118746890278) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 8707773011286746021908) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3473761) (lf 1098981670956531748) (lf 1220741)) (node (lf 127555698237576) (lf 7822176171160722800656) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045651) (lf 8855392018564662329398) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837160) (lf 1098986069003329604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 13087408144) (lf 8560262118987189125158) (lf 11745222795)) (node (lf 3422855189) (lf 1008892084880637976) (lf 3422855189) (lf 3422855189)) (node (lf 12691900403601495457816) (lf 9298122900026426048596) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16980599027) (lf 747672307484622856) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846089) (lf 1135014319756378152) (lf 107758314094640) (lf 48932092846089)) (node (lf 8389107771) (lf 7822203199355556839452) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 122605479264276) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 6936741465019331723284) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 963883583041880142) (lf 101161244426296) (lf 6509830161)) (node (lf 15772278987) (lf 954855488033030184) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582820) (lf 107758515421232) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359031) (lf 9003056024455457079316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 111056849027108) (lf 11208417415)) (node (lf 7315365931) (lf 100065222246416) (lf 7315365931) (lf 7315365931)) (node (lf 134704738771155) (lf 8855446063959214129210) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 945866978798223434) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 107214597963800) (lf 6936804527508742930474) (lf 1812111379)) (node (lf 11363716799950965997588) (lf 927837185984806936) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 104576584825608357357895706) (lf 1080981566367072342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 8560036922513145774088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 107214061633582) (lf 118753162035248) (lf 14698111123)) (node (lf 12685090977) (lf 119857237147676) (lf 12685090977) (lf 12685090977)) (node (lf 8929278100447367282850) (lf 107758515421220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 81370034864148) (lf 3293449) (lf 3293449))) (node (node (lf 827429) (lf 117660831383638) (lf 8707746011679214305340) (lf 827429)) (node (lf 43435743043599) (lf 7600878309163263246382) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 134148203995184) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 891806189405683748) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3260753) (lf 129749620228132) (lf 155655)) (node (lf 22542605918217) (lf 783705503086870544) (lf 7969939303522319876164) (lf 22542605918217)) (node (lf 1728595) (lf 8855364992568851546158) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 1044957721445335096) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 3219847) (lf 765703199339659302) (lf 2885804043)) (node (lf 130853629116558) (lf 9664659472) (lf 130853629116558) (lf 130853629116558)) (node (lf 47834326425623) (lf 138552827412566) (lf 47834326425623) (lf 47834326425623)) (node (lf 138554908754132) (lf 1044950569250971730) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 5704491029) (lf 878297595318222876) (lf 972875381952888880) (lf 5704491029)) (node (lf 66524279136281) (lf 16912449560) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441811996) (lf 1004400582565707784) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056887) (lf 8707709954294892953608) (lf 1056887) (lf 1056887))) (node (node (lf 846764701413228692) (lf 954870335869190202) (lf 846774591849726002) (lf 846764701413228692)) (node (lf 11953940565910645915652) (lf 8855446047466539712540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 122606686961702) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 7969840197942238478356) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1044936275599491108) (lf 1597587)) (node (lf 57727649128457) (lf 85771570872336) (lf 9002984000946279481426) (lf 57727649128457)) (node (lf 133605092909203) (lf 1008901982096457774) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695729) (lf 909834883244310596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286277) (lf 107212047581200) (lf 828753597075750950) (lf 1286277)) (node (lf 837769598262853778) (lf 8855446040869469945872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 8265105228598277226574) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 129757338239068) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 837761900606865448) (lf 882808885621522480) (lf 14429642899)) (node (lf 138001394393267) (lf 131949449314328) (lf 138001394393267) (lf 138001394393267)) (node (lf 106389051217826615441096736) (lf 122605478903828) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023663) (lf 81369229459476) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 15033983072) (lf 7748524324844804292664) (lf 1269903)) (node (lf 963883583311200390) (lf 837761897721184296) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 882798991828877354) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 1098959680724140052) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1062957271447273508) (lf 1006706695)) (node (lf 102816082649227) (lf 8855193839290336739344) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 1080963974181027894) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541480) (lf 122608834707526) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 963877532305375248) (lf 846770192460939306) (lf 13892968591)) (node (lf 4094107669) (lf 783718697226534936) (lf 4094107669) (lf 4094107669)) (node (lf 123159866687700) (lf 9298140914424935563348) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846315739) (lf 846751500763168776) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 11678277678) (lf 108857020432432) (lf 84628054252200188107210760)) (node (lf 499741) (lf 783712105122873372) (lf 499741) (lf 499741)) (node (lf 1990885) (lf 1044916484390510612) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 765693306687799316) (lf 2105569) (lf 2105569))) (node (node (lf 1319057) (lf 113262784872526) (lf 7969939296925250109496) (lf 1319057)) (node (lf 8634058124478159274122) (lf 8855401018067335692328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957033582760) (lf 122609103093808) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522871) (lf 828753594659684388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3375473) (lf 118753162035236) (lf 1122313)) (node (lf 7315365925) (lf 8855256889685120040976) (lf 7315365925) (lf 7315365925)) (node (lf 134704470319253) (lf 117661569302606) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 111057050501194) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 113262784528408) (lf 7453331375972059414570) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 1008901980485435416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331803290) (lf 9298167939321234718810) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658288700) (lf 8707628889501600137224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 878304194132918326) (lf 134148203872304) (lf 8043618171440365453450)) (node (lf 17181409464) (lf 138548935098396) (lf 17181409464) (lf 17181409464)) (node (lf 7047258181) (lf 111057050353700) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 6936777493816350752788) (lf 3490065) (lf 3490065))) (node (node (lf 88859811120682653817520134) (lf 119859854639194) (lf 8707755018878469062716) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 8855256906177794457646) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 1004410480989077554) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 972870983906312228) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 97861903990820) (lf 1138821)) (node (lf 57727649128487) (lf 927820693310210064) (lf 1098986069003305028) (lf 57727649128487)) (node (lf 102158438020456222141603906) (lf 8265096203806836424750) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 1004410481660166204) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269899) (lf 3441021) (lf 846767993437683750) (lf 1269899)) (node (lf 62125695688721) (lf 927820696129224720) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415315) (lf 138553095848026) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 1098993765584724050) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 13087506460) (lf 1098976173398310960) (lf 85771907383428)) (node (lf 66524279021593) (lf 981901273039798296) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 909801897895477256) (lf 778327) (lf 778327)) (node (lf 974959) (lf 8560262102494514708488) (lf 974959) (lf 974959))) (node (node (lf 778273) (lf 107214866939962) (lf 1062947375842721842) (lf 778273)) (node (lf 1026937276495052932) (lf 95668786282536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 1004410480183771174) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 7748515297854340235284) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3195229) (lf 891816085010481188) (lf 2483101701)) (node (lf 128105521160359) (lf 8264843985735028801552) (lf 8707908156658962727000) (lf 128105521160359)) (node (lf 8929206032956583854226) (lf 1135002771931463726) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926084153393) (lf 1004418178778546244) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5301739535) (lf 878294295977984016) (lf 7453331373773036159014) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 9298239956233342550032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 9298140911126400680014) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643491687329514818043960) (lf 1062977070374420584) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 963870385950048390) (lf 981891932425502760) (lf 945859281344233520) (lf 963870385950048390)) (node (lf 846779546229620890) (lf 7822176177757792567324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709958062240) (lf 81370236190740) (lf 123709958062240) (lf 123709958062240)) (node (lf 2105473) (lf 1044916484390027284) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 16107724912) (lf 909828285167910968) (lf 1826959)) (node (lf 1663051) (lf 119858042454056) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1004421475568648234) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178801) (lf 9002956945263654748180) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 945864778902454308) (lf 4764852231)) (node (lf 1053937981793255562) (lf 6862972500923845558288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610181) (lf 138550948364346) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896979) (lf 108858027245638) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398537) (lf 1080953530431176720) (lf 93463857463338) (lf 44533509398537)) (node (lf 7852204053) (lf 981877083783626776) (lf 7852204053) (lf 7852204053)) (node (lf 1794139) (lf 1080980466855444564) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1044909887320260616) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 954858784151683107) (lf 1062958370958917680) (lf 6107144219)) (node (lf 12685107357) (lf 8043600157037493141532) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 828743699055116308) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 1008922877850550356) (lf 9002983986652628320312) (lf 303139)) (node (lf 1941701) (lf 9298140890235679752232) (lf 1941701) (lf 1941701)) (node (lf 7315742795) (lf 122609640030256) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 972868784883023908) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 134148203872292) (lf 9740061023700435124228)) (node (lf 1433647) (lf 7822257235954015617040) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 13825409102) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 1062960569982378058) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 119859854393368) (lf 8707709972986590625834) (lf 14161191059)) (node (lf 135802102669491) (lf 12214255640) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 9298240000213807661152) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 882780298319101960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478020867438799962132) (lf 954870335600754742) (lf 118753430536240) (lf 10478020867438799962132)) (node (lf 565315) (lf 927827293198991388) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 122609640030244) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 8707664924895688933396) (lf 3375385) (lf 3375385))) (node (node (lf 127005338443943) (lf 123156242038880) (lf 1062952873400860732) (lf 127005338443943)) (node (lf 1071978770998050958) (lf 8855274920576303972398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314408036) (lf 1004418177570586674) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 1098971775351734308) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 846777889042399268) (lf 1138823)) (node (lf 31339370061861) (lf 1008885487810838544) (lf 9003074066341757288518) (lf 31339370061861)) (node (lf 120410953392339) (lf 8265105211006091182126) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911023) (lf 1004421476776607804) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3383707) (lf 972868784883105830) (lf 11476885643)) (node (lf 62125695639569) (lf 9298113855443775946768) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415255) (lf 16107110512) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880279) (lf 1044953867785855064) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 981891931620196380) (lf 909828284765110320) (lf 954848892909928580)) (node (lf 33539064487979) (lf 1135024762163740696) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 74773166784520) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 765693303332306964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 13826023502) (lf 1098976173398655026) (lf 778263)) (node (lf 56630687883271) (lf 8043564134837543878696) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 1004418176765280294) (lf 15638257863) (lf 15638257863)) (node (lf 3375401) (lf 9002893894868871446548) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 972880879511109668) (lf 4630814725)) (node (lf 127555698237606) (lf 6420223621556246741008) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933972369477) (lf 131953610063926) (lf 48933972369477) (lf 48933972369477)) (node (lf 111225898279995991998988336) (lf 122608700588100) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 8560136018197622521894) (lf 9731956875)) (node (lf 7852204083) (lf 10469212184) (lf 7852204083) (lf 7852204083)) (node (lf 66526426865689) (lf 9298239990318203011150) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615707) (lf 1099008066416705644) (lf 8389615707) (lf 8389615707))) (node (node (lf 48930482233365) (lf 1080956277062393896) (lf 1062952873400696880) (lf 48930482233365)) (node (lf 1126002723126591642) (lf 6715398554930970476572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 1004410478975811604) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 6789149498030877360148) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 16912769148) (lf 8707773031077955321912) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 138549740404776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860044840) (lf 1044957720505810986) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391797) (lf 9002983966861419020308) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 1098987168514752548) (lf 11208302727)) (node (lf 4094042155) (lf 8264925050528321617936) (lf 4094042155) (lf 4094042155)) (node (lf 51132995510293) (lf 8855392020763685584954) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 1062972120894373958) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 1135014318145765392) (lf 1062942977795948586) (lf 9731956873)) (node (lf 7852040213) (lf 1134999473395925016) (lf 7852040213) (lf 7852040213)) (node (lf 67626206978123) (lf 8855419057754612645974) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 6936723444023752441864) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537361547) (lf 981891932828155950) (lf 1044946171204288560) (lf 10537361547)) (node (lf 138551150198940) (lf 8855274910680699322396) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 14965669924) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 909808493555744788) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 981902379597906006) (lf 9003074058645175894072) (lf 1400995)) (node (lf 61028331806795) (lf 1080956277599633448) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846266603) (lf 14966030384) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 93461709930532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454789) (lf 3195253) (lf 1044953867785797668) (lf 92918464454789)) (node (lf 91277957943850287122137102) (lf 837748703581650960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9002984002601856041108) (lf 123159530176596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389599349) (lf 122609640030288) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 131954482479128) (lf 9002983978956046925866) (lf 14161240211)) (node (lf 828762948696850582) (lf 102262634922008) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057749) (lf 122610042732607) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 1044909887320358920) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164998020239958036) (lf 1080963977066709046) (lf 127550328897584) (lf 10478164998020239958036)) (node (lf 1614019) (lf 8855392004271011168284) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 14966030372) (lf 15906709733) (lf 15906709733)) (node (lf 3244315) (lf 7453313349478921994260) (lf 3244315) (lf 3244315))) (node (node (lf 6715398561535624495238) (lf 131952335061104) (lf 8707836083671761879100) (lf 6715398561535624495238)) (node (lf 53331750412305) (lf 117659421818926) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091621) (lf 1098976173398679602) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260747) (lf 107756703318052) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 118753161773092) (lf 90117)) (node (lf 1384489) (lf 138551552344184) (lf 9003074060844199149628) (lf 1384489)) (node (lf 1513271052884099088) (lf 7822347324439237607470) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1957999) (lf 122607895183416) (lf 1957999) (lf 1957999))) (node (node (lf 92368641532038) (lf 3449251) (lf 1062977062656868388) (lf 92368641532038)) (node (lf 96218677297294) (lf 119856431841296) (lf 96218677297294) (lf 96218677297294)) (node (lf 65426915254343) (lf 123159664394326) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 1004421478253002834) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 756694358065217564) (lf 846774590507466800) (lf 46731190542357)) (node (lf 1515577) (lf 15033171992) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 1004393985495842824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606910140) (lf 7231970428395444469768) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103914654638229) (lf 1135014320695902262) (lf 1099008059235991600) (lf 103914654638229)) (node (lf 1459221260487139394) (lf 8855419025868775440412) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443547845) (lf 134148203995172) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 8707691946493453205524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3211609) (lf 945857082320945188) (lf 1335435)) (node (lf 57727112224777) (lf 6420169578360718196752) (lf 1062968266563715152) (lf 57727112224777)) (node (lf 133604958691475) (lf 981880384332185646) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129856946257) (lf 1099000917242314812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537279621) (lf 3539327) (lf 7453313359374526644262) (lf 10537279621)) (node (lf 133603213631667) (lf 8855419019271705673744) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 954876378753957966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 127550328922204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691175955) (lf 107212853674012) (lf 1044936275599491120) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 1080987063388209176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800609) (lf 1062972116733624328) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056439) (lf 882786895388770324) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 14631067738) (lf 9002857885863061717048) (lf 1319055)) (node (lf 127008023109831) (lf 7822257249148155150376) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1098969576328912934) (lf 16577781927) (lf 16577781927)) (node (lf 3440941) (lf 972858889278717972) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1613957) (lf 3490145) (lf 107757508788260) (lf 1613957)) (node (lf 1400875) (lf 7895963147455695224848) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 981884782378696758) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 1099000917779185732) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 8707908129171172032550) (lf 13892706443)) (node (lf 7852154917) (lf 1080949679992307736) (lf 7852154917) (lf 7852154917)) (node (lf 12691900407449987481624) (lf 8265123246295321624660) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 16980599019) (lf 765686706262540296) (lf 16980599019) (lf 16980599019))) (node (node (lf 84626873552489231146975240) (lf 819750800632234030) (lf 1044942872669356080) (lf 84626873552489231146975240)) (node (lf 4094124061) (lf 8043564128240474112028) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 1004418175557320724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 7231889370199221420052) (lf 2105597) (lf 2105597))) (node (node (lf 10805813393) (lf 981897981551394894) (lf 1044936275599687736) (lf 10805813393)) (node (lf 15772377291) (lf 9298113868637915480104) (lf 15772377291) (lf 15772377291)) (node (lf 1080992019110461608) (lf 108858027065392) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408183) (lf 9003074038853966594068) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 1062960569982205988) (lf 13355901063)) (node (lf 4094042149) (lf 7822239221555506102288) (lf 4094042149) (lf 4094042149)) (node (lf 119311307530389) (lf 1008908579166224442) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 1004418179181199434) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 107214866432024) (lf 8707691958588081111082) (lf 3422724115)) (node (lf 1499191) (lf 954858784151683096) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868874) (lf 1135024762164019286) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 8707610875103090622472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 1135002774548742190) (lf 6174670896) (lf 12550627467)) (node (lf 17248526521) (lf 123155772080156) (lf 17248526521) (lf 17248526521)) (node (lf 1876069) (lf 122608700391460) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1044916484390125588) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1008926174237950042) (lf 9002893916859104002108) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 7822239238048180518958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 1004403883919212594) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 909820588183601188) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 134148203610148) (lf 155659)) (node (lf 57727112241189) (lf 819734300642705424) (lf 9002956971651933814852) (lf 57727112241189)) (node (lf 50033618231379) (lf 927837188803641390) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 1062972119954849848) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033385995) (lf 3375485) (lf 6936741474914936373286) (lf 5033385995)) (node (lf 3288719401) (lf 138548129792016) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615636) (lf 1044957723190165586) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 83418980732527781374738436) (lf 819744752848519196) (lf 97862709297200) (lf 83418980732527781374738436)) (node (lf 3825541145) (lf 981897974504865816) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 972852292208951304) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 1008908582051905594) (lf 7969840214434912895026) (lf 270363)) (node (lf 11953940565910645915652) (lf 9298167905236374257692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 1004400584578973734) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 8707709960891962720276) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 1062950674377408548) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 7600761199080276983824) (lf 1098993765584699474) (lf 57728185999369)) (node (lf 8929206034056162730178) (lf 9298167915131978907694) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 70926084186193) (lf 1004413780731969604) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85771571773572) (lf 734172510832263184) (lf 8560118003799113007142) (lf 85771571773572)) (node (lf 1089973376620322978) (lf 1008885489422041104) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882133) (lf 8855401038958056620110) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 134148203995228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 878304193193394216) (lf 891816085010481200) (lf 12282159239)) (node (lf 103916399583387) (lf 6420223628153316507676) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537184) (lf 1004393986301149204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 945837291111481364) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 16107044899) (lf 891813887463702584) (lf 1826971)) (node (lf 1035941177349128326) (lf 113260972589096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 1004411579963850794) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 7969939277134040809492) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1098986069003108388) (lf 1543577607)) (node (lf 129205167055019) (lf 756683910288834576) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076869) (lf 123157785346106) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753663525096) (lf 945864779774967878) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 882798990016774186) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 11274616856) (lf 7852236857) (lf 7852236857)) (node (lf 14564376788) (lf 8855446078252865290324) (lf 14564376788) (lf 14564376788)) (node (lf 16846315707) (lf 882780298319003656) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 13087653934) (lf 972886377069330480) (lf 84628054252200188107194376)) (node (lf 1024061) (lf 9297942725255005323292) (lf 1024061) (lf 1024061)) (node (lf 1876163) (lf 1044957719029415956) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707628896098669903892) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 1135020368882270286) (lf 945857082992246840) (lf 15100813457)) (node (lf 15906463941) (lf 963862687287787560) (lf 15906463941) (lf 15906463941)) (node (lf 131957033566376) (lf 5369225264) (lf 131957033566376) (lf 131957033566376)) (node (lf 3359035) (lf 846767993437601828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271623) (lf 3408241) (lf 6174670884) (lf 13745036271623)) (node (lf 1351112876781551652) (lf 819734305072136208) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 134704738771141) (lf 119860592590926) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 122609103241290) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 116561319460888) (lf 846770193803214890) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1080959575597105176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1080983765390327898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 801715503818473480) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 12215148598) (lf 972892974139195440) (lf 1286173)) (node (lf 140750106329248) (lf 7822347314543632957468) (lf 140750106329248) (lf 140750106329248)) (node (lf 7047258149) (lf 122609103093796) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 801722102901522452) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120685952352403462) (lf 1135026963804553306) (lf 8560199080687033729084) (lf 88859811120685952352403462)) (node (lf 131405532684431) (lf 819750797746552878) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 1004411580500721714) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 93464662720548) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 972875381952888868) (lf 1204357)) (node (lf 31338833174537) (lf 954842291477086224) (lf 8707908145663846449220) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 8855392014166615818286) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 1004411581171810364) (lf 16040943823) (lf 16040943823))) (node (node (lf 1400971) (lf 3506557) (lf 882796790993518630) (lf 1400971)) (node (lf 3288670225) (lf 8043735258429244735504) (lf 3288670225) (lf 3288670225)) (node (lf 119311441748119) (lf 131956428636256) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 927848736091652124) (lf 846777889042399280) (lf 954848892909928580)) (node (lf 12416639145) (lf 1008922871206674456) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 122604673957896) (lf 778319) (lf 778319)) (node (lf 974943) (lf 8707836055084459556872) (lf 974943) (lf 974943))) (node (node (lf 221207) (lf 1135009371618508858) (lf 1098976173398556722) (lf 221207)) (node (lf 1630279) (lf 7600842277067709333544) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 7969876226739257507860) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 909830483788398628) (lf 4630585349)) (node (lf 128104447402121) (lf 8855139796094808195088) (lf 9003056061838852423768) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 7822257256844736544822) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129454063665) (lf 972885278027612228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301723147) (lf 783715955024183312) (lf 846767994779959334) (lf 5301723147)) (node (lf 4094107699) (lf 1134986279257047056) (lf 4094107699) (lf 4094107699)) (node (lf 66526426882073) (lf 1008919574282502222) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 1099005860212703327) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13745439023113) (lf 1008898686447255592) (lf 972880879511109680) (lf 13745439023113)) (node (lf 1126003273486450858) (lf 8264898035527627112476) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140752589668512) (lf 122605479002132) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 1062930883167944724) (lf 8658067577) (lf 8658067577))) (node (node (lf 999887088542466190) (lf 1335416) (lf 7748542339243313807416) (lf 999887088542466190)) (node (lf 58829979639883) (lf 123156577386536) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044900) (lf 93464864456746) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309873) (lf 972858889547218964) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 972886377069330468) (lf 4765048839)) (node (lf 1053944578863022218) (lf 95667175669776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972254741) (lf 927843785873408058) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896947) (lf 122608834805830) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035244966473436872712) (lf 89619862323216) (lf 972870983906361386) (lf 10035244966473436872712)) (node (lf 4093943829) (lf 1008898681950502936) (lf 4093943829) (lf 4093943829)) (node (lf 51133398278219) (lf 9298239993616737894484) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 1062924286098178056) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 954858784151855150) (lf 1098987168514752560) (lf 6107389979)) (node (lf 16980091067) (lf 8855256896282189807644) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 122606686879780) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 846758097833033748) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 1080980471888609364) (lf 1062950674377703480) (lf 319523)) (node (lf 15839346884) (lf 8855446054063609479208) (lf 15839346884) (lf 15839346884)) (node (lf 7315742763) (lf 118753631862832) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 91265639432228) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098481635332) (lf 3506545) (lf 972892974139195428) (lf 9740061028098481635332)) (node (lf 26941189349415) (lf 8043618164838932889616) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098997070630109380) (lf 138552290541646) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131123) (lf 1062972121162809418) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013723795) (lf 123156241842200) (lf 972870983906623530) (lf 12013723795)) (node (lf 101717107859607) (lf 1008906378532012056) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 1135039055815180400) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180221) (lf 909801896485978120) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164982626875818004) (lf 981891933365026870) (lf 1044953867785797680) (lf 10478164982626875818004)) (node (lf 581699) (lf 7896161312436369653788) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 118753631862820) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 9002812830075578630164) (lf 3408153) (lf 3408153))) (node (node (lf 100616656707719) (lf 123158389522528) (lf 1098981670956695612) (lf 100616656707719)) (node (lf 1071978770998018190) (lf 837765196256067630) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091627) (lf 1004421476105519154) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162443) (lf 97859890708516) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 882806686598234148) (lf 1204359)) (node (lf 26940786647049) (lf 1080943082922508304) (lf 9002956974950468698186) (lf 26940786647049)) (node (lf 133605092925651) (lf 8855401021365870575662) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040714415) (lf 122608163717180) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3408255) (lf 91265639514150) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 8265105194513416765456) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116164759) (lf 138554572243056) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 1044957723592818776) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558702747780) (lf 1008913529384468508) (lf 101160438923312) (lf 116558702747780)) (node (lf 67623924883483) (lf 1008926169741606936) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827023) (lf 122604674056200) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 81367081975828) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 14227767331) (lf 8707908135768241799218) (lf 778255)) (node (lf 12027736550504854511682) (lf 8264925063722461151272) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1004421475300212774) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 7969885233938512265236) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122437) (lf 3375457) (lf 103360267517988) (lf 1122437)) (node (lf 127554691580040) (lf 6862945479326081286160) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610195) (lf 12214796342) (lf 64327403610195) (lf 64327403610195)) (node (lf 111225898279995991730552880) (lf 1044942872669577284) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 8707709970787567370278) (lf 9731956871)) (node (lf 4094058533) (lf 927827290380009496) (lf 4094058533) (lf 4094058533)) (node (lf 66526963769369) (lf 1135020364117508174) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615675) (lf 666607514057605128) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 92369916461096) (lf 1098981670956531760) (lf 31337759285257)) (node (lf 1548349) (lf 6862972507520915324956) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1004411578487455764) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8707610881700160389140) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 16912449603) (lf 9002920936257845018680) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 8855364989270316662824) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860028456) (lf 1099000916034355242) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424565) (lf 1062930883168403476) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 111056043720740) (lf 13355786375)) (node (lf 7315267627) (lf 8855220860888101011472) (lf 7315267627) (lf 7315267627)) (node (lf 64327672045589) (lf 954865383637680186) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 1098987168514957382) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 107212852920344) (lf 1098971775351783466) (lf 10805715081)) (node (lf 11363716799950966112292) (lf 819750793317302296) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 51133398212635) (lf 981902374564741206) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558109) (lf 7231871349203642138632) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550643867) (lf 1008901984982138926) (lf 1062960569982206000) (lf 12550643867)) (node (lf 516155) (lf 113260167282716) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 122607492284452) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 81369229557780) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 1008923975214694486) (lf 7305793462074738245692) (lf 1466531)) (node (lf 61028331806791) (lf 9298239969427482083368) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 127550328922160) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 828755793682972708) (lf 3178821) (lf 3178821)))) (node (node (node (lf 756683911430455428) (lf 3277173) (lf 1062968266563715108) (lf 756683911430455428)) (node (lf 96218744414351) (lf 9297996761853464100880) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 131955623329876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131093) (lf 122610042732624) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161436819) (lf 10939727896) (lf 1098971775352143914) (lf 14161436819)) (node (lf 1107986675685277862) (lf 13825064984) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555767837) (lf 127558314950719) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 1062924286098276360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361557) (lf 1080971125167358006) (lf 129749620588592) (lf 10537361557)) (node (lf 1630403) (lf 954848890963263516) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 127550328922148) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 828743700665794580) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707362447522) (lf 131954482544752) (lf 9002983988851651575868) (lf 8486322024707362447522)) (node (lf 62127843434513) (lf 123156980039726) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 1099000916571226162) (lf 16175177957) (lf 16175177957)) (node (lf 3359055) (lf 108856349163556) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 6174408740) (lf 286725)) (node (lf 26940786663461) (lf 702640708586242064) (lf 8707755023276515573828) (lf 26940786663461)) (node (lf 12396716473473078771728) (lf 8043708253324154880046) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 1004418177973239864) (lf 7584211023) (lf 7584211023))) (node (node (lf 92368641532036) (lf 3506553) (lf 1099005860212703268) (lf 92368641532036)) (node (lf 130853629149350) (lf 123154966773776) (lf 130853629149350) (lf 130853629149350)) (node (lf 48934106488855) (lf 131955757547606) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980628) (lf 115455097012306) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677893637) (lf 878294296783290396) (lf 882803388063301680) (lf 1677893637)) (node (lf 3825655833) (lf 16107044888) (lf 3825655833) (lf 3825655833)) (node (lf 12839492374438441861148) (lf 74771018940424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703804) (lf 7305757404690416893960) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12684894365) (lf 12483584058) (lf 6936804531906789441586) (lf 12684894365)) (node (lf 1459212463387459588) (lf 981870488727535644) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1099008067021611204) (lf 134155384815652) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 9002839851673342902292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3227993) (lf 972878680487821348) (lf 1597579)) (node (lf 31339370061833) (lf 6715317483540607893520) (lf 1098997064119550032) (lf 31339370061833)) (node (lf 133605361377491) (lf 9298140893534214635566) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856716849) (lf 891820484734795844) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187973) (lf 123156241842243) (lf 828753596270444582) (lf 1187973)) (node (lf 133602945163411) (lf 981863891657768976) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 9298113889528636407886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 127558314950748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 1062950674377408560) (lf 5838921751)) (node (lf 103916399648939) (lf 123153356161048) (lf 103916399648939) (lf 103916399648939)) (node (lf 70925010313297) (lf 1098953083654496264) (lf 70925010313297) (lf 70925010313297)) (node (lf 2056431) (lf 891794094777729044) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 14631329882) (lf 7453376419664914595896) (lf 1826977)) (node (lf 118211393151111) (lf 8264979106917989695528) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1099000915765919782) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 1044916484390387732) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 945863679390810148) (lf 13221666949)) (node (lf 3959808043) (lf 8043537100045640073232) (lf 3959808043) (lf 3959808043)) (node (lf 64327135158341) (lf 8855446061760190873654) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507124990184) (lf 909835982755938374) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 954870333050617872) (lf 801734195516145706) (lf 11745222791)) (node (lf 7852154901) (lf 85769960259608) (lf 7852154901) (lf 7852154901)) (node (lf 123709622509781) (lf 8855419056655101018196) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980599003) (lf 74770012209160) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210772) (lf 878301994572759086) (lf 1062957271447273520) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 8264925057125391384604) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 1004421474092253204) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 7453250299084138692628) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319069) (lf 1008919577168183374) (lf 1062950674377605176) (lf 1319069)) (node (lf 14698504331) (lf 8043744278822639026216) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110461608) (lf 122608834625584) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424567) (lf 765703198936973348) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 1098989367538040868) (lf 13356032135)) (node (lf 7315267621) (lf 8043600150440423374864) (lf 7315267621) (lf 7315267621)) (node (lf 134704470319301) (lf 1080966173204283450) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 972888576562495562) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 1335320) (lf 7231970447087142141994) (lf 5570207763)) (node (lf 31339772796967) (lf 963865983540641816) (lf 31339772796967) (lf 31339772796967)) (node (lf 999919527894007962) (lf 8855446081551400173658) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68726792364093) (lf 765686706665242632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 1135014320159031342) (lf 127550328799280) (lf 14698111115)) (node (lf 17248526497) (lf 131951865233436) (lf 17248526497) (lf 17248526497)) (node (lf 7315726437) (lf 108858027065380) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 1062930883168043028) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120685952419553314) (lf 1008926176385433690) (lf 891816085681651772) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 8043600166933097791534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 1004406082942500914) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 93463857414180) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 828760191729549348) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 837748699420622864) (lf 972885277826285636) (lf 31339370061863)) (node (lf 63228026216531) (lf 9298086850338686091310) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194343) (lf 1098979471933562936) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3391869) (lf 8707628905994274553894) (lf 5033517067)) (node (lf 3288719377) (lf 8265069165716397735952) (lf 3288719377) (lf 3288719377)) (node (lf 103367511432038939215052822) (lf 131956025983066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980628) (lf 1062964968028889170) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670547) (lf 878301993364799516) (lf 1044932977064558640) (lf 117108525670547)) (node (lf 8120639529) (lf 1008919572671741976) (lf 8120639529) (lf 8120639529)) (node (lf 794719) (lf 891787499385962504) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 1044909887320621064) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 1080966176089964602) (lf 8707709977384637136946) (lf 270359)) (node (lf 15369674949) (lf 1080949680529866780) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 1004403883113906214) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 9002857866071852417044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1098979471933243428) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 7822122127965194256400) (lf 9003074072938827055186) (lf 89462576903014139050622984)) (node (lf 8043744303020015894674) (lf 1080959576134516782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722499121) (lf 122608700489796) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 878287698908119056) (lf 8707691956389057855526) (lf 1171471)) (node (lf 1089971177395601554) (lf 9298167898639304491024) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106603545) (lf 8265123242996786741326) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445950943288) (lf 134155384815708) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 11275624488) (lf 909830483788398640) (lf 14429642887)) (node (lf 138001394393259) (lf 6862945485923151052828) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 765693306889125908) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 972858889278357524) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 16107462768) (lf 8707755016679445807160) (lf 1237135)) (node (lf 1035945575395639430) (lf 116559507521576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500754985) (lf 1004413778987139114) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 945837291782946836) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 909835981346619428) (lf 2617319431)) (node (lf 837765199679471754) (lf 9297915697060171284496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672078421) (lf 131953878499386) (lf 64327672078421) (lf 64327672078421)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 891806189405732906) (lf 1187857)) (node (lf 3825508373) (lf 927833887449874456) (lf 3825508373) (lf 3825508373)) (node (lf 15034163414) (lf 1008922872817385556) (lf 15034163414) (lf 15034163414)) (node (lf 16846250203) (lf 74772159692808) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 927837191689322542) (lf 108857825738800) (lf 1269787)) (node (lf 8389107741) (lf 100066027552796) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1062972117538930708) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 9002776801278559600660) (lf 3187075) (lf 3187075))) (node (node (lf 1843361) (lf 963886881576763476) (lf 9002956965054864048184) (lf 1843361)) (node (lf 1663173) (lf 8855419032465845207080) (lf 1663173) (lf 1663173)) (node (lf 1925227) (lf 6375997488) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 882796790993436708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 127550328799268) (lf 13745036271621)) (node (lf 11068532865974057386020) (lf 9297978747454954586128) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 119311307415701) (lf 123159127523406) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 1044946171204460618) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 117658683621400) (lf 846770194608521258) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 95665565057048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 9298239996915272777818) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 828737101985349640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069845) (lf 13087719478) (lf 1044950569250865200) (lf 51129237069845)) (node (lf 17181409440) (lf 8043708243428550230044) (lf 17181409440) (lf 17181409440)) (node (lf 7852630117) (lf 14965932068) (lf 7852630117) (lf 7852630117)) (node (lf 3227925) (lf 7969795161945964691476) (lf 3227925) (lf 3227925))) (node (node (lf 100617059377319) (lf 1135026965952036954) (lf 8707773033276978577468) (lf 100617059377319)) (node (lf 1071978770998051014) (lf 9297978763947629002798) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194667) (lf 1004413779524010034) (lf 7584194667) (lf 7584194667)) (node (lf 3260743) (lf 1044928579017981988) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1044932977064558628) (lf 1335429)) (node (lf 57728185999399) (lf 963849490866044944) (lf 9002956972751445442630) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 954858786567913518) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 1004413780195098684) (lf 16040943791) (lf 16040943791))) (node (node (lf 1663115) (lf 3539325) (lf 891803990382477350) (lf 1663115)) (node (lf 7583703081) (lf 8265096187314162008080) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415303) (lf 15033368672) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 118753631895640) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 954870333855924252) (lf 882806686598234160) (lf 116558702747794)) (node (lf 12416630952) (lf 1080980466318344216) (lf 12416630952) (lf 12416630952)) (node (lf 1843423) (lf 1004418174752014344) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 9002983960264349253640) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 1135014320964337722) (lf 8560262125584258891826) (lf 221199)) (node (lf 56630687948871) (lf 7822203205952626606120) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040927463) (lf 1004413778718703654) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 882786896999645204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3277149) (lf 103359462211620) (lf 2483200005)) (node (lf 128105521160329) (lf 702640714760290320) (lf 9003074076237361938520) (lf 128105521160329)) (node (lf 1744981) (lf 113261912113206) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 1004421477313478724) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723143) (lf 878297594512916496) (lf 7748479278952925855782) (lf 5301723143)) (node (lf 3825623077) (lf 756690501989793816) (lf 3825623077) (lf 3825623077)) (node (lf 66526963769429) (lf 9298167932724164952142) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955257345633878072) (lf 1099005867393450088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945346069) (lf 1008913530189774888) (lf 103360267518000) (lf 48929945346069)) (node (lf 1126003273486450842) (lf 8855193845887406506012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564909216) (lf 1004400583371014164) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067569) (lf 1098959680723779604) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 1597560) (lf 7969903268128231079992) (lf 1318945)) (node (lf 12175328519692063694914) (lf 131952670539816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282160193960349040680) (lf 122606955757610) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326257) (lf 8560262109091584475156) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 108857825738788) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 7822203192758487072784) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610133) (lf 8043735281518988918842) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255332435) (lf 1044957722384859206) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035389090458612408334) (lf 107212048367632) (lf 93464662769706) (lf 10035389090458612408334)) (node (lf 7852236837) (lf 1080956277062172696) (lf 7852236837) (lf 7852236837)) (node (lf 67626206978131) (lf 1135023662652391508) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 747672308155727880) (lf 2072701) (lf 2072701))) (node (node (lf 85232590957988797898440714) (lf 954870335063883822) (lf 972888576092618800) (lf 85232590957988797898440714)) (node (lf 139100906021021) (lf 102265050841116) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 122606955348004) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 882786895388868628) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 116561319755860) (lf 1098979471933538360) (lf 352291)) (node (lf 1695823) (lf 1008898683561574440) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 122610042732592) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 1044926379994693668) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098951421956) (lf 3539313) (lf 115454895603748) (lf 9740061028098951421956)) (node (lf 26941189316623) (lf 8264979093723850162192) (lf 26941189316623) (lf 26941189316623)) (node (lf 972894631594852500) (lf 117661971955796) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727597867109) (lf 1098989367538212938) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161207443) (lf 123158389325848) (lf 1062942977796210730) (lf 14161207443)) (node (lf 135802102669479) (lf 1080963973643681816) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 122606687084582) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719085) (lf 74772159791112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 1008906383028650038) (lf 1062968266563715120) (lf 85837127663781805736280084)) (node (lf 614467) (lf 8043735265026314502172) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 122610042732580) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 6936804515414115024916) (lf 3424537) (lf 3424537))) (node (node (lf 127005875314855) (lf 1135030262339436640) (lf 8707809062073997606972) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 113261375242286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 122607492628530) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 101158828245028) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 891813885987192868) (lf 1335431)) (node (lf 57727649128485) (lf 79172890460176) (lf 9002983996548232970314) (lf 57727649128485)) (node (lf 118211795902611) (lf 963865985822670894) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 1044957721713770556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537279627) (lf 3441023) (lf 1044926379994775590) (lf 10537279627)) (node (lf 1466419) (lf 8855401004873196158992) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 16912449656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1062968266563772504) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 945857082320945200) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 1080983764853276696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 1044909887320743944) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 801722100888141844) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 14228676692) (lf 9003056040948131495986) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 8855220874082240544808) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 122606687322150) (lf 16040911047) (lf 16040911047)) (node (lf 3506473) (lf 8707754996888236507156) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 1044938474622779428) (lf 10000343173)) (node (lf 1044936279962468488) (lf 92368640737296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933972369429) (lf 138550679928886) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192107241) (lf 1044957722250641476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 878304191582781456) (lf 8707745999584586399782) (lf 11745239183)) (node (lf 4094058517) (lf 954848888546885656) (lf 4094058517) (lf 4094058517)) (node (lf 12691900407449987498068) (lf 8043744303011894837332) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8255332443) (lf 666607514862911496) (lf 8255332443) (lf 8255332443))) (node (node (lf 48929945329673) (lf 107213658980392) (lf 107757508788272) (lf 48929945329673)) (node (lf 499771) (lf 95667980976156) (lf 499771) (lf 499771)) (node (lf 843843) (lf 909808494965243924) (lf 843843) (lf 843843)) (node (lf 8657969249) (lf 765693303735009300) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 16913031292) (lf 945857082321141816) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 8265096200508301541416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404841) (lf 122607492284464) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506485) (lf 1098959680724238356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 945866977925742628) (lf 11208351879)) (node (lf 4093992997) (lf 783705508053106704) (lf 4093992997) (lf 4093992997)) (node (lf 64327135043605) (lf 963872582892437562) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 1099000917913403462) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 95668450738200) (lf 6936777505910978658346) (lf 87970662170760)) (node (lf 11363716799950966112276) (lf 837765192095219736) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626072629275) (lf 9298140915524447191126) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889492573) (lf 747672310303211528) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698127515) (lf 1008913530592428078) (lf 1098989367538040880) (lf 14698127515)) (node (lf 516151) (lf 116558702215196) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 122607894986788) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 945837291111579668) (lf 3211529) (lf 3211529))) (node (node (lf 335909) (lf 1008923977362178134) (lf 882808886426894396) (lf 335909)) (node (lf 44535523106831) (lf 1134999473396580392) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 127558314950704) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 846770192460890148) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79174032212100) (lf 3252619) (lf 1098997064119549988) (lf 79174032212100)) (node (lf 131403384971431) (lf 113259361976336) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098997070629994644) (lf 14228062292) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389566549) (lf 14966030416) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 13087211544) (lf 8707908131370195288106) (lf 7748434236364146507923)) (node (lf 1107986675685277846) (lf 14227767320) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057693) (lf 666607518017028104) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 1098953083654111240) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 103914386186389) (lf 100066497855542) (lf 134148203970608) (lf 103914386186389)) (node (lf 1663171) (lf 9298113862040845713436) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 127558314950692) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 7748461254658811691028) (lf 3391773) (lf 3391773))) (node (node (lf 8486285992611741450374) (lf 1135039058432458864) (lf 1062952873400959036) (lf 8486285992611741450374)) (node (lf 62128917192721) (lf 131953073193006) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 1004410481391730744) (lf 16980517101) (lf 16980517101)) (node (lf 3457359) (lf 111055640854564) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 127550328537124) (lf 548869)) (node (lf 31338833174565) (lf 756683904919994384) (lf 1062957271447371844) (lf 31338833174565)) (node (lf 1513271053890756624) (lf 8265069182209072152622) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584210991) (lf 1004421476508172344) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3187075) (lf 1099008059235991588) (lf 1138699)) (node (lf 130853629149326) (lf 131951059927056) (lf 130853629149326) (lf 130853629149326)) (node (lf 65426781003847) (lf 14362280022) (lf 65426781003847) (lf 65426781003847)) (node (lf 138554908754148) (lf 122609640112210) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5704458261) (lf 783715955829489692) (lf 97861903990832) (lf 5704458261)) (node (lf 8120639543) (lf 983064) (lf 8120639543) (lf 8120639543)) (node (lf 12839492372788973043740) (lf 122604673695752) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609204256956) (lf 8560136001704948105224) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12684861589) (lf 13087752250) (lf 9002839868166017318962) (lf 12684861589)) (node (lf 1459221259480481796) (lf 9298140883638609985564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892455) (lf 1004396186532397094) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 846758099175309332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3277145) (lf 101161244229668) (lf 1335443)) (node (lf 57728186064937) (lf 6862891436130552741904) (lf 1099008059235991632) (lf 57728186064937)) (node (lf 120410953375891) (lf 8855446057362144362542) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695761) (lf 1004411581708681284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286289) (lf 89619861536784) (lf 7969822193439333613606) (lf 1286289)) (node (lf 133603213598867) (lf 9298140877041540218896) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 8043744299713359953998) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 129749620613212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 878297596123529256) (lf 1098979471933243440) (lf 12282159251)) (node (lf 103916399648923) (lf 1135030259721961496) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537232) (lf 81370236092436) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056415) (lf 909808493555646484) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 15033720928) (lf 891813886658396216) (lf 1269911)) (node (lf 1035945575865442498) (lf 8855274917277769089064) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 1004406082405629994) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 1062930883168305172) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3539297) (lf 107758314094628) (lf 1105927)) (node (lf 3154468875) (lf 8264898028930557345808) (lf 3154468875) (lf 3154468875)) (node (lf 46734814781461) (lf 1008906380142968886) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541484) (lf 1004413780866187334) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 963859940119330832) (lf 828755793683021866) (lf 13892706439)) (node (lf 4094107685) (lf 1134992876326060056) (lf 4094107685) (lf 4094107685)) (node (lf 123159866687700) (lf 981901275053113428) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980598971) (lf 828737101985251336) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252196339615170568) (lf 837765199141748782) (lf 1098986069003108400) (lf 84628054252196339615170568)) (node (lf 68723570860061) (lf 8855220867485170778140) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 81370236551188) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 7969759133148945661972) (lf 2105585) (lf 2105585))) (node (node (lf 15100813469) (lf 1008919579315667022) (lf 1098979471933440056) (lf 15100813469)) (node (lf 129207314800843) (lf 8265105207707556298792) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108541542568) (lf 111057050353712) (lf 128108541542568) (lf 128108541542568)) (node (lf 3506487) (lf 91262686642212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 115454224498724) (lf 7305658333200028598407)) (node (lf 7315365937) (lf 8264961079325340647440) (lf 7315365937) (lf 7315365937)) (node (lf 117112149942421) (lf 116562057658446) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 1004421477716131914) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 1597464) (lf 7305757423382114566186) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 981880382318559256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967331868826) (lf 1008926171352268890) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658419772) (lf 6936741458422261956616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 837769597188259894) (lf 129749620490288) (lf 14698373275)) (node (lf 12617973920) (lf 10469965852) (lf 12617973920) (lf 12617973920)) (node (lf 7852597349) (lf 122608834625572) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 1098959680723877908) (lf 3457297) (lf 3457297))) (node (node (lf 88859811084653856798556166) (lf 1080983768276009050) (lf 8560181066288524214332) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 8264961095818015064110) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 882803389875388466) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 945849385739436068) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 846774590507466788) (lf 1106053)) (node (lf 26940786663433) (lf 9663873040) (lf 9002983993249698086980) (lf 26940786663433)) (node (lf 50033618214931) (lf 8043735274921919152174) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194319) (lf 1099000916973879352) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171595) (lf 3416479) (lf 828753594659766310) (lf 1171595)) (node (lf 7583703087) (lf 8855364976076177129488) (lf 7583703087) (lf 7583703087)) (node (lf 119311441748167) (lf 14630715482) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908639444) (lf 1062972121699680338) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 117108525670533) (lf 10940022812) (lf 1062947375842476080) (lf 117108525670533)) (node (lf 8120639513) (lf 113257751363608) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 1004411577682149384) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 1062924286098538504) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 102265521111098) (lf 9002857882564526833714) (lf 270351)) (node (lf 14295801989) (lf 9298239962830412316700) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 1004406082137194534) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 7453367392674450538516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 882808885621522468) (lf 1409359877)) (node (lf 101716168335497) (lf 8043483056850111528976) (lf 1098997064119582808) (lf 101716168335497)) (node (lf 8929188018558074372242) (lf 9298239972726016966702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084153425) (lf 945863680263340100) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3154255887) (lf 756694357259911184) (lf 7231970444888118886438) (lf 3154255887)) (node (lf 1089973376418857106) (lf 1080943083460100112) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769431) (lf 8855419053356566134862) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 1062977062656868447) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 13087604776) (lf 103359462211632) (lf 14429905047)) (node (lf 102816351084699) (lf 92369446043676) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471083827036192) (lf 1004396185324437524) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1153058960071049438) (lf 81370034765844) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1826967) (lf 16107044931) (lf 9002902921859335503928) (lf 1826967)) (node (lf 8486466157489704943750) (lf 117659019165736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 972870984376451114) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 8707809040083765051412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 108857020432420) (lf 4764803079)) (node (lf 1053944579064422562) (lf 6715398548333900709904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076821) (lf 12483231802) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 1004421477447696454) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854089) (lf 1008913528579162128) (lf 909820588183650346) (lf 26939175854089)) (node (lf 7852204069) (lf 963862685005709336) (lf 7852204069) (lf 7852204069)) (node (lf 15034163412) (lf 9298167936022699835476) (lf 15034163412) (lf 15034163412)) (node (lf 16846250171) (lf 972852292208590856) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 927848737299611694) (lf 1044943972181000240) (lf 3959660571)) (node (lf 8389107741) (lf 7822239228152575868956) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 1098959680724262932) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 801722100888240148) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 981901280086278228) (lf 8707836081472738623544) (lf 1335331)) (node (lf 1941707) (lf 981877085797302312) (lf 1941707) (lf 1941707)) (node (lf 8255283307) (lf 115455096930352) (lf 8255283307) (lf 8255283307)) (node (lf 3440955) (lf 91264834125860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 129749620490276) (lf 22541666230281)) (node (lf 1351139265865924644) (lf 102264245534736) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 134704738771093) (lf 131955220676686) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 1044957722653294666) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 117660831105048) (lf 8560136020396645777450) (lf 12013707411)) (node (lf 101717107957927) (lf 1135002771930857496) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1080987063925211232) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 846751500763267080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521685) (lf 927848737836482614) (lf 1098993765584617520) (lf 51129505521685)) (node (lf 17181376672) (lf 8265069172313467502620) (lf 17181376672) (lf 17181376672)) (node (lf 7315693637) (lf 115455096930340) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 8560090972305744085012) (lf 3326229) (lf 3326229))) (node (node (lf 96218610196615) (lf 1080987068958376032) (lf 1044938474622943292) (lf 96218610196615)) (node (lf 999912930287337614) (lf 8264979110216524578862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389533805) (lf 122607492530226) (lf 8389533805) (lf 8389533805)) (node (lf 3293511) (lf 1062942977795899428) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1098976173398310948) (lf 1597573)) (node (lf 57727112241161) (lf 981863889643962384) (lf 9002983994349209714758) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 9298113871936450363438) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 1004418178241675324) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3359103) (lf 91264834207782) (lf 11476787339)) (node (lf 7583703057) (lf 954842293893496848) (lf 7583703057) (lf 7583703057)) (node (lf 119311441649815) (lf 138553498501216) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 122610042765400) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558232961156) (lf 963877533110681628) (lf 891813885987192880) (lf 116558232961156)) (node (lf 1531963) (lf 116556286296088) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 1004421473286946824) (lf 1827035) (lf 1827035)) (node (lf 909375) (lf 747678904554389524) (lf 909375) (lf 909375))) (node (node (lf 188431) (lf 13825761358) (lf 9002983983354093436978) (lf 188431)) (node (lf 47834057990151) (lf 7895990182247599030312) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 122606687223846) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 8707745989688981749780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3293533) (lf 945859281344233508) (lf 4630683653)) (node (lf 101166412513416) (lf 9297861653864642740240) (lf 1099008059235991644) (lf 101166412513416)) (node (lf 51133264076883) (lf 123157516910646) (lf 51133264076883) (lf 51133264076883)) (node (lf 111225898279995991999184944) (lf 107758515617860) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 846767995585265702) (lf 5301985295)) (node (lf 3825623061) (lf 783712100156669976) (lf 3825623061) (lf 3825623061)) (node (lf 53332287332377) (lf 1080977168320561230) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 1099008059235991647) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 1080956280485314600) (lf 1044938474622779440) (lf 18143619751945)) (node (lf 1126003273486385306) (lf 756690507358601244) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843877) (lf 882786897200971796) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 747678905225494548) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830105) (lf 16912449571) (lf 909828285973217336) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 11275272232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196222757368004648) (lf 1044928579018416170) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375413) (lf 8707836061681529323540) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 1062958370958917668) (lf 10134560903)) (node (lf 3288686629) (lf 8043564121643404345360) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045637) (lf 8265096210403906191418) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332403) (lf 1062958370959122502) (lf 8255332403) (lf 8255332403))) (node (node (lf 82209907429036952849072136) (lf 1134996725959720976) (lf 1044928579018031146) (lf 82209907429036952849072136)) (node (lf 7852236821) (lf 92367030124568) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278171) (lf 8265123247394833252438) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084829) (lf 6789149491433807593480) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 111056849027120) (lf 10537361555)) (node (lf 16980091037) (lf 7822257242551085383708) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 6375735332) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 891794094777827348) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 8707908139066776682552) (lf 1368227)) (node (lf 44535523139655) (lf 9298167911833444024360) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 6376095792) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 1062940778772611108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 1098993765584617508) (lf 92918464454791)) (node (lf 91277957943850287122169870) (lf 8855274904083629555728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109332) (lf 119860995244116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727597867093) (lf 1099000918181838922) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 131952334995480) (lf 8707836073776157229098) (lf 12013756563)) (node (lf 135801968418983) (lf 12482723864) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 122608834625599) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 972852292208689160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020239958042) (lf 1008913531129298998) (lf 1098997064119550000) (lf 10478164998020239958042)) (node (lf 680003) (lf 8265096193911231774748) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 6376095780) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 7305739396888977145876) (lf 3490073) (lf 3490073))) (node (node (lf 100617059360903) (lf 1135030264486920288) (lf 9002956967253887303740) (lf 100617059360903)) (node (lf 62128917192783) (lf 116559910174766) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 1044957721042681906) (lf 16980484331) (lf 16980484331)) (node (lf 3244363) (lf 103358119936036) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 909828284765110308) (lf 1597575)) (node (lf 31338833158153) (lf 1134986279256260624) (lf 9003074068540780544074) (lf 31338833158153)) (node (lf 133605361361107) (lf 8265123225404600696878) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 1062952873400721468) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 3473791) (lf 1062940778772693030) (lf 1187979)) (node (lf 3959873587) (lf 963849493148254224) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 8043735292514105196622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1062972122102333528) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 972878680487821360) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 119854821228568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800657) (lf 1044957718224109576) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105583) (lf 828743699055018004) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 14362632278) (lf 9003074055346641010738) (lf 1319067)) (node (lf 12027736546106338197510) (lf 783718702192640040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 1044957720237375526) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 9002902902068126203924) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 1062952873400696868) (lf 13221568645)) (node (lf 1044936279962468488) (lf 7600815242275805528080) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 8265096208204882935862) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347177) (lf 1062957271447494724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 10939924496) (lf 1062940778772955174) (lf 13892722831)) (node (lf 7852236851) (lf 981870486713761816) (lf 7852236851) (lf 7852236851)) (node (lf 12691792317210438565912) (lf 8265105231896812109908) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8255135803) (lf 8707529810309797806088) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846101) (lf 1134999476013858856) (lf 972885277557686320) (lf 48932092846101)) (node (lf 4094124061) (lf 7600842270470639566876) (lf 4094124061) (lf 4094124061)) (node (lf 843811) (lf 1004413777510744084) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 6789167512429386874900) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830169) (lf 954876383787122766) (lf 972878680488017976) (lf 6509830169)) (node (lf 14698537163) (lf 8855392010868080934952) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388457) (lf 122608163455024) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522869) (lf 8707908119275567382548) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 972888576092618788) (lf 13355835527)) (node (lf 7315218469) (lf 9297942718657935556624) (lf 7315218469) (lf 7315218469)) (node (lf 119311307530437) (lf 981886981401952314) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 122609103142986) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 107214061027352) (lf 8707664936990316838954) (lf 1204243)) (node (lf 11363716797751540088852) (lf 11677319192) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 7969741112153366380552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 95668451344430) (lf 115454224498736) (lf 12550627475)) (node (lf 516143) (lf 117658213859356) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 122608163455012) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 972858889278455828) (lf 3227913) (lf 3227913))) (node (node (lf 303109) (lf 1080981571400237142) (lf 8560172059089269456956) (lf 303109)) (node (lf 61028197556295) (lf 100067235512366) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 129749620613168) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 882798990016725028) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756683911430455428) (lf 3375481) (lf 129749620588580) (lf 756683911430455428)) (node (lf 131403384971407) (lf 116557896908816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 138552693194836) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 127558314950736) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 138549404860440) (lf 9003074050948594499626) (lf 1220629)) (node (lf 1107986675685179542) (lf 14362001432) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718556701) (lf 74773166325768) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 8560117987306438590472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684861595) (lf 107214598504502) (lf 1062977062656868400) (lf 12684861595)) (node (lf 1728707) (lf 8855401011470265925660) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 129749620613156) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 7969822183543728963604) (lf 3440925) (lf 3440925))) (node (node (lf 8486322021408760414342) (lf 1135039060579942512) (lf 1098981670956793916) (lf 8486322021408760414342)) (node (lf 1513271053890756686) (lf 11677925422) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484325) (lf 1004411580903374904) (lf 16980484325) (lf 16980484325)) (node (lf 3490127) (lf 5369102372) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p32838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ab61ad92aca54b0dcc95252b38a2e4aca92fc57d24bd0fd628d83f4849b0764126425183b20942127c1d9049d138e28b84e287930df41e451d783b6475a1f7c51b07dd0fb628d83ec87e7146c1f9442b86fe10aa0ffc1d703fd07ee0eb81fa8403075c100425383b2094a154c1db05510ab60ed82ac88670dfc219442d86fe10b20fcc1d703f10eb61bd83ac894b146425244a38a32128a250c51909410ac60ed82b08557076c15542af83b60aba12ac1d904a90ebe1bd83ae87570dec1d543a786f60e9a1d4c37b075110c61bf8430893b146424e449f8a32127a275c51709d5139e28b84e689cb145c27244e98a2e13a2298c5150a6114ce28a8532a4130dec904531b86fe4c6a983c1d9260d4b860e292e0a4ff146493f52a783b64a9a9a7c57b0d0d4d363088648a697037402e81fca69305149a3c83f0eeb220c3ba534583f207fc2cf8286a68701bc77d534183621cba99fc283018a02f403d47878f0e067299ec5510d0d1e6e441879a903b211440e47c591061f1299dc05d03654ce63088642a66f1cbc14081b2a41301942d283ae9f570314060802a87130dc41c44449889210ec22a84511f2111267d58449088a3e4a7d5cfab08ba4822217c37f085d20a605e927090331cec28884df081620a44158899111e20ec40c92ed031a122a99ac5790b8d4c4e39d84b509f64cb40dd884702ea1e0e3ec878289bf054c35f840b09bd411e3638332a08b4c4c8228f230886411a297c50d0a5d0e4601f8390a667166c2e353318c1a182c2b0532f907e22064418880a65b14340dd84fb0a554cae2cd85c2a4173e64907843d241548ae7de9211088e48aa994c71d0e461bf2217c66b085d47de1bf837908f1478e7c691f7088e478a217c0fb085d4c9e5e08b1700de2a5a992c73f25524c642b05323964a2f540378aaaa643016403d531f8a321454264531d80b207fa98dc5170a3210aa98cc5a30b3e1cba98bc37f01e210ba98ac6c706694c4e9898f2b087e3cba989c459088e41d2954c73f25514c463a1836aa61f0dfc217530d90b21d8641c8760a6170dec2cc83aaa6131b1c19b53078bce026c12953058e6619e43745303838a0d9a980c5690b6d4bfe14292fd8c3218542b044c1890213021c2c37107094bee25984b119294be63a4836ea5ef15a41c452f58cba198419c52f38d12197c23a438b8ade0e2a3f1c8390fc54bc62bf86fb0d0d1dbe3eb876ea49f169492752ef821205d2976c4b50a554bae3a481cd06d54ba63a48532a5cf1d0c38152e58e9207341b652e38c0e0d7c14880af04ed4b861ab92df8e860db296ec6070bde18e296dc50d0e7a0ff429652d983920db296bc3710ade0e1a96ac57920914b4e1bd851b0a320eba968c1cb25754b3e3a485358a2a073429a4fcd8436083c7e650939ff2082484952cd81f610ca175c35d05d54b2e3ae87dca59300cc1c352c786f6017c06483aea58b0bbc92742a58056494c15282fca587146492a802b02ae06ca3d2c8990f494b0641e92bf911e1df2936d26d0ff51b0636186c10ac14af60e492bb817a037295ccfff212e082477a52b78bbe18720fec1d703f9493e0eb924ea56b1b1438143f18a3603241f852b38d92107c2734843908a210a958c1c901b94abe020926100554ab635f815306414aae36792a98c161cba953c66b01f60ab2952c59300a60e823aec8890eb94a8e3088646a54303bc94fc041253b061c088529b8fb6214c1c4867b0b6d4a66363872ea52f1cfc37e52958d8a1bf2949c0ab02f606040d9529180ae0154007928b251f0cac0d9528d8fbe218643e8860a517061406d80aaa5131a8409782fc8fe71fcc44387daa50f0064008807ca50b15cc01b845d07154a0e31f863d0e5d4a0633486d1055d49fe350812f094149f60908693029249ee35992798eee2114442527788de045293ac60f0c8d49ce0d181a105121ca417f52718c220a22937c35d023e1a5417686b30f82226443f411b8d8a139a08ac11b00260452042c0930155020e042800f010549ae28a85348c97498408846458c8a1c7c325526181da03ac0d94791a4d61e421f8c61b07e11c1e28d861b07e91c16382871b0e0d40360ed900c800f001c00192608f2f146c1f847598eb21e5a3f7c8390fdd49b644c88688fcf221c3f9474d8e9a1f9a002c0050002163c0f3526b910e214a934c3d120dd499e3f487f4a4cb02ac40ac02102211d563aa881490ab001c000858d073d1d463a88854a4c716dc29d867e8fd31d443f452618ba20ee242ec7f3110e21723c9c8890f25412e2bd857d2095497e236925aa4bb221c3c8525b86f20e4292cc58f0b6d495e23181188ecf21c43b35255825204b401552538256049c01552518c8e15e4324524f80ca07fa926c517077e0fc2925c351248b07141b651d781de0ab2347c07700f200aa344c68f0a921a228c2c6330c5a475a806c0ef0cc20ab2159c2b3230a491482082b5231d0ace80682cb05660b1c80b5243a4860b2c163900aa4931c6c923c15b0669491615c82cf201d46168c2900da48a0afc16a900ca48b40b415d9186a4873fd416a9126a30b40648c282c323454906920862d0c4e44da920d1390c6648028cdd241221e18cc8cd52418c5a189c886523f8e4248f602e8061036548ee02081189f5b10e42258faca4730dc4229838484c3098413382691fb1) (ReplayFast.packedGroup 6 0x1aec89086eb11161e9459283050616311c5ea92db1852091497153fd8cc24bc29fdc69705d50f1620c84e509420f1492a523987e24c1c9a2477d8efa48e20b2c3c502ca13a29fcc03d00fa4fde00d8110a7730efc9dc535da6ba05c2400c78510014fd615782fca7df05840d953b98e361c7c9acc4e925d306a43cb52db86260dbc38e871f27dd49b63c087d2a47321c464a4b858f9a1e9a5b8c7750ef11df63be93f5171a28d41fe81c124722d2405782910ed61c3c2778b850da2059c9ba84e916e20ec49dc523987fa1cdc14b85ef0e1e13bc5c286d102ce4d64936470f8bde0a5c1fe873725b64ba4420870f24714fd6544936b19314fce0208084a7e30104055477d96ce2a2464c84fd0e6e0ff43be4c4f835213a23bec77d189d4fbe0f68289035a0bfa936cb7109d202c430283b124d94fb615582a901ee4aca9f5c5a500ca0eb29f4c41907594d160649344a7cf16dc9f2c7510fb94f8e01e928b00554f8696e852aa7bf06a406e53dd8bce1e5a9bbc6c526ed4f6e0db810302964d740b953d988e2496a9ebc0ef022d4f562a385570d154f4e128824d0bce22529e8d30707a54f3e3a481cd0a6520ae415883ca79b02c406a53cba2ce09a47ff53c98e824dea9e3c60f27494f163409330a7871d1c96c52c381464b0a9e0c15f03654b7e0e492de8f131d9c3c4526d8c7249b41f153bf90d218e29dec7110c71055e0ab810d03114d1e297934702951dae05788010ed603529c8c0af272221029ddc6990e5d4ee630483e2a76f1b2c19a86658cca1cba9dac1c527671d1c1b642778c1209da9d8c8430a5d4ebe02d807c8a5b13f439b852ca75b053c35d8322a757177412753a98b06496a9d3c74526f54e963a38648a6e309141914195815a06549b853a382ba4dda9add35b0c714e8614b81c10e7a181443ac0b110e94e7e297934702914e7638d871f09d2139c98384211f560a1a974c73d25d24b6a9cdc74126bd4e6614182890c2a094a9cbc6c526f14e5605b83e4a6d713f49b553938da213aa9b5c1bb07fa0a5c96d936b108206549c8c76701a94e3e3a2935ea71b004c15653898d964e229c5c0bb01b94e260af82a706714e1e9538338912b059c2744787a57e1e1a3c1c78311294e1608e81b2a70701640fe538184be42229bfd2e90a594df62cd81fca6f7071c29953798832138a270c6b909c14dde1df84e8a6d706ec9b55359877e0fc2443c6bb110e181c12288690f4a1f2c9ac8276a6eb0efc9b9c1670da213a29b8c32304860a1a9b7c0bd050d4db62ff86830df94dae96d9369a58205da9b3c0bd26a54d962bd85c6a6c7053c0bb53618d8a13a29afc1cb0a654d7695f8772a6b74d542975359832a0c8a9abd28b00fd4d564218872a6a7184414353458c360a1a992c57d0b32171a97bc7550fc14bb643d8850a5d31bac96ec87b10794b2610b9006a5530e1c94dc7e30f154a4e425883aa5231d5c41d528b80aa015c0d9527d833a213a43ac0d50c721dac43a526f8156006403d52639ff215cc805523990de18e2905c6110509424e07d866b055d0466007801b02313f360eb9324914715cc94d48a180824a4a44fc019252122762b392629137075c9a248198d26206244cc4b324f9223e224920a911b3f3484948898e764bb2443c73525b9220e184926e89bf143c26f487d80664bda361c6c3255121c628a92e887170dc41c5484586e24b2241cc7470c8d20b601d928a84ef0d7c13b43bd86ea0ef2296c50d0a590e6e1b9839a87430dcc1d042ed86ba0bb20f4c1d303d107960e981e483cf074c0f341eb83a607aa13cc35f04f10ee61ba83b885d30d7417442e786ba0b9a18fc35b063d0e1e1b883868fb300dc91c438386e20e0a20ac37708290e761b9839c873f0dcc1cf441186ee1042209c3770825138628784e087c7144c1f147858fb21e123eac7d90fa91f263ec87c88f7f1f643df47af8fb21eba3b5c7d90ed50676422819c8f0321143c047ff908a1ffa3ebc84510591da642287688eef21143bb400d8fae00323dac7d70f691d8e3eb8762906f20e441b480b9072202a437c87110dd1ff643887fc8f5721c43d547bb91061eea40dc883103521ee447888c9057223c41547cd911e1f323dcc88f0f711e8644787a090972264425475791321d5a40bc899102d1fee44c87fa8f9722643e547c191321f02433c86710f520d64338834904f219c413415590fa0552419c87d1065201e43e88068fef21f43fb48239112208a402c88910091e36443878c8e97221c3a5480f910e203a38cc89f0e31225e451871890a3226c38c484f91421c62426c89d0e31212e44b87188a87213c2a14849909a150a3c7c84b0a851e3642485428f1721442a1419d8f1a06723c4c78b03391e163c7819c8ef31e240ce47578f0a06720aac77902a900363ab800c8ea71d4c006474f8e9e00323a5c74b00191df60dd850d0a5a20f4447877d029e05d444686bb0dd220ec44c87cb058a0c8218ec35b06390c861ad832086470d6c191448b8a22122a246c51109190f9628983e4876f0dd41db43bb86ea0eea1dac3750769105e1bb84168a57143429545278a1a149a294c50d0a513eb62298fac87230de41c8411b8a2e046a97cc1cd25f14c760eb931ca5ab15f496a52c58b4a4b1296dc1c125b54b3633592cca50b0dc49425351838e49aa940c1db2501)) (q (ReplayFast.packedGroup 6 0x4e6438f924aa75b0d3c12293aca82b13f40bb541382421a4c24554118f8a1f3aa07d03f1e12086c89c48a38f1a228a428c7cd10a1503610f9006a81715dc1c45029a8165034814821b2245503611482231fe9502e7768eff043a3b1a671c4bb0962338aa04c4a3280f118425252af8126076495754058d2a0c24356523fa47e3262a01c3f716c9500625384bb095e127457f53698376054427893690a550c8e0dd832281f30c2407c53ff8612047c34a82eca7f72c0c9fad2fb19054dfe9bf8b06975f4efc5d753ed825e12929cfc1bf273d2b1e2778ac6845b1ae411653e7837e05229eed3bf190e12ec57f53bf895e12c458353bd8d261aba07cc11f268503d607c80f503654e8601f8080a73b12dc63e537f896a2bf29abc011003202029a1c73b037e12ec9cf53278462171a991c5bf0c894b760ad8336a5232a2464c83fb18e149463a392748d9f1c6c36586cf24a21582936c2510c264f7291fc3f718e1442e30d80c907e5318e5448c631931431609293fa98c70ff464a4c5d8126314a62dd3e7070d314e2ee8250988f024c1284c23992a2f3e54483f918e11e260ad93148ecb19843454323829e1afc278832324da05da2e5c84b277d17262e485450b9503563c480d481af070428680d70eca1d9c3ab8841026a14ba5e0c03b01552ea620c84a0828714342588121252214ba067c14f06b606e40b8877f0ef61dd43ab80cf02851ff63fe816105512e162bf8686962f01340f448918c364fd23fed2a70ffa0aaa436c5e504a521ae08081b702e921a60a4877d8eee1f1a056c0ad0ef91ff633484e68f7f00f403e4127824e0be2398d28b00f905661f187fd108102b636a81590d1202b45578a970cfa1cc41a892e5155613e48ff473194f21cc450e479b853e4ab2398c6bb0cfa1cd4083870f15564be418185ef0dce22443dd82dd05c20a7c0ee8a6b0626292a387c4f9037e21a2056c159015a0d441b383032496492414e873125ca1b54344870f0f3619f414b913a8f3733341fe8297225d1c3e6778b2919a2070427c81070cfa12dc29582dd0f7e211a136c1250f3502b6438815910da1b54344886b052e2c5c056826d199a318c623867d020e0a7c8888af91ecd09b638784f918f902b658b81bd052e1b543448313015a33345ea867d03ba402a056c5ef052e1cd41fe870f09f213bc62d8b85264e331c35d851702ba09b405680c901ae328c3b4860510e618e257cc0ef055125f609784a290d733bc39b886a90db0dbc39892f90daa1a244358af912fa21b414b8b1717523334623867d060a449a5d4c5ef0e361c3c27c84ef198e4e8c9d08ca2962f2c9458b84f90e1d2be614b8af9170a19f48b44b8598b6221c60a4af987fa318c35d939c90db4be436a868925b60a5c436867d22fa13e48858b2492fb0ff45e7486d962e314c5e0486b99de31945948cd103821aec27c867d10d312dc3cec52b25ba1ba23cdc51106b61a5c14f876b85d61bae3e48896878b02c40578c0a82b321c40ac426d8bde1cd40d982f305060a2412186030c7221a443587cb0f4221ec13686e703ba0b0c18f8ba882b30564544422d8e6e4dfa0fbc28903de07dc18a415999321bac3b583c513e227cc0ac835102b6492c14b80a903121c6c38f80a1021a0cdc01585ef247e44e42ee8251032b3eac14441598ed60c0c39a8c630d7617bc1168bd503ba0a5c6318b25264606f49ab814d035205645c28c29179e0652116c29718c60c0c1898b25188e0a7c08f879b19ce4fb4887879d02ba08b23cecc63185209149d590c4845b02a414b89f313e22f3c11693fe8f370a5c6318153255a2e143e787d118521f144378bcf277a0baa1e2c3fd09de0a5c1e28351225d0f16647815d25660ff414b85ef045a0abc05486d5078a0c543cd886d110e2be43ce8ba890db2bb45cf879d83ba01bc9ab479b8f3250040ec81d70ab6153447d893b267e18049a143c58f3217bc14b83fd03821cd436a83130f364ffc3ce8af917e64e4429784a7096231741e284190e46139a3cec29707fa221c5ff479b8ab615344be898f0c020a7c887479986fe0df4272422d82ba108461184e4832b4e640f1822d0f3a1e643cd87690f9621b406b86390c0606529abc0a91ab24d5c76254019f56145c0d9925305e605943928288a7ff145c7d581b327fe1c9430a81650056094c0308282a7ff0a1c144930703de139420c813098bf0a7c881476b8dd60d9c1b783510ed6318c14b86bb273a221c6148c5f16494fd6064828898bf442c96d8c5ea73b318c1fd8bcf196630a49dc8b8502a6339a885cc5317a9317e9fa8c46979f0fec91c8cb2970b09149718b8506451dae1b7836706a207041fe84ef052e1dac5e793fe98470f3c8b34bcf852e221c1b3835106de308c6298bcf173e24ec49e910a98a70c2c621c1dd1fe91dae14b871b131e264462f815d274613a40548c5307624e74058860507c61dac5f94c2386ce0d441b7888718464fd46218beb12fe25f4885c15d22154fd6182911a98470dbc38d871d06ce0d4496d895f12c2308c0ae92b302ca139c054925308424fd29ffc8fb11fa2be458f888702ba2bb4885c0a927391bae38793ff0dd60a5c89a46eb8e6a0d4463182970bde1aec375888b0f96442c1898bd503ba4012885cc63188e0a7c956910b27da339a9ffc73506ce0d4463182970bde) (ReplayFast.packedGroup 6 0x12cca3554eb824206fc2588737269214aaa3aceb50ae60e243ed880f0c9e1044a75931f28e953ae2048381295e11ca44cc31111314b4e02d92d2816b117422280b51a9510b6216931b0026152492d54e788ca5342a72c5190a36532aa70c3f71989536ea1b8d4aa8eb145428b8cc31d3637762578cc696fb119ca674b1f8daa1a1a587c5150a2e2df466484f1199d2c2e28b851b0136179c1e44abda47e325255dc01901551db698f8e9a816b533c74540b3816602d43a5416f8eda05bc584476d8eda0d2c70e476d9d4a145428b816f157e1db46be8ddd04ae36e40c383251a960b046fb476d9bba1db475884891b72095c6be476d84ca35f2244c5dd072f024c12941af85b235f20b7cd7d29c2352ca3a86d51d4a536c01a816f02d60d540d782c11bee1984a7882af1d16037c221810b0eda20cc24483970a11122675294e11a9606bc1608df729e23a2c221866128ea05bc1aa82af01be1bec7588571006a0744a6d85170a3653cc5878b1f1caa134c20694e71cdd0e5e28a851929c906bea7081af1a9505bea708d4b02de06be16c8eb482df53846a5803503a251d40d783031d4a536c67d85150a16145c28d866f0df63ac416085711bee53c4745837701ca110c55e94f31caa12042448e9b08d638f41c487db0fca1dbc085816f02da2aec58d8b0b163e0e5c39d86b50e962214059819c957753846a582c11bee53c47458ea5157653aa55ec5150a2e2af2a79cea529c2352c1608df729e23a2c28b94e91cde134c58054f18a32145ca664abb9d4a2aeca708d4b058237dca3a86fb1d6215c401a81d129b6146428b837d259a3a2c072840b081a539ca77ce5529d3146428b851b074e0ea42a780190791539e1bb85150a32145c28d8481072e0e5474d84c908d638f41c487db0f1a1d2c2e6808707912aee28a851b157613c458654e1a8ea3a94a6d85170a36538408a84351afa53a437d927708d211c47588e9b1d1638f42b8848100720e2472a87db29ce203ca76c021003603bc9698df70a9e528c1e494eb89a639baa74d4e11afa3ad4020811101de0b0c6fb54e1830e51d675294db0e4e1c8428a85190a2e3874380870329c201041e78d7d1cde0aec6fb866101de51d408b8e8b08de134c74d8b1b095e2c7aa73c51b0a32044400783a8a9c338746a582d31af9382600883c8835f06bc75a94e11c112afe55f94e7163613f459054e789e213dc5934abd96222c4c2788abca9cb12bca71c4cd1d3506be70481af1afa0b1c1668e1d030e352a0d7d4db1afa38240d785190e56146c16682b51a9637dc93b8115201a3a6c23482ff24123a2c2408e5484ef02dc13b54e1859e35f2a6fc5190a2e13bc27c8cbc99bb146428b8cc109da3372a6ec8230fb94d569aa863a99b31afc428879a994f145428c85170a36335c66c83f7194d536e28c8afea9b3145428c84bb27e9535e171831490eb1f943b18874a9ab0164040487590ea51e2a69c0f10865533e28c8517299d534632f931aa99f03c421654cd86fe4b32a4ec5b5293a01c2a57c5150a32133243ac7dd0ea21f943b187db0e9a1634a4994af009e16d40388605052e06f443a54cb80b60ea2a64c7370dd9531e3a09350a80713bc5ba4b5b83ae08e2444c50d09f219dc444932f0d5d2b1ea018b5a957f2afc5638ac0a98b11941c852998e7e4a62a61d3e50b69530635582150b6d51be114946ea97f014c0f3476b8d2a1daaa5ec72509c552ee19282ef055152e620a8009074152de35284bca96b1b1427154b38d4a16caa58c2510a9e07f2a57c58d009e0e7a42ac58d10a952b617781fe962f163c58b54ab8b1a16daa54c2ef0559529e35093eca81700e4a0554a58cbe1a2aa51c0e90cb2105aa50d465109d527e2bf868ca93b0a440f3486390ce218aa4dc5570d09526626984168eb31d643f254978b1e4a6aa4ad2f70829524e2c6804f0b6a01c41fd839e90ab013c42a54918b1a523e31385b4a91b1634933548b80e24c342da52678c6616d242ac3d7073d001e1eb800724ce2152a44c58d0b692a3e1eb8a8e8773499c1dc54878af611ac92d5485830e4fc2a41c6470b8152060198389259601c23c5c7ef0f1551fe3e28778a8fb04849de947ba4f20512a3cc04f00e551de2ab8686a8eb03c4234930ea8e70aac154855128e3006c100546f8c5216d2a36c5d507714ec69d887c6a8d712ec66b5469882a1d543f654678962339a54dc4b309762a6aa32c513016e0672a31c6a5160d51862d280650401517e00c8200a8bb16341cd545b891e516602d83aca8af02342ea83baa8ab1f1ca29c7770289497e022925ea8a3198415553d9808a4f62a27c57d24b5513637d8688a897197ca24c57b0d15511e049824ca88b1634a21c04f074151062c69300a62f123c98b543f8cb203a420a543d81e2045aa1dc58308d60e429ecc58327b150e62389437808a496aa1ac583072150ce2be8390a82712cca09543186b61aec425542da85a50bc63683fb150950be1fe83f714f950b65438c6f07f2324a214c551075610a2a15c1d903ae0a12214c429094919963348664a8531a0434192fca84f1c74251542583961d1493554238e3a1ca43214159838202c40ac852ea8430134019807325960e12a0fc1670da2139a3cec7370f39507605c80bb0055506e3a08532a8331a7c18053cd83820fe49e654178512))) (q (q (ReplayFast.packedGroup 6 0xaec6f8816f201a0cdc17182ef0bba024c6cc82510b1e082c13881e49a0f08741118d069a27134ca1c800d0ad6145428c85170a3653bca748c8b190231ac7279209075253940238d131c6a39ec68b83f904465202689c51f096238b46cb8d1304165082727c4d3195e120428f8e48995f39ec6578e4ea9e7010439381ab01de05bc0158093253a0cdaa74c43f29d153bea1c8d330a2a145c28d846f18ee322c635843f09f238b464883f70bfa3232a1ccd330afe50e2a76c7630fe153a621b8e349963327c27c8cb0a9c711bc98f54db88d2533aa3cc059274134ce0068cfb1a5215aca3c8d4d07a234e401c83870fba1d446998d40a9a70bbc1554d339a66499e2b5821d24cd52e601c8386a947145c28d8095079151e669482651a6551d628d8e8f1cf2398c726862728cf0f5c63754538e9a4a9272ece5d171d3ad673984d31d1d3ac632486008edb1db465c4ea5a7ca4c0274dcdab2412361a745c6df0cfd39fe33d8cd29cdf146428d858f0b1a367a72ec4f119e1395607781109c7b0f5c7044e1d8b1e013410b81e69b73146428d804f009a367e72c92091b41352e2ee82529a77163c2c68d2b9aa648246b34cfb8a32146c2c7858d1a56482469d4caf8a2e146c1eb8c6a885b146428b845f0859329e28a8519192a4efc643480188da4c7a3dec5190a36163c2c68d952412391a36ec80107c515062a085392971148ea2987bc8a43146428d858f0b1a136e6c892091c4d121628a85190a16145c28d8c71192a323c64383e107be148c29084db09b21214241927c8cab08a46ea462b8a32146c6cd92091c9d188e11194788b2300f411794d48a13146428d8da524123972243c5190a2e534a1edc5190a36163c2c68d9d2412394a1ccc5dd0c010e5628a8c78835f134ca51416f8cc205b607782ae816b4bc419b405185de4032006ce7f194e38f402880b5035e3a6c2378d4b006e3a9421a83850fb6203c3f384611d1603946cf800d1cde134c1eb84170a820ed2006cca71c7a014405a81af1d3611bc6a580371d4a10d41c28d9f0fba20143ed880f0fca05bc284812108c23a2c072837119f6142c5858db903aa0f6c0b6853b07320e5420b800d09ae02243c281bf037a10020b6c3db194e38f428b83cf161636e40ea872d0e42190405a8051035e3a6c2308e8b0a1211bc6a580371d4a10d41c287e1106a1f6c0b7812101ca0dc467d85150a16146c70e84870a0632b40db816d01661e12243c5170a3632341fb8c6a87b7329c71e8517079e3ac42b78b0b1b72174c0ea872d0e42190405a8051035e3a6c2308e8b0a1211bc6a580371d4a10d41c28d9f090e1f7440287e1106a1f6c40780e506e233ec285851b0b2238743c686550c5614941ed88970c4632ba315c5150a16145c2808ce50dba188c44b4591890e14ec2c88395082e135444b85250c560ffa6cfc0b500a206bc74d8ea508c23a2c72a8d9f09a653a47374d9f8a36146472a92091b3e074c3f088350fb6203c3f3816f0a1204846538e3d00a202d40d78e9b08de352c01b8ea508c23a2c0728371086a33ec28584170a821954328848d103e2074a748e6f076a0eec05983d90116213c3c28525036e140a70ec509016a01440d78e9b1d4a11847458ca71c7a0dc4269840d1cde2c2c1e78db91d62174c2b7878c8a13329c71e8051016a06bc74d846f1a9600dc2308e8b01ca10d439687210a1239bc1e78eb11cfe19041c587db0e9a203c20a853b29de0e6c6fbc5150a3235f664183f7190914266538e3d00a202d40d78e9b08de352c01b8ea508c23a2c072843509a6104c3aa87e1070906be75280b5086a014428b851b035e1f6c4078eb50a1235f423480411d16120472a94ed022135f62538ca7016a146428b8d7c8a1305bc75a84b1035e1f8441a84a7194e02d421a85190a2e05ac28185091c3a35f66a5847506fe4b346fb82c11af9387605a805108d2061c7458e1d09a61b94a3a41af994e38f405a8435035e0e1275ac5190a2a39fc68fc51f1905329e05a805102de1cb4390846508d611c47528e8b1d36352c09e8d1f29ca395424083cd07a239bc3208e7f09a6329a05ac051016a38f42c194db00a202d471e858302de4c7c74d813d0722347a05ac05129a23a2c05a843f1d490f6e1ed8525112d38260298593073d103e32c8414816b05bc28a8519098e31d463c84b11d35014675a87270e42145c0288e3d016a3a6c752840f08be3a2c1e683d11cde3ac437e8cdb89a61b7c648476d87ee326a207c76d016b014471e8eb50e4e1c8428a8519081e0f4405a440f82de145497d40b59d4a39fc75886fd0a3e1b7c66f40519d6a014421a80b480a301440d7c0391af9014675a81af29e6352c75a94670c9e102466d857307121f8441a87db101e0e041b8816f19f61c9c39085150a32142c28b851b061e19e475284d309ae39bc5858db929c614240b581b7022a11cc2538051082a337c06f86fd0bee3824088405183aa0484349840f028a1dc440b8757091a0224028874aa9c705bc28a85190976538aa79ceb528ce193c66d857307121f84433867f1d4a134c36f94759cde0f3c75854679d6a146428b8e8b06fe4b346fb82c31af9336e75a85190a2e51d4745837f259a37dc66d9467058a352aa35c81b0ef1519e23194ce99b705bc28a85190a2e3a6ca35946719b551ae28a85190a2e) (ReplayFast.packedGroup 6 0x4d639681b1045e0a2467a8d9d0a2a146428585170a362bfc5fc8c691902320c09a8139016e182426984d70a3e1b7221dcdf51be2120421d83cd1bd910ee28c8517087510f6240843b89a63202206c2c1059a0b4c39681b11c0e366c70c8df3045e016433081f985de07e41558325050d0ecea688d7082df10d498f843502de53440fa8ead08aa3a5a0fac45b089e3a820b7c16f089e110c741416f9d0e10f474b4133826604de28c851b1a5504ce09b8509081a16a4132816f05860b6416781330356228a0b7c5190a36367a09bc40d0a4236341bb81371a1e00c4111856b011216a40b78d3303ea02d41d98471087621f43f287dd0ec61d442da946f052e36e4038440d8a32146c6e292091b110ece2d4872d0e4205bc09b8d0f044607d405a86430a32146c1d992091cb218a463d43b38b521cb43908643047636843148bbe82df52bc09b8d0f04460b3445185211b1a0ddc2b581d10112145428c85170a3616a4315813d058204cc169866102de482411d8ad1159a2b4c56784af081a16dc429878d0b9a0ecc26d416f82de364c6e282ef05560c9412b8daa8a43146428b85a906fe4b3409985210a12536c1608d328a43146428b837f259a0b0c09944dba946365221dc5190a36136a0fac5a91a66146428d8435299e36340fa92090876389c21f8e52887716a46998435299e363428d851903ea482421d8041275110ee28484411ca507d62d48d33086a533c6c681f50a1210eca7441f58b5234cc21a94cf1b1a01040fa8d91087e36720fac435275105be28c851b1c9d04dea728e4929ca04dc7098dc504c6359a09bd4e51b8a18cc39085a90e5a19246c9816f026e153c28b8d67043a148469994db294636347298e4709a62f340fa822f201a228c15a81328a4353946c98d6700b204dc2a881b105820b3409988a305de08bc1edc2ab03cb0c9444d416fa9ca359c28482d91b2604dc2a885a91a660b0c167813311460bbc8eb4137a5a6359c09b81332842228c9698d93011216a42b5822103ca0b3c1638d330a12384c077816f030e389c91d803908de18ac3558c5a82df160c2388764826f4b4c09b88a3056a359a09bd2d31ace0b046c985a90b2234ca044c5a90b0e163c2c680891a1e4b4c6c983db1a6605bc09981370b22228a0b7c5a90b0e163c2c680891a1e4b4c1ed8d131a6650844518deb058e1424709866102de4bc41928e6f04be36aa1edc58f0b1a022468785871b26344c0f2c2c1059a04cc9fe88a28113161c2c7858d1d62163c2c68089026604dc45185190a3616a49048d130582079473782651b8904de15a8d12811302242c6858f026e228c0a08da6826f02242c6858f026e04f41ed94630a110f6e09b866107b60b4c68943db8b1e16342c38d550e5a06c46c98e1305de0ab4155801b064a0a1c10041378b5207946898e6f0b1a161c1328d86811316342c785870b52022428481371a66344c02082c305aa04cc0778111030e355470941378b1a163c04494390a1104ce28c851b1b9102262c6858f0c562004290803319ee162c29b853b0a7a14fc28c850b0a36538c67d94ef086a11841c483db1b1a1f6c072880f082a105c26984d70f7a2c2c2d681370266123440f878500921d2c0448e9a8b5b163c2c6862b29de11846c683db0a7610d4a718cfb01ca200429080330a6e0e243ed880f082e135c20a87e50ec61dbc67b858b0a2a142c08584f128d616b459254ef8b1a163ca74d31f0c5551ae03a80730372012c024946b091937ae1678d12900316a440085871aaa16342c794390a1211ac2c1868b0cc237ac1608d12a8730b646894801900234ca67bc5190a3633dc9048cf4a84353946c993fd845e0164a564eb19aaa364a727ce132412363a726c7df1bff21842f84dc99bd648246c54da78d562c1a6c6c5190a3636649048e4c9a1f146428d8d0f2412340a6c3cdc51aab146428d83a69147146428d8dff241236320f2c1ab016a00342c7858d1a2614240f282c31b150796006858d0a32146c90482c31bd506ae00688a30b1e02d40f28d3301de01046aa929d0e4e06ac19b8af905de361c12e8d8e9aab00342c7858d0a1217746aa809304a60c9416a8d8e9147079469980ef016a1cb40d888a30082369c08881871b920a2462e4dc99c4609746dd48a39b92228a715c22f263937266998da785de1c840208af901de492c0884d5585de475c2ab8d549abf49743ad48a383ca372469980ef001a31746af80ef29e21c9c0d58041079e04440c38337055e19341e8825d1c2e0ddc2b581d11b1e3854708820b0baa00e44514d5f808204440c382d51b4d079669981e50bba35560498253064a34ee39081a506d9344e28c851b1a75079602080ef253a35546af82591ab102d6699800d29b607946b883cf07a235ac6b18d790ad210fc1c187db101e06bc6ad816f0cc2344c71587270356317405a4e2ba01a0bbc6e4c72d03620a22689c6610e420694978836a83cb34cc00681e507a238e401c94db1d0e0f6c2b594e31d2e10e41c487dd0ea237649338e7c83cb00342b58d3328720f3c0f28d131c5600e421f83890fba1d441e787bd1b92499c72f41e5801a15aca6d8e3100720e1c3ed925d03ca381415a82c71be24ff470b41e5808215fc006872d0e4e1c840d581e50df6061c1ac811101de0ce42ee8eb083cb536c39381ab1c2e)) (q (ReplayFast.packedGroup 6 0x23b620c889a9147322c54183f918d5226e0ae84e6838f071c298487d807e01f2415c3c907a5204e3648812903f018c1d4481382ba10942734429803604a421445df8bbe0f22400c23501051ef62ce83aa8e571ca428c812d09461b7602f81b283e707cc17f422b844a08aca0646bd8d7a3db415d8f2c8d7b0b4c15e90128cab163c0f346418c820b0416c91928c833ea41618f6a8c6318c48ce82d91edd18c616182c11f8118ae33282ae8c47146c05f81b28b674fb40978461094516b6278852a8b2323b4477856082df12bc0b7450789a606bc28385419066204a29fcac5020e2dea29dc1bd037e2aaa261c29f05b91306324823b0c1a0802254c6130ac112161df93b90a66067c0d184e9087b1c943cb443b8e3e1c9437e440f8a2e4fba1edc1c506d50e6e0a8839a874312a426f882b0a510e6e0dd817682df1cec9de41359cee2c2c6dd40e98a2a145c6458b6109fa3242071c2d9058a356a059c0b329ce04cc07183cd0e5a1c8428c851b0b520f4432080e91cfa3a1c7358ea90c4e0f5c2408caa81d303a439687210b5219041c985190a3651d424084d318d237dc72f40e98a32145c0748481190103a639687210b52190428a85171d1e39e4313851f19c9038ea5780b31d2e0f3473394e71d06134c0998393079a32bc73340b581ca5262059d4af02660dcc04485a9026a15a40598d33016a536c0b780e31aea3a7c7418df303a200e432c92a90b9a1744a518e6681c705bc2d480b31a66536ca5780b5026a16a469983db02660e841b980e30b220e6c6ad8d71081e120432c80e9087252521cdc56900720e1c3ed87e5101e1d8c1cd86231a2a3424219c481287d0f6e2b4813307420dcc28a851929b2038c2c883db10b21f8c2078039071212dc2568c82881f34046b8843910f90f6e2b48089288216cc24286291a0e35621cdc43908963a1a0f2c18727e505be2d480b31a66536ca578133016a04d41d0900d05de038e2b480e31aea3a7c7038039044239ec1ed92d681c71cb439085150a32146c2d4864101c61aac6438c95247e120473c40e38e5a1c842d486410a3238147058e030902189c64240b3826a02cc0f280e329e205bc2b4803707121f743a887e1104e04cc1c9843329e21454395843c81c704d40b78569006e0e243ee875101c602241608def24ce36f2071c13303ca02cc1d0843b00b204d40b78569006e0e243ee88050fc2209c3ed880f0a2a35b46ad80e3056e103c6ae839b045e35e4009851f00fe130c5d980cd0b62101a0f2d4af0a7a0e8421d94af1aea0b340f28e06887b50045814433a882130421e440f858235c4240840e8737146428b865f086502ce1d0843b00b204d40b794af026615a401b83890fba1d4428c85170166197c21980130736536404082032881148602c807c873715a401b83890fba1d4429d8dd50c6639ea059c13502de52bc0998569006e0e243ee87510fb6203c3a6866f0112142c2908cf91d06039429d80b30736104c20a86050d7a19446ba8dd50c62087442685b7059a2204357453b811216d46ba821d1ba902ce09094af0a423a0c0728cf9026a05bc0998569006e0e243ed80ff06e6145428585170a363a5c23a8c79133631dc63381bf09a6135c30280b307ee1b72290c16f295e03fc23a85150a3214fa21dc13502de52bc2b4803707121f743a887e50ec61f6c07f85150a3210ec29d852108ea14fe63a84b118f114ee28c851706fe4b3429d853d9be60b046ba453b8a2e14641bf92cd027a34241608d008a431d3401b8569295e04cc68b8521292639ea290d4af0ca9142633094a8887752bc09a816f0ad200dc1c487e50ede145428b8afd16022c0c21d85151606146457f93bf1d2d10ee07f85190a2e13c423a810b0cbe037c2194135a95e145428c8e350a1204d421d8d0a826b142409a8d628a1352bc71a81330b5234cca6d8e31090238e428a85191906147c71644db8cc21a1a242cd810446348a21ecd71043a3742206c73b26d10f6e3ee875129210e861d094af1b350e8609985150a3216a41d08d9107b61034681843b827a2c0c9df8afe87b7146428d8d3316fa0f346cc8d95090231a41eb8d96874304cc25380890b5215a421d843d1a66354c0e883a11b32533c23483db194d0e861b98519090210e44cf89a107121f6c3a6880f0a820e843c680470c9e19646d294f31b1510f66ce843b026615a40b783890fb61d3404485150a32145c21e8c8119060e842788047009e2d7c68180a9014e01f221ec1330a32145c2408d9906fe4b346c582c11aa510ee01c8d52881b10341e68d94881b04cc67a8d9d087610346d2443b8d4a1212206c3cd1b2a146428b85831b3a531421e8d9887b736943528d9a83cb1c840d28059045e0bbca56855105560db417781b103c904d60d882d905a60b3416081351b4a388c7078dfb00b208bc17794ad0aa20f6a09ac2c1059a04d4a1d8d911bfa37a40fcc22f05de0c5209ac2c1059a0b4c20681351b2238446fe8de9045e19840fc413582660b041668519026a378ca788e0509022bfca6c8c86826b160c01f925b02660b0416985190a2e146c232843b0cc204d46c78e1b1c2e016411782ef295a1204156854f00420f246df8e15043a134c5e241358cc2119409981351b3208bc0fc4135890204d40fc8d9d0a2a146468f8d9683f31cb40d8805903f1) (q (ReplayFast.packedGroup 6 0x344e0028d1321d53746767820f1fa1344e74d8d1306063f0418992cf0a8e488483c8dd0a443186ca169069233b2c148cacc990976324a875ce9b150d3fa6068907904fa41227e0c2931d362ed27dad07b04b63fa274dcf6b052a0a3c14b8d130ac61e4c2be823114a64b3c30d942d1d353dae14a8e1d852e28f26cfc0c11b3d1e462c78e1d0f2216d2689cd130a8e3dac2bd8fb51f8141e60688c4720933b4c81bc25b1d853f067589071072e0d4c64d867919313dae68985471ed608ec7b78fb59d06186c7d2d3cf28593dbe758827d188d3dae6898e5e9d6341bc12d8fe49a271e4c2bd85a9051e0a5c25383030b9208c41898d130c3629745278a090e72047c34a86b310fe1f044cf829f14a20d4c52f85ef0cf2421a689c7930afa15ec14a82970ac63a6c316929125aa3b4c8438fd70cf6344a74dcecd20863f3c73fc04d1ab1385e33d810709723ee2291ce17020e148a6dfcdbf164612d458a4dbf897612e46654dab837e26aa4d7c6791cfd26ae34a88888ea70c4c0704155835236ac14140ad815a33ca070ca87193230e458289ab135e31bc64d835d023e1a546df808b8cf21ccc0588513037a1abc442887f0eee1ffc0ce9431109605140a483e301c2022c35c8101020a01ac0aa87529d2f059c0ae83589d1f3a3c524828b14b53a3e146829317393a2e30d8e829d0f286c1468aea9d072a1c1468bfc9cf70c9c1574e6f89763262733cca726fd396661c8dc9837e37226e8c28d185a2fa45758c270382372625d8695023e1cec72c472b8e5637246e84e5f950e0a4c5da4e598a5e20fc716c7750f8a22047164e4f8d7609b244ac02f1129374630d872d075e4b1c00c8dd09c5b267c0a282c50d5d389e7168e269c9312ec2064e47853e267a71ad2210c52488a395c61b0e55372630d872d092e1ef400c80c51b9138b6319862d1f7d389e7d386291f49385e083867b05c1384e39986790d5d38464be8314913f1cb401d807b113e4cfa707c695023e49f2705d07904223f42703c05900ae0c02701c0d120e137f639d81bf097614ba6fbc17f1577003c55d4def864a0e5a6f5c17f0155361e0208d869bd308d42e44d8f8a8e15146c74de3a86221fa6e8c0631b934e6494782828e571ef41d38019018a1cac9cc832b050537163ca87ef254936fe25392ce9b7702043968019251636ec68f4dbd85e607fa3c9cdbd0c5a1e4a6ded0830c6641ba6ddc32b273136e626283a68f2718a4836478f839649aa2e7c7930b9e1e3a6d5c32b01324e626d3c72d055a0aac19380f30365369692a84cc9b4348cc7da82c52329367e04982829b37068c0c28085050536660808d97a69214ba6cac353055d364e0c981709b231cb40c3864a9b1f4af406e80bf0c39363698680709b1707241b74d898d7e4a4a6c3c18724c934ae01080aa9a270134a404005800a344c695871f06d134ae695857b04ce40f2695c2671a55356e34a86b28dd71a543754d2b8e4a1c7c37f85490a8e410412d8fdd072e024c6958d5a9ab300cc6ac4d5d82ce13aa6adc25b1fba151c049825104fa3f2c38f8d5d06da49140e48bc11d92083c6ad8bda9acf4a6c9424d5f80b64c2a6aec2970bde0a5496c8a4c9ab71b7c81d4d5980e24b2c4224d55a65e14ba6a9c0df0221344e002903f1aa6344c81582cb210d354e2bd90829a2740fc2a485471a2609647f78093072e34ae392871f06da4914189819f039202ac9c683349a3f02f41414d138e4a1c7c37f903f1a3e1c7c14a92451a25334e3f18acc997309f430e4895809a38746af8070800b15242a385630e4a1c7c6848633112a080c695826704b63f74049825104e2186c13e8fcb000a40bc2c1838d079a1bfc820903b20661b7c6698cb9089a116c22083d720723c8481b8b5f206134ae10186330b52151c2b185450e4a1c7c81f82591fde024c12882710c3609f47eb823b000a41242c183cd0dfe421c83f90630dc632e41eb90571a47016c1d540058b1e001244acd091a46099c31985470ac6096c7ee8d0b01263f2c128858f042209c444a902f000b16d4429885924ba1f8c0028386912b0f3444a4d238c661c7c81f82591fde342c7eb8211248a0d2459a4d1f86960d249228b8e9a2f530c1c34d0f8b1e343a68ac58f0b69342e2a385451a15344e14b836d039229341a78a20912b1c9438f8703207640fc314825b1fba024c1cb825104fa3f2c108924517b62cd427b88951799343e0198acd009a1f6c3f287dd24ba1d8c3a8949c9a1709f40fe801904a1342683782672069341e392871f0e05340e259947c9a0306fc9a346cf8e4a1b3a0a1c1bf028507de06281f699f70a5c9c842a58aba0a92283c43f0a0d0e8627683a099f315b47454cf78aca523a444c733111108b6277822c82b30fe40ac4cf583765052387c7370e1d221e1a28886903312bc40c4ad1851a2b422d6c1bb0b590e6e278839a816b110c05a4cdd8aca5242657d4df19b932ae1af9464994f12ec9ce4c5b869e4daa5fcc577297107ce3a3836e825704ac0f945b38d4216ca58bc217162d2f162c194c496bf118c98b452d837614b2438c1c910e12c96131825721d52b4614588ae959f005400b9330959b15a44224227a05208641138ed0913f024c02a8059113e2b169cc824c92fb1a844be4a838b2a165c3974889896a22224cfc69505d523be049808f050d) (ReplayFast.packedGroup 6 0x1d3a9aec1bb06864d8a9a8c4e909c605849874f0da0da086c786534796462c7656193691639484e39d8f70a337047c8c8c10119094236349848c9ee306fc3d84f4d8e7a14ba798c11f028936463188f30990b06dc9ae8144913f3d3412b8f348f634ffc25d93b081c304b410040058a9a152c2a4871f000a227c07082650f624d4403b8d91017a362c0e4831306da08d41178da71a3e2c1490982c1233646423d8c54d000a095c13280e1019a227c101908d268e3644138829b0f621ecc92e87e3257a1c7c0e4836d045e347c2a2861b1a4608d405e82710406151c2b19391072e0d4c7b885830d12321421a803907113dc62a38f70a6d7013c86fcd8d291136469a3854d000a095c13280e1113e15242a385450e3e187405f935103920c4c1b68da700f2151c2a2861d017e311c6c890df05823d2a9a8c54d20f20382846d36b268e1534002825704ca038444f872d0e3e07241b6935126fe02f4846822f02aa06cc11780790a9a152c6cf93cf24aa13349fa92230c6648c29bfc54d000a095c132854726fe311c87a5391808236429c6c0a524a54dae9a383030a9a0014070889f0a961cb438f936b03920c4c1b6938d017a4e4411d8d1f02aa01dc03c81b3023a4e749df84bb190e367c92a539d80d202f430d81c90e7a4e7c9f3863307ee48fc3bb8c35110a484c16c9404a723095c132822f21194e369a3854d113e00149b583130a3a0c0c147825704ca151c947937f8c66311c87e536ba68e1534070889f26a308d483c53478a9a4b64070533f8d2a0c2435952d98e3e362a5b8cb71028942f63e3811f21794b1e07b81b2a4f718cc93d52138e5a4abc7135207899e106426652058a8e151411d824104fa0944189945ea1ff12ec39d90eb829249e435750bd8eee05223a9c3030c061d4a7d2c12f05fd32169029213190a42f2787c01b00f9038644f80050e623c3c12b826504c63a0c30d87310c06038430d823725f209f4a1690f481c30c4c7d28c9918720c0c5828dc923e2324c1b0941b01c11cc638f8731250e49145e04f0f84ca3c3a85fc36906de07141ac4f0f852e0a3c529829704ae151c30d908d0af615f4787942d25ca361c7b84f0f8406158c87a827d1e1e42fa846c23b04fa43d431990fc9dc7164ca5f4d0f855a0cd2685c0f71cf5227e44f800504ca095c77182050436342c68785470a8a311c9c1908c9dc73b8c5da48938e3e07241b6809d02fe224a771c28f113e2e4438f81c906da362c95490789a173ba46858ee29e1f3c3c73f92069a1f029438f81c906da36ec6c5489383921c7c6c580bd1a1e505a3bfc71f26bd1bb633c87350efe1e044408893260a1bb438690eaa09313149a84fbf8832507a0a5c6b5110a1ddc0a3c14b031a051a7cbc10926253cee0c98174913f227c0024d0f8e4a1cb438f87291b7a4cda44fc1dd2092361c87f857b0b0638741328257258e2cd47478563113e2b540808fbf1f2e3afc7a58d0f1a163cea963c66f0676151c1ab835117b60e5c5d38f4b0d760b0418f8bd90f961ccc8e1c88b0dcd461626292cea1ff41246c3854704ca095c7b8cf7105b20b0487f8def233d3dc67e18f4b05860e5c1928f7082f313f429692c102f143ae31486aca0931c7c1b692450342068c82481dd0e3e49148758b3515aa098c13281011f1543ae51f826304ca0a5c7c58101140d412639688a1102b010440a4a3f852a0a5c51047a1875603141414005800a1e848248a3ea1573bfc14b8a48a0931c7c6c58730a037164c0298dc503cd3fa612d8fda9edf057c3474c2d985a0a345574eff9dfe0c3c1838a0a9dff29ac1828a1c9bd3292c14b8bd8947f1e8400285470e3e4be46c58a3f046e3dbca168fe90c36294c1478e829b3737a41468ab1155e366c5194de9985a30bc5a38d9b861e19e40808f8495eb288c0808a0894932924187830715e929266248305165128fe77f857d0af61c7c1b78d8b1d1e186c97c8a3f1b360104a16902120e20b447944a3f8e3e362c747861b25f2151c6858f6f1fd241246f48225149228fc1fb8a469dff1c7c6c587931cbd3b068c291c50c52470a6f4c5632056406c763825b1fb6342c7e4820f1cfd344e6898eff04223b5a689c229041e42aa106c225041a3b023d0cd131bd21e82642c0530ca91e869638d1325b201e4117800500d20c0c2a3871f01b603643c983131b221e846238c8524d643aa642c547188e1e4c18184a7279e2c1461c8c9917fa324c34a811f0e764f9c3b887770f82221417682eb0d5e09cc1628f188f430cec2a585470e5a055468f81b304860e5c049811d24aa0d4c1a88b05190a326425987a0a62f4f3c266530d985e0a345584deb812237aa96ccd130e62001296ac39706a20212969d09306011cc6943803b1bd64a1c396803b105a1cc2966c05709494b2e5658101165d227e01d9321113d3a3e7478297051e0a5451c52c7800a344c1b0803b0a92381e396872901020c5400d928b1cf6381a954c03b1b7702f41b094d51b754a6e1a88bc0a51f2fec5ff8adf1b922f7a919d221176a0a2c5fe5221851e0a545c84d13a0f2344a6dfcdbf1652334425b8ceea1d746747da50798a8e151495e861d017e4ac27e0c16706711e8664d8b65160a06dc08081450ee64afc3d087b902f209bc36f82e09da301940fe4e9b9d8208447684075a59601d26dec0611b79))))) (q (q (q (ReplayFast.packedGroup 6 0x146d386110a8e399c70352d3800a369c2fc94750c222bbc145932315b143de04b82509c0f133c96945f9800a4f849c785f897ef4d2c7034baf993a19ec63f45f997ee00149f093c30392183c30885490a8e151487b85f90c8a16fc9a58e07099a0a2c9698baf27e943de5fb9475000a510487b52d3988e3ed23bec77d05d543de1458bb897ef00149f0938f17ed381e0e4871f1b161ca41a98315025e381c96984a497ef00143089475291e15ec5fb87250e3e4db487b50f584ca43d287bc0050c2251d46004fb5a1ee3ed25fbc4cf18024b8408a8bf71c2e2ffaa4acc2b186237245f65475a7c200149c79474a1eb43d412b906ea8eb0014a209474a9232b4c1458ae8a8eb0014a3a861115be0a2c565548fa8420012a3ec1e3047151ee35d831ea8eb0014a3a947b051651045d9547b8c222feaa3ad47527c20014a20947a8983037405d84c0a8f70a2c38f8d8b060600142fd86450b5206fc39b8bb7097619e435a8885108614ac27e80a7165d51d60029441000a18442a38b9117fe07742fd86790c8a15ec843825b188e3fc26d0c6791b4151ae266946b099d43de12b826521ed381e39687291da20eac180801b00be381a770c21d040a3b82a37c45f094951ae20c94a6a6974e0c9a54fd58452083c10d8fd49dd3095c77454658d0610ea387c1bf111219dc386870ea8c751ec357545f9b922982a22cbe7053e2fba902c1012409364e187873b0976364a9f0c00527c251062df9420a87312eca17c73b0a5d50862fd86448ed7144c35d829f023e1daa294d3490a51506e529828b14794f86002861127c20a4c1458a52a7c300149f08a3ca82b04bc180540d839a506a9f0c61125830a345c85205869a05e26d3c5fb000918c65d0828d149905260db873309fa12ec9f094c8800b0524582828f02922b7c96080bd0a924b040e4871f06da48146c583131b4e00142bc857f0c614b0614b8149141d48160a482951595470e6cf93989c8f391c59a508597b60a4c55850158202041c5bc4895912a365a6c9c3491b253a2e38f860324964b8453a8aad0d7650c433c91c28ddb1a5439c833b02a2336453a8353155a13dc37681749b2706fc297883d257e04046c98d9699b30d7466c4e47852628ca554c293155137a614a8de89b374b042954d919e5a095c7a34d8f96ee37245a746318e3e07241b693910c8218cc3188d91202a4212320c64120e23ca41629010845b013ca2294ed00e105261168d8f02923a0a140c753051a2fa41408bf08ea729a453b8281823e391a0a4c22d1b1e0a0497292f9000a366c189833b039a1c7c30d926b0bfe02b425383030bd62a1c61c8753193606f4068811f029219e439987730eee21ec4428da18dce1c343574d9b9b1e08b472f473197b20a4c55742819b1e00142bc8da105021cc41204281845a363c6d082811d1600142bc942d240a098c12c8d9b1fc948160028579206a2c946cdc73124090a066cd822d1b1e0a04741833b06c24b8405683030c3650b472c8c92850308b46c78e83000a17fc6c78361067636841818d9b0a9200142bc822d232a1c940568359281a08ec90282811b4e0ce40a68c3923362d92a06c61b285a0c0c2a487250e5a01a41178155251601f400982ad067209fc0d9811d2686324a6cdc549000a15e41168d8f1b4215fc38f8729062604ac1b4824104720dbc03e81ed03420714009803d05fa36546cd540595460a34610540195520a3461353fd94660a345a34da19b1e08b400285791d1e020c30d942d1e1a2ed26c7c22d000a1c7c6d0935f0e3e362c18981c9060632646498c390d2a06fc08f8d8f00d243fc33c85ff1935368638f81c906da36846c54e079cf606ca116c22d1c0e3daa9bfc295176d41e602d83eea02b0b1416c90149c0f1c7c6c581c906da08b46d0c54920f200ec703422d845a36849ce5317851e0a5c52e4da1845a4dfc03480050af21c7c39c8da125f2073418183130e56186c93584a70bfe0a5c38f860314c229f454586950a2619e4357888510fe1ddca18814714de04049258a289b4b0a3c14b8a4e9b4301a46d0872b0c3650b414b8a6101f22a126d0c313047207b4395c28f052e294a116c71f26be1c7c0e4836d0676362c189937f045e0c0c03480050bd615143948da1192a30ec147873d037e047c5ff861b0e5648fc9cf84a725f6329c643849d0832323c11685ff1939368638f81c906da0cec6c5831326fe08bc181807900d215342a585450c061ca439c828f27620d7434a8da1094e12e425d93fb18f22fec30d872b1a3e31b4251849d0a26495420c8249191633646254da1a6fe01a40e4871f1b160c0c117831306da0a3c9d88079000a15e42bf854d0a96152439693ef17f602f40aa8da703664c5c9c88d9f0c6636946d05317817a1cb40e4871f06da05540d985491b160c4c6d3854d0a964e446cf864124aa4c5c83453ef823e1ce407c93e70c664fb63bb88851ab54ec63968bdf186e186c05e8155186a06cc1fb811d26854dfe83c939d26fe073483c80050af208ec0f1824106260c0c38f8739052e298434a93ff24d61f04253887f0d5e19e42ff8a8aa6ff41e4002857904820c4c181937f273b0a5c544537f851e0a5c5298a8514c2186ca178dc88a7f040429f5363993212e463d485190a20c7a786cf0d04520874766475d823e267a3a7c0710eba) (ReplayFast.packedGroup 6 0x4b846c583030e72186c301935f0ed7312c64b8c3718da0d6c3b547c38c32224a214c7fd0c2a1f0c092871f03920db41a9833b1c0e1ce40028b9f2736186c39286030e52312c4d48c3718da4bf4a1486950a2633642148c8a973f1c7c6c583030e724e6c57dcc3716c631e434a811f036e12e49914a9b836e12e408186772a251ff63fe871f26be1852540c41f283d1ff63e1871f0c2a362c1818e070e72049400287fd0c32186c39489a9186e2d8c64b92fd0d2a047c0db81010cf2518c25392db27f51ff609284cf022a1a2470b8c788f871c7c30a93e1024a1dfc14a8bb28c2b0a5c092861b0e3e180c30a81c525c2492c1b783031ed61a5c3fe8739052e1f0c8248a6115162a047278a6e8f870a5c3e1829714c21a5439c8a7d151629fc54d8a6e8c2b049457d8615039a2ab638f85328f8712e453f46ed823e1bb45568a27145a267c33d81070f861ee426148cf852e298230ac2970c36001446788cd14ce4bf4184861495f70a5434b8e1c955b1bb414f8a269537144c6f193488ffb1c7c922833b25c21ce45468a67155a144c34a85ef1d151bb60db811f0d2a0404991814514e21dc414f8b9e8c2b1ce414b871f0c061ca45468a671462144c0db81010c2a129c25c8a9b152a106c25081a703420db437692b31541185608f8695028a544c3b8866f0cf21f0455682eb291e0d4c14f8a74824b185458386150c2204945824429883e1ff433641258c2a186c092818f87ee2bea092c0050c2a30ec14a8acb1c0e186430d872911ce4bf409284a71cce4efc96d8afe824b381c47392fd0d2e2bc439d871f03920db419d8d8b060602f430c872d257a01dc03c8e2b1a3e05540d9818f02622bfc01081252732505c41f8353157214b4584418f95e21a54473861b15f61cec28682710e4a180c394847f085249540c782490d5e0aa457b866f0cf633643368afd08322c0261dc6110c2a2c1430a8775852e283a30ac6150c221dd464c48959c1612923bac71f0eea362c1818e070c2a4dfc34b873d0c22186c91f8619000a1ca461d89b5023e4bf495e80691a464e7c2538e67277e369c64347758c2a4e723b6c6610e0118567238895017a12ec39d81bf0c22185430d872d0e3e07246c5836d06064af4034803b1b7639641178d1f02aa367c12981b3282e0d4c08e8ac727ce1dd441f852b09fa1db2723c89509761474138871f0392362c1b683031c8e1a5c95e8069045e4fbc9d84e5986061cb4034822f268605549c24e478e3e22540e4836d1b164aa495e48958c36184444a8e470d2e1474a1690ab1cb1391e3088e5f112b186c308851d285a0a5c7b586971dfe517a3d8c1bf287220fc44084bb0e76047c3d8889501f138b612d8fdc9bd3099412b8f4a9b433ac40c98de890f720f443d883f11020d2c6d04de982064c4a6d0c5ef1b411d4e53483090202544c534811f0cde19e455892e1291e0d4c519875302025152176c11f0d2a38b20c7c885108614bc0c7818d05d928fe51f8e468e6337a43985085a10a0a5414b8a4c8f7706fc39b84b709f214ac41e887b107e1eec1a581070cfa532413282e0aa431ca40959289025e547e3de881b09491a36330868d0ac200a46ca4fcf8df61a3276ecedd04363f3aa8ec01d0755546e0eb8236aa3307041fc852e9dbf086c76f5517820e544aa8ac5510aae18723c1d4ff266105d60ba87832609544e08f869528c554463309314aa1f0df41bc85fd07a554360b18250aa171c9438f94f4aa131cdc08084fd1e75541e0d680dcaa0b04bc20d83011da2529aa71c7250e520a8ca718300aa0719bc21d5501825e0c0440d94a70756348c02f80dca56f1c9420c94a709c616741df92b69c17382c25154ff8bfa537aa7ec33f019d53ee20d84a0a9f3067c1b654f7804a4cc2a7ac5fd0df953ce1fc8dc8a9df06fca5c54ed8bfa1912a74c733037651d2a73c3ab294d53960a7833f25dd538e0d38338a9bf1c9438f86810df9536620f83bf09c553160db810128c54fb625d81bf023e1ce46e481010c664fb40a254c380820442a5fc5d70c0152e608f8695264552760eb81db05f552662f08c46a91f1c9438f8700a8eb0d34a3a4f3b836e14ac41f883d0eea4afc79d8144a8eb13f433c85f98bf214aaa20c5950b854fd62ca85c0a7c30c4c6c544a98c2e12a29dec2a305f9137626e83e2a6931ccc33b86ae85db221443f87ff0f820f9480d82ec9b3304bc6cc94a69137107c44d41259102049433793bca647041c33d94629b3319ac1804305823e06fc1828d98a5b7106c969c4a1093a04b41d5527386fe0dec24e4895912a356a40dc1db06fe19ac2b0469786264b6c0f69272891700ec04041258d2e0494392872910361f1424550f58d021c02860c2c520253ac625b81bf02064d249964e0b8836133a703c1d903ae347a35ac6b51c15052e08385b10e7212e433d814a8e13495425146b5843a1ad2245c48b218a102414e866c8d6b081486046b18d6a1c243584da788361272113c227044a40a25fbd0f51d612b4e33c873b15a5214614f8850973f1f044cf4a4b94960a4c1458a5c94972e7c1468a4a95a7149c2fcc83f107a220443d86af0e1a4c12002c7250e3e4b4c9b692d3000a4f846d3860f0c2215242a287250e3e17e4a1281cb0c8a15ec2df86ff17ee132a2fcc0051b4e17e43088e0715d20a2c9918ad29c0f)) (q (ReplayFast.packedGroup 6 0xec41b783690f96067c0d0833b06a60bf459d829d10364ab42758b4282e70c3c21480ad0e5604140b980050ec24b7c19d8353024a12ec39d872502023cec27889630f6653fc99889471876250a3d9c4bb0e7606fc5f195130bfa540a3b0c005024a183c25d873b0e4a0d240808f3b09e2258c3d994ff266225343b088b28f672f8c52a94f3180510a6056872b020a05cc25d873b037e29245f48101023e544c0a2866f0ee2523c3e08353133e0a7c5f84173a5c2001438f81731b164b7c9f0830306760d4c557842909761cec39281011e7613c443d94ff159e258c9988027124a04443d947758eea3c624b1c37f06fa138c4ac487b97da04543d9c1dd1e3217f43bac25b1e6510a625d873b0eea2fc4080814f1e7613c461092b718360484642417382e60c3c306860f0c16001438f872908520c4c1b78369033e068419d82fd103612ec39d81011e7613c408d8a57180a1d861fc8d928853049439d92e1000a0d24214950b0d022b3c055802329ed10a65f6829314a905ce25d871f1d1e296c18983491b260dbc20683f9033e50149bb8c08820b02b40b98429020a029c5a24105815a1cac0b984290e3e362c066887b062a080c14d87b30ec230041018d8b0606033433c80a709761cec0df8b390d2a047ca8986af21fe041443f80710f8201349ff487b815a1cac0b9842910f6001438f93e103920db4053860d0c162424483835912a71584623934b29c521ee0538b4688531c7c0b981c906da0cec6c5872b015a21ec0b5833b060602b4002835917f606dc21448b5825e224e9a5830088531cec25d8125112610a44b289632662040479d84f115023092449c73b28ea305a43dc303184e30bc3fec4bb2a1105ce187872b015a0014392871f0c0605cc43d87fd12a6183c449895b12ba30ac5a28c0717ce4cc4399924b248a144c34a889b17de0cec66c8c1e9127183c45a889314bd22d625d873b037e1c9438f8ad3116a22cc5118a4f26620d2c176924b11361f3c528879b14ad2b4e25d860f0e3e2d2c922833b15a62e4e08f8695037e19e46e480d121fd2b4e3078725128625145f0933107f2226c56984ef17c92d2e59c94f3167d254e6138b47185e2fa428681bf0e7612ec925835d0d2a2fc435d892785da21323fec87b124e1ff24a8c4fd1b3633d2493cbfb0976249ca748a5e924f183c2148893981a0fe4a4a487b8e3e224c5ef8951038a0dbc189887b14b20a4c5cd487b837e12ec002871f12a20714925924506de0cec189887b0e4a19e449388b51166294499886bb11361e742778a56924f183c3928293124e24945c9933107f2226c56984ef17312546002871f0e5224244838b9726620c4c1b7836903424ef41ac4893800a06dc3fe860b0c1e18344498a5918560a4c399867902022e6c68183132a423062449c1b7097605ac002871f0e52224c189836f06d252740d0835905fa0a8c5679331004a02aa449c73b28ea21ee5d0829314bd1ff66138c2f085312eca7441738e5602b438f860302e61ff443d860f112612e44a89245067610a452c8c2b17ce06f439986772a2d10a625c873b085125465118b4b16722d140e089aa91272954608895112a6305c5f18c0309760d7434a811f07f2022a43dcc27185e304c6d58be88ffb21ec0928c2b11262f9a0b9c0ad0e3e1ff45ca817306260dbc1b481c506762d2c3878b4482e72e5c922833b02e60a4c52c87bb14bd05ce0b98b9a972f288c1498b2a972b29545a08293038a2e5c5ca4bdf968e3a3c0e28b9786260dba3fec0ad02d621ec0818689022a02b433d87fd18ba227a43dc1b71822305c39d84bb28e91dd66138c13024b1cec092472b815a0a3c5ff8775015a1cac9cd8775015a1cac1478b9710f61c7c9f08d8b06064b840e4828f17be2d1459c93ef1b9201a41fb80dd017e2cfa5efc71f27c20a3c96f833b06a6362c1818bdf17de2f9c61dc14f23352f7e38f93e11b160c0c14793ed17bd2e5e38f80ad052a0a3c395877525c24b7c19d8c3b0e72362c181861f17360c5459581bf0976040479d84f117324adc5cb86930242051493d8d9698771ce46c5830317da4f8461d84b90976304261dc73918762d1459c94ef168130ee39c81b7187636840818be70cf6544a61dcc1127da2f8a5f6cb9b172a36845954775815a0a3c3ba8bfe955f178412747758eea1c7c056935f0e551dd6056828f0eea21ee25d8bfa8eeb1c7c3958d8b06061ce414782950eea2e6c61593e117ce1a5408f86790d5e21fc3e082eb288a492ca628b448eeb1c7c3958d8b24424f84181828f0eea2fb49f680a716951dd60df871f03920db419d8d8b06061ce4147950910f650e429583f709de029c59f835926ea2d0a214c1bf0e1e52e45f64173972a1c3c5d04125897606fc27d8103265a3ac441e8193257e05ca056c71f085202b4092935f160510a63088429015a2c12214c775015b0494308871f085230ec67792e5039a0cec55792e126be02b2557c611024a10a461d8cef25f24b940e6861b196e144c5c68aaf0c2204943bf8cee955f0c0c19d8aaf0e621a5c62480ad023e04041a994fd18c930ee38f8c3b26be04942148c9498770a5c2148a88973f0e5c7da4429a79e10a254dc353189910a609286110852324a449c73315351ff608a86890f873cd430ac2651f8510a630a84290f861a5c092871f2496) (ReplayFast.packedGroup 6 0x53c291831314ce047c14f819d0fa60c72291cd871e7d0a769708a31069204041af87250e3e0da41b68313033e299c14e8aaf14ea091414f8f4115f2437214eca67023e0c3c0db8337262a094404d829d254e13ac3ae8aa10f8e05440ce417589761cec0b2810525c2033c1468005061e05d4291833b06a618c451288ab115a1e0c3764631861e0a34092826f116e22e43c18a628a4702b4067810502ca05d430592e1051a0014392871f06da067c2918aaf0c62289445588ad144e0a7c9988245067a1db486e4631861e0a34392871f024a0d2413788b71172298c9e287008a470cdc98a825100421db415641758c1a182c970828d05160014392872d0e3e1ca40ba833b0a460c4c1b7819f03420bf417f881b0c6222b47e686612a1518c618784bb0e761c943968729024a040479d84f109ce232c54994ff1f99148e187860d0c16288445788b1024a1584a7f8a4082eb0c3c97083690626288445788b1024a158487a8a4082cb041497080cf051a0a2c39580ad0e3e05946c592df06060cec1a9817517a62e2463093e1048a053c622829f0eba504418e44298a1a36242d6417589761cec0df850d25be0d4c19d871f1b160c0c970828b0c0605d42918c390d2a0bb43e7826f16b2091414f8cd90eba0c745c187c7029a207408d84090832504c5bf426f837e1cec25d82ed0f46047c34a810108520514337877108761f042f593ff0eba09cc161826e8a4712ec39d81bf0a461a5408f932316f230ec62c452396a60494620417589761cec38f8d8b06064f8459a8ba7024a04040a78bbf1e7613c45e692b7179204848c84165a80212ec39d92e1146606dc747871f0e520c3c08083491e7613c43a98aa306260dbc1b4819f03420d4c08d909305f904160b280ad019e041429193c30e3e362c18180050c6205d49258c970c1e180c399876a82eb0d6464b833b06062d8c39281b7020205d4357868d06fe0df46ae89e48d5f07640ed8fc113c51a36998868d1502322a0bac6b909ee05440ba4429820206dc3579463110a064c214468d8e662bea318c71f1b160c0c9e181c90c1a0a2c002872927c224cc49a9331014e2f5c399867906b22ccc15181b70202340c45a8bc68a470a3454242818e3e0c4c0b990be82cb0414067828b0e5602b438f940117a6362c9f08303188a029c3958cf10cf21ccc5c481b702024654a8941598d12133c87c825720f90416056872b019e04140ac860b0c1e183414093c302ca029c1ac4165815a1cac0ac860b0c1e183414093c306761c7c6c583030516001439286032496148c5b4870f09761cec0df850d06be19e42fc86310d2a0bb4a8986af0f4621340b2887e8c63242c4868b4f0c6215822fcc6790e7617e2318c4ef16a2059c20f84e68a471c7c92581c90c1a182c9f08903120a254a140c4bb0e7606fc286828d000a1c9438f8603050242fc1818523062618c451b88d711b229ec5368561067a1a5408f8cd926462a9c44d8a988c6312ec39d81bf0a1a0a341af834b0f7619e431885f909761cec0df850d09de1b6434a82ed109a1aec53888bb117a1a3453946d9916e22e45318a650d1b226c2b04631944e289435d8695124d148e25d81bf051a0a2c318834b0f7619e451088af148222c451d85610d76226c3ce84ef14890a0625d873b037e1434146828b06be1c7c301924b115628dc51088ad1456158418787bb016e05cc5168a250d2a047c176884d0ef21ae40a692b3145d056639d850d0e3e180c0ac80a703920db419d8d8b060612ec39d81bf0a1a0a2c1af8b8f166a19e49f08b530d2a0bb4a8986af0f4620fc426887f0a56059636c87c127fe1d7413982c104dd0566146835f0e3e180c5198ab11d1e0c3c0e2924b06de29dc18986bb05021bac5344105819e0a2c39580ad000a1c7c0828d8b060604940b2816b0e3e07241b683590676362c18184bb0e7606fc392810128ea3cec278852327c21a343b0933102b22a04648415982b233223b0c1d903b63f044f5468d86fe507c4f64523928224fc5e18bd115024cc20b2c16b0e3e07241b683590676362c18184bb0e7606fc392810128ea3cec5ed8e5d27c233b40acc16502ce507c9e99386820b0a343958105061e0a34002812502b105ce38f872906260a8c1b781a105f9056625d873b037e1c7c1a4810128ea3cec54c88d711b213c49988aa72566067c74b836c820b12ec39d81bf15620c3ca3a40cf820a4b8439580ad02b2309c5a2860b0c1e06dc18783490202301c28980cf17ce047c0b98a5925be0d4c5f79445029e267c3e384298f0205c20b9d2e1168a0404392871f29fa2fbc1a9836d033e311c19b40cf815a05643958c270c1e04149708b45020200144ae860d0c16256c2b0871f0e52033c52c92df27c20d4c5cd8aaf03ba53fc60881150cf63c6444f825b0df63cca067cc070a264b845a2810106920c3c1498b9b062604ac1b7836903420d4c17e8bef1036033c09094e71831056608292e10e5602b400281bf0e7612ec0b98b471212241c305860d0ac20c3c0ac8b390d2a047c99194ff1681056608292e1015a05cc3958b470c1e2cfc00289090c1a182c483856109761cec392871f0c061ca40ac92df27c20d4c55794ff1656077419d81c9061e241c25d81bf1682045433d81070a46227c08e868d112505669708a23172e54640ac83131076))) (q (q (ReplayFast.packedGroup 6 0x239457f92db266105d600280ad016e1c7c0b993e127860cec0ac83e51b160d640b2830329d22ae20b2c7330c1e180c5868ae911ea23cc579851306be4cc434a8a81157e2c6c35c92ed26090566056871f02ca492c55783e502ea02dc0ac8e671605059605683e50c16311c0b281758cf22eba0b2c1150d1202dc0ac889f1cce2c4c0848ac0820b067c9ef40b784de05e4145872b02e604140b28bd9273602da0b2c10525c205d4082826f0e5605cc38f81c91b160db49f0816506a60c0c19d8b8d18923194677814f1cde466a0bac29d020b0414137817905161cac0ba8bd8820b09bc0bc835f0e5605cc392871f0c0607246c5836d27c20c0c19d828124960f8c556810519de33cc6248c650a1a06fc39b86bb023e0a7c122826d063e33843e787d311da1f1467582e702a609d40ce43e38e3e05cc6c5830304de1cac1f2810519de33cc3dd8cd085031c7c0b981c906da0cec6c5830304de1cac0ba8cf3171a4d7c6778e6f2a1109be140817502f20a2c0b980ad000a1c7c291826f127a24ec6c593c326620c0c18a94ff166e040449d893d2662183438f872917ba4d7c1ac8bd5054613f4a759505179509be291826f02e64f0c1a9871f1b1607249c781750c16183c39485fd2a16191411a80dd035a02ec3de839b173e128c97d8c868737501c266426f800a05cc9e18359039202b43058c470a76148c3bf871f1b161c941cd8645046a029406e811103520f8c1378339099a47dc0ed941c873700140b993c306b20724056860b188e14ec0ba85230efe1c7c6c5830327c2183430787250e5a1ca494184c100d201e4691852d16ce0404088839b25f614fc0d384a3190d14fe1378339103611da29dc029004e4e24998452d8676182c3068725094e13341f1939107a22d9c0db8101028e1dcc95f8171029a09bc19c881b08f514a62e394ec8a4705d429f81150c1602b41f284cf0736107e6538c9487cb1dfc0b943e38c16183430787250e5206a40d680bb2a3e0ce21e2cb25206a09647f2439b988e364214ed39b02e50a06053817284df4bd4343417982f202b43958bfc82f305e40568bfe82f305cc9c780b682e700141378179051a0a3c50e88a71152286c99881730502503450c4281a5c228141a485fd053a28340a78f9729fe284a0b9c17904de0a341478a1b000a229c45493310516281c50e8a1f050228140b993cf14310a0650f87330c1e2844289835f0e3e180c92593b5141a0cec14086bb048a282c34a885082e709bc0bc828d143a1ccc1478a1b0c1e28442898005114e22a4998828b140e0d7c301872903760e4c506817314163bfca7486951356129c2578a13142a2a0420d84a1142e04740a886b929410e4e27e93ad0fa61e049ae4179815a09bc5768179279e2ba20bcc00511ba237c504829715d64cc41498ac902f24b8455b83490bfa0a7456e814f1f2e53fc571429d8e4a1c7c1a986ff276619840cf931482f3183c570873b0a26237446f93310e3e180c5778179156e071492593b503e62b7419d828106061aec56d826d0d2a2b9466c881315cd05e60e0860f15c20fe405888dd11be4cc43928603069e14b40bc883b107a1fec95f83e3073633d41d88ae7029a13ac20f810915c509be9e7800504de02b40ba829d051a234c3958c2d11aa4cc4559860f1522292c38f86030a762aac39b8393146a071492593b503e629e419d828106061aec1228a6b04da047c14f8a9f063e204c3e98aa502a632aa1c9c26f015a05d414e828d15661cac616828d1556183c5e7828d155614ec902429d815a1cac1378175185a292c52e93cf015a183c002895f12c24cc46188c0b18520fe414e8b49038a07cc1408303251d0a763078c0b07f206f4902426f8e5602b438f86030e524b841378c2d0c1e503429d8523169229746058c29069204041e2851307f20a740f9836903420d4c5f9835b029e05c43bd87fb0eae0f94090811f072630745f592892126129214eca5d0c1e302c1fc8a4b25c22d24080800512be2584998830306262fac08f829d29fe3052291c26f063b0a34544429d896e13ec294426fa81a02da0bad3cf016d049652982931721033e08081b70e6619e4a8940b7824a02b408280b725be0d4c557833b0e3e362c181816525c2033c002817516c60a741378c4a853b18343078729094e12e49fd92d3135231e44d3841b266109be0a782450202148c8cd897512ee1e0a0bad2df06a64b8414580050e3e4f84499893516662e949988101048a53fc14e8bbc824b12ec39d80ad020a02dc96f8353155e0cec38f8d8b060607240b292e1019e00140ba8315024a2d545a6811f053e1d743e387c10eee21fc9f38d5b00d216a4260412589761cec392812504de040479d84f1063a091429194ff0c620dfc1be84e312e518c64b593308a4704542678f46863b25a44b38783186505d696f8353155e0cec38f8d8b06064b84145800527c205d45968903120a0914998831d020e53fc598431da9fe2cc414ec1150cf63c6444f82650df63d2a0bac4bb0e760a2c392812502023cec2788175048a0c74a7f829d06fe0df42718930853b2b3c998802702220a7218ec115053b3c642fe82651e9505d6494892b0f062e8a05bc1650c1e182c08280cf051a02b40ba8a8d0a2602dc970828d146206dc1458a4706be0c3c0808349053a0d4c5578a75048a) (ReplayFast.packedGroup 6 0x20be4178eb715fe0f44720482f95fe39045a18eb30afa2cb473a804524b6144c28785d1076a1fe43aa8b3b105e0114288850d086a119c7558e910a06104c0b58d52968b189c1ff4b4395fe39045968e751676200c59fc5130a1a0ffc3198de09677144c28787e7076a17441e88eb69673144c2868c6c966f068424f4b338e8a14d2596caff079a3902595c04f07392c4e289850d16252c962898511008e016c1ce8e5a96272fe4586cad308012bfe6f08d830a2614345fc8ad90fba201414b840095b3144c2868ad895f703446f04af38e860da21ddc5d1077522660de806f1131287e0328a1e95df48f41004a1f8b4a0eaa35ac6b5143d2bae34e84a290db0cb44364adb8c2249c456d828495cf153c2a385c695cb199415549d7975e19f433c8c7c8ccf199c4eb867b1405199e33e867913a9198e33386630e5d2b8634c872f0cce129256ec457088a41d256dc0c104a52b665fc8ad307fd2b5e985859902e601949384ad3900e1f7a567c65d0cb61cba0dcc231266505de0dc834f02ed2b2636494d8958315e42e04ab7824212cc8464ab58e7a07041fe852e9563010ca274aaf8b421cba556ca830b812a962cd82368a474fac144861b0a452a8ea15802b1f5601641444aa185823e1254fc57f29361802548c37d06f215642a5860107a52a3653683ec8857197c2154a81846e29ee2cd85c094f34f243444a758aaa5472539c55102e525ce4b9914122fa11747b04a718a8a153c3004a6d875a017c3cb4a6ba48244ba533c7250e36191a532c5bd0b7e1b02531c0b30019297602786290aca08a486f4887851e221a40cc4ed103128362f08a0c94b71a64a7d475d86121d7252cc6a11b31295e304939494ab1a847d24a4f8b4a3b423c4c3550f11292e02d92cc921324247a64a43992632342788b64948312942664a378be24a341c14a338d4e1aa435591809463004c00d8080945f16542be85c49457005400e8080944f0fdc4d64a2580b61ef2511c88f0892114c21c8fb0943f400c8b9820b2131287602c896a942b140441987de9423514c3ed497392e63d9c22b8f5492e7116c22c914692b725cc4ad4a0d8b3e32e2505ceed2246085c84749eb97562ecc1fb8bb493c7063c58249ab811a51b24b9cfd51dc23a6a10fc21f1da925ae2cf81fc92d3147c2804965a4c615d42bb914692c7434c12f917492b7258c77c895b1d89258e4b192c91f8d258e11182092139257e77c82211d89256e111820b1da9254e77d8ec504be3b924a6cc7b18ce0fdc63c49479dee42644a1c209200525068b3825f21a124f6a5384cc92770f8c08280dd0c4605ca49acbb7176612ec56549339e5a04ec8124075908a00cc03a477f83b61dfa498c04f009a4252485c261121524ae80390d704be45fa493d0cb04be3fe2492cffb04be4332486c48f098d098613090d904ba4022485d0c92272097c7fb49098e7a4d52483c7a504ed2416267946f0999240e18495128fa31f443d582768c63091413b44ab895618c463e84ad190d23b62bb8e7e883f399c20f8b0291bb128c15246a7a23e45cc353917691b31cf49ad48d5877e0fba45ec09f271922e6823950d262922be5b184bb15711f56267841d099905c60a68170895f129c457416f8e7612bc6aa816e8f930d6c34a8307053e225c3e487d50643267c0c98320916b19dc25a84f90f39022e18784b30d26048404541e980a607a2459c3f917e921a6068886891630bbc12047fd861e1ff23b7c76f10b522be1f282a4915b5194a6f9330913f21ec11d489b85a63ea244ac3fd16091dfe3bf802a8d5f1cb4357933b0401224e11c85218076148243dc03b00f9214633c867b1531019e1d280668f7753a464d42a98c7a0aa220fce67083e12e463c47b381e211ca29fcf0b0a7e46fa0c7c18f16051e8e3968729060206cc3bf8e7a8f070404563477f8e5a03cc963416382c63dba3bdc2fd045e0c023b6c4bb134d1dae01c80351f251d860ed80f70d1d1d4e8c982bb20e11cae81a870fa3120b0c8f94709a3e218a48f746ed8cc20ab2375c0bf07dd1b6605d80668d5f018405b468d9c6a18cc31692308c6312e42598c7489572bf457f84ab160d18762f082548a7f04ec7d1452d92fa0a92294c57b27e9148e2ce83a6853b151414e44c1816e08ea211c729094a22541bf84a8854b4f749fd412b82560a921f2d2730e110f8e0d095068737044423d42e781de48ea154c57927e90a762a3861c851715bc6ac42818e4a1ca42ae866d084600aa05bc7250e5a1c7c05b42758122023c0d9426f808602aa136cbc9052e290a0cecf6b1cbd05e607b8327055105ce02f83aa824b0494146941a82cb3ba47694159813206ca05bd319040102b605b80ad02b20a3c56f4159816e2c140b9938f015a02dc0ac949102e602dc05681590392182c623860d2696059438f8d8b06064f0c30780050e520c54a8080a70a5200141ac94e30b2212bc0bc828b11ba237c2b04179956a53a456c416595da0a2c56b415982ca05cc9e1815906a61c7c0e48d8b0c1e02dc2fe8645046a03740d680bb0f7a2c1c2fe860b0c1a02dc002872902f2542ca7f839b173e128c2c884af27f505e62678b9f094605d673393fa82cb05cc9cd8159816e2c1c0b980a7016e2c2438f817327860d641f28159000a02b49f0833b0c1a183c05b872902ca05d425384af11ce)) (q (ReplayFast.packedGroup 6 0xb0c6b0439d905e00b402386270a2614341de839d1c490ef60168627105e159c00085130a1a0ef41c883ff10061d345a18d0d10be35921dec0d3005a189c41785130a1a10d422f8b7f10060ffa1cecb430fd6201c1ff40d3905e00b402386270ace0004289850d01a60ffc4048827168a10d4226839d076b0e4468c885f1aed0e760438b4481a73a54417802d008e38cc31385670dbe21741e68e64808f159c0cd88050fba2b72016c82f1722011c71f802d08ae3a9a016c5671c7e00b474e83830fb61d344078b43169a395c1ce8e8c808f2e4402380d3079e2cfa069c3cf094e20bc2b380010a26143c28680d307061f6c3f087dd0e9a203c41a880516862d341ff861f076a39a428086d50c022d3c16c8d68876b144c286882f0ace034c1c187dd100a0ffc30f87e1106a1f6c3f380010a1e0ed41de85cd171e18046d986d50a01034e2b3845708ba11147348d471d0a034c5a18e5116be15442ab945b171e34646d988450fe60ef2069c5130a1e034a023cb91105e140c02343b78e2a38ca043c44d1c6d011e2b383cf008e00b471b844d0ff201046b082d91a6d011e2b385130a1e38cc7328e9508ae011c1c193730fb61f9c1db83bd010e352c6d74503972220bc2b385130a1e143421a83cf08fa01043fc8e331cca3a541c18ad30fb61f8406687e7106a0edc281808702d602aa3fcc5670a2614340168b451c5238dc41088250fce201c41983bd08021fe46d480cd02d602125c8c3d117212e56a1b8cfc97230f347388b139bbe2c4c6bf4b8f8a26143c1cb8c4726e60fc46354b838086496a5bfc74d101e2d0c5a68e4a96b3176c2b04b53900e1faa5a8c80507fd208e4118878969f155c2ed8e611c8a39945af8d3c877b144c287808d0baa0ef25a5c7410a6921762e88b2510ba17c242fc2230c4e144c28683ff100a202c42f88590b7616d433c85390be12d1e289850d164a0ffc282c8050fe9000600085050afa16045a586450c4e2d1a5a5c5810afa377c3228633168f144c287850d18de324c2428c8c8ff3143c28687f8968b144428694b68ff3113428143e987d205ca282c0010afa35ec2c08eaf105e144c287850d00860f347518e6d0dbe2c943fc87f5106a2014282840102d6033412f80851b6d00060008b451c7615e471f8d6104ca37025a2c001105e38dc59f854900060f3c71f4b3f9ac238a46e08b138a26143c286863307fe200c40587e710b20ed429c9266961b201420040038a261434313854107fe38bc40188090e9a20d45a186371c4a116c2268d3716be38ca000c82f000600021cec48f16560f4c1df839c8337144c2868b448007158c289850f0a1a2b743ed87dd0e9a1f9c4028b4307fe066c31983b1076e000c043808d1626370c2b18b0d005a373c6e985490a8e2d7c2478b2b26e6094c16c8d2c9657143c2888c809627144c286856315ba1f7440283ff0c66355a56ecbf90706115c6bb419b8336359456c86331b85066e2b1802d16562cfc5898b4715ba066c6b74b4780722b6458686331b9d2cfe6b98ad90c66374a595cd6915b218cc6e34b138a1e1444247839d077e32021cec5130a2231a20cdcb4d0eaa1f841c140d38fd61d343fb87db076e000c1c3402d8a22143422886a50706537425e4001905e00040698579005a158c4228d2119fe00e496b402d8fc220d40168d211a32115c31b402d8fb61d342a485630a2614440198b0d005a114422b845d1d2a3a146a38b5f16563942016c7e1106a158c016863715a603446eb402d805a2c4c0688dde81a7158c68e8ea308ae2b4c0688dda8003000441740478a1e31da000c0d30ac6144c2888001008e016c0cd83830fb61f843a68835073a18dc728419b8002016c02380d30a26144422b819b0fb61d341ce8b3f1ac9066e5fc8d76800300043df819a8e2b115c74a419b81a6144c286819b1a4e4a143ee880507fe18b46ab46378a1e14345a3419b81a62b6431682d91a61034e0168b1315b201a438a819103361c2c14b863710e61da40694b0d888a2d3a016cb4b1af500060668001008e016c28985110a1a2c4c20088030e9a0e746b24001819a152428985110a1a2d44228845d088a00b45898401100620143a687dd25ae00041ce8d651a4e35bc5af8d72805b03342b185130a1a00b4586838696a303342b18ad2969f0e2497b8b4d8a1e14443278410805b00e40168b4b8af235fa569c5130a1a10045698382805b00dc016854d0a96142c6a480db01b2498404f802a8a83143c288864f08822d2c2a084109697143c28686df088214025a4c09500552cfe01c850f0a1a2cfc1c587e1106a39445a3c6df0a012cfe22b8e5095f7209c3f6482f95f638344178d4f059a360a59dc08f15ff02543cb4afb95fe390457d88030fce0f4475b8b25079a39d2592c5130a1e17441da4afb95f62cfc7594afb905e353c5928d25005e144c2868afb040608c46f08da301a20134200880d80e21d8c4064afb964a3494289850d16761fac4038afb08012cee57f8e410afa14440dc85c71b4616649528e5a964b2bfc720803f1676200c3a68b25168e3acc11a8080968f2cec401874d164a202c42c8aff1c8200fc4178d4f1686396c1e88eb70c4e15945a385b5040602025a3c58f1b4608bc9628df90582360a5a1c5130a22517259dc5130a1a10040668b3f10023aca596c827097d) (q (ReplayFast.packedGroup 6 0x4b9a385c2c520151b9e3a38d8a8d9b34a40718d848d5b0d040854159849a025c0ac4207840e0824776421f843e423a30cc73d156a0ff49aa4613956a0ff467d45c38aaa15342e044eb8aaa15342e144df8a9e151c2e044c78e4a0cd2261c47b098d0c7e18f8d78890b1204952441787ae12046344321846651e218fc48509860c7c68d83211c7215dc39681b10a32146c62e8dd90512086c9048e53009e35640688e7c863f146c18f8e530a32532a18fc31f082e298c006820b01120c8471c857717f21f6c3ee925d0ea23b8c2da828f1bb1105e73e831f0af60c8471c803b082e3aa41e78e6b07ae2fe43ed87dd0e9a20147048d9d0b36016411985c500fe187c0668402863f0c7c261cdb504ae3762190cdd904ca0f44754431f863e3ab419084859d52105e1328dd88643024c6a58325058637d218fce1b04c63762174c64f082d0b6e107894283332b540808b3482170c1c14f86bb0e6619e419087b711160b6c373810b0f9e097c18f410b8cf21aec399829f060e0c8444586e70bd61ba434a887f0d5a15942d487b70986384c25382db006a1f14174875d133e082c2c7819902461f24301862102164b3c2228b228217113c27e810b0ede16d2222c7470c850c863e087cb064110f627e81bb0f39109627984de880b01049eb43ff815e03521f5c6190e5d0f9e998864880034f3c00043c78b320e9a0cdc03b1691000659c819b277200021e0c1c906cd066e287850d0336322a1dac57b0b81066e3a48000810f072c2984003876a0fca000c003088a021c00180010a1a0efc366841918f1046e1df9358810f13ac001c0030a6a1314000850f090a31da001c485165500060018001086a132c29a4001886a000434480030002143c286851119ae1b1421a83bf26a2197c36640038a1e046c647811b0a1e14346458003034649ac25380870237046c1df800303524ddc242850b00022b3c21a841f0d0a133c2c1857f0af638cc0cd8e9c82371ca400181ad07d612942518485240d000e08d924d0236000c46a848f07ce1b32043c50f010d046e00184a70a1e046c647808796020c3c04341918af61a12043c50f191e00043378713032206643858086876f185c1d183f2823710d42678002810f518c081937b16c1000e0018535088900b61be857f16b1000e9268003077e00b2001c001010e197c39492730c26185c0018560805b00042c1857b0236066c714802d1c75066e0cd8b251cda35a43138ad883371f9c3ed87f5100a066c5fc8d7a823700042bd857f1ce22c4c75740878e520ffc25083e70809000e2868485134d000608d83c70a6a000408d83c1078e10f438e87f3084a20bc289808718cd000608d83c1078e10f438e87f3084a000c000882f0a26496c00780450a620684251930b076e319a3f9c7f3175110f6289851118d210961e3848507810ede74c84551a91021e1db8451010d0f1e289850d18da0f0408d80010a1a10f41bf84eb084a269c25487f9074615042b083c726b11fe625483ed07e60f1c0d68aeb0ac113ae288850d190510f61e083bf0d9a0f02202c1a7035a10f427543ff893e12740d6872907e50f0628684050a22143c64083ff02360f0425087f3834214c21ffc11b0e3a14d21e0c445023600043f983ff0a6a14c438e871f03420dfc289850f0a22320463589a30836128c3cb83a307810ffe222811b105e143c29a874107fd1fce08d81a30a610f061e0856082374f3c287850d0236322a364c3ed07de1ca41dac1ad0949046e1da811b0fd64f3c3f986c9086a24323f9c3b502361b323f5c3ed07de1c9462746cd89c6139439292e8876b144c28693cf105e1b2436683b48e2b059c9c946cda79e046c362920709c51b269e7811b0a26144428686c90e2a1b346548ca1272e32d2366c11b279e1c5490386cd0f2e06a427246cd8e2a4f3c903811b29791b269e7882f0a1e1434364867919cd1b269e7882f0a261434364867919651b2608d86c90d9a1e5c1f681a9091e1392366c11b0d921c949bc93cf0a1a31e2364c5110a1a4f3c64145418d921b342b045038c1e1e5a08dc5110a261c541df8c690e2a0efc000882f0a26142c08d85030a8213143f58ca30cfa32ea2a0c5130a1a1c541df8c6c8a07046c38a83bf000600044178ea30a82144c2818ca282371c541df8003000220bc289811b1d4615042818c668a83000c20c85411d11046e000837d0e2a0f0c2868513077e1fcc4e2839d105e142c33c8cb5023619ec650411b8d8a106408d81a7094a16642e0950b0e7e1cba3f9c715077e144c2628c670a1600043f5882f0a2619dc63947eb8e821b14a7a8aac8e2b4f3c2224541800620bc2a083cf1d5d18de05f83f28a073a8c22b845b1c7650dc6a44501a7ea17042cc83f2888b143c2868c8a880b143c64543ff98ee324433b8c8e877b183c9fa43b58cfa32d21cec5970d321582069c73f0c8d00b63138b468007034c001802d0c4e20bc289850d073a0ed421a845f1d0a2d345a88810876b000c1ce802d105e159c00083b4873b00b4313882f0ace0004289850d073a217c1ff8809106a18dc21a845b24b60114693439d800220bc1ce843508b60e445ca439d905e159c01686270dbe21741ce85130a1a18dc4188805080a033402383cd1a21011e01f93ae800720bc01680471c6e20bc01680470a8238bc001866b1bce) (ReplayFast.packedGroup 6 0x2754239855d0a962c7a081c4a70aba152c2ac8553140612b42c889dd0206531c4e589e109722732081c4a700520de400b837f1742280c25689170ab2154c2a5855d0b2200a41bc801706fe273408981031f5a3e5421b8f90895b129c2598bc7095912ce25384b3298e272c25648e986f60df41fb86eb133112ce47a84b313e521ae4e3886b11d12e9625b8ba497870fb4a16495d8c0a181c4e3898912b9237e18288de895b239c256899c93ab27544e84ba5896a23f25c9c30512ad2cfe4c48954944727544754a03934212c447349ff820224424fdcfb512c6400a4e4c15b0661252e94084e285b70c144a582db004a1564128828d051e3ed446089b10bfa0724a1289bd136a07cc4d4830329d2029c48849518e6e2542497c30512950b6e80182db223e0df48aa837f22d6157401482b522120abc18b89c885b73bdc16d837d22aa0dfc8b5892f22120c4c4b6829f139325ec2699170925f1574014831305590b6e2a5892f20060b6c1119099266645ca491c56f1089247e6e882051dbd23e633c91768eb3134ca2b41e98b2607a238acee30eb22fe2223cfb9088e48a2369c4a71445199e1bd837d0f310c165c986d3140607245d286970cce4dbc59f80bd13121c541b3832b06091c560e48ba5017a199c144822f01b90c1601481c9003e07cc97c836f10ba23e438e8721036604c493984a7060a244438a830712d90c164bf89c9124627cc47e83f7060923e64ff89ef13f623e43fe891e974b02f433382890392005ca6a80dc8e2b25b44da8ba51379199e05e81c9002e1cb459f864b06fe0df438a8666974b033c4734667815a15742a5868706f20dfc3334b3f839200942ac835904a62cfc1b64b9394061b4c5cd92df06a600942ac825326de1cb43949367017a4e643a18d8b06760724014801f02d206cc179813124e6129c9cd89111352269442e936895b70d249774a038da61574014854b004a15641bc837f25c2057450182ad13da094c343936f0e3e02b492281870ccd280e0ae92e10aba152c012855906f20dfc34b868714060d44129936f030e02b4333c47b0cce2f42501c0bd004a505c0e1801f0ab2154c1b683670e3e52b49b7825313db0d445d24995905e2092435c4bb13911e1e08f835d0f0e21aa4bdc37d06fe261c38a89a4920325dca5389dc8da723045e492e10da5217642e89f30e7a27ea42ec7390e7627ba369c54b0ab2265436989ed0c0226240ae86d30d2e07144ca885d06f20dfc2ae854b0d0e11ec4f6818700520ab41b6924912024b9418180250ab2094c485829713de25ec4fd8b9311f127b62ac86110e8e492c56d82310c911b4e4ca815d0aba007c01285590aa62a4430887472496094c3698adb050e07fc17a9340939715742a5837906fe1a1c239499590ba07141b3855d0a960de41bf86871751260e0e28357262124064ff8995139627b450189011306181439c835b02a6144c05886bf037a383a42ec85d02ba07142ae801f004a15642a992e1179618443a3924b06de094c3698adb1b7a0a1c0ff81a903622f0a5e5c54b0ab24b84300837906fa0f4a42ed2e1179a199c2ae854b25c20714342869702ba00a45e581f306ce0d440c382b110b92f2e2ae854b25c21a1434b815d0052156400b82ad022e21743a3924b179521765e8837906fe2f5442e904497ab0a5c4e94bd186f20df41bf897322ba45f48b784d3139d2f2e5e59338979b4b840e2854b0ab218043088747274a07cc9258bcb84622b6a5e4c025002e02aa5e3c02906f2005c1bf8ba091331ce42d8889897870bd499b4bbf8e860d4ca7c9314975f2ebc27f84fd13a12ebe48a84f912352ea60c3847a9743044423a4b9b86fa0dfca5a49898c360dec1be80c907e91e6630783ec82bb05743cc40d5a76a2e6c0d480a7118a2e8497289d102b626241ad815d139e05344e983fd0382143c14b80d5174e23aa5d0c37b06fa02bc0588ba093ab12ec4ea4ba786f60dfc08f812117451c1e0648706974b49249224ba392e2529c4e64ba1937e1c1c4aa4b9f85aa404a5cdc029002e045c0e2818897333e2c81f82d924052e5e5cb82d510492e5e5cb8f35057e3c725cbc2bd05ae405a3dec8910f7a0a225cac57f1699084681e82111f952e462cc9334971f016c2454b7f87ee2eaa5afc60f1449175e2eb85d90e5d1ff61a687fc96272c4c1b64b59815a24325a8cfb91e5a0b0c7b64b4f84f64f046a54b4da5fa15842ee8286958740540848ac29693175c2ee936e968f151ca3b4b4590da0d8c3974b4381f649fa59fc71f26dd1c26920870896733e642268f94966b094412685e506692cae5958211043a3f5a595d083040a430a592c28924e20014a5f4ad38bba2b4a589c1a305112c0601b838695bb15a42c78d1695b31c74394864895a7352c12780970511250e8b4916108a244f2486c0bd051123560e0942e90ff1a84a0a485fa2220b047b3485d90ba0b0430a8f6690bb4444132919e906b3a94566479b86820a7c3cd9411218920ce2c794c0906315442a485c0905f0b0c16a82d91ed1209641282c105a6463a412cf8d05763dca410c11f28fe1d72404c5472935201e9798686900711c408a47f994c62b3a3fac51927751fce2a885490b8d108621a811512e505860b0842109c91f3e227844d1ecd1f260ee8ec48f6f084c10b86b28edf1d1c1b447138d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15340eb801527ea0b6e03e895b047624b2158ce2d207d059e0ed8825208103e60b380f88123005c09786a10ef6188c048876084bb12ec2fc42558b3608cc98e421f891e4faa105c3350662179462341e18a7239320c6cc9716c613dc64541778b1e15ac10585b682bb3d7c3e78f60823b112444786d3088d040e27a84ff09f633a207cc1db03b21b4419c40b1840e087a014c7e71355009639b852a803f0d441ed4017802e244408189b5004a26a4058897b04ba20f495f81bb01f2267427a815115b5005e053802501f2040c00f8017099e0782012c025273600a2012c029016203e42a58025002e261c05586c70e820d543c487650e0100a64de8029023a13cc058897a805304744da8677023a15742a580f90d0a00a41bc801706fe045c91541458cea19c46b3411d81f22672058d3cf0161044e18192f88163051435d8113136a03e4058891b122a2ebc33b834105d502c60a280f902ba02c44e889e509e605da058c15d028a26d407c80b1139e13bc08e86ad12e102c60ae89b5028a15742a580f901621a1418b8029004a15641bc837f0cee13e4915811d060a0ac412a919921f60c640c391fe82ef05144da811d0d5a25da08ec9b5028a1ccc35d835b01f2040c1bd837f294e144416d811d13a2273c4e6815305ba26fc0c6884f0c1205da0c6c843103a1f5c295852709c206341eb848c85bb040c4c4879d0cce255446289d3156a181c94942db86f60dfca538511136a051439986bb0aba152c07c80b10d0a0d6c1be867705b627743e389e5084a102c3eb921b242a213c1ef895d138e199c4f742db828a26d433b837b06fe529c17187330d760b6c4ec8153068a1ba444583050f964dc421e42db8a2205144da834110321a4c33b87330d7622d437481c11116232c18294310f3a256430489c2828b02c44de4113816226f407c811309fe2672089c0f9022623ac08980f9028a05de1828954828b2e9c0db814f275a1f4c3c08cab02ee26fc3ce88c482270de41a389b50cee15742a580f901621a141bf802902d6005c08991e3062e0d62058cb9b028a02c208ec9b501f20dec1bf82da8163543c05889b081ab133c24f40b190ba03e405889cf13ca040c9708919037613ec996883d257e5392058c9a910ba02c4460879d01aa18143038305129d035642e89b501f20dec1bf811d01aa0b6e3498695174503561ad8103085224541ab80d4823b217405888c1023a0fdc35f850f06b626d4081881909da149c41d884b0d2203e42679273134104763ce835b136a03e408189bf103212b434a8429014e244a058c1530d7e143c1ad89b501f2040c0e083fd156a20ec058869307420472058c0b11369047642586050c0e2cfc4df40b182062ad441d850f0162047434a884b0c0a181c4e0898912ad04760818613060a10f2058c103156a211c41d81c106f60dfc16d82df10961a44252811d0f0a02bc05882dc85bf181430382dd895a262421e42db82062ad441d86951096181c497422d87fa0a5c31c4145804a005c9e4939b015503e64da82df06f60dfc17094a705ba26a40a2839b17360df436484dd05b6033439d8b9b020603e46fe852711e213c405388da81f320ec3fd883f11021cec08188e712da266408f83090d2a3dc499f80f906921edc01787b1045a295a26ec73b0a1a50b428388c11076070447389b1134a1f144b689990ff6047c34a860501621d5c26e884a8a0f040c6fe88d511510d260df8d9685c3051416f89df05ba26a42ac85530a9615742c881bf02060de41be83d30bd60b844e083f70c0a23641478b9285c3040c1bd837d13121bac4ab861311910b7ea87839a85bb05141cd874113420dec1bf84c5166e49aa16dc8e91361097639d85ac83c301f416d41af8e86362a0a2c8e707364b841cd89ff028a06dc48841458d260c3c0908017005204444708305004a156412886d5086a040c1bc837f028a1dc43b98777102e1ee44429413156e11ec3378d030d621ce4471837906fa09740f081df035e3d0c7a2838909a6285212ec37906fa0b7c1708f271e460d2428341af83c207740ef825d05ba0de41be948910a6216440787e3035e0e247c748e38b1a0de47ca8f2f0ad200e41c487dd0ea207742da48e182060de41bf873b037e518c337847a91bf0d444e4486ba18e3fd412f91248c270704309439b8aba152c343802906f2005c1bf839b0a961574343886b06f20dfc5d4486ba76a2a423e3c37b06fe1a4c34a89008a23144428789d88f8b0d7c497479d86f60df437544b38e8a191a256c37b06fe25bca5389c0887b0dec1bf8945294e255a175c103087a1e740df88da820700a41bc801706fe129c25682eb144611d408884a7095a0bac511810313950bae5d284ac8207040c1bd837f294e157401482ad0f120bac181898285d712b4253837b06fe040c24f81a124e61c74935872906fa06b41fa886b0e46138c08e8691294e12cc47e897f13d226440df8153053e0bac3e38cab060a2582259c4ad094e0dec1bf8103093e0684939871d24d61ca41be81ad07ea21ac289872309c6047434894a709761cec47088f111c60d7435f829f133e1f14426860911bd12b6253837b06fe040c24f81a124e61c74935802906f2005c47a89f30972275423a84ad13ee4b8408844ad86fe0de4253810306f6127c0d092730e3a49ac47a89f30972) (ReplayFast.packedGroup 6 0x10ac21681f482df04ac1d894d10d1d04ae21585150a2e04ac0b784f909e6041c58d416f885604ac69d851502de0d5c0838b2682df04ac276842b020e34ec28b8357164104ae095842b014e34ec28a8519086e0d5c54c8cc10d7205ba21bc357199d04ae21580a9014234ec28a8517086e330c16681dd09a62ef428c8515197e145c661835118ae1e6c61f831302564c6c70244378daa10ac053851709de1ae46578a9302df0b6416681c102de1b02215c6bf1a7610dc2158d430d9e34a436c8d3f09a61b4c36a86888db32c2c1e78d2f04be3532369c51706ae3322367c6bf0856350c21b80a70a2a145c28d86cf1a7e134c6618c9f15260fe46a046cf8d7e354421b80a70e4e1c8428a83cf1a9a1bf46a086df0d72333a215c6bf0a32145ca78842b01c510de35f80a90a32145c21b8d4308563544366c6cf0d9910de6998441086e10fc6a88d45290e34e2360c5150a2e1b02216c6bf0d9e116c22184591d2610b472146cf9aa2110422b8d43085a34e2366c44d1a891b066668cc709de335235fc1871a751aee28c851502e91ae628d86b909da13bc65283f915311ae628b851b0d720fe465846b9952613e455346b18a2e146ca708c9e8d5f38546f68187058234fa347cd6b09a635c2318ce93058637c22afc55f1d41182670c8d7505aa3a822cfc5190a2e533ca78842b0d99157e1618df28a273a4c16c8d7081c7038c6a88d29058634d2071c0e31bf60b046c2448788fa121c23943fb9baa36c412b8d7486f313840ca42eb8bea17ec21242db85b62b8c25d8c1485b712d425b8aec858b1d1c33141cf807621ec01580db04e9059e2cf8129093d00762bd84da802b22fc0b3801d0029059e14682de81a7441c8b482c31ffd005601181db004e0054069900b1fe60b1494e8f1a81a7034c94e885e81a70b0c16c929d1e9d022e8938ff50586440200ec08b003a15340eb8555002a034c2e082da81a7183c011855f0a9a4bc406986868117059c4d682eb011622fc9d3899707f2269a0b3c08b117e0fec4cb408b86f2073c487802306a2022c00e801500fa187c16f854d0aaa144c2e28167127e221c49445138a9a075c2aa85c104750de60e7802306ae243a170cf671e9e0b0c78d41cf82d60baa0c5c2450fa24eb2045c2eb00460d5c4dc802306a20de434782df06760d7c0ed81cf03ae062c17089c5114a262c304824504ee1e9c3e6947b053e25d443f89db11e6022c4f842e180460d444c2899705be0b843d6863085c31da49e6418b80460cec16f835f03b6075c46188cd1176144c30487370d76091413b87ad0f4e1eac42187ff0f9a1c6452b947b26e20a7c0c588b70a5e21fc17046918ece4f321bcc9ad0d1e0b7c0e2874706f20dbc1818313051a233445388d31b9222da347c2eb274e26b2342c57f1f9d19de2bc860080c7018c36e409b8136179c128467583c64c642cd8a628ce34104162900e8ccf031c01545f9838222d22ddca4f07e2287a2dcc04f01a23634a4645ad88d2512a2cfc49d12fa1a64156439f8f160e7a2cec6d90055009635c84ef109620ec0124591808a03c423381168ac337140f4455d8b7614dc2dc45598b3a2aba00bc0171699154e00b8b94832b005c0ca419b802e066a2a0c0170a810e7600b839c87cf005c1f3454b802e2a8a29cc017258514ae00b8a648a4f005c3bf4511802e22f2286c0171159058e00b81628953005c2544507802e507227fc017255d138600b92fc89bb005c36744ad802e4f8a246c0172661120e00b92fe8893005c3604447802e494a21ec01724a910a600b868e8057005c0154425802e1582205d31718590f7e3858ff287b7265c51389a687432014201439b8e4a19221bfc1bb12a1059e101816686fb0cec5cb4207840a081a095c55f02550dee3a392a286f32b4416f4355812621b21a4c0011b990d1e00b827105be3eaa1a0c30f1b1d0a062af828085db0c1c176433d860628ca095c69b0255033e18380ce86330d34a84414b8622052a18bc59f0d5d0c161878dc8842702c47e38ff504263b1217dc1d905f325047ff40f98ade17c2011c0f925c2008a148c0bf0f2d059e00e81d7002a01ec4ad410b8e824ad207cc02325be0baa03fc54d0aaa171a011c54d004607242af81db03b20db438d868706660c1403f80a702cd01fe2a6855b00464f0c30089fd05be0764147890a80470b7c0ed854d0ab6076401182f900fe03e418b897905d6237c4b386010bde0d1412290f081f315342af868703b6009c0ec801501f22e5c08888df060903e603f854d0abe1a1c07c82df02160a440ed81d902ce237c17d867922750bee0ed8c5f131d059e0ed8027002a04440b38679105e248447d81011e41042e0ed802703b2005418c88d3021619e445d816711be044207cc31711a20b7c05781db03b20c5c47b89f9037a1ab44c680f911be0cc44f3891d029a143c27b834d0f0d01fe01182f911ae260403f831713f90be60ed81d706260bec17c871d03420daa03fc8ff14020c2497289f507fa3722011c023117e0cf449640239372005416f8ad1004602ac0ed81d911be005400e807f06821f24494434185be07641a282451dcd0cf603788e48633076c0ec8341069a22ec46f88aa862f008c00a93b501550c161a5833d13250bae011801501550b8624188c685bf252416ece072856075c0ec920b003a)) (q (ReplayFast.packedGroup 6 0x192e4598a528c732a2c63983f9192d18d62a084e88c63400c7af82c1221118ae8ba916b22aa42648b8917703a6002a2a1d09326e65332005c56d0ba20dd4269864f1092150c3fb87550015182604f802a8c0b1d1c1f045d785a60b547b3459f96a20b6416091968acf13f42778b608abf027c23b80f5005515660af802a8a2f183ca20422595d6145a03ac13b044a01d229ac5310a6a0684a13453d932a19c4790452f976a28f45d9863716fd146e38e87290b2e520a28cc39d07c9145e2be85c68a2b0c94849451380c201740d9450b81f619aca5444ff8ace49620fcd03f058207e48c64117894204a408b44fb807a08b227cc6c706a61c0226ec59b04aa18fc26e84250d3607d227bc2f505e6121c27ac099036513ce06d80d902de06ca162c2c509e6050409e8f1e89e73b1c09f8eba858b24cc767400d801a0b12031c00d00c5073e00681ce89db00342ac44d9801a2b92258c00d169d12b600685d6890f00345a24159801a05621f5c00d07d5110e0068ae0886f0034315442d801a2ab213ac00d04e910ae00686628813003456743fb801a2bba1f0c00d15050eee00692988767003433243b1801a13fa07ac00d01e90e5600684ac870300349db435b801a4a2a1abc00d11410d0600686c2863f003498c42e9801a4a0a173c00d255508b6006864a8457003493041f5801a1cba0d9c00d036506ae181822b044e257a0d2c00d0af6191c556416f801a05ec325413787ae013c4068402826b003403183aa826700340eb86ef0dea17dc98c8424801b003418f412b80765352081c05904664df2074c5930f19038e2fa86468167091c3a540a98afe07d2044c00f27ed003600681a50e420dba006c0890256078c099822d0019022628a8519016602a415280ff02560ba404494af0e4e1c842af86090356061c37e80e8815302a409582ef0166166c1188af905d252bc07185c5026e1c8492580e8815302cc0548b7d02560ba42cd8231295e038c2e281370112145428c85170abe18c40818481026a3202054c12b05d2166c11894af01c6171409b80b3011202a423994f101d205bc6fd82bb030e388a0b7c18702dd038e054854901c508b6095823105d252bc05493330fe6038e2be8486816752bc09580a901660034071812b01520e340dc41378e4e1c84a7a40b3a95e022409581e30152145428c80b308ee0a94a78855e81c711f42bd81b8811304ac0f187270e420224071866f0cea298c825932681c70224a5780a91ac604dc23b840901c504dea578d750256078c09b8b7d045902260548435070252bc17384870a9235d46c2857307061f8443385570c9a02241a0800d0d4a19fc67c86d50c0236021a0c0a902560e04a5784870a92154411885c4811302a421a812b070252bc17384871aea36142b983830fba1d4430f8089001a08c43f94089811252ca173c38105ce52bc09581e303ae1c9c390867514c6536c32f857b046234a46ba84250d0e4cac3ec85cd0bea1b5430f87df1b02218407c42e7a95e04ac0f180a90e4e1c84173847285d3078c393872105cf19d4531823126c908b66b884810a2a1464641851f1ad907d62ee86fb0c0106ee02081b1814e0442074c5150a2e063407484f109de2da20b7c2c305aa3792095c72d0362145428c8289295e0a9409540e38a2e146407194cd0a26350a0a1c51f0902320a005c3bb00160ba209ac4ef1905040e28a85190206337c6718b188207145464b84b1161102a698f81030152298c0f1872d03620a2435d812b9baa35d41fd826518ba3a7a054d31f020615ec3b280a90a2a146408a81750a7a3512081c7210e4e040c37e83cf0255040e0548103026a2c3a081c5150a2e040c0a184ed09e62e2a0a1c5170a2a040c5c384f9170104ae05485150a2e04ac0a1816f0376040c27d85fd19c906ee28b8b6082df13b427984f5171617f45c441438256145428b814309ea13ec64541438256050c054851502de0fdc5b1416f8a2a145c28d8b6f09da2db20a1c1431cf2533c740845b0d99050e2208e80825717ac05487270e4214540d285170a3604d458787010bfa04ac0a18b7716d62dd45bc84d907ee0d4c5ab816f052a0dbc598831315fa0d045bd416f86b6146c5b586050a2a2ddc1fb873d0a322dcc28585cb0d262dea0a1c7270e4202a409a8b0f0e0217f42f585190a2e146c1ca84f1037632f464f86b1198a1cf41a98c5506b6053c0b783e102862c420b7c73d0a2e146465e816f10e6210c6ee852e82df145c28d8c9f0c0a1cf439686350c7208b4099828f1526078c4868c0e826b02a428a8517026a500c5bb41358a2a145c27e84f7198504ae0548e771ad60b641618d3f05ce37b2054c12b015204d473b842b05b235aa09ac0a9025610ac1e7813501521c8439383cf0dfa07d40538d811ada361436f86b9076104d616c813504be3ae2054c12b08565344054844308b2398c1e68e30815334ec095833b01520f3c37d949f1ad6198435740a99a76534409580a7015205bc36983b3085a3ad4a518357101110b612f83571012528c96a8dac876704ac6b593d529450ec669d8515086d05be69d812b06761b5440494a31ad639cc12f8dad1bde1aba095c12b0b3e05bc09583b30762029c28b851b0d1e327c54983f91ad905be09583b30856145428b8cc309a605bc2cf8512876710ac22183b303eb) (ReplayFast.packedGroup 6 0xf3400080e5a23640841e88265238900066af9433007e000488b912722324484a438465223e105c88e40018002014ca1984351abe00fc0d891bb234a428c70091b7290e11948da91b30a3e120429a80e5090a15841ee87ed0eaa209c2098433097a12fc26b8139104106c66af943307a20b941cf81b108d640b413291d8873f409c13291d285cb0b9480e41b187ae14d40a1d1cf04ca4092029cd5f286600fc34782350286014c0d883cd073e3de47c08f85290e1aea1cfc46d08e2119c8e891af239a46ec20b91d483633dec23891c680a7050c3478233046a50cc21a8d5f00a60f348d88f7b214a469c23381d30b2647048de800b07a24712029c14303621a3c11a8053073e0f441e6826523710e7e1e6901e80a7050c34782351abe50cc029901d1e3e11b42339025204e105c811405386ea050c3478233046a357ca1981d10aea1044259864f235642a41eb83d100a6164c8e985d1073d12ce7c08467239510460a1868f046a357ca19841109661aec23391a90c2a472229ac51f0a691aee7bf8f770c2b147c1eb8535a5f231b2259d25f08be3df2208c68f03a2050c1198235286610d46af841124be3ce47bb859307a2002c7c144118d1e06c40a18233046a50cc21a8d5f07a207441728417214e14d48e742e584ca46b20a1c1b12866050c236847108ce0b9420883d109660b3c30a46a9813e10a230acd5f0c2a099491b46158c2a0994916461584ca486420b923489670f441729433028611c40d884b304ca489a259c2cf05c9104617282cf05ca50cc0a18471036209941e883cd243d0b96a19814308ce11c423684351abe10441e883cd20c6419482f905b20ba418482686a90902147c32782e519f11046a19814308ce11c423681b10d1e08cc21a8d5f082241648409077096641f2208c3d106ea1044835905520ea3f4c83f83d70c9e074c02985930ba215b41cf441187a210448299057209e4144354862d0ba215b436f864f19f2218c2f8441187a2104483386cf20e51046208907b1fa2074c29ac5930015104632784d30d5212042088811101e1fa443b8cf924d238f47eb44b3a0e2105e1eb8416828706c4a1984b308be050c79583d104ca3eba0a1cd5f286610d43478233096611ac1e681431e5e3c9478b8f351e4e074c2c9800b07a23cca0a1c1b1028600fc1e8826504c637a40428f8b02fe061428cc35b00f912ce0d886c30d1e08cc0d881430d8250cc30a83d1086a12cc01f86bb0a3112ce1018f2f1e2e3cb4795851f0902121425985610fda0c245964417882e147c29a8c6c8d8318540a1868f007e357c7cd86bb846a4be46af86c08c2b357c5e286151f3e0b3c79246158362185479683d10a3118565e2814303620f441e686d30d7612cc354861489674a445e78c95015a12ca369cf291e6a3c9c367c6a907ae31c20a1c1b102861b0e79483d10d7709947d343c3887a127a0a1c1b11abe50cc01f83c3290e119404383d1013e0f340a181a709ca18ac35d8f2f1e4a3cac793851f07ae134c65646bb8d7609947ce46bb84ca37a47d78fa103b210f420b462b8a323cb20a1c49f02860a9428cc2651f6d050e7978f251e5a050c79543c387860f4428c868f036237a4140c0db013e036403b8233286615f401f81d90852157c5628163036610f4079862b121a0a04270462b988e153c266938f0b8114660d8868f046650cc21a8d5f1e5e3ccc7928f1703a6164c12d8f1903b2036404f83cd01b610a479380f500163caa1e1c3d11e6a18540d8c68f046608d46af9433007e146410186bb0d861b3c0d88fc7211e0b3c85042e5904612f20d8c46708da080c21a857d078606c488f91172242447428f8481090a2bec25e41b188da119c31582e503621e543f786d9090a0b3c80042e59ff60b3c8a941b1840607a417281b11fe60b3c888462ba0060b3c8bb43c3810e10d436986dd0a9e155c2ad85c105d6029c071871d0e7e1274152914b223e45c431581e906120f0c55f46dd810e1b7437481e922961aa48a946e9810e0b943749109036303bc0d846e98d520a94888849d03b60e7236ed11f2242147c9fd89a7073a1272369c7950fde1b64369911f222e121488e46d9a2ee454c242916e8da71aa480182d5057244cc95091088d9f080c35d86c31ea21b3678d82cf1ecd1b0e21a948708e211940438f5f1e6e3d5c7a88f611eba147c2408b03090a15843f68309104e12f228cd4330d1e08d428c86ba8d8301f41528057093d1aee7ff911b1eb611c416791688a33146435d46bfa86615f422f84cd14961c74071839c8a334a1c01f807d0d1e1474a168015046a357ca19857d03e61dbc1b281c501c6146422f84cd073a292a28cc57d0a3a005428c82a501123d7a35dc0150d1e08d46af94330afa00fc35d92cf285a16f40f9876f06ca4a1c0cf80e30a3210941528f5f08ce4acc8b8916b11460f2426991548d77357c9e7925f1eae31b41eb86b9879a3d62347c68f010518ae8a590990b2618aa347c6b9010e0f449d08d5f00ae089402a80590d1e006457382a504a227ea35cd3a11abe015c112860b8b924e3c26640e38c16038a358d11f204a081485346afa5660f22112d4330afa08942e3845f0b2e1292347d271145e0a2233fc08701050be65fb82f88ceb0b647c3467187660ab22f1c5e30791199651e83f91755198e53083f91869))) (q (q (ReplayFast.packedGroup 6 0x8a626f8c46842300cc03887630fca35641c28feb0ae6116421f8ff11e3216b47f341e7809a00cc038875b0ec649743f281e70a6e2112014c007097a08d43584007872600a4003825904ce3fbc62385570136418c84186291da608a4049824d097a19143c9821120de04141058bb50c2a08ea003c4bd072600a4314903f04b63f74a4c84450d1e0724623854f1276001a314c393005218a412c82671fde026ca4c8c4701260934831854f088a1b3c148879320de348ca3390568c530e4c014903d207e18a412d8fdd013652646238093049a153c22286cf052240d469185b518dd1b3e01d8bc1038a056c28c468f988e155c2a78093049a3a3c11d83130402003c00d8085295227b230ac0cd05de14d48eb90571e660e7e017813684230e4c01487930c8a12f4747823b062602b4a30800704b2099c7f78ed320de415c04d80d120c60fb4547400780520e4c81e8ec9207e40d481880d104b629747ee8007073d01f612c82671fdd00a61c9807d019a31741e886bf005207249e192df14e20f141e7893b0c2a09647f68ec31fc608447f04615a07a3b248199031042318cc114861480530e4c62e83d10d7e01f425e80db078a4f0c96f836d14e21c7c1e782911a46084401482591fda3f8c7f0863328cd08461179382805340f47ee90332062084401445b5a0660f5c81845758ad2345a1cfc09b206501f61c984bd18ba0f441e286bf00fa0e7c12c8fed1d8618cc2b482290b6a00cc2dc85751f8a3f841899460873f12f462e83c500fa0e4c1e886bf207a3b243478569045200cc189823b0b725184818407da5ca00ec05683cf274a01f41cf942c8d8702b49d246bfa05e09647ef45b5809a163c11480330ad216d2347d2e507263a3c35893b51d9217f411480d1149a1afc81d439384c6095c13283930d1e1b0c8788c470a9e151c9e185c08d871a3c1c9857927861b0696f84168d1f0e4c132825704c612f434790f12932311c049854f0a8e09342e385c106264ecc3a393b5033e021410580130ce11a3e1c9825704c612f462e83d1078a4394360823504623b9c84580d10d1d093e2ee824f18a6008474786bb073115d69608a3c8727099412b826325ca0e4c0e493c325be1b0c62e8c4723e248042a7821d0ad615d4784893b006216e48f4457584c6099412b92e507264f0c96f86c318ba0724623857501b201dc1d88b4717311b0e1e290ef0c66029c5b290ed192613f464d4393a5ca099413184bd07260c4c05693a50d86026c62e809323e250b493683ed018e518444f46c3815a4e9412b8263078a43bc3198e828d83095c132826321e24b9474786b1276a3b9c2fe821b01a2293487686bf948e13f451046bb862602b43a18671177d16d63c885b5051a36321c9c57525ca095c1318e8f0c8a4ecc9da93a518ba067c39283c521de3b9c19b85fd043a034451d8a4d1472291c1c98a208aeb09941318b8f0d62036c9e180d906da1c7c1f986bb013631742ba91ed23e247a459583d724822eea35dc26504ae098c87883c521de439c1e78633043a43a41eb8bba8d6300ec74793b524dd1a3e10d88ec8a6b0bbca3044bf809a163ca4544bd878212fc29a84bd048208dc2cd8c470a8e1dbc2e04575807601642ba4615806604da305c2d1208115d662380930a9e15d412644bf8782185425f8fdd04b6182c81f467fa50e2f02014c569291a0f5c01488528c2b0f0425f825704ca43c4305c6150c1612f411b859b0ede2b0225ec03b260612f230ac60b048208e402c83c110f512fe1e0876f04b2098c25f82671fde4be41b3836903461c7c1e78fe50f2e50b225fcc5d097d182e1e08534897f0f0425f4575804600ac100815f0542082a2afc0ef031112fe049826704c612fc98193f105923cca29ac76f1d1d12fe25f826304b2099c7ed8c5d2055146e077802a897f406412b826521c231748d044b38dbe1b9489d43df854a27ea112c22507bd0e7e02a907886cb0d94083810914090d96509810114590a0622486fc834b0b34168900a80a71dbc25981f280030d9400083030dce0d9401f8053274e12f2029c36500a6005401f86bf00f9014e1b28b3300a6000418181a5250e12fc1cf41a586061b9a029c36507a2357ca19803f00a6521c2328b33034a0a94911906904ca4582029c3d105f20d94347800100a603fc140803f010a4ed40498303097f20b40f9436580020c0c01f836526060f0425ed28701550d96347851b00ee15f42e084bd07c20d9425f800106064be42cb855500a6357ca19803f01b2027c21480f50a6a133421e84a48a6b155407f85510afa1a1c2af451b8afa170425e83e106ca00fc6f58518897b0004181871b097912fe00083030e862bcc25ecd8b06de12ce943882c882f29c42e044118b7a0baa1eec6e70b910e7ea1683030edd0b962a084e2834b127438e87230e520692072c71d0e52191a000c001046a1724000823507a215f4072422585b2217a0d8c92522a104e680290d504be45ea072c5c70b2a20e2000cd5f0002080c9d08057044a0394305808281cb000410193a10cfe357c02b822506420a94358400b8a361292000c3cd01ca000419080532866357c09c800b203e446413283d12371002e1e8800b1f9242b4132908e80170f441eb81d30b260b648138535086a40ac81390250016117c8114139a22e0f4417240018642) (ReplayFast.packedGroup 6 0xf3c29983f1285a1902190c365052e40545618afc85631bcc37c81f4854f4a24266429b8a561c0a133c1a702c60562131cdff10ad09663ea8a4084173e0c780813d239d07e60498b3480fb050409d8fb6801306cc22383fa800f082c03e8093000e00240fc82591122098c5e08267285a0e4c938426780764dec38f887b0036152a131c00704b207e405e80db05121c7c1b6425983f2016443d826303f30024105800704ce09641bd81f9000d002610580091a1109ce4ad823b0f260662133c20b000e0dec12c82670b36001c105807d012606740f6823106ce0da4981819f0e3602ac2e080130a8e1524687839684cf096410580090f26078c003819d150e07b412092e518720c0c6498c99160a484c08f81c1097621a49ff4259a57a001a105c00704b22d64290800704b2099c10586110c7e2c4a105c2670af2001c12c8b591122082c1e282730731099e12c8007047601d412c800716b2067212cc25900b221ec131c059091608bc1e042598012001c13185790b36099c31f8259079e0fc456b829b1d9240d42da80d114f90a6e31f80070c22166c01182eb08120ecc9da80070c2223bc9f8837c84cf099c131c00700ea0f442f58009000e0f3c1f88a1f257a082c8218f0d1d9a41b482780330ad22b342c68875106a1ce42ba407d801201f41584259804602f400b861126ce04141c0848880c3024c03093f0843b024c2f39307283e0f22108c05b143e1ef20fcc891041506d65458297193504ae5a9840280eb18449d240498afe154c12d86008013001c011826304ae099409590f1042201d405e800921760a24102800500921382025c725004600ec06d807702c6149c19a4049817a0a243928093158a224402491e10086000408280dd066a070c3308e551731012685d8891019a09c42bb82591cfe3c22004c00700ea0844132826304ae04ac878800923c20c8495e400983f2503c784857704fa02f406691f101ba06d414d83d507e64fac23f85771c3e388410e8bf91ab247f48fc87db0fba00240258049043e203c40291f50802100c21f8413082a149431284d509ae194493e421d97f247f43ee851f161901d6108826504c6095c09590f1000e01d444891f1054e478400083cd1e1247b4068820b14fa2b5c10e42a7a176081444882710aee0964784804d01a2356212ccd5f0e2a47a203ac27b04b2503c78491f101a201d48f083cd07e247b450f8a7d043b0f5c8f4407581a2024c2bb821d147a01841188f8b00ea468212cc03b04664c82108c00704222d64095800704222244131826523e219141054211842209941318257025643c412c80068537356450f804f23d1096695e81f984f6016406d83b11f1607e416691a0842304ac322821080c3024c1ab818100c20ec210ec0ab27e2004c7c58b99059a0b048d0850923190846095800704c6099490091f1042247841e683f104150846319821d04ca098c12b90f104e200e45fc85750fca16343da91e904220a6c784421181262f045c7822f260504ae00382110256184412c863f162618fc2bc8093091218442ee802304f6166c26e842508120ecc1c081a7020a0d5c4ca4259800e04ac30886490e36084424482a724e206a419a83cf0346024c41483d10c3e177413182710bf609649b983a1047612c485791df1e0615ac3c844b180722fe43f2876309623c1c85c91ef01a2013403844b18aea161c2c7881b1db242cc85b90b1216a03442698a448743008c01d8bc10abe0652173d1a305b23dd2153c12b000e1844324871b0422187c13182710bf60f3c1e883f104b20a9c1738f0723de47ac01880d1026e287c8f342e78ad60b9c8ee8f03006216e450f91da85cf00e42ba8bf90b1a1f943da8a1f23ca3c1414dc0d105350a9e04984890bba008c01d80590056057c19a82a701e6109425881f101b601ea12cc26304060a4c10e82e723be47bc8f58b8f17f2479c3ee83d7074104ae0038259017a12f410880930912001c12c85dd004604ac0f881ef0b8a185408285728c2b024c244802301b6058c21484b101e64c522e2c0070422096409592bd0126008c0f780a500560e642bf80bd01b60ec425880f3132904ae09592bc8ae74c5405285ff00560a9c21245378cea47ca173c21d04363c1a12cc2110bba001c12c852105ce08ec0ce4521872612f605682888727031443d425984ce0844003852104c64b940ce81ed04820e4c2448bbf0d7603cc12c439387320f3c2a4857f07e250b48f9870f05b2475c7c342e78af21804139c743015a2c4a133c57914f5096e37a840884b3024c00984b1038a0212108c00704224d4c0d193b2849f16342ba4211800e00a40039345078a082e972942c805302b49b74007897a001c9e193b30e8e4ed40cf80292932311c049824d010a0b9c105801303cf0bc4338402980520e4c03e802907260ac2014cc5d000e4f0c01493b525ca0e4c1e285fd03ce096476180d114520d3c54541e79d9240ec0688a29150a13f45454007800e0e4c25e825b0af2093c1e886bf04ce09cc74781e7040608c41e282591d863f14068804d042109ce2bc86c083cf0e4c25e800704b6099c7648579049e3f741e886bf1d1e080c11890351f96034413981e684cf15e411a88010b8a4b7c538424f849e4b7c1cc425b800e0e4c12d825904ce08a47f7425b8726001c81f825b1fba)) (q (ReplayFast.packedGroup 6 0x149428883cf014e027c9af835909f600ac0b1937301ea06cc23d843d099204fa2b9c73f0c85157e2af90e304ae40aa2afc2651fd1154e042809306a209322a5c57f168e1802296c101097914462048b84836b072406c8511013e029c0da81b28a4b156c2a686008a434a249f5407b8d8601ea285c1bf04b91176625845d186d13de1ac81c92842027c052810507364e9406e83390a7602ec0ed802a892304141cd814304761d1c0e4816487371c6c1cd44458d5a111453b828d17e1111614b828f14a10c5e6d28316878b4c3414b828f14bd0e067438297051e2822139c2731d0e04049fe431794d20a345f44273852e0a3c57a41b58ab20d6203dc07b000a050c91941999b161c743a1949d05fa0d64150850682870c4c120407b800e01ec0028e8f036a08ec1208361008637ac18b868f28c20f441e693cf17860be203dc1b507a2072405383cd020a4f3c06e814326c209cc11d807a8287029c0038359036a0f349b981c901ba4f3c08283e3014e0f44021800504e608ec18a8d8b0286066438e81d9188e141c2a785471276496c20e84a484e70014003833b00520cb4113827319322c147248c8c865b0be43c9862d0c66095c87e430180c60eb2139cbfb051e324a136c11d04d909c623e84e3027f047409f426d878a0a3c0ffcc11168230542068c0e836b001400381ff1d1e08ec120868f06c20d8c6c3826d04020c7c0da86f325c20e0425e41b5800a07fc747823b000e09041b0826d0402361c3478a71097a06d41a8838084db003c6f585128333256c18a8d8b0e360ce472a84bd04e606641668ec083ff07fc002923283ff07240028007047609041b180ad03fe027c1368270852b133c20f89fa852713341ef4271a8c2041431b83fb02ca153c362882a84db1bcc0828164844f2cf41478b6483ff001411d94610482001c1b181c9020a0fec0b28a7103920f8c13a80ad0c6e001c05383590da2178c1e940098a9e00220cec72306520c020b2c31f07f501d6a3882ac8093059413290368053068c87b854f07f5001603a8049033a0014014415583de07d2002c0050092001c049882d0076122ca6a815506b500160028049257a02b4222819c80f71d0c18a836e800b001c00286f30df2177402485ff06a6352c00c80c1015a09c416f81f5051207bc2d181fe800b01d41cc800514e21484024800704da0a4c0e283511a962b4c0088019018201ec0ff84f7044d0a4e149829503ba0e642bf9085147e1cc450d8101036e0c2c39986790ffa3cd46818aa9022a461454e426d800e12441cc857f000a42140038359147e0c94196852d020206dc39887330cf21ff418785251a06142c3a481f50d4209b2296ca07052e2b52292c00721560c5481691871b0e2a82290c0bd164a09f49d280bd164a001c04c81c90366012413882df257a29c4288931c8a3f129c296450b948e0a5c5e94167a54e059a26ec5d90d961092024c07500910c1664b83051939135e3fa869d08490c165848305187913565a8859f218241f224dc1c10bf21c34444449186a2122222ec6ad1929114e57b86ad15e1113e5148a8b141e1ff4544413f96ba05d463e8c79081a31da03ec07d1d7e04fc789443f81fa11e421e81748803117422d920c83ef114c22a844f242107be34f869b0849012621f8049047207bc1204049887e02b40fb887b00910e06098810116ca0a5c5144131941e0a5c5824049800e1a5c21f8381015a23bc200823b03e207dc00383610d2e10fc02480ab259e004c2588287090e124409886a30366155c195c32b072d1246024843f0802001c96780ad11de08ec25882870156010c248835327a11246024843f0802001c6c392cf092202b4477823b09620a1c24380ab00860d841ac832b0366126c23a44918642107c31544018d2e10fc003840107030d4497081b5870205240da86ad189a0a5c5374401815a23bc003843f047607dc02480ab0026010c2008287279e12c2200c1f103c60d841b1869706aa09ec24384910d461fe42004491892212640d9832b02d24c1c27144bd9bd21dd2200c585265210041ac44b1819209eca168bf6874320b41d0443fa57a01dc03c80490d2e0724056890d03e238ac97c8d8b0e8602b49b780bd04e20b7c00388ef028614e4129824b06b1050e26682a50d1a29240a144158e721cec6494413899e1334248847a880309c416f824b065610940d987f502610f166688b79162a332c7248cc48763029401540d595a60a12024c3d101aa01241d8823903df07bc43d43b1800e08bc1b0815507430d6c43d4149919e30e2024c27105be02b448681f1017a2d2402481ed01aa38ac03b807926de17ac003833b11de036c24484290762094c07a92f906a20d4c2668479023a275c63e8c7916ba2bf40a48c7e87270ce41ac438195120a5c64c4319960e0e0414b8cf319de0c645c6438195662aac18c8a3486cf0d9c1c08a97052e33421c0c851052e26ba1b3c67d0cf62acc14b8cf284a709c416f8253087a0d9204cc32b0132352a1b2c32b036503561e8823b03de07b40f88241000e0d8c1b080ad11de4af46c38365268a0a1c1d581ad0a6650b41b380d506a61bec26c864081ab18042ab84ad168e1a8c320850b08f603521b3c5490afe1904a5494d300260d440554365800e361c056836106c607c413882df0bba09ec2448049064a) (q (ReplayFast.packedGroup 6 0xe5c2a4857b06a20d4c35184c506420d9c3e1413ba59e01f2098c3250556155c1cb407d800e002402480ad000a01f4118828901825214142889104aa137ca168397064a0d8c1a9818f0c8101f60048007036a01f425382550012012434b90ab046e078c00384cd099e04ec1a8835306323efc0a08131150a0a5c64941418012001c19d8413052e0b7a098c73b001200142d48883029101f612a80090092001c05688ef290a01f4098413b815a012412a8009000a137c2588397050d012612a800900924be42058313062e05041398009000e361c09d84bc828300240a08006809311e400482550816001c02483131b0e0c5c09d84bd04e605069708351088a0f1209dc0070012361c2058c47288e151c2ab835106a61a1c13983c50cf21f0a024c00904aa102c0248007070205042af813b06124a841538316828300241c0840b000e154c62394470082151c2ab835106a609cc1e286870cf20c3c7c24049801209541c08009000e01f4a4280930092157c0a08fb488f3001c00481b48827285c502840d14310ec60e281f2839f00241d8839f0976073a1cfc009073d0f762f4842487630024507828d15bd0e7e542828d17f508a624c8236833b107424f40ed884a4e242834009800e0024076819d015a23bc05e80ad062a0a249b782f5090d089e953826c833b002491980a7000a09540768009000e04f618a80a5013e17f41ac8579266a01fc9998605088e0672076c00507ba00260038009030e010405681c9000a4a8409e80ed06c608b4a618871035206b405f8027044e08a2196c7390d650b7e59193470e762ca2114c007030e530c0788089022a4a8400284df04164c2c6238293093e129423787230dfa0e4a113c32d107103b604f8005039207cc2e180070416137c6c5871d25f200240208187027a03f40768236827b072405e822c81db001c9508005030e01046238293251203b207ec0d9045610a2076c43d0932518407683e524ae1292004c8710012001400382df041500260538008819f15ec378842c8013001416f85c3000e033c1b180ad062604f426c80fd046a072408283e301ba00240528506831f15ec2048686827b033c00280ad0462243416f80fd027a0a4c25e8235039204141f18bf70c462af426784a7000e0cec7df8227031e124c39d9346844f0404113413d8452001207ec0ad000a033c118890d01fa511c09e8fb485b711e408e8afc827b0b7c00280cf046a012425e813d039204141f18bf70c46278a07ec2df019e001411a81c9020a0f8c31180fd009212f47da8bf7027a278a07ec1c9000a033c11a80dd01760f8c13a8105000e0d4c16f80ad04622434189836303b20d542438c47064a0f842ab8b470d460ec407e841d09aa0b6c6df42df814e4e3c00380cf06c602b416f8359073e09541e886fb0de6104c0fa439f800e033c1b180ad06260b7c26c835904aa0f4437d84c885bf00140678235039216f4056800706c60b7c26684cf10720f8c49d8443000a001c19d8fbf0822269c48789b31346392447242df800e0d4c00280cf046a07242de861f015a0d8c10180cd04aa14441e7893b051f0f4423e841f13ae3ee478a921d244a0e7c90b4255815a20e20ccc1f71f79033e06780050d2e02b448682552579033e97c81c903e60014003819900ee036426f820b188e0a4c2e180cf000a07240f9819901b2137c6238007041612f45fb828f05a306bc1ac428f800a08cc97c8007039207cc105829314aa157c03c8d8b0e362924147862d05be14640b182cd05a2008419c86ed210d066605380070392001411b810507c6037424c80a503310b6e14782db18222ba425c8c288933166c1fd42c5881210ac23c4257a1e6095c834420b8af2170453886f90de610b203ec2c504ca01f4105413b8092157c09d84bc88eb2d0c94443a18b322baa1b2c5e907390cb60538c5d082217f41ac86cb067101ee391807a80131f5407e4005801200143619232863b0d940ac41b5807606d20e7c31d17fd00263618008827f14ec28340cf813a14e203dc5e903dd002603d83a10012036406d813f019e076419688f725c213ec296891c819f04fc03d83a100ee002400380ad2736036406d800508ea0cb45fb82930e864b8427d84bd019e46747da40cf81b2036c27d939b0676129c26780cf0b0a07d424a84990c6e073c55e840f0a49161619d86f10d8a11ec1e68291157a1496249873b0f062c72249cb2302022e2223ac353288d0e8603d803b000e06d66f592870741033e3ea8493039d002603d8077007604fc0028007019e2d6c11c8009065a157c0da8a4884cf027c21e400981b2036c01d8267188e024c00440cf800e029c1ac93cf00f6036406d800706a204fc00280ad06c60c4c23a832d00760a4c04f851912f227e447b891d13fa1db4067451982c610f40d9447581b2036c01d81d906aa099c623809303ea06cc2a78557087a1a8a136c6d11f8104fe09f800700f600ec6f5889306c2146209fc07b00f201dc056800501b603641e8813f16b6362c97c871d0e361d0c53883cf014e027c148802b1a4608ac07a84af09c609b454f847504721334a53820084db0014003833b08f6133c136413f87a201ec06c80db015a001c1b18313027e1bec37992e106a64f3c0fa84fb09b2104c264c47d083e135209fc07707a2036406d80790676) (ReplayFast.packedGroup 6 0x3fd47a882d9224d13de16982c1220513c637d8af289cb2bf40808b5c89bb3fd47a882c12201135ea8a840889931c7c92244bf82023d820d2c1a50d9912f616c8ffa89731bec96f44b185ae402a257c2bf05aa4042170c2e1200d124ea6594590c2e0a4209fc13f1fed12467ad848785b245a2170cf6305b2460210cc21905c1120e39487250cda12a223ccac716c511563e7815d08aa45f222ec5490c010cf619e86a722461a94893444f89520fca144c4e10511111e88d908f222e431c12a9118888b3d8c80382c1221904e60028138836300140d841338bfe04ca208c0051255100622a8400805309ec014440d881a104217dc00505f50656a15819484c300141304443800a242a217c2dd090509ae002826a858b19a416244138e8613e2175c2eb081b002400a4381870212ba205c35d1041100e002896287d70b4c16a8f8481db0014076913287bb026c1e94199889606620fbc3dd03ee2ce21eed20d241e116c7c943d79ff63ff47e38fff04aa3f621eacf551ff20b0488242db8012005416d419988a206621e2d1471ff20b647aa4169891628c40b4835a87730bf4a4e8446876313343ea94a6873f10ac250438193661db44724367894e2372040d35714620204266835b1496481c0b443659a26282a190c6bd1f1240e4160918a8633117464b4317a8c208ea180c43d09410b7e20c84e485b712341ee4225a616357c9c5421b89ae07d202cc059020a144a10cc0ff0449081e0588ff51d8e083c7e440b18162081c10d82191dad0b1619482aa81471abc212409d813a028c01542a7923e251a139c72306c909b6a0f842f04d907ee18f81fa801300249e1418da19244bc848912b04aa44b209ec18d0ace2da42788c9080ff426c8b190d522ae09548a64009827a01fc00485fd274a4af4a4c8272835706ac8144273814e13da0cec69d0b4d040e094819c801304f40048103274a184450e410380fe4e3c1e7813d2842002400280cd274a00ec56c861f1456122c5af848d00ae09cc0818297899e133420d84a4827b029c03f863f1b16002409e4295a296458484c90d304aa4552147c88d1de1040e081916080ff01fc322428d800a4e047e342718ad600c41384285842e12fa139d357095d09c6111936a84bb15dc1048e7e849f0f5c20185051355089e0028940820742648a5810322a904ae113941e820738f41eb812a80ff00243f9807f020615f424688388207040c002824f201109562ea8254849f0024081824f00fe1fcc002861f1fb2073c2e98839091a15ec805813904af15bc22b86df146d095604683d7077238f2081c103049e4d9c00482568207040c12a824f001203343f98005039e427c2bb804d04122edca4084350cf651248c14103849e4d9c12e810303e1097612781f1000a002403f87f31072093c48580d901b600ec9ab825d088e1e8a12ec7471b16002418a4255849e4d9c004825504af166c0e4934a84ab187c127936704aa095c12e80cd04be001484481cf009a0824145425d849e07c212bc25f000a03340819089039e00e496b87db0fba1d344028407080614741ea8d5f03624a9423f829284ab0be4127c00915ce092e1bd8c46839f00140e741ff9ffe44bc134916683e717940fa41cf839e45120f8c00512a5052639f86fe827f44ec16c8f5281db45d4134900280134f0c0a4800926ce12440a480090b7e16f409f80a5014e17f42fa8359271e072406e80ed121e269c47289b30ffa26e209fc14907c604142df800914ce029405381f106b20ce40e4883903b604fc06e41f18e7e4e6c93a864705260a54394950b29fe123453a9408839f0014493418f88f6133a0a4c0090676052432286e70606029c04f94210bfa0f3c1ac938f26e64e9429d8429134e23944d989b9037e159c12e4149846a1b9a0a0c00510d503f62b485652289002630f800918ba20a49c792bd18ba07c405e80930bba0764101800500f208cc06d80fd07a2094ca2c82a5099a452c8b990030ed6093c89f4049806e3c6a004c00910521b9c11886448013526441c400781b603f2002c009000a01241058006824b176c3cb411da5a606b43cb40d5823e51549ff407d8c7e0f8499a40098092001431e863f0012001c00b811d11de521406a807d266903562cb859b01aa0faa08ec005000e00240248017024a361c03ed3cf099e0f4431e863f002a1044006c00d081211ea00bc049000a001c00b807d0af24cd4999860501ab0d54905407d80fa005e0038009009200142bc83cf166618f431f8015067616f41e88d87023a0fc456b801704620354905824b09ba0d441a984250fea14440068270802f0f4419d81f3076206840d19353002e0d540068409088609c208ec04918ba001c00280090c7a06d410183cf166618fc30f811d07da073c1cf82570c9617f41468511051d0476003811d06c200142de8009009215e41e7863d002a05043cb81a9035a0c040a48425073a003425041498bea01220a0c1351bee4c2a08ec007000a0024024863d036a0f442de8b330c7e15e400a833b06de0ec40cf81a3079e0bac31a8797001a102416282db023a107c0ff853f051a228c54a8a97081a28b209dc44f1509012609d800500920dec2e4413b809201f60048124809301f43a480050092001c05692f904620a141aa83e111de121c34b800904aa04eca4284df085a))))) (q (q (q (ReplayFast.packedGroup 6 0x4af4311850721ee08940818ab104d9040e08183de801721c400484df0b86029404f81c9099e133421e8fbf020a4ac43118507044a0f2420e83d30afa002a332c4a72736002420f82a508fa0e842be85c08b3b4e6c26784cd08f61074247859c891700242454651812649b20b2c42702ca0724189836d257a4ac411d81050e3651cc014833680eb15142a4807482cb109c11d82ef03924af40b2421b8df21bcc10d454382620a0a0b2c36302c9109e002821884eb11f423d848f0a8509b613a835907a60f241368427283d178e0e4836304ea188c2f183d289671b8c25991828c9745ec370917c8c870dcc027874e8bc74a542f186fc841f083c76e46418e1229aa31ad32f065908a6114824084c71594313826319b918ce0eb8065005515562ba84a481ef198407b4493941a07d20cdd459092615540cd452b85ae0e621a2c52b16d20d145aa44ad99322d943dd8c9287ff1c8c38d84ac84af095c7b2428f837a0ffa102c28f111a3b2c1028eda8c5b008420e830082cf25f40b3461785763d3a305cebd02f23bf22efc5df08f5086e2fb821a89ef3d4c27b8ff68a3745dc88482c32005134e8ae917d09a645ba287c5f70b09032e2488ffe811f023c065450b9ffe44bc1698f5a89d31c9427444c9861e142a0ccc4a703310176383805c85130b74144419d8c2e0672014c1a9005109fe2f0827e88b7076c28d4455802a00244d6443f802a002449b43eb802610fa1eecc5d07b9094e1298250804b143c012414586e20512139c72904e5033e37b80ce801b1d1c00640538012014a025c0d9009505be0cf816e868f523ca5f42e78992148a087c71d24890436087810d00550b5e2ee88b927550aae31690a081ef0ab415580f7261109fe13f90f6850f0d1c270828685970b5c22a82cb0c163c82165c2cb05923cd216bc2e707d640b416b8f1e88ab0b3416382cf1f1905e616c8ec482bb11540ae917708b645c20b2c2c502f20592063c3f1149e031a193c32709521e5a02ec3ed07de017405b462d9e6e0b647e34255a1b642848a9825522b90f0e07883c28c5708d4040418388c624f20bec18302fa0d6a314c0131e1d148e19383f2875300ac1938afe850751849a28282818b148c06280c907510a0e1418a1f0a8a1e82312d00b2142082477e4533834614ca1c3c181070d083e10782051d9918562bc85190b8110b637786f5085918263d9847c8bf344bc8b482d51ffd17a618983fb04750c5e189831689830c4c26045dfa54e08622ecc2ef28e5135e15e84f71fe510be26b868a818f0fbc1f680c712d50a0e9a28a1f085e29cc14145c59e1a3ffc8b282231de916e64eb917687ef326c64b83f718e516d651e8bb507fa2eca193c0c30ccd05b6193816d095d06761d1819c895f12bc395444988921c022d3caf923ae19a496e459f95fa2eb40378a7e8aeb1c742ba43ff86be0ffa257c4af0ea50afe2cf85a7057e2e7a2d3d197057641f22cfd1fb23160b0c81c45758e461ca410d432f89f20ab2193c327065e41c416b8f288a570d0c1a78c508a4b14949b244f5988e110a031c063036604d4061802a85371cfc14d4097812e13d2223c0131a550eb6077843681f3115c36f80f88537002400a829a8717167c32343658a564a5a036d2f900d90c2e3cb8333018e0eb211fd13b22721b7c89a4067825a019a07cc0f9071501b611b830b088e0d9411f80090c3e001488a8eed211e448c51e8acb00da2b72223c0050aea169c88f91151dda133c2668033086a16d48639115079e0e1488c844722421f6c24787e70eb244722dac63f0af218f400480150bba086c1aa876e8b3f49d42ef4067818e019a0f9c1f3072d15d6322874724ea167c266847f06de07140048abb2616001488a8eed211e449488b8a1112450e1e086817b00c600aa0f0c38703c215d207cd28d01f1169e253859f846e14422c2c6810d0610921cfc3a1084a0e741cf41958c2206522b3ca7f18f20fe4633452f8afa50da1e3ca6d078d144697c8510866b00242e442ff943e0bfa109c6651765083692183350a5e44ea103c0a50c1102c61098207016208321d3c3e108490bfe52a83a7103e168417f455f99a61e522acc5792665154e2be932a8a7f17dc212453d800a458229cc51326f914461858539126a14ea185c30b0a222eda29dc005223d14e60028c4285730ae47f94537817a43da185c30b061a2c1a173c2e7203114be1678ff689e713e41574335a486444a199c4a907d909261998335049215620ccc19903ed11762ab845c8917278c0808478865f0b5444d43278a6e40d218ec37d0a79085637a86ef02a902062458057010600ec279808082d30c742f44081800a020c00485c901b6122c1ad805700b60364066803b29aa4d5c0b483c125f20dbc0bf871d0e3e0e0410a84cd099e0204252832708c2086210ad11f22c242648b982150a5d05a69e78539062a133c266808300764d5ca6a80db0916016c1ad80a728d616cc43f8a5902d2342c209832f027a110c1e7807e8a73122c02d80830076535418a80090b92147c35a8f5f014e4b2a296cf3d1e36097c7b2428d851a427a292c6f107c106163138f6482ff06140bf81b2824f13e4093407b8e5201ea28cc545267912c62588f1a8a230c3c56544ad8afe12b437786008a0b4dcc84944bd9eae12f48a944f981ee03cc0d941a5834a) (ReplayFast.packedGroup 6 0x1254062400798ba05640ec80bd0912024c1e892bd0102036c0b18429000e06cc09480f5098505c6167911a82d32a0412041598afe0e640b482f5015215fc2ee81d90dea0564212866102e2078c3fc827d0a5505c60b4857f03b217740ac84250cc21bbc040807700f202a416b80bd0492470a0acc57f0aa21bd4377831f02b231720b4c57f073202a40ec816918ba1224082951109c105a62bf839904b604cc0ec85dd042a02a4486852b04a200841564159817a0a220a6c24506860c8a034c599001a4cd201fc16902e2020403c8077007e0f7c00489e307b60844133800501b603640538479013e00ac07a8415094e09541fb834f010208bc18182f500d206cc20784f9029a058c09e93db06b205641bb4255801200141ef808100f20f6c133821102d2072435492e125be0d4c010848b02b2001c2964169810201e41ef800907b6099c35482550bee17fc12c8575144a05a212ac211001202041ed86a90042314c0028171157a08bc53883f70a96348c33c83cf04a9096696f821b8bfe086a108c17107be11fc05e8211095d05c61ef808100f20bd45ad82671b161aa438e832f02d3008412c83e4807f05a41c8854d007e0f7c13383df02d250d41c885451a46133c20f849f02ce164426a416982d200fc1ef82f5010205c45ad82670a360cbe50f84b882e3020427a831300120204181807702d200fc1ef89e300d2029c23c81b704ce146c1d5855103921aa4316848b094e50ec23681470ee64afc06c832f03660df40b8416981020f7c004838d02d20f6c2ba41698e3a07241b6872907be1a8434e83931c5624342ad86a902521ca439180d9079a0f440b4451b920a128a27ac00907b512ce50f8238882b128424f85a107550f7e1ef800913c60c3c55e43df814e00240408abd07be1a4c4f18121082a0a94266807900ee01a423c848b036e43ac33780051ebe146c40a845a895f002488583df01020b74117890d0e52027c040807908520f9421e8258894b2c0c44a8a0e88bb0a4443d442d91221694885440d87a219121ddc0051ecd0cc615a84f483df1544004801503de50641dd82ae801b4f3c08e84cf081a18f41e8833100190e560029134866300240b6811c830711bc2678a79022905b6020926508de118c00a8041030e02841c393cf02da1c142fb85ff030505b60c393b502d9060e266843d0aa905b69e7818102f60054050810d0a2601041c3818702ae0e540b6845d08de13340c18067055a50b4257416d88da0f4c9e7818102f60054050810d0a2601041c3818702ae0e542378463099a060c033843d043a50b425283310d3205b21c1c0a1022108fe11f84b30c950dde89c90c9226244a48819091226e07542e983770cb215bca4b838282df06a40b743a78afe0e9c216449d88d62ac2215c5290af6197c24643b3817a0e72198c15b0b4e0cc213fc3ed04fe0fba11ec23d0a210dae3a1836a873f002c120436b83920daa0f3c71d03cd047659983cf073e18fc31e85790012005420685f508560ecc2ba811d09390ece1cf863d0c7e103420483b3054a001428d43c78aea12721cfc00901062e443f982eb0b360f3c004879916660f1c2888e11073d0f1e15382130a790e7e59982a4823b16641e3811d073d168e217859b016116762c1846b1705154e11885528a4716641da45018b924ccc03643bd8df6152a000c001077a4ebc00a803d0c52148a27ac005222112c6117808086b7022402a800f02de06041ad413f827e175c25844c789c218720a4ca67029112e611c8080892721b413f81f4885f080c04081aa883b00140d24417848214421d3c73f0af61bbc2f9863d04b60e9a107c20f25710c6e18d92e2874301bc0408ef6873b020406e43478972152a190c45d05590bd604f80d905ea00242e1808100f201dc0158321099a10f411a83471abe09641c9c71d1b150d1e17a80090b86020403c807700560d1c19084cf0faa14042bd800708f50d1e00480010afa02fc2804321872600242e1808100f201dc01584df046608d406c80db000e13e41a3825113f6082c19043938012170c040807900ee00ac17a82a5083e10f41d085c10af615f43044347a5b2243217ac081046a4be214ec4df0ced09ee0498428845b0a74217406184f601820fcc8af16cd040e24b84cc804f0bd4249400b8016002411683e3014e040c2bc83cf07a2045404494c30c1207e41a382912616105c013800909be13341ce825883f3040c11680090415040e11680a70016010408282311caa040c20e81f8820708b41f181050016029c08a81c90c464af495893cf2986002426f822521ee040c0e48623044a010472a94c324be09642f187230725107605e890d098e470a1efcd7d18d108b60058041013e029c0e4822d022239540d481ad017a21c40e4823b062e17a42d18381000a096428d429584a209342f2924682cb1794128400b801605941ef85790462002404f80a5079e0f441a3890d18ba0f8c011800909be2b0433b85990cca16740028294882f00242bc939b082d07e60fc844287bf059400582310012137c0e4836d0e3e243427a426d817e2244328400b82ca002c1a9800909be0e5c10585c3014a4e6c0e49329020a0f8c95886230bc6141c112857d17062414081400b82ca00241058165014e0d6400484df0b86029c05281c910e2002c08283e32562)) (q (ReplayFast.packedGroup 6 0x141a4415b82b60d440c4424f815a03ca123c02701b9002e00582368463002417a800b0b91089637d8023074d0826299844e83d7002400a9297068216120c8c7f3032102c622c80b083ab0014803826922fd074634a81b724f20cb20dbc1b71e6105963a380f281831d1c308927116260304249401380260a841dc415d82ba1a244eb8efc82bb3bd4a06815d001204141f1894d0392188a0aecc7914fe159c1fe8c7b0bfa1cfc93a40df81be3d8a0a0ca9719a20ff466640df82ba0eea05dc2030102256a05cd46124fe4822059d10b013609fa058c457077502360028f5280f7011472a404f81ea0efca5e4029a2ca16348a44027801201ec29b84df00f614dc2a780bd000a036405c81a30352013c7ff9009200e189c2b28027166a023413d88b10051023606c8ec5200e02ec05c80cd1f8e0a14052802f08b63c6a013c0b9017a02ec0598243000a02fc004833b004e09ac11d879f173a241c5dd404f800a02340e880b9017a036405d807b016614dc2e6809b049a090c1a480bf001203340278d051df63be477a8ef304d2189c1ba8eef064a009c775823b1daa2e745dd858f1a2a09dc1ec885310b2215c3d7878d1016218432b8653080e17c439b8896811b15c42b5917e809f01ec29b854f000a036405e81a30162037c046804f009a454484f821504f50236002807b0162037c8b38031017202f406c80bb01660334038808d0eb5037e05e80b9049a001406c80cd04d2037c8978325004e441c84b827d0582034c89e8f5b030e200a06fc269006214dc2a78005017a02e40d181a9019a189c142827101be2cd4895909104f614d412040df817202f405d80b30012009c11d8bb4804f14dc2a780bd0172059405f81a3001209ec0148027048102c605c80bd01b202ec03d80b30a6e153c0b2824d000a02fc0d1800922fe09a489b83250162013c026914f213a0ebc13d80292512009e1cf80270dee2d1a059c2032962256a058d10d019a0a2c22282c32286061c08a8471230102363a6803100f614dc2a780bd0136001405f80cd044601c43af876310c2216c046915b10aa05cc8a8408d844600c429b85570a8e173405e80bb01b202e40668627050a15742f880050daa19e4343839f2962428203dc00501b202f406682f903e201ec04684110162293c0d8804f016600c4111856b04e201c431786270eb621d43a6885522b62fe41e681ce816703640f8807b017a02c452781b1009e0dcc0eb82f9011a10440028009019a40247ec86270aca07541278ffd079a02940e78507006621145fe80df01661f6a058c0d903e20be4046841100f6110c0028009019a256c05881d30b1e01340a090091fb20a2c313856519ee174c0e78939087e0a1442980430f1a141c0178f1b254203c47f9865920010506026858f019a00c42b580710eb61d8c92e885b162e16dc1718307062a0502046c07b01b207c417c8005017e02f40d181a9019a14e4058804d011a08940d883cd07ae00c410480710eb61d3471e90cf04be456a046c0d903e201ec05e81a3035214e4058804d03a6001405d80bf001203340e7837100660294046825d20123f6498592d709d606c43ed85070b26497406f874b048e535c0f540b1800a0a32046c00501624c2c49882d680f7080c06c81f105f2001405e80cd014a029c03d84110476075c28380df042a06c402782d7039e0f3411881d1006215ac321936b0c4e4364046915a80f7029c05280d903e2110c05d80bf035a068c06682dd039e0f342be807b046e002ca43829b13f614c420a82a484630be42218005017e02f40d190091fb23ff4185857d00f608941eb407b817a02e40d181a903ae08c424c850700f60ee415082d0861703342088627049e08540d842dd8406001416b804f261606c216bc28b1ab215dc80442ada8d2510a14dc4652949085e10b84fe8513001477e428783ee10040cc8459245d05162ea814481d30dcc074427d809a085c6ac42798c0e09e2131cf1b1eca09a412f82631ea505de063942c82bb3d7c352815d1eaa114433785490ac63c6c01c940b0fb61f943ee874d0ec61d4416781771ea23cdc7ad828704fa0bbc75e822329263d5c09f8283064a534a143c66f0431098e6f78f3c82bb3c6c0ae82030446020475e415d8d723d841318f57071a16047b2858307761b7c78d85490ac616a42e88f5b0c8a189c2f88865106e05747ae844118f505761dd815d01f60b0c7a7415d9ec24c3c218848f09a23d7c0ae896884c716047b2858307761b7c1e68f5b1eb21744131427d9e360b3c2588f5084f70ecc9a5418b800a062a0ecc1d9098d099e009862c84b7003414d425982ca4f4a12ac741252909463a2927483cf1ca40f3424986a61c4a003c009000d07862b281e0848b12a41854215862e0902108c041070d072e37b8524804b1cdc012415f85ba0a1a06ac30901a9056619d84d681eb0efc14840f38c9200343234097812e0942025c7390e6a3272003c04b000e021a025c04b02be0e62025c00702b2072c2c085dd00960cac2ee853703b207240d980810d52008407a80eb01e60fac26a404b83960f040e485dd0a6e0e74117848918ba024c025890c83974af462e415fa5be0d4c24440078422001c0e58c5d017a05640ec83990b024b441ce827b091202940af80f5045606cc23d8267099508469cd800682c7) (q (ReplayFast.packedGroup 6 0x2e20d6c57901e5069e08a80f901a3034427241978852036427c41958d1203820adc15b158105fe2cd817d8afa03ca0bdd2e10d1105e62a7854701e5059e1f080f282b72a942e4413983ea0ca421b413785de150a09ac2cf066104c62bc8240825f3d24797825f1f7504361e6857d264a0432088c0051dd9043628b83ec81f7003428840f9800a3d42079c5c1001a171a075c3b5001a4d92072c1c502b5038633e83ba81a3041c0848ab8813b070c0ab80230139032e1a892dc8183003432240ab81de52ea033c60f0c1a018410985c701750186006823a80ab0034120402f854a147c0708366802301541fa400d801a00bc599801080570fcc0d684a2801b0014006802f0b7a16fc0558009002a0394015841f095609443a292d301e610ac246866b043100ae006802f0b7a16fc055802b01ca299c23e81eb100d00ae004801517060f345998a67054a00ac16d85570836296c03083c68057299c5c18b33054a0394004801504ce07ac021809306020e04319802b08ca011c02f8067008600541528093087a02140bf823f0c7207fa055c02f2006003420180ed0c6200240da8093064a04c412680fb03da0302051c31302610046008802f001a0a9400482008077012426d4011805e003400482010076004405180192616030c28140a38022002400a80cb01e2028c00780ab083d028e00480150145032e20f80110b7a0034017803b00c2128438e92750756006c0078009002a02ae108811080c3069c0d081ad0a0604d2008c009002a0184008804108790046030801101d60e0a030c03b005e16fc0068009002a128c1398093001a00bc25185bf093e03c434c8009002a00ec13980610156003c1bc80cb03ca059c14a40cb80124fc2055c0f101470104015403b805e003400480150082025401d80e507c900ee04a8009002a010421e85bd07d20d5a017c0a3001a0024002802f027240148bd917d04d244d40f282d91ec100be0178005001a00ec004801506ca02ac30f83d3012a032c221948501c6034416c85cd04ad038e002918304be436a065c02f001a0f4c01d80e30bce032c98340e3800a09a416a91828197003401d8009002a0d9400280d12276079406540d1800a0b644eb816d04c6086201dc005001a02ac01d861f1d8a4024805803301f217442e98ffd1fb20dec04d40cb864a0862055c00d005e02ac002914481570014006802f1ff2032c00481cf04d244a40f280ab07a9032e7fc8009039e09a489481e5078902ae00e828f04b5000e00184cc805f00bc92f849d000a3d8480282d922f900be92f800d005e038c065810d026e04bc33780ab01a20b648374137801a4942097c0cb0dbe003400480150cde0d9401784a7193a31cc9e78c970e76546442080050d210436086800d00120054065866f06ca497c2df85bd079a0b940028f5d1eca336c7ac40cb956200bc071846b079a032c701900a819711ac071802f24be003406580ab01a2489a065c00d0b7a16fc004801508be0b942358365071e497c132825f21b6021492880ca81c7497c01d849d051200140bc8ebc805f1274006803b005e038c0028efa81c7038c01d802f0dbe0a22071c00d001200541b28a8a805f043492f85bf001a16f4004801501c62ac423583650e8e49d42358203001200541e6800505ca00bc36f8a8a805f002430f83bb22d24574269802f026e228c6dc9152819700249d380cb0dbe45a426988a2819718e4065410d88be2ac2071d25f0b3a003400280ab9eca015e8c182d9201100ee00680e5046600249438629032e00ec43d80ab032a015c02d93a7120a0f742214063807a1efc0be811080c3018400493f10042530c030c5bf037216f4030818102f6144c004801501420434149406182f606040208009002a038c0308475025e018a030c28300c25182071c18102f6144c004801512fa038c30883fa8527003400484ab04030a6c9f989fa81c701044be820111de0f0c01540a38b7a00340728a67001200542bd874724a20dec07193cf099e11ac0f583d3012a028c1c5800d188e3a5c221422d8c56014a0cbc0090369064e0498bc081af0a641fe81c10e7601bc25d831112124d0c6808717032e064c06b41d980924b7a07dc2f105ee08da024c32f01f60a8417b82f1051e0cb400480cf009103ee19680fb051e1bdc3c786610df608b43418353055e00840ec8292845b0d0437b80090cc208b405f82fe8683198405e82ff83920d4c27940fb851e198493f80fb1b290a3e37b832f065a4d7c14786f7065a4d7c19786f10cc2076c1a084a9099a133c2d984ed1a4624ec1b082fe86831a0c267432f86a65142196c3530cc24b8422382ae83fb0c7c0fe432b9e363d94134808c8647443c80482c11ec90a3e26686a1054106260c4828e862f06242e5430b83122dc216ec18908150b5e0c4884c85a306243bc42a18dee1bc40fa429b830e03b211ec0052795012625c823c806b00d40248ff8806b00e401a8f5482b313dc0ac86171e350a3630880f280bb017411d428b86b61efa143c6c707590a1600281f784320bbc0d2415d8b3e05720ccc0d9047502c60cc81f7050e02c47d9427f8a420a0a110c6ab04424c0213ec461289509ee112861484ef15fc37a85f709da1092138c4690cbe1a12135c6870a3219743a392d30c1e07d212ec569071101f6006807c8313) (ReplayFast.packedGroup 6 0x1444008860f02c900462888131007204f4a5f86010bb6004422e40398a22001409892cf0002014c01c413d82624b3c2bf85790bf604f46c5871f029200e40184149879e0a4209ed2cf000a04d2098c131027a1d1c0b4413d86d203641058416826b000419e8c628247047414e408782be021a069c00d04f5021e0438000818f325c25d80c702462a2a063cc97097604d464d80d3018d04d664b84bb026a04f41828313018d04f61fc81650c1e31ca09ac005192e12ec1d08bb881a7325c1fe80d317720c4c1824123800e031e187853a816b151c2ab85db066501fe063812318ba02d408782e9022e00342ac93b5000a0f3c0c6834500fe4b94368813c816b00142fe85a9016a0522091c611001a1d1c1bd85591625031e2218179049502d601180eb001a15ec0dc81791a0e1cfc970800906da0c540d08447018d00de37881668047048c0118037030617f40ab4037806e44dc09a910d057a3d8a01bc3d1228645e437d8b85289a193432f843522da055c0c18f63006e05843ed880f016a0f3c8ac4161870a450a0abcb850cb6197c011857f22e62ccc13582a4826b15fc01185fd09b5008e1ff827b077a008c09a86610a9609dc0ec81c525ca026a09ad137221a0aec803412381d6089428c40638c52018a08dc0230891045e2cc81ac821f165c0d640ef80124672073c0eb0a32165c2ca82a081b7001c40a93f08143061c073802301b6028410840db830e06040738157004601041738007030e4ed406d81c701d350b401840e7808250f406d81c700824f5c0738175030e4b8434482be81cf061c020810f022d0376951937c81b7036c053816c81b7061c97284ce81b301542884097812e0014064809a806700cc1c440d78dea070a069c5b101ad00860e980e88027008400940c78a8a07ba05ec4c10481016e02d819a81730054a1683bf0fd602e42a280bd0e4a4e8c2718abb27d102f61df924d151a06a416f40b9877e058456484a9064e046c1c7854114e20f4a055c007035d02a60038d8a814b14342b9409d818e02ea049c09304dd026ea1680008117022c09a82b92015021e2da93c7042501ee31b803e80ef157c58b40738bce094a038c51901d501463df82ca807b0a7c16e40278202047c34a829f0efa06da003c005000200f400381c9004e0374258826d279e00fa026c831269d00f60e4803d048e00f40e480dd017a02fc00280090002029c1e880a5279e0144118839f08420c54026894d07b6256c2838a4f07621822028c009068d01364f58000808b07dc155403d810218ac022803d096206640e480a709f61044002800106260c8c10c86270cde4f3c053800919262c1464c8b65187239bc39d81bf0202240a01ec1db007901160028001008a020403c8077039200241de93cf014e00fc06c809f079e13ec14885270431011600281c908864b941b683cf0e3e0004148803e807b036c04f8196807300fca164031800a0002016c22d0b91004602d80108053327464a8b6718b6326200ec161129500060ff802907a200b406981f522c200048b2802d22d21a948b38029006200747ff856b007a119c8af91630c9e33e443c87512956452401c8ef500b601ec950809d008d00e60fa91610002459401691690d4a00748b38029007a458c233915f0c9e33e443c87511ffe00e41348217225e0be40559096807b00a402293d6807305c48b4402da7b200a60fa916300520bec11e82f9225e01040c3835503ca021c0dd83d3254205bc08a80f1043a026c2f380d309ce10b42c2813c8053458c89e801d1ffe00040fa940b0fba1d443f08867007200c48b291611b9617ac014916903da1a942c4858b113a157436d86d7062d00a600e913d1ffe07d4a0587db101e45840149107057644bc13886fb22be152ca1f8b3308fe0a92014c0290afe00747ff913d000200c48b2940b0fba1d443ed925d0ad6076c3308051201a425c1718d1503d2187c8a4868707fe09da014c57f003a3ffc89e800103ea00c4a0587dd0ea200e48b2856b22c2446c20b81770d56088415a82c7044e00f484b855d0b0e00a4883912f03ae187c0778661015200b405c4031840602042e2401d83ea458400e913d0896458a00ec1f522c24f648b4844d22c500060fa91610466457c000843508720802000c0311ffe000489e823322be502c026912f0576441c077801d25c2530a026c7db101e15ec0fa916103d6441c219823e8063034c11981f5000211cc20240018466457c7ff81f522c2093408e93d922d200043278ef500620b3c88d8553212e083c02681cf2292120424285930ac2406c3f882ad02461d8c0738073031201c20e7c57d039d093612693d922d109367ff91670cde09a489792a101a508fe0e79148800315f402282f5000108ce7ff82330b5a45a48b382690586097c89791070a2a4342119c1f5023a16b410585f8844f0b3c8b48271058e44ba100c52f227907d6100822722d211bc0fa42279ffe19bc248866f01a64a842fc4201844e3d6c7ff8201090d089e7ff820122d210141619106840308040c18f5a840303fc0fa41ff9ffe12440facfff1eb6142c16091070cc201249788b471bde089a0f6c66f227a45844a1825d0d4a3a920f5c0490039073e2cc80f2838b1bec37a836d03460f3c1f741c3881204ca0bbc83327ca09720afc0bb02ee171205cc32702be)))) (q (q (ReplayFast.packedGroup 6 0x14c99c8003005603ea02fc02b00e9016e64e80c71611011e0299274804b3264582830f004a2c149b180470a764be42674047808e017c5b24047800e2a1c02d804719260cec181802518f64b8464d849b1931017e0238c9300b60cec181802518f605ac0848c99096a4c4c03c84ac808f016c0128c7b281a326c02f8b650212001c6c3804680bf0094a068689193631ec02d8b05030e017a02dc05b16ca009463d8b0500c201cc64d80a100bd01ce011870480c3009402d817b16c9016e0128c7b000a05ac08492e519262c142678115096e3d7a012c06116ca01cc012834d1936092403d8412804b009402d93cf00c2290c1ca4073804a016c9e7806114862d940028c4d067e44d2012c02500b601845b293cf160a290c0028d87097d009601f92bd17fa4f3c07781c90676016c646806116ca05446498073004a0534626406180c24b8464d4061a79e324c582805b191a13bc1a584c91931016e9e7845500b60184018407b804613c2030c0cd00c250b202dca87279e00fc08280ab014e326c03d8c6f16ca324c27e803f257a2ff404f825903163134368833706724dcc95083cf00b604ba03dc3bf09d203d203cc14f153501860668ac9077e4ee405c87eb296a1b14276841900c101ce6498b6506fe326a02dc48b006100fe00392f9010200c401f807b0e3e02a201fc031007e02fc03981c901224fac093805a80e701e4018803f017e0bd40e483c11b161c7c1488b3b09724fac0398282810f001489b403b8b0600ea03ec891013501d6029864480c34db412240558182014e011806100a60152030c009006201841e7879900464be403a80810356084a03ac00d01020f4400685fb00461402030c061001a01d2030c08100c2008c1e88a1f00d901d6030802309650186307806102ca0202030c075001a018203ac02300ea293c1e8806c80eb01d40118163018a224424b83a3249e0bf491c82a305d501d603a807d16be059203ec11d00c101d6011851080e3131464440698482057c2da40678046056a016c105257608a2005c2f5005a002a030c0230481017e08380e080bb0284a61404d834a4a840454037836a0da2016c2370057000c2bd80f30a322d2c2ca80370b32165c01582a5005a008c076403780be001c0748003259d00b62bd8363006e01c2001c02d01a6003424e83d3012a000c0bc804d07920184067810a809b00b4006805d002a000c41885230af608243a0804c80c300b4006804c8007001400080eb0b2e09f4016800d0a4601742bd93f5000650b2016c49d00c200b42bd85c90a0206440e5807e80c300b42bd846b0b92140402fc0e700fd017607392df0012013201cc10101f100be30387390c75009612483532622008e01c805d274e17ec9708009002a008c00683130e8e492c0b2801107ce093c18c86030c1e000425384cd0c7200bc5e7881308a60d7434a88a3037e009202ec0390012008c55d867f00c20c4c3a38165051a02da01cc007279e00a4267816d00be017437d803880bb017c105854b00be001c01193cf006250b402e8313002a00140339345042a02d4300823b00ea0862033c361279e001c018942d0052177405980990206025c0d9405f800e4f3c018942d0052133c2668015000a017c05983a300ce152c09f405f80460c4c002813f00be0562033c50f0071017e07b854a80bb004401193cf099e001c14584cd045e08d400a80050136067402e857f0a961a0429f405d800e008c18980050c5200e41908218807300e42ff940d0bfa1d0c003802906da001426681a301360edc08d40398bfe50342fe8039000e0054011831306a600a400284cd099e026c10d84a9083611ec57c84828073503401c84cf002100e61e5940d0bfa008c189800700ba082c0148005099a117c01c809b0d920e9443e405d80ba11b4008405d8e86104c0118313291e136418e4023a79e00c41e78022805f198c61b40238046001c02e8213017616ec0178ad90bf600543a38011062a0f9c179829680bb008c9e3802f8046001ca1685b5079e0272011c0050b9201fc00485a90046361c01740478daa0652017c219008e00242fe802f021e0aa4091806900fa4f3c31f813907620b12023c1a5000e082c017c3d1006a25944b983c507121f743a887e50ec61f6c3a683cf000206d4170803512e6259410c81a50c1600bc25e813704ea02ec11d8bac805f524c42a82231ff9005e20f85b8802300a40088007259e17ec017867f002e04743a38007269a0e6c324800100ce2aec05e81fc805f00a400b811d0e8e004400380150bf60f9c2a8934d0c924b3c9da924b0002183c56c802f036a019a017ca1f0bb200bc0c3863080534b3c008800700524b84002809b0bfe00541e78abb10f6011c04383130071011e4188117066500a602e92cf008e048c2a5802901ca11f4058841f079e122400280011ebe45cc8699177227e45540a0899b18f631fc2d5814480bb00440508028808f4b3c0918005008d00e604d83f100720172014c54b0052036c008404781361604a5f804680534b3c0088005000e026c01494bf00bd00a6967801102460014000800701be1294002813b0052040406381f911f1017e00892cf079e001409180070f2e0fc41f6805f10f600e2023c3cb07e20fb40238039842a021a008c01109e22bcc0d785110262018c20e40118072) (ReplayFast.packedGroup 6 0x2464b8749001602bc1af81bd0a76007c5b481a702020544262830b0242322200dc0c10022002464b87490036314400e853b003e2da40d3810101f2118ca0f401d801606f40018313187a327402582ed0f524b8c121812a80370304008800b015e000c303835f037a00641898c3d193a012c34a829f05da0b743d4831b05ad006600492f9192d0046600800b00d6030403781bd0012325c4dd89b7000600143a481cd0d2e30f41b7800d193a012c1ae8695023e008c5b480070202019c176946301aa16ac2d7862105ae19cc2e7865480131474004801b0021002661e8c9d0006002c1fe851d000a0064600800903c6484c58440198a3a006400dc4a700b50066001861300150046005800307fa327446a883b0f4a0704002801100f616a42d88bb906261a5c60080af28fa09e2008cc9d061a0c0c005800307fa327446a884110de20ec3d28005177200640578279002200ba00cc697180100462d4947c801b1d249bd400380060092004c00300f90006a068011000200640028219001a002423b8353212500261c6838f001210ec266801b025204b404b401b899a0024994890507461d0c04c40178006144403c8168802300fc00c4001800211ec04e84728003006400080f1253d00060088001299a109a000c00308fa00249708435091e00140038017013600942b68001016602e402f81f1036217b433983c50bbe0114010803280331c140118009006e1d040164011803600740088463000a006200ec7432529006e36284e7033e1d0c1b780232529006610c81a5003a008c12a83bf0019005e00b8219027e0694805800f0046028c07140178002000c0d28023000e010c8c040138006010c000400f80061722006c0030135001e00691252012001c163803f2271003600380a1008200fc0098442800f001c006917f20123d94015800e801b3d9402b90091eca001c16983232272198400694d30a120d44045400d9eca003477d801701fa451458087db24ba16a4003909f0476535c58b40179eca402416c82d30646460c01d9138801f0b648c1400da0123d9416980a52271001e8048f65059a4492001c0550102000c02a8315000e000c03a800d017e00ac14240078006015403a80310056003c0028747008e4f3c0418007015219e4312400d80e6000c00680750056003c02a800526fa006c599805d02fe11f400b400d8006014403992cf00061d1c018807506c20064023860502fa0154041800300ea00ac0028625054e0814228800d010a11f4044808f00c10036001807500560154050847d00d1000e002800300da01d42cd80eb0099000e0018055071a00c403a801901e6059c08687450b46020a001c07f000a025402a806d0e8a01d402993a7001a0244001897300d10256267809181f601d203fcab1081900560508815002901ee30c8f4d0e2218d2034c08100d101ce029837a80d3001404f406786120742013c307004d0196002832a80a301fc03a4029804600a201bc023056500b6165948f050e1c02014d2f9001300a4029829d001200dc029802914e205cc0648023005a019400282410046031201bc0090052008c0288239143e019c034857f000a00da034c0530c0252fc092406780520f44004802300a208e410f80b70156063c032c0530a95014602980c6806f014c01180b0805b00140298009149e02ec0484009800a0f3c011802900a6026c00486010afe0004062806880534b840298029022e0aa4002809b07e6030c016805300ce00a60028053013600dc8858023019a08e42fb85ff00a21bcc37c831f00520fcc03d81a903460fea014c05100461be401b8053013617fc014836f034201cc266405180462bca01bc5f70bfe008c066823927d602540568053013600dc158806500a202de0118241019900de011823900ca1c7c05b8037028502b62ff805300461bec09980d70cc202b404d861b038a14ac13f40cd80a61724063c0c7000a008c0128001017216c41869122818f014c002809181220002062c0ab034902de30d80b6817b389c05e8f62803b141400e402180421f6a060cb09177201bc005400d801a046406e40bf813a133c9d38114817b06140004007800e18e203ec00700f901a600380688173001c6314037800e00da05ac0072535002600480b48163001c09a4063800e018a055c0070515026e003809a8153001c6114051800e0142049c0070125029e0038192814b001c0da408f800e023a04fc00702b90276003816c81330024140409780120ea204ac0090ae9024600385b48117001c2234085800e159a041c007042501ee004815480f3001c9fc40738012108a02cc007250d00fe0038d86805b001c5e04015800e4fc2009c0070109002e0038a8a80130054003c0070782002401f81c9035e362ca8d80a70482002c01680590e3a081c009835880130cd4004404f872e17840f9404d809a0832004d2f9085e2ecc01892f9085e00245da80a7165e1444253873d13d601cc9b48bb1240e013a039c42f014e2cbc19d834f06d62ee2030c22b00b9017e01f867e8087189c012400f801e014c94b801980a6299a007c0550012020c02f8053001e341c2b9800301b1003e39f86f1001e15ec0b3400f8de2014c004832d00be018402a873f008601b40fe81fb001e0064a1183b88087002400a8053008602949d440618e7e)) (q (ReplayFast.packedGroup 4 0x984053808b1d8a1bb428482e300ee3f1a008c005001603fc01a800f001a1b540ee82d3222644a4011802b000e021c32081e0801f0124002800b01fe003426e802b088a1bec0098322801b0adc16482cd1fee01247f9400ba5c200340078115001600043418016801f003400280f9001e3c6c15a82c71e9e0124046400f883a0036970800500460054003800d01163c6c10c806504be079c79e83250e86013a006c015000a008c003802b1ec64b8436a8f1b03be077412f8f3d01263d5405e81e080174b8493b8001022900265848009192e044c00584a700124b3c64b400b80220034088800b18a2002464b874925d6007c031803916d100360058c510022003c0048c97000a00345b48101002a3af2007c009192e016405a92e48017002464b8019001602040068313193a2da40138c3c80170064008800b037a007463f800f187a42f400d400f8012325c005800306262ee40078c9d0b6222640388f10803b00640088003020e051c3b887c100360c4c5dc814b1939006e61e829f0eba3272008c009192e002c0608011015e006c648801d18a2054c97c800b037a0c4c61e803d1939007600d8c910182004400580af0006181c1af81bd003a0c4c61e8c9d00961a5408f82ed0f520b5c16892e30d6e054412180cb16d1007600d8c910022) (q (ReplayFast.packedGroup 1 0x400485ef00050006970800d00020344005400da5c2003c00683d10126110a006c005001603fc0078159001a4b840088ff51fee3fe4011802b03aa) (ReplayFast.packedGroup 0 0x148005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32838 : (runProg 6 (evenMask 217) (s32838,get4 s32838 0) p32838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h76 h82 h88 h90 h96 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R (R Z7209 u82 82) u88 88),(R u1 Z3 1)⟩,⟨Z969,(R Z4730 u124 124),Z7730,Z969⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5472 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2801 u86 86),Z6461,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3860,(R (R Z7289 u82 82) u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨Z1174,(R (R Z4862 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2191,(R (R Z5774 u36 36) u100 100),Z2191,Z2191⟩,⟨Z2997,(R Z6652 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u26 Z471 26),(R Z4120 u76 76),(R Z7489 u88 88),(R u26 Z471 26)⟩,⟨(R Z1393 u95 95),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2369 u38 38),(R Z5964 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3226 u110 110),Z6827,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u70 Z708 70),Z4466,(R Z7565 u88 88),(R u70 Z708 70)⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z6228 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R Z7114 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R (R Z7231 u82 82) u104 104),(R u65 Z28 65)⟩,⟨Z985,Z4751,(R Z7824 u104 104),Z985⟩,⟨Z2116,Z5500,Z2116,Z2116⟩,⟨Z2860,Z6527,Z2860,Z2860⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3885,(R Z7319 u88 88),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1273,Z4894,Z1273,Z1273⟩,⟨Z2238,Z5819,Z2238,Z2238⟩,⟨(R u127 Z3063 127),Z6688,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4182 u124 124),(R (R Z7508 u88 88) u110 110),(R u15 Z519 15)⟩,⟨Z1470,(R Z5050 u76 76),Z1470,Z1470⟩,⟨Z2466,Z6023,Z2466,Z2466⟩,⟨(R u127 Z3251 127),(R Z7042 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4568 u36 36) u100 100),Z7641,(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z5221,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6288,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z7150,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3761,(R Z7247 u82 82),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4777,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2142,Z5635,Z2142,Z2142⟩,⟨(R Z2906 u104 104),Z6567,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4012 u36 36) u100 100),Z7389,(R u79 Z340 79)⟩,⟨(R u26 Z1296 26),(R Z4917 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2266 u36 36),Z5842,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3151 127),(R Z6748 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z585,Z4252,(R (R Z7527 u88 88) u110 110),Z585⟩,⟨(R u26 Z1507 26),Z5095,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2518 49),(R Z6144 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z7071,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4628,(R (R Z7669 u104 104) u110 110),(R u15 Z767 15)⟩,⟨(R u102 Z1900 102),(R Z5296 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6363 u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3572,Z7171,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R (R Z7268 u82 82) u110 110),(R u65 Z128 65)⟩,⟨(R u22 Z1085 22),(R (R Z4828 u36 36) u100 100),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2165,Z5702,Z2165,Z2165⟩,⟨(R u113 Z2947 113),Z6607,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4072 u76 76),Z7423,(R u1 Z411 1)⟩,⟨(R u26 Z1314 26),(R Z4958 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2319,(R Z5860 u124 124),Z2319,Z2319⟩,⟨Z3195,Z6776,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4364 u124 124),(R (R Z7547 u88 88) u104 104),(R u79 Z657 79)⟩,⟨(R u96 Z1644 96),(R (R Z5152 u36 36) u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2540 113),(R Z6195 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R (R Z7091 u88 88) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R Z4688 u124 124),Z7695,(R u26 (R u22 Z882 22) 26)⟩,⟨Z1990,Z5435,Z1990,Z1990⟩,⟨(R u113 Z2739 113),(R Z6399 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7193 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R (R Z7213 u82 82) u88 88),(R u1 Z9 1)⟩,⟨Z973,(R Z4736 u76 76),Z7754,Z973⟩,⟨Z2083,Z5485,Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z6484,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R Z7293 u88 88),(R u1 Z206 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z4866 u36 36) u100 100) u124 124),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2204,(R (R Z5778 u36 36) u100 100),Z2204,Z2204⟩,⟨(R (R Z3014 u90 90) u124 124),Z6663,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4132,(R Z7496 u88 88),(R u26 Z478 26)⟩,⟨Z1404,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1404,Z1404⟩,⟨(R Z2374 u38 38),Z5980,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3233 63),Z6837,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4488,(R Z7581 u104 104),(R Z720 u110 110)⟩,⟨(R Z1736 u36 36),Z5187,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6240 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,Z7123,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7235 u82 82),(R u65 Z32 65)⟩,⟨Z989,(R (R Z4758 u36 36) u100 100),Z7836,Z989⟩,⟨Z2125,(R Z5504 u124 124),Z2125,Z2125⟩,⟨Z2872,Z6539,Z2872,Z2872⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z3976 u76 76),(R Z7339 u110 110),(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1282 u90 90),Z4898,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,Z5824,Z2243,Z2243⟩,⟨Z3087,(R Z6696 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),Z4206,(R Z7512 u88 88),(R u79 Z551 79)⟩,⟨Z1480,(R (R Z5054 u76 76) u124 124),Z1480,Z1480⟩,⟨Z2476,(R Z6104 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3257 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4576 u36 36) u100 100),Z7654,(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R Z5256 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6311,Z2647,Z2647⟩,⟨Z3539,(R Z7157 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R Z7255 u82 82),(R u1 Z89 1)⟩,⟨Z1063,Z4781,Z1063,Z1063⟩,⟨Z2146,(R Z5650 u124 124),Z2146,Z2146⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6576 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4028,(R Z7400 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1300 26),(R Z4922 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5846,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u127 Z3162 127),(R Z6753 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,(R (R Z4330 u36 36) u100 100),(R (R Z7532 u88 88) u104 104),Z590⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z5100 u124 124),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2527 113),Z6159,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7078 u110 110),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4644 u124 124),Z7673,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1923,Z5300,Z1923,Z1923⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6372 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3579,(R Z7176 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R (R Z7273 u82 82) u104 104),Z141⟩,⟨(R u22 Z1094 22),Z4835,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2172,(R (R Z5762 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u113 Z2956 113),(R Z6615 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4092 u76 76),Z7436,(R u1 Z426 1)⟩,⟨Z1363,(R Z4962 u76 76),Z1363,Z1363⟩,⟨(R Z2345 u110 110),Z5865,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3200,Z6791,Z3200,Z3200⟩⟩,⟨⟨Z669,Z4424,(R (R Z7551 u88 88) u104 104),Z669⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5156 u36 36) u100 100),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2544 49),(R Z6203 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,Z7096,Z3397,Z3397⟩⟩,⟨⟨Z941,(R Z4704 u124 124),Z7703,Z941⟩,⟨Z2016,Z5440,Z2016,Z2016⟩,⟨Z2750,Z6412,Z2750,Z2750⟩,⟨Z3644,(R Z7197 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R (R Z7220 u82 82) u104 104),(R u65 Z20 65)⟩,⟨Z977,(R Z4743 u76 76),(R Z7765 u110 110),Z977⟩,⟨Z2104,Z5490,Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z6496,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3876,(R Z7309 u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1192,(R Z4881 u124 124),Z1192,Z1192⟩,⟨Z2218,(R (R Z5782 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3018,Z6671,Z3018,Z3018⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4152 u36 36) u100 100),(R Z7500 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1414,(R Z5037 u76 76),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5999,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6875,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4508 u124 124),(R Z7616 u104 104),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),(R (R Z5212 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2606 49),Z6256,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3498,Z7131,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3743,(R Z7239 u82 82),(R u1 Z38 1)⟩,⟨Z1005,Z4764,Z7846,Z1005⟩,⟨Z2134,(R Z5508 u124 124),Z2134,Z2134⟩,⟨Z2877,Z6548,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z309 15),Z3984,Z7345,(R u15 Z309 15)⟩,⟨Z1287,Z4902,Z1287,Z1287⟩,⟨Z2249,Z5831,Z2249,Z2249⟩,⟨Z3095,Z6704,Z3095,Z3095⟩⟩,⟨⟨(R Z562 u76 76),Z4236,(R Z7516 u88 88),(R Z562 u76 76)⟩,⟨(R Z1494 u95 95),Z5066,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6115 u88 88),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3264,(R Z7050 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4580 u36 36) u100 100),(R Z7660 u104 104),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5272 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2665,Z6332,Z2665,Z2665⟩,⟨Z3545,Z7162,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R Z7259 u82 82),(R u1 Z101 1)⟩,⟨(R Z1072 u86 86),Z4801,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2150,(R (R Z5671 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2926 49),(R Z6587 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z372,Z4038,(R (R Z7404 u88 88) u104 104),Z372⟩,⟨(R u26 Z1304 26),(R Z4932 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2295,(R Z5850 u124 124),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z6761 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4341,(R Z7537 u88 88),(R u15 Z622 15)⟩,⟨(R u96 Z1529 96),Z5122,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7083 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4660,Z7681,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5306,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u49 Z2706 49),(R Z6380 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,(R Z7183 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3830,(R (R Z7277 u82 82) u104 104),(R Z164 u36 36)⟩,⟨Z1129,Z4842,Z1129,Z1129⟩,⟨Z2182,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2182,Z2182⟩,⟨Z2966,Z6623,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),Z7442,(R u65 Z441 65)⟩,⟨Z1371,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1371,Z1371⟩,⟨Z2352,Z5870,Z2352,Z2352⟩,⟨Z3210,(R Z6796 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z692 u6 6),Z4444,(R (R Z7557 u88 88) u110 110),(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5170 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6212 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,Z7105,Z3432,Z3432⟩⟩,⟨⟨Z950,(R Z4714 u124 124),(R Z7716 u104 104),Z950⟩,⟨(R Z2027 u104 104),Z5451,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2774 u38 38),Z6428,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,(R Z7201 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R Z7227 u82 82),(R u65 Z24 65)⟩,⟨Z981,(R Z4747 u76 76),Z7796,Z981⟩,⟨Z2110,Z5495,Z2110,Z2110⟩,⟨(R u127 Z2850 127),Z6516,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R Z7315 u88 88),(R u65 Z237 65)⟩,⟨Z1201,Z4888,Z1201,Z1201⟩,⟨Z2225,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2225,Z2225⟩,⟨(R u127 Z3056 127),Z6679,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4172,(R Z7504 u88 88),(R Z510 u90 90)⟩,⟨Z1452,(R Z5046 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6015 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7038 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4560 u36 36) u100 100),(R Z7629 u110 110),(R u15 Z737 15)⟩,⟨Z1785,Z5217,Z1785,Z1785⟩,⟨(R u113 Z2623 113),Z6272,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3508,Z7136,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7243 u82 82),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4769,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2138,(R (R Z5614 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2883,(R Z6556 u110 110),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),Z4000,Z7350,(R u79 Z328 79)⟩,⟨(R u26 Z1292 26),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2258,Z5836,Z2258,Z2258⟩,⟨(R u63 Z3127 63),Z6712,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z578,Z4243,(R Z7520 u88 88),Z578⟩,⟨(R Z1499 u95 95),Z5089,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),Z6132,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z7056,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4586 u36 36) u100 100),Z7665,(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R (R Z5276 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2672 u36 36),Z6340,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3564,Z7166,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R Z7264 u82 82),(R u65 Z117 65)⟩,⟨(R u22 Z1078 22),Z4809,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2154,Z5690,Z2154,Z2154⟩,⟨(R u49 Z2932 49),Z6596,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z380 70),Z4048,(R Z7409 u88 88),(R u70 Z380 70)⟩,⟨(R u26 Z1308 26),(R Z4936 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2303,Z5854,Z2303,Z2303⟩,⟨Z3185,Z6768,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z646 79),Z4352,(R Z7543 u88 88),(R u79 Z646 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5135,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7087 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4676,Z7687,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1980,(R Z5310 u124 124),Z1980,Z1980⟩,⟨(R u113 Z2731 113),(R (R Z6388 u88 88) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R (R Z7188 u82 82) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z179,Z3843,(R Z7284 u82 82),Z179⟩,⟨Z1154,(R Z4847 u124 124),Z1154,Z1154⟩,⟨Z2186,(R (R Z5770 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u26 Z2978 26),(R Z6632 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4112 u76 76),Z7482,(R u65 Z450 65)⟩,⟨(R Z1388 u95 95),(R (R Z5000 u76 76) u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2360,Z5934,Z2360,Z2360⟩,⟨Z3218,(R Z6803 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R Z697 u6 6),Z4458,(R (R Z7561 u88 88) u110 110),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5175,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3445,Z7110,Z3445,Z3445⟩⟩,⟨⟨Z964,(R Z4722 u124 124),Z7725,Z964⟩,⟨Z2039,(R (R Z5467 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2790,Z6447,Z2790,Z2790⟩,⟨Z3666,(R (R Z7205 u82 82) u88 88),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R (R Z7210 u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z970,(R Z4732 u124 124),Z7732,Z970⟩,⟨(R (R Z2053 u36 36) u38 38),Z5481,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2806,(R Z6468 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3861,(R Z7290 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4863 u36 36) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2197,(R (R Z5775 u36 36) u100 100),Z2197,Z2197⟩,⟨Z3008,Z6656,Z3008,Z3008⟩⟩,⟨⟨Z472,Z4122,(R Z7490 u88 88),Z472⟩,⟨Z1394,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1394,Z1394⟩,⟨(R Z2370 u38 38),Z5968,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3227 u110 110),Z6829,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z709,Z4468,(R Z7566 u88 88),Z709⟩,⟨(R (R Z1733 u36 36) u38 38),Z5184,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),(R Z6231 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z7116,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R Z7232 u82 82),(R u65 Z29 65)⟩,⟨Z986,Z4753,(R Z7825 u104 104),Z986⟩,⟨Z2119,(R Z5501 u124 124),Z2119,Z2119⟩,⟨Z2862,Z6532,Z2862,Z2862⟩⟩,⟨⟨(R u70 Z284 70),Z3886,Z7335,(R u70 Z284 70)⟩,⟨Z1274,Z4895,Z1274,Z1274⟩,⟨Z2240,(R Z5821 u124 124),Z2240,Z2240⟩,⟨(R Z3068 u124 124),(R Z6691 u110 110),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4184 u124 124),(R Z7509 u88 88),(R u15 Z524 15)⟩,⟨Z1471,(R Z5051 u76 76),Z1471,Z1471⟩,⟨Z2467,Z6024,Z2467,Z2467⟩,⟨(R u127 Z3253 127),(R Z7043 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4570 u36 36) u100 100),Z7642,(R u79 Z744 79)⟩,⟨Z1808,Z5251,Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6291,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3530,(R Z7153 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3762,(R (R Z7250 u82 82) u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1023,Z4778,Z1023,Z1023⟩,⟨Z2143,(R Z5645 u124 124),Z2143,Z2143⟩,⟨(R Z2907 u88 88),Z6568,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,Z7395,(R u79 Z341 79)⟩,⟨(R u26 Z1297 26),(R Z4918 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2268 u36 36),Z5843,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u127 Z3152 127),(R Z6749 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z586,Z4318,(R Z7528 u88 88),Z586⟩,⟨(R u22 Z1508 22),Z5097,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2524 49),Z6148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7072,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4632,(R Z7670 u104 104),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),Z5297,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2695 u124 124),(R Z6367 u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3574,Z7172,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R Z7270 u82 82),(R u65 Z129 65)⟩,⟨(R u22 Z1087 22),Z4831,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2166,(R Z5703 u124 124),Z2166,Z2166⟩,⟨(R u113 Z2952 113),Z6608,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4076 u76 76),Z7432,(R u1 Z414 1)⟩,⟨Z1341,(R Z4959 u76 76),Z1341,Z1341⟩,⟨(R Z2342 u110 110),(R Z5862 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3196,Z6777,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z4366,(R (R (R Z7548 u88 88) u104 104) u110 110),(R u79 Z658 79)⟩,⟨(R u96 Z1645 96),(R (R Z5153 u36 36) u100 100),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2541,(R Z6196 u82 82),Z2541,Z2541⟩,⟨Z3359,(R Z7092 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z917,Z4694,Z7696,Z917⟩,⟨Z2001,Z5436,Z2001,Z2001⟩,⟨(R u113 Z2743 113),Z6404,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7194 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R (R Z7214 u82 82) u88 88),(R u1 Z12 1)⟩,⟨Z974,(R Z4738 u76 76),Z7758,Z974⟩,⟨Z2084,(R Z5486 u124 124),Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z6488,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3873,Z7296,(R u1 Z212 1)⟩,⟨(R u22 Z1183 22),(R (R Z4867 u36 36) u100 100),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2212,(R (R Z5779 u36 36) u100 100),Z2212,Z2212⟩,⟨(R (R Z3015 u90 90) u124 124),Z6664,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z481,Z4138,(R (R Z7497 u88 88) u110 110),Z481⟩,⟨(R u26 Z1408 26),(R Z5031 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z6864 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4498,Z7583,(R u15 Z726 15)⟩,⟨(R Z1737 u38 38),Z5189,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2596 49),Z6244,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,Z7126,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R Z7236 u82 82),(R u65 Z34 65)⟩,⟨Z990,Z4760,(R Z7839 u110 110),Z990⟩,⟨Z2130,Z5505,Z2130,Z2130⟩,⟨Z2873,Z6540,Z2873,Z2873⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3978,Z7340,(R (R u70 Z294 70) u86 86)⟩,⟨(R Z1283 u90 90),(R Z4899 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2245,Z5825,Z2245,Z2245⟩,⟨Z3091,(R Z6699 u110 110),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),Z4208,(R Z7513 u88 88),(R u79 Z555 79)⟩,⟨Z1481,Z5058,Z1481,Z1481⟩,⟨Z2477,Z6108,Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R Z7047 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4577 u36 36) u100 100),(R Z7656 u110 110),(R u79 Z750 79)⟩,⟨(R Z1814 u100 100),(R (R Z5269 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z6316,Z2652,Z2652⟩,⟨Z3540,Z7158,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R Z7256 u82 82),(R u1 Z90 1)⟩,⟨Z1064,(R Z4782 u124 124),Z1064,Z1064⟩,⟨Z2147,(R (R Z5668 u36 36) u100 100),Z2147,Z2147⟩,⟨(R (R Z2911 u88 88) u104 104),Z6579,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z4032,(R Z7401 u88 88),Z349⟩,⟨(R u26 Z1301 26),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5847,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3163 127),(R Z6754 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,(R (R Z4332 u36 36) u100 100),(R Z7534 u88 88),Z591⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5101,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2528 113),Z6160,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7080,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z793 79),Z4648,(R Z7674 u110 110),(R u79 Z793 79)⟩,⟨(R u102 Z1956 102),(R Z5301 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6373 u88 88) u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3589,(R Z7177 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z146,Z3827,(R (R (R Z7274 u82 82) u104 104) u110 110),Z146⟩,⟨(R u22 (R Z1097 u6 6) 22),(R Z4836 u124 124),(R u22 (R Z1097 u6 6) 22),(R u22 (R Z1097 u6 6) 22)⟩,⟨Z2176,(R (R Z5763 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u113 Z2958 113),(R Z6616 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u76 76),(R Z7437 u104 104),(R u65 Z434 65)⟩,⟨Z1364,(R Z4963 u76 76),Z1364,Z1364⟩,⟨Z2347,(R Z5866 u124 124),Z2347,Z2347⟩,⟨Z3201,(R Z6793 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z671,(R (R Z4430 u36 36) u100 100),(R Z7552 u88 88),Z671⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5165,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2545 49),(R Z6204 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R Z7100 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z943,Z4706,Z7709,Z943⟩,⟨Z2022,(R Z5441 u124 124),Z2022,Z2022⟩,⟨Z2753,Z6416,Z2753,Z2753⟩,⟨Z3645,(R (R Z7198 u82 82) u110 110),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R Z7222 u82 82),(R u65 Z21 65)⟩,⟨Z978,(R Z4744 u76 76),Z7766,Z978⟩,⟨Z2105,Z5491,Z2105,Z2105⟩,⟨(R u127 Z2846 127),Z6500,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3878,(R Z7310 u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u22 Z1194 22),Z4884,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2219,(R (R Z5783 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4160,(R Z7501 u88 88),(R Z507 u76 76)⟩,⟨(R u96 Z1425 96),(R Z5038 u76 76),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z6876,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4510,(R Z7617 u104 104),(R u15 Z731 15)⟩,⟨Z1765,Z5214,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,Z7132,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R Z7240 u82 82),(R u1 Z39 1)⟩,⟨Z1006,Z4765,Z7847,Z1006⟩,⟨Z2135,Z5591,Z2135,Z2135⟩,⟨Z2878,Z6551,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z315 15),Z3990,(R Z7346 u104 104),(R u15 Z315 15)⟩,⟨(R u26 Z1289 26),(R Z4903 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2252,(R Z5833 u124 124),Z2252,Z2252⟩,⟨Z3096,Z6707,Z3096,Z3096⟩⟩,⟨⟨Z567,Z4238,(R Z7517 u88 88),Z567⟩,⟨(R Z1495 u95 95),Z5069,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6116 u88 88),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3265 63),(R Z7051 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4582 u36 36) u100 100) u124 124),Z7661,(R (R u79 Z757 79) u95 95)⟩,⟨Z1885,(R (R Z5273 u36 36) u100 100),Z1885,Z1885⟩,⟨(R Z2668 u36 36),(R Z6335 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3550,(R Z7163 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7260 u82 82),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R (R Z4803 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2151,(R Z5685 u124 124),Z2151,Z2151⟩,⟨(R u49 Z2927 49),(R Z6588 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z374 u6 6),(R Z4042 u124 124),(R Z7406 u88 88),(R Z374 u6 6)⟩,⟨(R u26 Z1305 26),(R Z4933 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2300,Z5851,Z2300,Z2300⟩,⟨Z3175,(R Z6762 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4343,(R Z7538 u88 88),(R u15 Z634 15)⟩,⟨(R u96 Z1530 96),Z5124,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2532 113),(R Z6172 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,(R Z7084 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4664,(R Z7683 u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5307,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u49 Z2707 49),(R Z6383 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R (R Z7184 u82 82) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3831,(R Z7278 u82 82),(R Z165 u36 36)⟩,⟨Z1130,Z4844,Z1130,Z1130⟩,⟨(R Z2183 u110 110),(R (R Z5767 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u26 Z2969 26),Z6624,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4106 u76 76),(R Z7469 u104 104),(R u65 Z446 65)⟩,⟨Z1375,(R Z4987 u76 76),Z1375,Z1375⟩,⟨Z2354,(R Z5872 u124 124),Z2354,Z2354⟩,⟨Z3212,(R Z6798 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R Z693 u6 6),Z4452,(R Z7558 u88 88),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5172,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6215 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,Z7106,Z3433,Z3433⟩⟩,⟨⟨Z951,(R Z4716 u124 124),(R Z7717 u104 104),Z951⟩,⟨(R Z2028 u104 104),(R Z5452 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2781,Z6432,Z2781,Z2781⟩,⟨Z3661,(R (R Z7202 u82 82) u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7228 u82 82),(R u65 Z25 65)⟩,⟨Z982,(R Z4748 u76 76),Z7807,Z982⟩,⟨Z2112,Z5496,Z2112,Z2112⟩,⟨(R u127 Z2852 127),(R Z6520 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R (R Z7316 u88 88) u110 110),(R u65 Z239 65)⟩,⟨(R Z1207 u32 32),Z4890,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2231,(R (R Z5787 u36 36) u100 100),Z2231,Z2231⟩,⟨(R u127 Z3057 127),Z6680,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4176,(R (R Z7505 u88 88) u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1467,(R Z5047 u76 76),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6016 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4561 u36 36) u100 100),Z7630,(R u15 Z739 15)⟩,⟨(R Z1786 u36 36),Z5218,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6276,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,Z7140,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3758,(R (R Z7244 u82 82) u110 110),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4772,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2139,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2139,Z2139⟩,⟨Z2884,Z6559,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z331 79),Z4002,Z7351,(R u79 Z331 79)⟩,⟨(R u26 Z1293 26),(R Z4913 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2261,(R Z5837 u124 124),Z2261,Z2261⟩,⟨(R u63 Z3128 63),(R Z6731 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,(R Z4246 u124 124),(R Z7521 u88 88),Z579⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6136,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z7066,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4587 u36 36) u100 100),Z7666,(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z5289,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2673 u36 36),Z6348,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3566,(R Z7168 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R (R Z7265 u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R u22 Z1080 22),Z4810,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2155,(R Z5691 u124 124),Z2155,Z2155⟩,⟨(R u113 Z2940 113),Z6599,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4052 u76 76),(R Z7410 u88 88),(R u70 Z390 70)⟩,⟨(R u26 Z1310 26),(R Z4953 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2304,(R Z5855 u124 124),Z2304,Z2304⟩,⟨Z3189,Z6769,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z647 79),Z4354,(R Z7544 u88 88),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5149 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6184 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R (R Z7088 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4678,Z7688,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1983,Z5311,Z1983,Z1983⟩,⟨(R u113 Z2732 113),(R Z6391 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,(R Z7190 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3847,(R Z7285 u82 82),(R Z188 u76 76)⟩,⟨Z1167,Z4848,Z1167,Z1167⟩,⟨(R Z2187 u110 110),(R (R Z5771 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u26 Z2981 26),(R Z6636 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4114 u76 76) u124 124),(R Z7485 u110 110),(R u65 Z452 65)⟩,⟨(R Z1389 u95 95),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2361,Z5942,Z2361,Z2361⟩,⟨Z3221,(R Z6804 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u70 Z702 70),Z4460,(R (R Z7562 u88 88) u110 110),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5176 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6223 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,(R Z7111 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z965,(R Z4724 u124 124),Z7726,Z965⟩,⟨Z2040,(R (R Z5469 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2791 102),Z6448,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3680,(R (R Z7206 u82 82) u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R (R (R Z7211 u82 82) u88 88) u110 110),(R u1 Z6 1)⟩,⟨Z971,(R Z4733 u76 76),Z7739,Z971⟩,⟨(R Z2054 u38 38),Z5483,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2814 63),Z6472,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3863,(R Z7291 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4864 u36 36) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2198,(R (R Z5776 u36 36) u100 100),Z2198,Z2198⟩,⟨(R Z3012 u124 124),(R Z6659 u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u26 Z473 26),Z4124,(R Z7491 u88 88),(R u26 Z473 26)⟩,⟨(R u26 Z1397 26),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2372 u38 38),(R Z5973 u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3228 u110 110),Z6830,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4474 u36 36) u100 100),Z7567,(R u70 Z711 70)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5185 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2593 u82 82),(R Z6232 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,Z7117,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R Z7233 u82 82),(R u65 Z30 65)⟩,⟨Z987,Z4755,(R Z7826 u104 104),Z987⟩,⟨Z2121,Z5502,Z2121,Z2121⟩,⟨Z2869,Z6535,Z2869,Z2869⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3959,(R Z7336 u104 104),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1277,(R Z4896 u124 124),Z1277,Z1277⟩,⟨Z2241,Z5822,Z2241,Z2241⟩,⟨Z3085,(R Z6692 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z531 15),Z4194,(R Z7510 u88 88),(R u15 Z531 15)⟩,⟨Z1478,(R (R Z5052 u76 76) u124 124),Z1478,Z1478⟩,⟨Z2468,Z6027,Z2468,Z2468⟩,⟨(R u127 Z3254 127),(R Z7044 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4572 u36 36) u100 100),Z7652,(R u79 Z746 79)⟩,⟨Z1809,Z5254,Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6292,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7155 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7251 u82 82),(R u65 Z70 65)⟩,⟨(R u22 Z1025 22),Z4779,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2144,Z5647,Z2144,Z2144⟩,⟨(R (R Z2908 u88 88) u104 104),Z6571,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4024,(R Z7398 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1298 26),(R (R Z4919 u76 76) u124 124),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2269,Z5844,Z2269,Z2269⟩,⟨(R u127 Z3153 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z588,Z4320,(R Z7529 u88 88),Z588⟩,⟨(R u22 Z1509 22),Z5098,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2525 113),Z6152,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z7074,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4634,(R Z7671 u104 104),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1906 102),Z5298,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2696 u100 100),(R Z6368 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3575,(R Z7173 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R Z7271 u82 82),(R u65 Z130 65)⟩,⟨(R u22 Z1089 22),Z4833,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2170,(R Z5705 u124 124),Z2170,Z2170⟩,⟨(R u113 Z2953 113),Z6611,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7434,(R u1 Z415 1)⟩,⟨Z1343,(R Z4960 u76 76),Z1343,Z1343⟩,⟨(R Z2343 u110 110),Z5863,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3197,(R Z6779 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z4368,(R (R Z7549 u88 88) u104 104),(R u79 Z659 79)⟩,⟨(R u96 Z1648 96),(R (R Z5154 u36 36) u100 100),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2542 49),(R Z6199 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z7093 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z939,Z4696,(R Z7698 u104 104),Z939⟩,⟨Z2002,Z5438,Z2002,Z2002⟩,⟨(R u113 Z2744 113),Z6408,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R (R Z7195 u82 82) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R Z7215 u82 82),(R u1 Z18 1)⟩,⟨Z975,(R Z4739 u76 76),(R Z7759 u110 110),Z975⟩,⟨Z2095,Z5487,Z2095,Z2095⟩,⟨(R u127 Z2837 127),Z6491,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,Z7305,(R u1 Z213 1)⟩,⟨(R u22 Z1185 22),Z4879,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2214,(R (R Z5780 u36 36) u100 100),Z2214,Z2214⟩,⟨(R Z3016 u90 90),Z6667,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z492,Z4140,(R Z7498 u88 88),Z492⟩,⟨(R u26 Z1409 26),(R Z5032 u76 76),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5995,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6866 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4502,Z7586,(R u15 Z727 15)⟩,⟨(R u102 Z1755 102),(R Z5190 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2597 49),Z6248,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,Z7127,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7237 u82 82),Z35⟩,⟨Z991,Z4761,Z7842,Z991⟩,⟨Z2131,(R Z5506 u124 124),Z2131,Z2131⟩,⟨Z2875,(R Z6544 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z300,Z3980,Z7341,Z300⟩,⟨(R Z1285 u90 90),Z4900,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2246,Z5828,Z2246,Z2246⟩,⟨Z3093,(R Z6700 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4214 u36 36) u100 100),(R Z7514 u88 88),(R u79 Z556 79)⟩,⟨Z1482,Z5061,Z1482,Z1482⟩,⟨Z2478,Z6111,Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R Z7048 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4578 u36 36) u100 100),Z7658,(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),(R (R Z5270 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z6320,Z2656,Z2656⟩,⟨Z3542,(R Z7159 u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R Z7257 u82 82),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),Z4783,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2148,(R (R Z5669 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨Z353,Z4034,(R Z7402 u88 88),Z353⟩,⟨(R u26 Z1302 26),(R Z4929 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5848 u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3164 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4338,(R (R Z7535 u88 88) u110 110),Z618⟩,⟨(R u26 Z1519 26),(R (R Z5117 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2529 113),Z6164,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4652,Z7677,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5304,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2700,(R (R Z6375 u88 88) u104 104),Z2700,Z2700⟩,⟨Z3591,(R Z7178 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z152,Z3828,(R (R Z7275 u82 82) u104 104),Z152⟩,⟨(R u22 Z1098 22),Z4837,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2177,(R (R Z5764 u36 36) u100 100),Z2177,Z2177⟩,⟨Z2961,Z6619,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R Z7440 u110 110),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z4964 u76 76) u124 124),Z1366,Z1366⟩,⟨Z2349,Z5867,Z2349,Z2349⟩,⟨Z3203,(R Z6794 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z678,(R (R Z4432 u36 36) u100 100),(R Z7554 u88 88),Z678⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5167,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2546 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3415,Z7102,Z3415,Z3415⟩⟩,⟨⟨Z948,Z4708,Z7710,Z948⟩,⟨(R Z2024 u104 104),Z5442,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u22 Z2757 22),Z6420,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3647,(R Z7199 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7224 u82 82),(R u65 Z22 65)⟩,⟨Z979,(R Z4745 u76 76),Z7786,Z979⟩,⟨Z2107,(R Z5492 u124 124),Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6504,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3879,(R Z7311 u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u22 Z1195 22),Z4885,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2223,(R (R (R Z5784 u36 36) u100 100) u124 124),Z2223,Z2223⟩,⟨(R u63 Z3025 63),(R Z6675 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4164,(R Z7502 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5039 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6008,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),Z6877,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4512,Z7624,(R u15 Z732 15)⟩,⟨Z1782,Z5215,Z1782,Z1782⟩,⟨(R u113 Z2621 113),Z6264,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R Z7133 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R (R Z7241 u82 82) u104 104),(R u1 Z43 1)⟩,⟨Z1016,(R Z4766 u124 124),Z7848,Z1016⟩,⟨Z2136,(R (R Z5609 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2880,Z6552,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z318 15),Z3992,Z7347,(R u15 Z318 15)⟩,⟨(R u26 Z1290 26),(R Z4904 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2254,Z5834,Z2254,Z2254⟩,⟨Z3097,Z6708,Z3097,Z3097⟩⟩,⟨⟨Z569,Z4240,(R (R Z7518 u88 88) u110 110),Z569⟩,⟨(R Z1496 u95 95),Z5070,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2505 u104 104),Z6120,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3266 63),(R Z7052 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,(R (R (R Z4584 u36 36) u100 100) u124 124),Z7662,Z758⟩,⟨(R Z1892 u38 38),(R (R Z5274 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2670 u36 36),(R Z6336 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3551,Z7164,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7261 u82 82) u110 110),(R u65 Z115 65)⟩,⟨Z1075,Z4806,Z1075,Z1075⟩,⟨Z2152,Z5688,Z2152,Z2152⟩,⟨(R u49 Z2929 49),Z6592,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z377 u6 6),(R Z4044 u124 124),(R (R Z7407 u88 88) u110 110),(R Z377 u6 6)⟩,⟨(R u26 Z1306 26),(R Z4934 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2301,(R Z5852 u124 124),Z2301,Z2301⟩,⟨Z3177,(R Z6765 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z643,Z4344,(R Z7541 u88 88),Z643⟩,⟨Z1536,(R (R Z5128 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R Z6176 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R Z7085 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4668 u124 124),(R Z7684 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z5308 u124 124),Z1977,Z1977⟩,⟨(R u49 Z2719 49),(R Z6384 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R Z7185 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3832,(R (R Z7279 u82 82) u110 110),(R Z167 u36 36)⟩,⟨Z1135,Z4845,Z1135,Z1135⟩,⟨(R Z2184 u110 110),(R (R Z5768 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2976,Z6627,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),(R Z4108 u76 76),(R Z7472 u104 104),(R u65 Z447 65)⟩,⟨Z1376,(R Z4988 u76 76),Z1376,Z1376⟩,⟨Z2355,Z5890,Z2355,Z2355⟩,⟨Z3214,(R (R Z6799 u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z694,Z4454,(R Z7559 u88 88),Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5173,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6216 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z7107,Z3434,Z3434⟩⟩,⟨⟨Z952,Z4718,Z7721,Z952⟩,⟨Z2029,(R (R Z5465 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2782 102),(R Z6436 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3663,(R (R Z7203 u82 82) u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7229 u82 82),(R u65 Z26 65)⟩,⟨Z983,(R (R Z4749 u76 76) u124 124),Z7811,Z983⟩,⟨Z2113,(R Z5497 u124 124),Z2113,Z2113⟩,⟨Z2855,Z6524,Z2855,Z2855⟩⟩,⟨⟨(R u70 Z275 70),Z3883,(R Z7317 u88 88),(R u70 Z275 70)⟩,⟨Z1235,Z4891,Z1235,Z1235⟩,⟨Z2236,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2236,Z2236⟩,⟨(R u127 Z3061 127),Z6683,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4178,(R Z7506 u88 88),Z512⟩,⟨Z1468,(R Z5048 u76 76),Z1468,Z1468⟩,⟨Z2454,Z6019,Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R Z7040 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4564 u36 36) u100 100),Z7631,(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z5219,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6280 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3514,Z7143,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R Z7245 u82 82),(R u65 Z63 65)⟩,⟨(R Z1020 u82 82),(R (R Z4774 u36 36) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2140,(R (R Z5616 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2886,Z6560,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z334 79),Z4004,Z7360,(R u79 Z334 79)⟩,⟨(R u26 Z1294 26),(R Z4914 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2263 u36 36),Z5838,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3136 63),(R Z6734 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z580,(R Z4248 u124 124),(R (R Z7524 u88 88) u104 104),Z580⟩,⟨(R u26 (R u22 Z1505 22) 26),(R (R Z5092 u36 36) u100 100),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u49 Z2516 49),Z6139,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3272 63),(R Z7068 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4588 u36 36) u100 100),(R Z7667 u104 104),(R u15 Z763 15)⟩,⟨Z1897,Z5294,Z1897,Z1897⟩,⟨Z2680,(R Z6352 u88 88),Z2680,Z2680⟩,⟨Z3569,(R Z7169 u110 110),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7266 u82 82),(R u65 Z126 65)⟩,⟨(R u22 Z1081 22),(R Z4811 u124 124),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2156,(R Z5696 u124 124),Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6600,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4062 u76 76),Z7412,(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1311 26),(R Z4954 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2315,Z5856,Z2315,Z2315⟩,⟨Z3191,(R Z6772 u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z648 79),Z4356,(R Z7545 u88 88),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5150 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6188 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7089 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z4680,(R Z7690 u104 104),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1984,(R Z5312 u124 124),Z1984,Z1984⟩,⟨(R u113 Z2733 113),(R Z6392 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,(R Z7191 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3854,(R Z7286 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1168,(R (R Z4860 u36 36) u100 100),Z1168,Z1168⟩,⟨(R Z2188 u110 110),(R (R (R Z5772 u36 36) u100 100) u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u26 Z2984 26),(R (R Z6640 u104 104) u110 110),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z455,(R (R Z4116 u76 76) u124 124),Z7486,Z455⟩,⟨(R Z1390 u95 95),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2364,Z5959,Z2364,Z2364⟩,⟨(R Z3224 u110 110),(R Z6805 u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z703,(R Z4462 u124 124),(R (R Z7563 u88 88) u110 110),Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5177,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6224 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,Z7112,Z3452,Z3452⟩⟩,⟨⟨Z966,Z4726,(R Z7728 u110 110),Z966⟩,⟨Z2050,(R (R Z5470 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u102 Z2793 102),Z6456,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3684,(R (R Z7207 u82 82) u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R (R Z7212 u82 82) u88 88),(R u1 Z7 1)⟩,⟨Z972,(R Z4734 u76 76),(R Z7752 u104 104),Z972⟩,⟨(R (R Z2056 u36 36) u38 38),Z5484,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6476,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3866,(R Z7292 u82 82),Z194⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4865 u36 36) u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2203,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2203,Z2203⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6660 u110 110),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4130,(R (R Z7494 u88 88) u104 104),(R u26 Z475 26)⟩,⟨(R u26 Z1398 26),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2373 u38 38),(R Z5976 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3229 u110 110),Z6836,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4476 u36 36) u100 100),Z7577,(R u70 Z714 70)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5186,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2594,Z6236,Z2594,Z2594⟩,⟨Z3462,(R Z7121 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R (R Z7234 u82 82) u110 110),(R u65 Z31 65)⟩,⟨Z988,Z4756,(R Z7832 u104 104),Z988⟩,⟨Z2122,Z5503,Z2122,Z2122⟩,⟨Z2871,Z6536,Z2871,Z2871⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R Z3974 u76 76),Z7338,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1280,Z4897,Z1280,Z1280⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨Z3086,(R Z6695 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4196,(R Z7511 u88 88),(R u79 Z550 79)⟩,⟨Z1479,(R Z5053 u76 76),Z1479,Z1479⟩,⟨Z2475,(R Z6103 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3255 127),(R Z7045 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4574 u36 36) u100 100),(R Z7653 u104 104),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z5255,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,Z6308,Z2645,Z2645⟩,⟨Z3538,(R Z7156 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R (R Z7253 u82 82) u110 110),Z88⟩,⟨(R u22 Z1026 22),Z4780,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2145,(R Z5648 u124 124),Z2145,Z2145⟩,⟨(R (R Z2909 u88 88) u104 104),Z6572,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4026,(R Z7399 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1299 26),(R Z4920 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5845 u124 124),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3154 127),(R Z6752 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z589,Z4322,(R Z7530 u88 88),Z589⟩,⟨Z1510,Z5099,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z6155 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7077,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4636,(R Z7672 u104 104),(R u79 Z788 79)⟩,⟨Z1911,Z5299,Z1911,Z1911⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6371 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3578,(R (R Z7174 u82 82) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R (R Z7272 u82 82) u104 104),Z139⟩,⟨(R u22 Z1091 22),Z4834,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2171,(R (R Z5761 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u113 Z2955 113),Z6612,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7435,(R u1 Z424 1)⟩,⟨Z1362,(R Z4961 u76 76),Z1362,Z1362⟩,⟨(R Z2344 u110 110),(R Z5864 u124 124),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3199,Z6782,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),Z4422,(R (R Z7550 u88 88) u104 104),(R u79 Z660 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2543 49),(R Z6200 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R Z7094 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z940,Z4698,Z7702,Z940⟩,⟨Z2015,Z5439,Z2015,Z2015⟩,⟨(R u113 Z2745 113),Z6411,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7196 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R Z7216 u82 82),(R u65 Z19 65)⟩,⟨Z976,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7762,Z976⟩,⟨Z2096,Z5489,Z2096,Z2096⟩,⟨(R u127 Z2840 127),Z6492,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3875,(R Z7308 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u22 Z1186 22),Z4880,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2217,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2217,Z2217⟩,⟨(R (R Z3017 u90 90) u124 124),Z6668,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z503,(R (R Z4150 u36 36) u100 100),(R Z7499 u88 88),Z503⟩,⟨(R u26 Z1410 26),(R (R Z5034 u76 76) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5996,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6867 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4506 u124 124),Z7587,(R u15 Z728 15)⟩,⟨(R u102 Z1756 102),Z5191,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2598 49),Z6252,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,Z7129,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,(R Z7238 u82 82),(R u1 Z37 1)⟩,⟨Z1004,Z4763,(R Z7845 u110 110),Z1004⟩,⟨Z2133,Z5507,Z2133,Z2133⟩,⟨Z2876,Z6547,Z2876,Z2876⟩⟩,⟨⟨(R u15 Z308 15),Z3982,Z7343,(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R Z4901 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2248,Z5829,Z2248,Z2248⟩,⟨Z3094,Z6703,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4216 u36 36) u100 100),(R (R Z7515 u88 88) u104 104),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5063 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2479,Z6112,Z2479,Z2479⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7049 u82 82) u110 110),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4579 u36 36) u100 100),Z7659,(R u79 Z753 79)⟩,⟨Z1817,(R (R Z5271 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2658,Z6331,Z2658,Z2658⟩,⟨Z3543,Z7161,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R (R Z7258 u82 82) u104 104),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),Z4800,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2149,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2149,Z2149⟩,⟨(R u49 Z2920 49),Z6584,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z359,Z4036,(R Z7403 u88 88),Z359⟩,⟨(R u26 Z1303 26),(R Z4931 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z5849,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3165 127),(R Z6759 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4340,(R Z7536 u88 88),(R u15 Z621 15)⟩,⟨(R u22 Z1520 22),Z5120,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2530 113),Z6167,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R Z7082 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z811,Z4656,Z7680,Z811⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5305 u124 124),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u49 Z2705 49),(R Z6379 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3593,(R (R Z7181 u82 82) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R (R Z7276 u82 82) u104 104),Z158⟩,⟨(R u22 (R Z1101 u6 6) 22),(R (R Z4839 u36 36) u100 100),(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨Z2178,(R (R Z5765 u36 36) u100 100),Z2178,Z2178⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),Z7441,(R u65 Z440 65)⟩,⟨Z1369,(R Z4965 u76 76),Z1369,Z1369⟩,⟨Z2351,(R Z5869 u124 124),Z2351,Z2351⟩,⟨Z3208,(R Z6795 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z684,Z4440,(R Z7556 u88 88),Z684⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5168,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2547 49),(R Z6211 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,Z7104,Z3420,Z3420⟩⟩,⟨⟨Z949,Z4712,(R Z7715 u104 104),Z949⟩,⟨(R Z2025 u104 104),Z5450,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u22 Z2768 22),(R Z6424 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3649,(R Z7200 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R Z7226 u82 82),(R u65 Z23 65)⟩,⟨Z980,(R Z4746 u76 76),Z7790,Z980⟩,⟨Z2108,Z5493,Z2108,Z2108⟩,⟨(R u127 Z2849 127),Z6512,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7313 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R u22 Z1198 22),(R Z4887 u124 124),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2224,(R (R Z5785 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R Z6676 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4168,(R Z7503 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5040 u76 76) u124 124),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6012,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3245 63),(R Z7037 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4558 u36 36) u100 100),Z7626,(R u15 Z735 15)⟩,⟨Z1783,Z5216,Z1783,Z1783⟩,⟨(R u113 Z2622 113),(R Z6268 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,Z7135,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,(R Z7242 u82 82),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4767,(R Z7851 u110 110),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2137,(R (R Z5613 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2881,(R Z6555 u110 110),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z320 15),Z3998,(R Z7349 u110 110),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R Z4906 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2255,(R Z5835 u124 124),Z2255,Z2255⟩,⟨Z3124,Z6711,Z3124,Z3124⟩⟩,⟨⟨Z576,Z4242,(R Z7519 u88 88),Z576⟩,⟨(R Z1497 u95 95),(R Z5071 u124 124),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2509 49),Z6131,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7054 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4585 u36 36) u100 100),(R Z7663 u110 110),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5275 u36 36) u100 100) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2671 u36 36),Z6339,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3563,Z7165,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R Z7263 u82 82),(R u65 Z116 65)⟩,⟨(R u22 Z1077 22),Z4808,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2153,Z5689,Z2153,Z2153⟩,⟨(R u49 Z2930 49),Z6595,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z378,Z4046,(R Z7408 u88 88),Z378⟩,⟨(R u26 Z1307 26),(R (R Z4935 u76 76) u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2302,Z5853,Z2302,Z2302⟩,⟨Z3183,Z6767,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R (R Z7542 u88 88) u110 110),(R u79 Z645 79)⟩,⟨(R u96 Z1542 96),Z5131,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2534 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7086 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4672,Z7685,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z5309,Z1978,Z1978⟩,⟨(R u113 Z2727 113),(R (R Z6387 u88 88) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,(R Z7186 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z173,Z3842,(R Z7282 u82 82),Z173⟩,⟨Z1153,Z4846,Z1153,Z1153⟩,⟨(R Z2185 u110 110),(R (R Z5769 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2977,Z6628,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R Z4110 u76 76),Z7481,(R u65 Z449 65)⟩,⟨Z1382,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1382,Z1382⟩,⟨Z2358,Z5918,Z2358,Z2358⟩,⟨Z3216,(R Z6801 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z695 u6 6),Z4456,(R Z7560 u88 88),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5174,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,Z7109,Z3437,Z3437⟩⟩,⟨⟨Z960,Z4720,Z7722,Z960⟩,⟨Z2038,(R (R Z5466 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u102 Z2787 102),Z6440,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3665,(R (R Z7204 u82 82) u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R Z7230 u82 82),(R u65 Z27 65)⟩,⟨Z984,(R Z4750 u76 76),Z7817,Z984⟩,⟨Z2115,Z5499,Z2115,Z2115⟩,⟨Z2859,Z6525,Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3884,(R Z7318 u88 88),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u26 Z1236 26),(R Z4892 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2237,Z5818,Z2237,Z2237⟩,⟨(R u127 Z3062 127),Z6684,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4180,(R Z7507 u88 88),(R u15 Z518 15)⟩,⟨Z1469,(R (R Z5049 u76 76) u124 124),Z1469,Z1469⟩,⟨Z2465,Z6020,Z2465,Z2465⟩,⟨(R u127 Z3250 127),(R Z7041 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4566 u36 36) u100 100),Z7632,(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R Z5220 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),Z6284,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,Z7144,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7246 u82 82),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),Z4776,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2141,Z5634,Z2141,Z2141⟩,⟨Z2896,Z6563,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4010 u36 36) u100 100),(R Z7381 u104 104),(R u79 Z335 79)⟩,⟨(R u26 Z1295 26),(R Z4916 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2264 u36 36),Z5839,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3140 63),Z6746,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z581,Z4250,(R Z7526 u88 88),Z581⟩,⟨(R u26 Z1506 26),Z5094,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2517 49),Z6140,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),Z7070,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4624,(R Z7668 u104 104),(R u15 Z765 15)⟩,⟨(R u102 Z1899 102),Z5295,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2686,(R Z6360 u88 88),Z2686,Z2686⟩,⟨Z3570,Z7170,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R Z7267 u82 82),(R u65 Z127 65)⟩,⟨(R u22 Z1083 22),Z4812,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2164,(R Z5700 u124 124),Z2164,Z2164⟩,⟨(R u113 Z2946 113),(R Z6604 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,(R Z4064 u76 76),Z7421,Z406⟩,⟨(R u26 Z1312 26),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨Z3194,Z6774,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4362 u124 124),(R (R Z7546 u88 88) u104 104),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5151 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6192 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3353,(R Z7090 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u26 (R u22 Z881 22) 26),Z4684,Z7694,(R u26 (R u22 Z881 22) 26)⟩,⟨Z1989,(R (R Z5433 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u113 Z2738 113),(R Z6395 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7192 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3858,(R (R Z7288 u82 82) u110 110),(R Z190 u100 100)⟩,⟨Z1171,(R (R Z4861 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2189,(R (R Z5773 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2986,(R Z6644 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z459,(R Z4118 u76 76),Z7488,Z459⟩,⟨(R Z1392 u95 95),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2367,(R Z5963 u82 82),Z2367,Z2367⟩,⟨Z3225,Z6826,Z3225,Z3225⟩⟩,⟨⟨(R u70 Z705 70),(R Z4464 u124 124),(R Z7564 u88 88),(R u70 Z705 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5180,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6227 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,Z7113,Z3454,Z3454⟩⟩,⟨⟨Z967,Z4728,(R Z7729 u110 110),Z967⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5471 u36 36) u100 100) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z6460,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3686,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32838 ok32838)
