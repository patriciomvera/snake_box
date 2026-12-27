import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 1044957722250641476) (lf 57349)) (node (lf 1319067) (lf 113262784528460) (lf 828760191729549348) (lf 1319067)) (node (lf 1153027620231119008) (lf 102266795671606) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 122605479125012) (lf 1925283) (lf 1925283))) (node (node (lf 40133852274697) (lf 3277139) (lf 630578718649188360) (lf 40133852274697)) (node (lf 102816082665643) (lf 79170474967056) (lf 990885382684377130) (lf 102816082665643)) (node (lf 15638012041) (lf 16643981408) (lf 15638012041) (lf 15638012041)) (node (lf 138554170441900) (lf 891817738975625228) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 11745222795) (lf 107212047581200) (lf 76969840771084) (lf 11745222795)) (node (lf 33538661834789) (lf 117653516156952) (lf 107759924707388) (lf 33538661834789)) (node (lf 51132995625029) (lf 7084387492795500675124) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 108858027065380) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 13826023502) (lf 81371645378580) (lf 12282159239)) (node (lf 105565532897460) (lf 9298023790048298139676) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956382669815962) (lf 900825485033406528) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 118760075051058) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204359) (lf 3359031) (lf 108864469893190) (lf 1204359)) (node (lf 2214830105) (lf 13087014996) (lf 120952453562404) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 12483035194) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 122604673597448) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033271307) (lf 3277149) (lf 828737101985251336) (lf 5033271307)) (node (lf 11611234445) (lf 11677319192) (lf 990889780730888242) (lf 11611234445)) (node (lf 1053962173398212802) (lf 7084387488397454164012) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 1044957718492545036) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 107212048171024) (lf 7748398199865981878284) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 94568469331996) (lf 14496464956) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 900818887158333492) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 7785406500) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 16644333688) (lf 7453313349478921994260) (lf 3959660571)) (node (lf 138001260044443) (lf 963856088607408156) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555702301) (lf 981890279399964736) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050817) (lf 909828286174543928) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 118761350226002) (lf 2483200005)) (node (lf 319523) (lf 774698303697911824) (lf 111058459639844) (lf 319523)) (node (lf 127008023060679) (lf 117661166649416) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 909801897895477256) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42332338626571) (lf 3342697) (lf 972878683709046792) (lf 42332338626571)) (node (lf 11745468561) (lf 864785690750451736) (lf 909828284765143096) (lf 11745468561)) (node (lf 12322920488879339913230) (lf 900814489917128748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 891817739512496148) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 878300893853155356) (lf 828739305035202572) (lf 12013723795)) (node (lf 101717107957927) (lf 7379472334386467536924) (lf 8560280149878373056580) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 963869282746941492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084829) (lf 1004418176765280294) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129505521677) (lf 963877534721294388) (lf 972885281584218132) (lf 51129505521677)) (node (lf 35738221977645) (lf 117659287601196) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 113257214492748) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 108864469516348) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3162443) (lf 127558315868264) (lf 4764917767)) (node (lf 100617059360903) (lf 119856431841296) (lf 118758396362790) (lf 100617059360903)) (node (lf 13490512069) (lf 138552290541646) (lf 13490512069) (lf 13490512069)) (node (lf 7449960491) (lf 122604942032908) (lf 7449960491) (lf 7449960491))) (node (node (lf 702640716170477700) (lf 3424633) (lf 972888579313844232) (lf 702640716170477700)) (node (lf 102816619602099) (lf 1116991671687872536) (lf 972888582535069752) (lf 102816619602099)) (node (lf 50033618231379) (lf 810743596881182766) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 122605479559188) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 11543273516) (lf 8560181039900245147660) (lf 99516339626117)) (node (lf 35737953558581) (lf 810733702350274588) (lf 8560280157574954451026) (lf 35737953558581)) (node (lf 50033349713947) (lf 7379562422871689527354) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 909832139498405930) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 107214598307894) (lf 990873289667346452) (lf 121506572181645)) (node (lf 516155) (lf 11677859886) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1135020364117442638) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 14966227004) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548869) (lf 3162411) (lf 909835989198389318) (lf 548869)) (node (lf 1826977) (lf 10939531340) (lf 990889780730806308) (lf 1826977)) (node (lf 680003) (lf 113261912113206) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 122609103093823) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143287027277830) (lf 3359063) (lf 8559919828922833928200) (lf 9740205143287027277830)) (node (lf 6862972516324592599178) (lf 981863890047156240) (lf 972885283060613162) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 138555109113976) (lf 50033081294923) (lf 50033081294923)) (node (lf 16913301676) (lf 909804096918732812) (lf 16913301676) (lf 16913301676))) (node (node (lf 13892968591) (lf 13087408144) (lf 118756651335692) (lf 13892968591)) (node (lf 64324987412517) (lf 136347495530520) (lf 990900775847247932) (lf 64324987412517)) (node (lf 46734814781461) (lf 837768494254080052) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 122609103093796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 14362894422) (lf 972868788909555732) (lf 13745439023113)) (node (lf 136352328261814) (lf 85767544733724) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057755) (lf 105560633081920) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 1044957721042681906) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3522871) (lf 1004418179181199434) (lf 1597579)) (node (lf 2214797329) (lf 117660831187030) (lf 909834881834975268) (lf 2214797329)) (node (lf 1026930679425286276) (lf 109964048269376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 860288693024784392) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3440993) (lf 118756382900232) (lf 9597722763)) (node (lf 61026049810471) (lf 12885426200) (lf 8560181060790966075442) (lf 61026049810471)) (node (lf 8634058124478159274122) (lf 837764095133827116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713640) (lf 105013292859412) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1204243) (lf 1335320) (lf 765688910251900940) (lf 1204243)) (node (lf 101167217918100) (lf 105563585773596) (lf 8117459212916736180292) (lf 101167217918100)) (node (lf 12618104422856248573974) (lf 981883680853688372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 1004400584578973734) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 878301994572759086) (lf 8560117993903508357140) (lf 10537361547)) (node (lf 1126004372998013082) (lf 1116978477548699676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718556701) (lf 1135012667535917120) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 118759604346936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 990907373118521426) (lf 10000343173)) (node (lf 1400995) (lf 6641530507245635469328) (lf 120960775323684) (lf 1400995)) (node (lf 118211393151111) (lf 138551887888456) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040712) (lf 122610043125768) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217707533) (lf 3441009) (lf 891787497708158984) (lf 42334217707533)) (node (lf 12886327468) (lf 94564442800152) (lf 1044936275599523896) (lf 12886327468)) (node (lf 16040714439) (lf 94565516804140) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 1004413777510744084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 118756651532300) (lf 14161436819)) (node (lf 135802102669479) (lf 774704904257503260) (lf 8117513257211776352326) (lf 135802102669479)) (node (lf 136354006221000) (lf 98963563479092) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227619420) (lf 1004423674323501094) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51131384569869) (lf 98966986162228) (lf 972886381095862292) (lf 51131384569869)) (node (lf 68723839311917) (lf 136350985551916) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827035) (lf 7516880972) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 115455096930364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 1044956066809110620) (lf 11208302727)) (node (lf 1035927981531652258) (lf 138548129792016) (lf 882796794214907942) (lf 1035927981531652258)) (node (lf 15638012103) (lf 917588) (lf 15638012103) (lf 15638012103)) (node (lf 1958123) (lf 765688908842614796) (lf 1958123) (lf 1958123))) (node (node (lf 774704907479523460) (lf 3219847) (lf 1044953869933412360) (lf 774704907479523460)) (node (lf 133603213615283) (lf 100063074762776) (lf 8117513249515194957880) (lf 133603213615283)) (node (lf 102158438020456222141603906) (lf 837765195719196718) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 122606955348004) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966046916740) (lf 12080930868) (lf 8117513225325939146764) (lf 98966046916740)) (node (lf 66524816023607) (lf 7600896313666168111132) (lf 127557845287016) (lf 66524816023607)) (node (lf 138003542139091) (lf 864793389479493690) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 1004423674591936554) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084556) (lf 107214866579514) (lf 91263491948580) (lf 990879889489084556)) (node (lf 1564859) (lf 102266661453876) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 1117012562409111636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 909834889686761540) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 945864779774967878) (lf 286739)) (node (lf 1826971) (lf 113262784577614) (lf 118759604289572) (lf 1826971)) (node (lf 1728707) (lf 12214730806) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 127558314950719) (lf 7047258149) (lf 7047258149))) (node (node (lf 900799099506311300) (lf 3490135) (lf 7231790284410349322248) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 810733698323546136) (lf 1044953872215113770) (lf 8633913991695749628042)) (node (lf 50032947060747) (lf 6862999537914772619308) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 1004418175020449804) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224988445433233416) (lf 878301992559493136) (lf 6272640659568023879692) (lf 1224988445433233416)) (node (lf 64325524332597) (lf 1117005965339246616) (lf 1044946171204288572) (lf 64325524332597)) (node (lf 64327672045589) (lf 7600923348458071916596) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956054201) (lf 14497079332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330320810210796666888) (lf 1335392) (lf 765693308298412052) (lf 10330320810210796666888)) (node (lf 33539064422427) (lf 1134992876326453276) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398294557) (lf 9298086860234290741312) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 122607492825138) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3522875) (lf 990902975072010314) (lf 1089541)) (node (lf 6509830161) (lf 10939662432) (lf 1044942872669356068) (lf 6509830161)) (node (lf 47834057990151) (lf 117660629778496) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 122604673794056) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3539297) (lf 7231889363602151653384) (lf 11476787339)) (node (lf 11745452175) (lf 688152) (lf 972892980178993202) (lf 11745452175)) (node (lf 51132458639373) (lf 864785691555921964) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 1004400583371014164) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 10939367448) (lf 828739301277106188) (lf 5570224147)) (node (lf 31339772796967) (lf 119857237147676) (lf 8560199085085080240196) (lf 31339772796967)) (node (lf 135804250415303) (lf 927840484922605620) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 122606687060006) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 107214061338670) (lf 909808493555843092) (lf 14698111123)) (node (lf 35738222026781) (lf 98967589650476) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 981894675969966152) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 1044940129259290680) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 115461539659858) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 702640713149677584) (lf 120954064437284) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 786508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 1044909887320743944) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 990866690986704904) (lf 81000833945388945089052676)) (node (lf 12886311056) (lf 819754091852234776) (lf 7748515317645549535288) (lf 12886311056)) (node (lf 13893181585) (lf 963864884700430380) (lf 13893181585) (lf 13893181585)) (node (lf 112434676557187077582389332) (lf 118760074805268) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 7305793435686459179020) (lf 29139004497941)) (node (lf 135801968418967) (lf 7600842270470639566876) (lf 972892981789605962) (lf 135801968418967)) (node (lf 136354006221000) (lf 864791189650931766) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025498824769596) (lf 122606687518758) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 909808496374530068) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 102266258800686) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457348640) (lf 117654187327564) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375377) (lf 14967046204) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 122610311397468) (lf 11208417415)) (node (lf 1400875) (lf 7084360451406527102992) (lf 828755793951522858) (lf 1400875)) (node (lf 14564270277) (lf 14362083414) (lf 14564270277) (lf 14564270277)) (node (lf 16040943819) (lf 828739303625916428) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3359103) (lf 666609713080860684) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 927847081589604376) (lf 118759604781112) (lf 8929043885775664726162)) (node (lf 133605361377491) (lf 7084369478396991160372) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 101161445556260) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910035) (lf 12483584058) (lf 118756651991052) (lf 1677910035)) (node (lf 66524279119897) (lf 9150422815860589019164) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855819) (lf 900822186498523194) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 860288695843356722) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 102265520914490) (lf 828755793682972708) (lf 270359)) (node (lf 70922862567481) (lf 113261777895476) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876163) (lf 981902372954128470) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1004418178778546244) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 990900776048754758) (lf 1204357)) (node (lf 1564815) (lf 113262784806990) (lf 107756703416356) (lf 1564815)) (node (lf 97926681115943860034904130) (lf 109963645616186) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908965) (lf 860268901815189512) (lf 1908965) (lf 1908965))) (node (node (lf 109960827576452) (lf 3473755) (lf 8117233999950018412552) (lf 109960827576452)) (node (lf 33538124898317) (lf 85767544340504) (lf 828760195756130354) (lf 33538124898317)) (node (lf 99740291179273090748661770) (lf 810742498443296812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 990868890211549196) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956877) (lf 107212048007184) (lf 6789167508031340363788) (lf 9731956877)) (node (lf 33538661720085) (lf 138546787287064) (lf 1044950569250865212) (lf 33538661720085)) (node (lf 12544308438262509879316) (lf 864790090944610356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315055288) (lf 127556167467044) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10330428900450345582600) (lf 1335408) (lf 7748434233061047418900) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 85768350105628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767885) (lf 1116998268757901376) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969249) (lf 882806688410271800) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1044957722653294666) (lf 4630585349)) (node (lf 12953329809) (lf 136350381572208) (lf 108859436351524) (lf 12953329809)) (node (lf 98531217821732469624815622) (lf 136352327729216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 891817738707189768) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3342691) (lf 801715508247674888) (lf 13624500363)) (node (lf 16040452239) (lf 917528) (lf 990889782341763122) (lf 16040452239)) (node (lf 1695823) (lf 864785693971841068) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 122605479100436) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 13087146008) (lf 7748461250260765179916) (lf 10134659219)) (node (lf 65424633258023) (lf 138548935098396) (lf 945863681672626244) (lf 65424633258023)) (node (lf 118211661586583) (lf 981883680853753908) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 1004411579695415334) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 107214061568046) (lf 1044916484390223892) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 109962706092076) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944732) (lf 963880277863219272) (lf 138553297944732) (lf 138553297944732)) (node (lf 3350935) (lf 122607895478328) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 120960775348316) (lf 1543577607)) (node (lf 30239724199943) (lf 102264245534736) (lf 801732000922091558) (lf 30239724199943)) (node (lf 57729259987013) (lf 13825114190) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093896) (lf 860268902083624972) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293049483) (lf 3309941) (lf 8117450172732132589576) (lf 95118293049483)) (node (lf 63225878470707) (lf 98961684070424) (lf 882806689819557944) (lf 63225878470707)) (node (lf 1687696) (lf 7084360467899201519662) (lf 1687696) (lf 1687696)) (node (lf 112434676543674628493180980) (lf 1004423673115541524) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83417800140907063963435012) (lf 89620667564060) (lf 8117450174931155845132) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 7379508363183486566428) (lf 118760812740682) (lf 9076653869361651925142)) (node (lf 51133398278171) (lf 9150449851752004452406) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056891) (lf 882798991828877354) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230797) (lf 107214598209590) (lf 945837293393559572) (lf 121506572230797)) (node (lf 95509714816837451367415836) (lf 113261375242286) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 843877) (lf 138546787385420) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 127550328922172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3490127) (lf 5460866824533992112136) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 810727105280507920) (lf 8560118005998136262698) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 14630518874) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772246187) (lf 122604942229516) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3473791) (lf 972858892767887372) (lf 9731956875)) (node (lf 33538930286643) (lf 105559559241752) (lf 909834881834975292) (lf 33538930286643)) (node (lf 981902380672499858) (lf 819754094670823476) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 107764957872164) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 13087801408) (lf 81367887282196) (lf 5838659603)) (node (lf 106115288719541) (lf 864776895999770652) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675210) (lf 102261024522298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 1004410480989077554) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 105564055633984) (lf 118758664650788) (lf 221199)) (node (lf 11806492703664705601568) (lf 12080382004) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 136347495825504) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 990899676537126980) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 107764958265412) (lf 90117)) (node (lf 1319063) (lf 13086916684) (lf 97860561813540) (lf 1319063)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 122608700391487) (lf 1990851) (lf 1990851))) (node (node (lf 9739988966106397196292) (lf 3293523) (lf 7231754255613330292744) (lf 9739988966106397196292)) (node (lf 102815948431499) (lf 963849490866470928) (lf 1044928579018129450) (lf 102815948431499)) (node (lf 128107668906121) (lf 16912449632) (lf 128107668906121) (lf 128107668906121)) (node (lf 15705342124) (lf 891789698409218060) (lf 15705342124) (lf 15705342124))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 882782497342259212) (lf 13892706443)) (node (lf 33538661834773) (lf 119852807847960) (lf 909835981346619452) (lf 33538661834773)) (node (lf 64327672045651) (lf 837768491838160948) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259417144) (lf 122608834625572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642887) (lf 1597524) (lf 747678906030800916) (lf 14429642887)) (node (lf 1116998273120780468) (lf 900805692481929244) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810525) (lf 105558754033728) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 122610043469874) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3424567) (lf 108859436556358) (lf 1597575)) (node (lf 2214830097) (lf 13087146068) (lf 127550328635428) (lf 2214830097)) (node (lf 125357748953282) (lf 12483166266) (lf 125357748953282) (lf 125357748953282)) (node (lf 7986815079) (lf 860278797419986952) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3318163) (lf 74770817515528) (lf 2885804043)) (node (lf 1417357) (lf 12080021528) (lf 97864319991858) (lf 1417357)) (node (lf 981897982089117834) (lf 7379535393577343860780) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1076488969238724782) (lf 105012756643852) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187981) (lf 89619862257680) (lf 972870987395973132) (lf 1187981)) (node (lf 101716973740181) (lf 95667980976156) (lf 1044956066809086012) (lf 101716973740181)) (node (lf 12618104422856248672326) (lf 900818887963639860) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 14966226980) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 16644595832) (lf 7748461254658811691028) (lf 6107144219)) (node (lf 855786745484361882) (lf 981870487116922908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057693) (lf 9298140903429819285568) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018049) (lf 1004413779926663224) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 118761349439570) (lf 4630683653)) (node (lf 352291) (lf 79169937670160) (lf 118761349333028) (lf 352291)) (node (lf 118210990497927) (lf 13422559304) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500755017) (lf 1004413776705437704) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 15944059559941) (lf 3285391) (lf 8117396129536604045320) (lf 15944059559941)) (node (lf 12953444497) (lf 900814488306286616) (lf 945857082320977976) (lf 12953444497)) (node (lf 13893198023) (lf 900814490990870572) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 891794096455729172) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 882782497342455820) (lf 14161207443)) (node (lf 101717107957911) (lf 774704902915325980) (lf 990899677946413124) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 963869283820683316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558109) (lf 118760074952742) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 33537050976269) (lf 981891933230809140) (lf 8117450179329202356244) (lf 33537050976269)) (node (lf 35738221977629) (lf 119858310889516) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 117653516222540) (lf 778331) (lf 778331)) (node (lf 3260681) (lf 122608834625596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 14497079412) (lf 4765048839)) (node (lf 127005875364007) (lf 9664462864) (lf 990883183661121574) (lf 127005875364007)) (node (lf 119310502125765) (lf 14362001492) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266891) (lf 860278797688422412) (lf 8255266891) (lf 8255266891))) (node (node (lf 774698310208405636) (lf 3449251) (lf 972892977360420872) (lf 774698310208405636)) (node (lf 100617462112403) (lf 864791188308672536) (lf 8117477220718175928376) (lf 100617462112403)) (node (lf 63227757764691) (lf 810743597954924590) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986667575) (lf 105014500835364) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 13087637548) (lf 972888579582279692) (lf 810733704834072708)) (node (lf 31339772813337) (lf 9297969746852769595420) (lf 990907374527807570) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 864793388137316410) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 909820589593149482) (lf 1007727) (lf 1007727))) (node (node (lf 720662262378037388) (lf 100066497790006) (lf 1044916485195890708) (lf 720662262378037388)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 876579) (lf 981902372551442516) (lf 876579) (lf 876579)) (node (lf 3490073) (lf 891820491177246788) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3244331) (lf 909835982755938374) (lf 90119)) (node (lf 1269911) (lf 13087014988) (lf 97864319909924) (lf 1269911)) (node (lf 1614019) (lf 12214501430) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 122609640030271) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143287027277828) (lf 3408215) (lf 666607514057605128) (lf 9740205143287027277828)) (node (lf 8633913991695816810658) (lf 9298140877041540218896) (lf 8560172049193664806954) (lf 8633913991695816810658)) (node (lf 58829174317131) (lf 7379481350381815316524) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 1004413776973873164) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 878297594512916496) (lf 990868890009763852) (lf 1187857)) (node (lf 64324987412501) (lf 113255335444504) (lf 1044943972181000252) (lf 64324987412501)) (node (lf 64327135158293) (lf 9297996781644673400884) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775325369) (lf 115461539381284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31337759301653) (lf 14631067738) (lf 747678909788897300) (lf 31337759301653)) (node (lf 136352328261812) (lf 981870486714155036) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332555816989) (lf 1116998268757835840) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 97864320016434) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3211577) (lf 118760813355082) (lf 1335443)) (node (lf 4362346521) (lf 117660831318102) (lf 945863679390810148) (lf 4362346521)) (node (lf 125357547602052) (lf 12885524544) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 828737104602660872) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3473761) (lf 990866690986508296) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 13422362648) (lf 891810590539431986) (lf 11142328850567594852366)) (node (lf 51132458688581) (lf 837764096207568940) (lf 51132458688581) (lf 51132458688581)) (node (lf 202318730371182) (lf 122605478903828) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 3422724115) (lf 1597464) (lf 6789203536828359393292) (lf 3422724115)) (node (lf 12148162708) (lf 109961632350236) (lf 891820486144081988) (lf 12148162708)) (node (lf 119311441748167) (lf 98962489573428) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599027) (lf 860288695038050342) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 878304193596047406) (lf 828743703081713684) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 1134992876326617116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718491165) (lf 1116998268758130752) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 118760075100216) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1004423677276291154) (lf 13221568645)) (node (lf 1466531) (lf 6715317483540607893520) (lf 127557845188644) (lf 1466531)) (node (lf 127007486173319) (lf 688204) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196222757368004680) (lf 990866691188293640) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217674757) (lf 3457393) (lf 909801896486076424) (lf 42334217674757)) (node (lf 11678351504) (lf 1116987273641295896) (lf 101162854875192) (lf 11678351504)) (node (lf 13893165199) (lf 1116987273641558060) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 945860935041040404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 89620667269148) (lf 990868890009960460) (lf 1220629)) (node (lf 135802102669463) (lf 774704905331245084) (lf 1044953874094161990) (lf 135802102669463)) (node (lf 14564376776) (lf 1135006070466150452) (lf 14564376776) (lf 14564376776)) (node (lf 14020102025499227619388) (lf 1044940128051331110) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127537679366701088780) (lf 1135014320561684532) (lf 8560181044298291658772) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 138550008840236) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 136347495596108) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 122609640030268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 1044957723861254236) (lf 13355786375)) (node (lf 1035923583015338118) (lf 7379472327789397770256) (lf 945847188998209574) (lf 1035923583015338118)) (node (lf 13490512009) (lf 16643981396) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 860285394758287372) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 3391869) (lf 118756383555592) (lf 1171471)) (node (lf 133603213631667) (lf 1116992771199516696) (lf 945857084602859576) (lf 133603213631667)) (node (lf 102157552558725185994768402) (lf 95665028431918) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 105015306240036) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 13087703092) (lf 945832895347048460) (lf 810733704834072708)) (node (lf 66524279136281) (lf 837755298235498524) (lf 1044956067614490716) (lf 66524279136281)) (node (lf 121510733439131) (lf 864793390553235514) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 1044940128319766570) (lf 2105595) (lf 2105595))) (node (node (lf 990878240020267148) (lf 927848738104918074) (lf 882796790993436708) (lf 990878240020267148)) (node (lf 1564855) (lf 105565196386356) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 136347495694420) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 909834883244310596) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 1004418178912763974) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 963883583041880142) (lf 990893079265738788) (lf 1237135)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 860264503768612872) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 3359067) (lf 7305577260705321746440) (lf 900799099506311300)) (node (lf 1417261) (lf 864776894657298456) (lf 118758665257002) (lf 1417261)) (node (lf 58829979639883) (lf 7084360466799689891884) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 118760074739724) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784716) (lf 837759150552727568) (lf 6789149493632830849036) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 119852807913496) (lf 111058459639868) (lf 31339638464533)) (node (lf 64327135043605) (lf 864790090139303988) (lf 64327135043605) (lf 64327135043605)) (node (lf 136904835801273) (lf 14967046180) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330428900450345598996) (lf 786499) (lf 6789203541226405904404) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 7896134290838605381660) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605901) (lf 963875879145603136) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 101161445589048) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3178813) (lf 1004423676739420234) (lf 872488965)) (node (lf 6510092321) (lf 13087146080) (lf 107759924707364) (lf 6510092321)) (node (lf 98531217821735768226848834) (lf 119859653066816) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 882810539452432392) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3162467) (lf 7305676339897124077576) (lf 13624270987)) (node (lf 16040452267) (lf 14362001432) (lf 945853786067976242) (lf 16040452267)) (node (lf 1495245658989871172) (lf 7600923344060025405484) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 7852679251) (lf 860288693830090772) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 13086851096) (lf 7231952416195958210572) (lf 3422773267)) (node (lf 31339772698647) (lf 10469769244) (lf 972892981386952772) (lf 31339772698647)) (node (lf 119311441649815) (lf 8043708256622689763380) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 882810541465698342) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 945837291111677972) (lf 12550627467)) (node (lf 68723839311931) (lf 100067101294636) (lf 68723839311931) (lf 68723839311931)) (node (lf 16913244378) (lf 109957605851208) (lf 16913244378) (lf 16913244378)) (node (lf 3293443) (lf 1044936275599810616) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882786900221427845) (lf 3342661) (lf 115456506323026) (lf 882786900221427845)) (node (lf 10773348927598900822020) (lf 94567664025616) (lf 127551134302244) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 917580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136355080093924) (lf 105012488208392) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 1044909887320457224) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 864790088797028376) (lf 972885284000137272) (lf 1466419)) (node (lf 1687752) (lf 981879283209945132) (lf 1687752) (lf 1687752)) (node (lf 112434676557187077582389300) (lf 118757188689940) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46731190542357) (lf 981891931620196380) (lf 7453367388276404027404) (lf 46731190542357)) (node (lf 135801968320663) (lf 6715425576528734748700) (lf 8117513259410799607882) (lf 135801968320663)) (node (lf 16644776136) (lf 7896071254737473241142) (lf 16644776136) (lf 16644776136)) (node (lf 16980599005) (lf 828755796300333098) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736230924) (lf 100066497495094) (lf 972892978165727252) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 105564793733166) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695200) (lf 119853210615884) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 120959097602108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 127556167565416) (lf 13355901063)) (node (lf 32438747504683) (lf 810727102864588816) (lf 7231952432688632627242) (lf 32438747504683)) (node (lf 15638012101) (lf 14362214486) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 1004403881369075724) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3383707) (lf 6789068428839538032652) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 105558753935384) (lf 8560280143281303289912) (lf 8929061900174174208146)) (node (lf 120410953375891) (lf 819754093328646196) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 122607894986788) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 13087752250) (lf 8560280119092047478796) (lf 1677910023)) (node (lf 66524816023577) (lf 9297996768450533867548) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 102261024456762) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 105015306321970) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 107214866743354) (lf 93462515236900) (lf 270351)) (node (lf 11806208975238779568160) (lf 12080283700) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 119854284406874) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 118760410701892) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1004423676470984774) (lf 1335429)) (node (lf 1826959) (lf 117660831105108) (lf 111055640952868) (lf 1826959)) (node (lf 97926090784102505085681668) (lf 12482871354) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 1004384089891045384) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3490139) (lf 8559955857719852957704) (lf 1138699)) (node (lf 33538124849165) (lf 981870486713761816) (lf 882803388063383602) (lf 33538124849165)) (node (lf 99740291233316286277107722) (lf 9297969755648862617644) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 1004423672578670604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187983) (lf 107212048072720) (lf 765688906493804556) (lf 1187983)) (node (lf 64325524299813) (lf 981902372551442456) (lf 115456506216508) (lf 64325524299813)) (node (lf 12544308438262509764628) (lf 864790092018352180) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1121531562716496056) (lf 127550328922148) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269787) (lf 917571) (lf 801722105317441556) (lf 1269787)) (node (lf 102816351084699) (lf 85769423847452) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 1135012667535818816) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969217) (lf 1004410481391730744) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 111063493148746) (lf 1409392645)) (node (lf 105563922071696) (lf 136352529055856) (lf 945866977925742628) (lf 105563922071696)) (node (lf 118211393167559) (lf 138551351017536) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 891787499385962504) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 828737102253850632) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 16643981336) (lf 1044932977870307378) (lf 131403384938639)) (node (lf 61028197556295) (lf 9150449846254446313516) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 882810540257738772) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 10940022812) (lf 972878683977482252) (lf 10403094675)) (node (lf 65424633258007) (lf 6641602571436743295004) (lf 990910678431400004) (lf 65424633258007)) (node (lf 135804116066455) (lf 98962489638964) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 909832139229970470) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 878301994975412276) (lf 81371645575188) (lf 1286173)) (node (lf 33539064438813) (lf 11543347244) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553297944732) (lf 1117002666804510792) (lf 138553297944732) (lf 138553297944732)) (node (lf 3482023) (lf 107764957872188) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 122610312216668) (lf 2617319431)) (node (lf 56628540203047) (lf 105562780467216) (lf 7231952430489609371686) (lf 56628540203047)) (node (lf 40136939708425) (lf 117661569302606) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080077512) (lf 1004384090159480844) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 86321394720901) (lf 3342709) (lf 882780301540491272) (lf 86321394720901)) (node (lf 92487031319406406334308386) (lf 981883680853491736) (lf 972886383511781432) (lf 92487031319406406334308386)) (node (lf 13826064528) (lf 810743595539005486) (lf 13826064528) (lf 13826064528)) (node (lf 112434676557187076642734132) (lf 1044916484390510612) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840614172431630340) (lf 107212853608476) (lf 8560172032700990390284) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 810733699934355484) (lf 8560280153176907939914) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 9150512902146787754038) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 1004410480452206634) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 963877534855512118) (lf 990910675210174484) (lf 88521223348365)) (node (lf 95509714830349899516968988) (lf 11677630510) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 942181) (lf 113256140800078) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 127558314950716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 630578717038575624) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 9297969740255699828752) (lf 828755797709619242) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 14630649946) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980467885) (lf 882810539720867852) (lf 16980467885) (lf 16980467885))) (node (node (lf 9731956871) (lf 3506559) (lf 666609718449569804) (lf 9731956871)) (node (lf 31339638579237) (lf 105560632983576) (lf 118760409694268) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 819754095744565300) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 107758515421220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 13423370312) (lf 882786895388770324) (lf 5838921751)) (node (lf 136901614297269) (lf 864776896805077020) (lf 136901614297269) (lf 136901614297269)) (node (lf 8191345281055680184474) (lf 1135009369000935482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 891817741525762098) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 105564055797824) (lf 990885382684229668) (lf 188431)) (node (lf 11806492703664705568800) (lf 12080513076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 138546787516512) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1004423676336767044) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 107759924928580) (lf 155653)) (node (lf 1319055) (lf 117660831105100) (lf 882803388063301668) (lf 1319055)) (node (lf 581699) (lf 109963377180726) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 107764958093380) (lf 1990819) (lf 1990819))) (node (node (lf 9740205138888510980100) (lf 3424597) (lf 7305541231908302716936) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 79171280273424) (lf 93466273480746) (lf 129205167038635)) (node (lf 8560262138234951729288) (lf 16643981424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16913350828) (lf 1004411577950584844) (lf 16913350828) (lf 16913350828))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 909804095509135372) (lf 11745222791)) (node (lf 64325524299827) (lf 6443073560) (lf 945864778902454332) (lf 64325524299827)) (node (lf 51132995624981) (lf 837768492375031860) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710125199416) (lf 111063492804644) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429905047) (lf 14362001443) (lf 7231871355800711905300) (lf 14429905047)) (node (lf 1116998273120780468) (lf 900805693018800156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332555817045) (lf 981890277923455040) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958079) (lf 1004423675128807474) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3473719) (lf 122608835002438) (lf 1204363)) (node (lf 4362346525) (lf 138551552344148) (lf 7785119780) (lf 4362346525)) (node (lf 109964384813188) (lf 136351925076026) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274567) (lf 1004393985495842824) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033287691) (lf 3375457) (lf 882780298319003656) (lf 5033287691)) (node (lf 1433647) (lf 12214255640) (lf 972885283597484082) (lf 1433647)) (node (lf 1053955576127045770) (lf 7600896322462261133356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723048) (lf 76973599350796) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187977) (lf 107212048302096) (lf 8117333081340843999244) (lf 1187977)) (node (lf 101167217918100) (lf 98966515908636) (lf 120954064437308) (lf 101167217918100)) (node (lf 12617996332616565440534) (lf 98961684267060) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 860280998456541222) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 16913031292) (lf 972878684514353172) (lf 6107389979)) (node (lf 1126004372998078634) (lf 9298140883638609985564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718556749) (lf 105560633245760) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304157634752) (lf 945860937456959544) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 122610043732050) (lf 4630814725)) (node (lf 417827) (lf 79171279847440) (lf 990907372917112868) (lf 417827)) (node (lf 127007083520135) (lf 13422690376) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642341) (lf 945860934235734024) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957921293) (lf 3375473) (lf 8560117987306438590472) (lf 24740957921293)) (node (lf 12953428113) (lf 94563100622872) (lf 118759604322360) (lf 12953428113)) (node (lf 16040714443) (lf 94563637755948) (lf 16040714443) (lf 16040714443)) (node (lf 1126035163082014898) (lf 1004411578487455764) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 909804095509331980) (lf 12013756563)) (node (lf 135802102669491) (lf 7600833263271384809500) (lf 1044942873474957380) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 981883681256456244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558077) (lf 122610043371558) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237020685) (lf 98966986031156) (lf 8560172037099036901396) (lf 51129237020685)) (node (lf 68723839311925) (lf 11543511084) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 119852807913548) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 111057050353724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 14496464991) (lf 9597689991)) (node (lf 127005875298439) (lf 9664593936) (lf 7748515307749944885286) (lf 127005875298439)) (node (lf 110514274869385) (lf 14630469716) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255266859) (lf 1004393985764278284) (lf 8255266859) (lf 8255266859))) (node (node (lf 774704907479523466) (lf 3506553) (lf 8117513223126915891208) (lf 774704907479523466)) (node (lf 133602945179827) (lf 927841584031383576) (lf 8560199078488010473528) (lf 133602945179827)) (node (lf 50033618214931) (lf 7084369475098456277038) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 122606686879780) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 11678277678) (lf 8560199054298754662412) (lf 85771907383428)) (node (lf 66524279136309) (lf 7084387479601361141788) (lf 1044950570056351826) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 7600923351756606799930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 118760074985514) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 107214598438966) (lf 765703198936973348) (lf 8117288054694580748428)) (node (lf 516143) (lf 138550143057966) (lf 516143) (lf 516143)) (node (lf 942147) (lf 1135024762163740756) (lf 942147) (lf 942147)) (node (lf 3522841) (lf 891820484734795844) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 1004413780866187334) (lf 155655)) (node (lf 1269903) (lf 13087146060) (lf 101159096746020) (lf 1269903)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 14967046207) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499207) (lf 3424599) (lf 6789068426640514777096) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 10469212184) (lf 8560181056392919564330) (lf 8633859947400709554314)) (node (lf 43435877294091) (lf 7600842279266732589100) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584211051) (lf 945860934504169484) (lf 7584211051) (lf 7584211051))) (node (node (lf 9346855575561) (lf 878300893047848976) (lf 1044912086343516172) (lf 9346855575561)) (node (lf 33538930286629) (lf 963883575726948376) (lf 118760812396604) (lf 33538930286629)) (node (lf 64327672045637) (lf 7379562419573154644020) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956185305) (lf 115455096930340) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143619751945) (lf 14631329882) (lf 6789167512429386874900) (lf 18143619751945)) (node (lf 1531963) (lf 85768350040092) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 1135012667535753280) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067569) (lf 105015306780722) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3277113) (lf 118760812568650) (lf 1597587)) (node (lf 6509830169) (lf 119859854442586) (lf 118760409694244) (lf 6509830169)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1004403881100640264) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3490145) (lf 1044909887320260616) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 622616) (lf 8117477217419641045042) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 9150422824656682041388) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723048) (lf 860278798225293332) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570207763) (lf 107214061027352) (lf 801717703512834060) (lf 5570207763)) (node (lf 12349513876) (lf 10469605404) (lf 972888583340376132) (lf 12349513876)) (node (lf 135804250415315) (lf 98963563315252) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599019) (lf 1004403883113906214) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 107214061273134) (lf 882786895388966932) (lf 14698127515)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726983244) (lf 1135012667536048192) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3227907) (lf 122610043519032) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 1044950569250971730) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 7379400270195359711248) (lf 14496464932) (lf 10773132750418740527108)) (node (lf 8486466157489772093634) (lf 14362001484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 1004423672310235144) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 3482023) (lf 945830694041911304) (lf 42334217805837)) (node (lf 105564794618000) (lf 864786790262095896) (lf 7305793459875714990136) (lf 105564794618000)) (node (lf 16040714383) (lf 927836087681400876) (lf 16040714383) (lf 16040714383)) (node (lf 66528305913909) (lf 945837291984273428) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46730922074131) (lf 927848736091652124) (lf 1044912086343712780) (lf 46730922074131)) (node (lf 100617327796375) (lf 9150359765465805717532) (lf 990900777458040902) (lf 100617327796375)) (node (lf 16644776150) (lf 7084387493895012302902) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658288700) (lf 105014501474342) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 891794097865015316) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 98967723868206) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 138546787287116) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 14497079356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 120959097798748) (lf 11208351879)) (node (lf 1035927981061849222) (lf 774698307187736592) (lf 801734196187250730) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 16912449620) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925323) (lf 801717705861644300) (lf 1925323) (lf 1925323))) (node (node (lf 1140973579) (lf 3416479) (lf 990866692597579784) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 864793387331960856) (lf 990910677626093624) (lf 6863008549520194945170)) (node (lf 102158438002440724053245970) (lf 1135002771931398190) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 122607492284452) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703364) (lf 12215148598) (lf 990910674673303564) (lf 98966516703364)) (node (lf 35737953542169) (lf 837755299040804892) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 9150449853951027707962) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 105014769909802) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489035404) (lf 963877535123947578) (lf 118758396182564) (lf 990879889489035404)) (node (lf 1564847) (lf 109963242962996) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 138546787385428) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 1004413780731969604) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 118760544133190) (lf 1106053)) (node (lf 1564823) (lf 981897981551394894) (lf 1044936275599491108) (lf 1564823)) (node (lf 46734412161093) (lf 138550679928886) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 630578720997998600) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3391835) (lf 7748299118475156291592) (lf 109960357789828)) (node (lf 33538124898341) (lf 85767007469592) (lf 828760191998033970) (lf 33538124898341)) (node (lf 58829174300683) (lf 810742496564248620) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960527) (lf 118756651819020) (lf 7449960527) (lf 7449960527))) (node (node (lf 1224996691971784712) (lf 864780748316999696) (lf 747674507984289804) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 6443139096) (lf 118761349333052) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 7896071253637961613364) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153058410315186392) (lf 120959097602084) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10330428896601853558792) (lf 1597536) (lf 801722101559345172) (lf 10330428896601853558792)) (node (lf 67623924949035) (lf 927827291588378652) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398229021) (lf 981890277923520576) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034785) (lf 122607895019576) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 1044946177043005514) (lf 1409359877)) (node (lf 10805813393) (lf 136352529055840) (lf 990900775847247908) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 12885688384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 882780300131205128) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3260771) (lf 972870987127537672) (lf 11476885643)) (node (lf 11745419407) (lf 14630469656) (lf 990910677223440434) (lf 11745419407)) (node (lf 1495245658989871116) (lf 864785692092792876) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 7852679219) (lf 1004403881905946644) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 13087014936) (lf 7305739392490930634764) (lf 5570256915)) (node (lf 65424767508519) (lf 10469900316) (lf 8117513256112264724548) (lf 65424767508519)) (node (lf 135804250415255) (lf 927840485727911988) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315707) (lf 1004410480183771174) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 118757188403220) (lf 14698111115)) (node (lf 33539064504365) (lf 102266124582956) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832844956) (lf 8043708267617806041160) (lf 14832844956) (lf 14832844956)) (node (lf 3318163) (lf 105015709433912) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3162439) (lf 122609640308818) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 765703200144965670) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 16643981388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542600) (lf 74774576095240) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 7748515291257270468616) (lf 81000834017453136196747268)) (node (lf 32439284441139) (lf 900818886352863256) (lf 8117450199120411656248) (lf 32439284441139)) (node (lf 13826064528) (lf 1135001672419639340) (lf 13826064528) (lf 13826064528)) (node (lf 112434676557187077582258228) (lf 122610043224084) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46732801155093) (lf 89620667432988) (lf 7748515293456293724172) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 6862999529118679597084) (lf 990910678834053194) (lf 7010591510958326464662)) (node (lf 1794139) (lf 864791190456238134) (lf 1794139) (lf 1794139)) (node (lf 17249050845) (lf 105014769451050) (lf 17249050845) (lf 17249050845))) (node (node (lf 86322065875085) (lf 107214598144054) (lf 8117513229723985657876) (lf 86322065875085)) (node (lf 95507501207548606221221916) (lf 109962840309806) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12987084341976450695200) (lf 1135026961187029068) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 122610311200828) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 127551134302303) (lf 13356032135)) (node (lf 32438747488267) (lf 810727103401459728) (lf 7748461266753439596586) (lf 32438747488267)) (node (lf 13490495625) (lf 136353804124246) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 105012756185100) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239495) (lf 3408255) (lf 666609714691473420) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 963875879145439256) (lf 990893080876646456) (lf 8929061901273685835922)) (node (lf 133605361344659) (lf 819754093865517108) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 12818284580) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 12886237248) (lf 801722100888141844) (lf 3691192343)) (node (lf 11511308769138242404404) (lf 7379562406379015110684) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 138003407855771) (lf 1135009369000869946) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 122607492366386) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 102265521045562) (lf 882798990016725028) (lf 778273)) (node (lf 11806492703664705601592) (lf 117659824472116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 1135026961187078234) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 118760409915460) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1044943978019749958) (lf 1597573)) (node (lf 8191210140627507527822) (lf 119859854393428) (lf 115454224334884) (lf 8191210140627507527822)) (node (lf 97926681079912863791333380) (lf 12482936890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876165) (lf 105012487553032) (lf 1876165) (lf 1876165))) (node (node (lf 1812045835) (lf 3539291) (lf 666607519426314248) (lf 1812045835)) (node (lf 1351112876580225036) (lf 85768349646872) (lf 909824986230259762) (lf 1351112876580225036)) (node (lf 99740291233317385788735498) (lf 819749695282135084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1044940126306500620) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 963877532305375248) (lf 7231889365801174908940) (lf 9731940489)) (node (lf 64325524299797) (lf 136347495694360) (lf 120960775323708) (lf 64325524299797)) (node (lf 1761367) (lf 9150449850652492824628) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 127558314950692) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946378259) (lf 1597552) (lf 828743699323617300) (lf 1946378259)) (node (lf 138001260109995) (lf 1116978477548601372) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 8043744292016778559552) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657838145) (lf 891817741928415288) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 111058459811914) (lf 2483134469)) (node (lf 1335331) (lf 702640708586242064) (lf 118760812396580) (lf 1335331)) (node (lf 127007486189767) (lf 13422395464) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 1004411577682149384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3211625) (lf 7231952413996934955016) (lf 1155085)) (node (lf 8781505959233624260750) (lf 16912449560) (lf 882806686598266936) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 9298023798844391161900) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 882786897200971796) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 13087506460) (lf 8117396131735627300876) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 6862963500321660567580) (lf 1044953873959944260) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 98963563380788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 1004413778718703654) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537051025421) (lf 927848737702264884) (lf 7305793440084505690132) (lf 33537051025421)) (node (lf 68723570860077) (lf 113261241024556) (lf 68723570860077) (lf 68723570860077)) (node (lf 16913244316) (lf 113255335444556) (lf 16913244316) (lf 16913244316)) (node (lf 3178761) (lf 107758515421244) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 127557845901416) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 9664299024) (lf 972878685722312742) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 13825212494) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 105012755988492) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 3252619) (lf 972886380290555912) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 98962489376792) (lf 8117459206319666413624) (lf 92487031301390908245950482)) (node (lf 1638544) (lf 810743596075876398) (lf 1638544) (lf 1638544)) (node (lf 2023543) (lf 1044957719029415956) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 1135014318951071772) (lf 882782500563746828) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 810733700471226396) (lf 990910679370924114) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 1116992771199860790) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 891817740988891178) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682645) (lf 981891933365026870) (lf 1044953870738718740) (lf 121506840682645)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 963883576398102606) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 12818743356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 6272523563778688778248) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 900799095412162576) (lf 909820588183748650) (lf 90068884532266470469812234)) (node (lf 15638143177) (lf 136354072559706) (lf 15638143177) (lf 15638143177)) (node (lf 16980418733) (lf 882782499154460684) (lf 16980418733) (lf 16980418733))) (node (node (lf 11745239183) (lf 3539327) (lf 747674506507878412) (lf 11745239183)) (node (lf 31339638579221) (lf 1116998268757737496) (lf 990899676335603772) (lf 31339638579221)) (node (lf 1089990970752647314) (lf 9150404814656219037748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 122608700391460) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 1335372) (lf 945837291111481364) (lf 12282159251)) (node (lf 136902151184567) (lf 864776897878818844) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1135009369001033786) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1004411580500721714) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 105564055928896) (lf 1044928579017981988) (lf 778255)) (node (lf 12953526433) (lf 136351522422836) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 1135043453861691488) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 1044942878508122180) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 122608700784708) (lf 286725)) (node (lf 1564833) (lf 119859854393420) (lf 118759201587236) (lf 1564833)) (node (lf 614467) (lf 12214435894) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 108864469721158) (lf 1597603) (lf 1597603))) (node (node (lf 9740205143286557491204) (lf 3490133) (lf 972854494452875272) (lf 9740205143286557491204)) (node (lf 102816082649227) (lf 79172354015248) (lf 7305793452179133595690) (lf 102816082649227)) (node (lf 1663051) (lf 16912449648) (lf 1663051) (lf 1663051)) (node (lf 138554170441900) (lf 909832137485139980) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 13892706439) (lf 10939924496) (lf 945832893064970252) (lf 13892706439)) (node (lf 29140480991253) (lf 7516815384) (lf 118760543928380) (lf 29140480991253)) (node (lf 64327135158341) (lf 837768493180338228) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456473) (lf 111057050353700) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963870385950048390) (lf 14362632278) (lf 7748380189865518874644) (lf 963870385950048390)) (node (lf 136351858475188) (lf 900805693824106524) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555817037) (lf 105559559340096) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445859000902036996286) (lf 1044940128856637490) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3506487) (lf 945866978798223434) (lf 1335435)) (node (lf 6509830173) (lf 981902379597906006) (lf 891820483057057828) (lf 6509830173)) (node (lf 1026930679425286276) (lf 138550948364346) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 860285394489851912) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3408225) (lf 891787497707962376) (lf 5033517067)) (node (lf 25841409253391) (lf 12482723864) (lf 882803391284674610) (lf 25841409253391)) (node (lf 1053962173196812426) (lf 837764094328520748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723048) (lf 122604942688268) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1319057) (lf 107212852920344) (lf 8560054939110678544396) (lf 1319057)) (node (lf 12349513906) (lf 102265050841116) (lf 972886384317087812) (lf 12349513906)) (node (lf 12618104422856248672278) (lf 963869282075770932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 860285396503117862) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361555) (lf 107213927350316) (lf 8117396136133673811988) (lf 10537361555)) (node (lf 1126004372998078618) (lf 85769423945756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51132995575837) (lf 1116998268757999680) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162371) (lf 1004418177973239864) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 990907379560972370) (lf 9463472261)) (node (lf 1368227) (lf 85771570872336) (lf 115456506216484) (lf 1368227)) (node (lf 127008023109831) (lf 136352864600136) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 1004418174752014344) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143965709) (lf 3408241) (lf 882780298319200264) (lf 42333143965709)) (node (lf 105564794618000) (lf 94563637493784) (lf 990893079265771576) (lf 105564794618000)) (node (lf 13893197967) (lf 94564443062316) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159701) (lf 909808494965243924) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 945832893065166860) (lf 14161240211)) (node (lf 101717107859607) (lf 774704903452196892) (lf 972892981521170502) (lf 101717107859607)) (node (lf 136903762043081) (lf 981883682330198068) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329235005) (lf 990896932522786854) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 107214464090164) (lf 882786898610257940) (lf 51131384569877)) (node (lf 35738221912093) (lf 11543642156) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 6443139148) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 122609103093820) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 14967046260) (lf 10134560903)) (node (lf 819750800901554310) (lf 136349106503696) (lf 972885282792177702) (lf 819750800901554310)) (node (lf 14564270279) (lf 786516) (lf 14564270279) (lf 14564270279)) (node (lf 7181262891) (lf 860280996711710732) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907278172292) (lf 3187075) (lf 945830696323792904) (lf 774704907278172292)) (node (lf 102816485367955) (lf 100062001020952) (lf 972892980581646392) (lf 102816485367955)) (node (lf 63228026183699) (lf 819750794793762862) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130791) (lf 105014769303588) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966516703378) (lf 13087653934) (lf 972892977628856332) (lf 98966516703378)) (node (lf 35737953558553) (lf 7379535384781250838556) (lf 120960775520348) (lf 35737953558553)) (node (lf 121510733439179) (lf 864793388674187322) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 118758665084970) (lf 909407) (lf 909407))) (node (node (lf 990879889489084564) (lf 1135014320695902262) (lf 828753594659684388) (lf 990879889489084564)) (node (lf 1581247) (lf 100067638165556) (lf 1581247) (lf 1581247)) (node (lf 942115) (lf 119853210615892) (lf 942115) (lf 942115)) (node (lf 3391773) (lf 1004411581708681284) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 945864786217418822) (lf 155659)) (node (lf 1564827) (lf 138551552344140) (lf 882806686598234148) (lf 1564827)) (node (lf 1663171) (lf 12214599734) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 14497079391) (lf 7047258181) (lf 7047258181))) (node (node (lf 79174032212100) (lf 3473751) (lf 666607515668217864) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 774704900767711256) (lf 990910676686569514) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 6715425585324827770924) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 945832893937762316) (lf 7584211047) (lf 7584211047))) (node (node (lf 18143082815497) (lf 819744752043212816) (lf 76973598867468) (lf 18143082815497)) (node (lf 33538930286613) (lf 981897974504865816) (lf 990902974870536252) (lf 33538930286613)) (node (lf 51132995510293) (lf 864790089602433076) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 122609640030244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759285257) (lf 786467) (lf 765693304540315668) (lf 31337759285257)) (node (lf 33539064487979) (lf 1116978477548535836) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 9150512907644345892928) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 97864320278578) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 122610043666506) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 119859854573658) (lf 990899676335603748) (lf 4362346513)) (node (lf 47834058006599) (lf 12885590080) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 105012487749640) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3514795) (lf 765686707470549000) (lf 13624254603)) (node (lf 11745452199) (lf 13825064984) (lf 909824989048946738) (lf 11745452199)) (node (lf 51132458688525) (lf 7379562415175108132908) (lf 51132458688525) (lf 51132458688525)) (node (lf 202318730371176) (lf 1004393986301149204) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 3422740499) (lf 107214463729688) (lf 801717707270930444) (lf 3422740499)) (node (lf 1499191) (lf 10469670940) (lf 8117477227315245695044) (lf 1499191)) (node (lf 119311441748119) (lf 1135006070465986612) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599003) (lf 105014501015590) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 927848737299611694) (lf 891794094777925652) (lf 12550627475)) (node (lf 35738222026797) (lf 95669054717996) (lf 35738222026797) (lf 35738222026797)) (node (lf 105180088500219139439820828) (lf 109956800544840) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260675) (lf 990893079467360312) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 1044957723190165586) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 702640712344371216) (lf 1044956066809085988) (lf 10773348927599370608674)) (node (lf 7896134315035445444742) (lf 14630469708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 1044940126038065160) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 118756383096840) (lf 80999653353768227677749252)) (node (lf 12886327440) (lf 95662612267032) (lf 7453367412465659838520) (lf 12886327440)) (node (lf 8781650092016033906830) (lf 94564443127852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 1004418175557320724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801122323) (lf 107212853379100) (lf 76973599064076) (lf 46732801122323)) (node (lf 135801968418983) (lf 9297933718055750565916) (lf 1044943972986585158) (lf 135801968418983)) (node (lf 136354006221000) (lf 7600923349557583544374) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227422780) (lf 91267250511910) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736280076) (lf 878304194132918326) (lf 972888580119150612) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 100067235512366) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337444088922204) (lf 981902372551442508) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3326221) (lf 14496292924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 120954064461916) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 6862999522521609830416) (lf 801734199945347114) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 119861129461846) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925291) (lf 860288693293219852) (lf 1925291) (lf 1925291))) (node (node (lf 1140973575) (lf 3539325) (lf 1044909888126124040) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 105558217064472) (lf 1044953873154637880) (lf 8929061901273753084066)) (node (lf 102158438020455122562727954) (lf 6863008549512073887796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 105015708942372) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 13087719478) (lf 1044953870201847820) (lf 1237015)) (node (lf 66524816023605) (lf 837755300114546716) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 9298023806540972556346) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 93466273767466) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 981891933633462330) (lf 91267250044964) (lf 270363)) (node (lf 1581121) (lf 12080218164) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1135043453861691476) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 945863686705791044) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 122610043633734) (lf 1138821)) (node (lf 1826967) (lf 113262784675918) (lf 101162854842404) (lf 1826967)) (node (lf 55531042086981) (lf 105565599039546) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1004379691844468744) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960827576454) (lf 3440987) (lf 972858892499451912) (lf 109960827576454)) (node (lf 24741897609229) (lf 927827290380009496) (lf 972878686527619122) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 810742497369554988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 122610043158540) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971768328) (lf 89619861962768) (lf 972868788372684812) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 136347495596056) (lf 990907372917112892) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 8043645206227906461748) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410315186360) (lf 122610311200804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330428900450345598984) (lf 917539) (lf 7231925398996240449556) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 981870486714220572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 105559559405632) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 882810542673657912) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3309885) (lf 1044946171204460618) (lf 2483101701)) (node (lf 12953329821) (lf 138551552344160) (lf 1044943972181000228) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 12885819456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1004410478170505224) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3309923) (lf 8560054936911655288840) (lf 13624369291)) (node (lf 16040452263) (lf 786456) (lf 118759202127922) (lf 16040452263)) (node (lf 1495245658989821964) (lf 864785692898099244) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 8255332403) (lf 105013293056020) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 10939662360) (lf 7453313345080875483148) (lf 5570453523)) (node (lf 30239992635415) (lf 136349911810076) (lf 8560235113882099269700) (lf 30239992635415)) (node (lf 135804116164807) (lf 963869282075836468) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 891817740720455718) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 107214061436974) (lf 990873288056471572) (lf 14698373275)) (node (lf 33539064504349) (lf 105564659515436) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944732) (lf 109957605916744) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326211) (lf 101162855161912) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 120960776134748) (lf 1006706695)) (node (lf 1368103) (lf 100065222246416) (lf 801731997163995174) (lf 1368103)) (node (lf 1646665) (lf 16912449612) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 122604674252808) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 86321394720907) (lf 3277173) (lf 972885280778911752) (lf 86321394720907)) (node (lf 32439284424723) (lf 98961147199512) (lf 8560172056890246201400) (lf 32439284424723)) (node (lf 13826064528) (lf 6715425586424339398702) (lf 13826064528) (lf 13826064528)) (node (lf 112434528969722038816768052) (lf 990873288258060308) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 107212853477404) (lf 972885281047347212) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 7084360458003596869660) (lf 1044953874362597450) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 864791191529979958) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946140) (lf 882810541734133802) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506572230805) (lf 927848737836482614) (lf 8560235087493820203028) (lf 121506572230805)) (node (lf 95509714830349899919687724) (lf 11677564974) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1585337444088922144) (lf 136347495694412) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522833) (lf 127556167467068) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 127558315049064) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 810727104206766096) (lf 972878685990748202) (lf 58827831894059)) (node (lf 128107668906181) (lf 138552827412566) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 76972189777932) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3441023) (lf 7231790286609372577804) (lf 5301985295)) (node (lf 1482805) (lf 981890277923356696) (lf 891820483057057852) (lf 1482805)) (node (lf 1089990970954113218) (lf 8043600170231632674868) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 14965768228) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 12885450816) (lf 828743699055018004) (lf 5838675991)) (node (lf 11511308769138242387992) (lf 7600923335263932383260) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 138003407790235) (lf 927843785336537146) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 882810542271004722) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 107214866874426) (lf 945849385739436068) (lf 221207)) (node (lf 96718788228421268288241696) (lf 119858847760436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 1135026961187209306) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 122610043617348) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1044943972181205062) (lf 1138823)) (node (lf 1318945) (lf 10939531348) (lf 14496006180) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 117660227125306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 74773166325768) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3244381) (lf 765686706262540296) (lf 2885787659)) (node (lf 1417387) (lf 11543085080) (lf 118759201669170) (lf 1417387)) (node (lf 120410416439435) (lf 7896026213243641315372) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 1044912086343999500) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 981891930814890000) (lf 7453250294686092181516) (lf 9731940489)) (node (lf 64324987297813) (lf 136347495825432) (lf 127557845188668) (lf 64324987297813)) (node (lf 65426781003847) (lf 9298023803242437673012) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058409375531192) (lf 12818743332) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1946378251) (lf 16643981347) (lf 7231952420594004721684) (lf 1946378251)) (node (lf 138001260109979) (lf 1134992876326518812) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057741) (lf 981890278326222912) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050873) (lf 1004411580903374904) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 122609103437898) (lf 4630618117)) (node (lf 303139) (lf 9663873040) (lf 990902974870536228) (lf 303139)) (node (lf 113812943986823) (lf 13422461000) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 909832137216704520) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3309929) (lf 7305739390291907379208) (lf 15944059559947)) (node (lf 12953444525) (lf 810742494416699416) (lf 891813885987225656) (lf 12953444525)) (node (lf 12322920488879339945998) (lf 900814488574951468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 1004410478975811604) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 8560117989505461846028) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 7084324429206577840156) (lf 118760410087492) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 1135006070466052148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 945860936248999974) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 98961684193332) (lf 7748515297854340235284) (lf 33537319477261)) (node (lf 68723570860061) (lf 11543412780) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 981897974504865868) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 122608700391484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 127557845188703) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 117657408552976) (lf 882796790993616934) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 13825343566) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 76972189581324) (lf 7449960523) (lf 7449960523))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 891787500795248648) (lf 6346382602072256233604)) (node (lf 92487031319405306755432466) (lf 98963563118616) (lf 8560181064089500958776) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 8043591159733843034158) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 105013293514772) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 11544059948) (lf 972886380558991372) (lf 99516339626131)) (node (lf 1515577) (lf 810733701276532764) (lf 118761349611602) (lf 1515577)) (node (lf 67626072694859) (lf 1116992771199991862) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056863) (lf 1004411579963850794) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 100066497658934) (lf 118757188861972) (lf 121506840682637)) (node (lf 532543) (lf 11677728814) (lf 532543) (lf 532543)) (node (lf 942183) (lf 981897974907617358) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 7785406524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133315338245) (lf 3195219) (lf 6789032397843495747592) (lf 40133315338245)) (node (lf 90068884532267569981440010) (lf 900799096754339856) (lf 118758664798250) (lf 90068884532267569981440010)) (node (lf 14564270217) (lf 917600) (lf 14564270217) (lf 14564270217)) (node (lf 16913350884) (lf 1004410478438940684) (lf 16913350884) (lf 16913350884))) (node (node (lf 13892722831) (lf 10939367491) (lf 828739301008506892) (lf 13892722831)) (node (lf 64325255864371) (lf 5637767192) (lf 1044942872669356092) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 9297978767246163886132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 108864469516324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 1597516) (lf 118757188206612) (lf 14429642899)) (node (lf 136902151184565) (lf 9150449837458353291292) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029609626) (lf 900825484228100160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 1004418177570586674) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 109964249923656) (lf 93466273333284) (lf 86441664369572614215221262)) (node (lf 17248559289) (lf 138550545711156) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 105012756471820) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 1044942872669577284) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p35025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202413e838d05ea00942f885ef1f5a13ec0c286f527ba11ac2a15413852a4b12a06c49b0aaa13f2a05c4ad27ed4f7e9e4861d25a6502c9ef9277015a02e4a0853f3896212ac9f953dfa816484411f861d25a64ff49e4809b004a005c978860b0be617bc9628295281e1fdc3ff87a90f6a2024428940d227602bc08e82a325c203a4255866725da09f40f0838d071e0cb49ef540da8161874969840327fa4f2401292f10c1612b425892e125da04949f1841f08ae116426b84c325b54f8e2f885ef0a0e4f8aa05c61d25a6100c908823f2792026c012801f25e2182c2f885eb1f5a4f9c9ec88490f52218445993f7227602bc05692e124ee199c2f4849b0932189c2aa84b924ba189496d84550be617c42f785eb04da13f49e653f78c164bc49e4861d25a64f9c9ec88510f6a1ffc90893fd26e20a6c962442588ea10929e4d2f127ee4844a0593c927f1502e2f985f1063e0c248d29297009204f401753c9a8164bc42f885ed281a1fdc3d4887d2826011c024913b234a12b4258851325c24bb49e484a6a82750343ff87b510a2502c908804508064fdc978860b0be617c42f5802f28124694289841f08ae116496d809108a2047c2619411a27612b4970540982521ffc3da88510fee1ea443e840325e2182c09e813f252e4b9c35a850709da107c28e9408a81b4844022823f0c16094aa01c0472805502e9088045080608fc978860b281601248d2831f27aa21443da87ff04a5502e9088045047e4fdc978860b0be617c4017940b10a21ed43ff8253063e0c24a0691a4a81f08fc18d829504a9503609e9296a817100c9ea8421234a141c09f92e6a81317c42f5845708b2114c96d5407824a023aa02c11f011d4fde9fb93fd8c3a484402292d2a7ef4fdc9fe9210a807047c0715401854a4ffe08582caa7fb01a492e824125e2182c9fdd3ed04a54fde010805500d64b6c9fb93f98c3a4b4a9fbc7ff0f6a21443fb87a910aa189420292f10c1617c42f784590872107c28e850709f64b9a9f3c45727cd4fd642887b50ffe4dc29f9d2e1015e44ea9f8c4a50972130c96d862500ba10da9f7d2ed0ace4b9a3d8c7b111ae1b629f6c31b25894fae37a818506b14fa614b9210a7cf4f9400f801708be4304049c12501254f9630c92eea7c74b9c2b384fca7c321844738848a7bf0bcc94b44258052005c2124251807e090c14b861704a14f7600f801727b7047c04853d988064f548d28025002e106420e850d007e4bb489d93d783c205929eac6130086144c21053d38d821cec17953d18a1604b40ae53cf8c2a0c7c12a53cd8dea06142a053cb844e07fc2e987ed11e622929e4c5550ace4b9c20486b3025a13ba9e3c15d278b1ff43ecc8c30fb11f2643088e70f914f0e0bb86df032e1c0c9e0c7e3115e23929dfc483012d05b61f181750dc20cfc381882111e6237a0b3c72f0af902660b6801902cd025e04c8015012d4ef623e8651276f1c1c3868786a3d7103c8f553a18012058a8f5c67901721292415c40b08e2109a403c40b08ee10a203fc7390749001e0038005100d00d605682af0519002609d81390439000e075810b01e601f403f80f10006102c018842a80074edc01c8037006a00c477e8ef922f60a8c07480e30d0a07540ed81e1003e00940138029015a02bc39f821d243248bc8fa92290cce4ef49188003001109fe29d86f680131a0c33586850eae1e841684003807200dc2f585ef0c1648cc00491eb04fe000c907834704d909fe281922b245a14bc27d40038dfe0c4400380030db64e8446a87a90f562024415827f04f60ebc1bb4009807200dc0049227245a119c2998452a77b1864341866b0bea1a143ab879f0ca54ede01c8037006600c49db9102a777173435084ce900f1ad416e47b98f72201a004c009000e0004314825d086e201442ec8a310b94ee615782caa76f44249d3c40b274d4ed647988c4a767239c43053b18f5221529d7c13d02d14eb642a88e7117521be466886ea757239c404442b8c3a10aa9d4c85710c54e9e2388424a74322ec46993a091031ec444053a58c4a10da9d1c64b117b1eac45e53a18c96177c368539f827e05929cec02502c9206e3d8881a90af1eac42b539b881610929ccc40b08514e56205842aa72700e401b803300624e4c881939522194e5e30d9395881611cc21348698f6a21a29c9d1030c3644329c8c8e710054e3e40c880b91ba202a9c6c117271722ac3e9c8cd0fa51a260bf8183005d1a1634485ed0d0905f60c0817d005d4e2639781ad0af94e1e0788114a70b01d413643f987be0fe29c1c6930f32170c11885d50f7722ac3dd88cb0d5535661918afd827a0bc2575caeb15fa0dc41b28ae295fb2bac6ac836315f92bae1b7836106da2baa9c0c3b51acd4dfe969850125cd4b8e101820b03d14b3e96792d5095a4b8a967c4af09624b3a9bec1a9035a129a9bdc7730ee24de60eb81dd04394dde102820d03d14dd697a831b24254dce286850125d5437622c845f21b94dc611f8250a40348049b99370a25b44b48808309229d4dce9b9922505f64a8a900d20106220be4186920aa6e70bfc18a9202a6e34dc4900d373060a0c6c9005373a42e0c0494c5371a41a4a5418492caa6df013c215508b809a05aa83cd36f20f200cc01b90f0a0f34dbc845803d20f14dbe01a803b008241ea9b6c23307ed) (ReplayFast.packedGroup 6 0x872a4bc0750c761152a4ac24b0e621cac17a4105820a0404017441f8806107aa49c5f900464fa2a48c5c10f3a174aa47c79d0b3a054ca3793ef290952361d89486a917522c28585072381522e8e98513266549966148aab06ce30128c3c72f0b621d5a27dc41109f546168c291870a2649928c2c50b0a0e4612a44c3c7290f1674a3b5485844a0ec40d081cca907142c99a54818a26142c99b547f836a03e410e547d8f2a1714a3a84e11126225447988ed114a222c2e981f10a4d51ee30c8656a8f3089c45881cd0fd7211c3f55477846635b2a3ac1a50e5213842b154738e620e922ebc5c10bad10a60258428a4c3172c2a45189a31249840e19116a8e322a4470c8e311c151be2e082270b3a174aa36d46d15520da4552546d86e60dac601546b81ba07aaa30c93d12f22654a308972a8d3089460e8c6728c30ec46b6542d8c62194a9b1c0690092023a9a1c2af051532b68f093430a124d8a5bfc4030086056ca16841e89f71b0c27d4b71a8c22aea5a6ccad16fe2dc41d78b4ca4d7172c37884410a8549a68c5926b0a1249a2a33cee120aa14248034dd7a3764c6c284930089f7052427d4b8f9bae2ea42cc8b8e9baf16742d38dd6a8cb12142618454a28f451c87a8509228535b62e0879d0ba623a41fc4cad9ada32ec1d88caca8c717e4011826c874f0fa41d3546198720d9c609545f827e13f2a2ec01d0046023aa2dd44d28a15166024816528af008404754558b961532a29c1b307515146034826ca89f17242e584f6a89b18e431a878685bb091416e4d6d87760f1c6b6544b882204fc27d54498e620e9a200c7a10801511e20884faa88b189402e864b010e510e45f87c591461f129bcc7810efe4de2a20c049012950fe206846d0c5e11429dac2470c6209a2408d3b5102150f607882ac87530fa41d4543b87d21cc41d45439835607a2a1bc67901720a3aa1ac78b0d961d329a5c60f0c953476121809f04f117562ea8ab699fb1a7c34d86088837100c20d4cbf8486027c13e4b83890a132422a4a7d94fa2e0c0628cbe95d72bac99e845d264d2bae22f845b26952b8622f860f083d2b465758ad115c233c41b98cfc95c30d9c1b58d1c95a32bac5708ad106d22b4aa19c7750ed61c72a18c243014e09f2428c8a310a150be0968041063e142c9e793c502b51f6e45187daa85b214c3eec8390fb943b687290ed0a0e4362a15c5ed0bde1cf29c2c63b270950a60ab81cca84f1864318872ca84b1dec3bb877504c60d7410982bc8bab0afc55082c5147e2ae42e087990462508c2ea9425035606dc546858b156950962e082c5147e08c455c879907ce0afc55094230baa509414f83a8a84b1cc439d8abd0b122ad2a11c79928431a4c3dd541f8d260f9407882aaa83b1a4c355541b8f220fdaa0cc5c10f321752a0bd3ab0fed5056396879f0f0d504e20685cd0b961152a06c7090e1e1e1aa05c0a704f5205e4738816a813052427f433d87c60cf2a00c5e5109521561ef8854a7fb00e420e53fb881a01bc084845484d7091c03a82b704d54fe61a09384a7ef06b40d484a2907720ec9f9c8f310214fc62e085d503964fbe45387e791da1f9a9f6d3b510e51cb6396872b0c1103a633886a281cb039400b80e8a7d3091c13553e7815e12929c2c24727094f961f38400a7c7068c2b253df8d261ab29eec0af094d4f6630c8afd8cda1a0a474c843115b22bc456485584660fea213c051084d07b6361814905e107ae0f5820103d9200e1858513025605723dfc61104a51ed6314806308711eae9b887a9810a1c7e3fc85e591d21efa20cc41927c9109690893ed25e1106630585f30bde4bc420c90c10bca10949708407242208fc42a925d0c4e016c30e92d308be4f243d4880304be0cbc38f825305ee0c7c18491a515fa4a5a38fc45f080e1fe43ff87ab0f6a1efc428871f083a218625682a32275215630e84192182484411f85e525e2182c9fd841921824b4c22f85e5084a4b8420392f10c161ffc3da8851083a107c25684ab0a26215489d92ed234a01d402681e12812059242ac41921824b4c22f9211047e179421292e1080e4bc430592db0c4a01749e487a910aa042c04287bf0f8a1eac3da87f9109622fc43053c9847e1fdc42488bb10c3094c20f86cd0c95215620c90c125b6017431f848525a6117c2f2842525c2101c42a93a50972135a38fc2410c4e016c12e940101091c6e38f876d0e35179601b9210884b10942f885ed0bca101496d84c3094917962f293f88bcf222447987de8bcb4bc421284192182117c2f288490f5221542f885ed27e1179630585f10bda107c286850727de129a212c41921824bc43058025015e44ec019861d25a6100c22f842527b2107c9f993e325d9109620c90c1015e44ec01980b924ee4fa430588510f6a1ffc9b8921088334f2420c842525a5106697893df0d664b9c2f285e12792026c012860b0be217bc2f392ed0a1a4fcc9f3841910921ea443093dd227602bca0692e0a7bb179c97693c927e64fda2f3d2f127be1acc97393c9004a17c42f785e725c202bc9f18567227613fc01f851d25e21acc97385670bca177c30585f10bda128425c84c325b6116420f843310134ec442445e7a5e24f7c35a92970d664b9c2f385e12792026c012860b0be617bca05913b015a49dc9fe921128264b14a0787f70f52)) (q (ReplayFast.packedGroup 6 0x13c9cd55098f365422a78c1f929e1545e4008852aa2b4e2c2eb55138e5212242b2551182fa0d6aa87c2250b4635b2a86c73b0b01539634894e4a9e30fe4a788112aa171a4ca84d4f52a0f536435547ef8fce1fba477c7eb11dd54160d28564aa0701a49f455018c624fa2a7fc61d084553f63c883f8a9f7007c22954f9835a15faa7bc63b08a5534e39293430d2609cc46293f3105e534c15547e5836e1cec2bf475d82a60732357c7e511391aa6357875d0d5153d611294f38f360fe2a78c7d5108553be11994ed8f3a0fe4a75c843115a175aa74c79d07f1539e4568814a9cb03cc25f54e3a9ae1ab2a70c8cb0d59537e0d081cea9bb073c9f794bca9b71cbc2bf54d9908a2342a6bd4cf0bad53563f18842a9a707e41cc54d183461c8c2708562a99f22b446747d190e61f42a66c125012d532e440884ea99352f4a63c74f298b235c45354c3908622b4a5e54c18f6e22929c6c23101924e34a5e406780ca019c10e54b78f661fcaa56c6190ca552a60fd8114a93b4e34a4b547f83fe22e2a3ec1130d5651d63eb88d0a8cb007c047545b8c2652a2a22c619285950f621d8542a85f1c8c46e54278f1e506e2d194bca81f052436182f2a8170054010816aa793184c9e442bb87da0aea9fec40f28c94f2e2e093caa707161c9c153f1848e52da9f1c6df28f94f3e22e9444a74b091ca2d5387844e4fc23d5c0370f554db6123949c8ba71e542e953438f1a50720b6c36b02d92dc61f494ac95c31724a3f48fd8b8651d247dc03915c123e6123934291ef0f94a1e48f3a8da2dc2476c247284d0f7e1ef941a91d708fca1748e788064ff2471c667281523762e193e2919b10149d248af80824f3a451c615281d1efe11f87be9007010c4014035849200d2126c23f04990fee1ef83fa85570f94155427d848609f213dc24304f51276203849c913708bc9c34433880a10ca21cc40508710cfe1f1833e84bf090412f425d84820972156c3e505591266203849884a708fc129424f847e093a13cc24304f1095611f825485bf091416f42db848a0b6a423c3df26d90fde1ef83f687eb0f7c1fa43f387be0fca20ec40308391086201842089db10242764435880a10d221bc405086d13a620484e889d7102427545658b86159225fc5c7097d1fc642387f0908b211c4224831908e20c2414c84710511f9642387e48faf211c3eb41ff915e07fa443c8af110d1fa645787e890f322bc43c4839915e226a3eac8af0fa91f8e45787e2802720e40094801907220023e7c8390f9d1f1e41c87c68f67228c3d947cd91461f32441c8a31105232e46688ca90ef233443b4813919a204a442c8e31109207e471881e911b238c44648d791da23aa44ac8ed112921b6476886c901f23b440748b591e622d23dbc8f30f6d224e4798892911323cc444487391e621ca417c8f3105d208647988209187230c46b48a19186228241ac8c3106920b6461882c913f237444f486591ba21923e5c8dd0f9522ce47388b28f4f239c3d3487d91ce21f23b4c8f90ed123d647e876891e323d43b448b991f61da245bc8f70ed122d647887688bd322d42f448b3916617a23fac8b90bd11fce45b85e883ff1fcc0ff47f18fea07fa3f6c7f103fd1ede3f681fe80271edc00947b38f66004a3d7c7af00251eb63d680128f4f1e9c00954bf80a24e521cbc3e1072d0e661f083988ac7170c2b145238b8a148a293c5c50a4d14962e285248a53171429444c18b8e130224bc407092d126e203849a89df102427754bd8b82174a2e7c5c10b9d17462e085d0a9470924a51442b881610aa0b3c5c902cd52461199490a8e70fa4a394429881610a2200c3e7080151461239450a6df102c9b7544987d25122a2fc41128bd4fe631d93f8a92f08c4a0c48558f3a2152a18c66728614fde20793f6a8131b0ca0453dd881e4f729eac40327a94f4e12593d2a7cf103c9f347b5880a1ed2213c40b084d201e30d880680ff0fa403f53898b624e229d3c051274d0af61f682bc899f1734267428984920a22146c24905190a2e124828a8af317242bc44238816108a254c40f0951128e20784a28943103c2504d59849635621abc3eb06ad0d6e1f5835a86bb0fac1ae44f7882213da1d5c3e907550e961f483a487470fa41d1426d848e09b2134c24704d109be123826e851f092414742ed84960bb2178c24b05e113fe20884fe89f3104427c4267848e099a229c40d08a515162e585448a87172c2a145418b9615021aac3eb06a90d661f5835885eb092c17a42ef84960bba179c24b05e50a46124829088ab103422a4451881a1142226c40d0899113e206844e894b103c25244a7881e129a27ec41109f914f62e5853c8a7f172c29f45818b9216022bec5c90af915ee2e4857a8aff17242bf537d881e4df2a31c40d292d513e208944ea86f0924a1b46078c0e518a9e6c5cb279907b612581eca7d70fac9f55397809e4e5aa5dc193297322a43f0c8e30fc152de9c2826d0c621212135c63b04d552d62b5821c8fdf1fbc0ff54b38b3651daa58c043083d52be4138891915e2242411c8e3104552b614083a2a95706ac0f154a98dae529e20f94a590a22362934c12b16fd46168c29268a9470ac4058828ca943078c0d685b2a93f1f6c46c549d80da04149f4549b8c7218c438b4167836a059aa4cc06900ea121215dc7870576) (q (ReplayFast.packedGroup 6 0x58ce2b393dcac5305b47a685131e663d0c9edc47108453cbe22b84591e6e14ac6a6c06b08a511ee295854a82db11ec79587fd118657a417b8ee300821ffc3ed815d27b63d340b695e905ee353436c83cb1e5d57861d883cb1af54f6e771860b0c2e18447998f4b084611dc7a14f2b9dc657a417b961f2bc13c9eb0f8254885311d4214416d82da3cba792c06b27b533961f483ed0cde10ac00b829082db3d34771816d1e961844af482f72c3e339402082550ffa230c3ff87db02960fa41f38d4d065658bc79f93d10a16070c36c8e63077e0a8c6504ce5abd23ab47958f4d1a9a0c8c7938f2f2c3e3b8c0b68f4b0c220bdc1f483ed07ce33941278bb7182e1ffc3fe838f0f9a230c79286d30cde0a841df82911cc6005c04d80b9007a10ac06a8f3b095a3cca672c3eb07ce23aa566c3eb07da0f9c672836b15993cae0b68f4b1e561dcc3c083e71e9a1c5c37f8c38ac3f587c797416d87da0f9c0b68293059105b60b68ee30c2e3ccc305962588e6108a0b6c16d1e99353635a96251e4d11ee096812b1e7e58bc793416d9dc657a417b847b008209543fe88c32c5205b479386b51a9a58c62898f431e6611dc30d84229a9b57a417b83eb07ce1b5c475c6f9071105b677195e905ee11ec02082550ffa230c3ff87db0c7e0fa41f583e72c4a58bc7978f3f27a2142c47586d90dae1d141df816d1a9958be1f483eb2c5b052436182f4ac5719b433f5629abd211ec0a5832cac4b0fa41f586b10d660bd40a48f3e88f73ab477195e905ee0fa41f58f2f2c3e58947938323027a3cac7a682f50c2a1ac4b13847b04aa1ff446196292c561b5a23dcee3006200dc0228e2308f63ccab13c3e907d604f417a86c31e7e589c7a6562b87d60f9c3648d5106d62bcab14c3e907d604f417a86c31e7e1ac477195e91e9a185417b86d92c4f141c7a18f33100f0144403447b8c3211ec9cc561f9dc60a4c14a961eac4b58941f483e7182d5896797838f1e4a588e14f961aac430fb41f382ce9b5736ac1b58d56ac3f586c792561d82460b1ab0dc3e907da549ab0cc36906ce056ca4f86d69a170ec46855617813e03523fdc7cb0ff55806b008252ac2b078484554afa95e573ab09c1e3038658465ab8b5507662d8ab07c15b278a1efab06c6f90709582e28e852b1e6e582622e862500ba10e2b03c15b278a094ab02c4590c4a4d2aaf6c52b289557ae295846d0c5e114aaf4c3eb2bda57ac79395e917cd580e12a96018dae230c3fe55eb9dc60fac1f395eb2bda0fac5f34383abde0e0aaffc5f728f557e623d95f8abdb0fac1f383812bd957f630d94beabf752bc29455edabda0f9cafa8f2aabf3186c21455f787da0f9c09282ceabeb2a8c1b38beaabe70facaf8c3e7070157be3b983eb0f020f9c1c08716abd70becaf555edabd23c9c1f583e71e9a0bfcaf5c3811e5557a61f483eb2b0a3ab47a6831f1dc5579e1f583ed2bcb01a413355e387c21c9445a55478d82551a3a7c7250e9d5786020824cabbf08d40f455dd806e185418a95db810e1c7c129441b80b600e40439401083557660bb87952baf08b4aeac1930fc222a42eb55d381f203ec01743978e4a0e5aae8c2310bad573e371817b067d57360bb86df0a4d572e169832aab93185c20f55c7905222c2ae2c17d005e0b8c1ac55c38d221aaaadcc36b2b7157061b581750dc20cfa87cc1c7039243e2adfc1850a8956f639194c8ab771b7c3804c9f82ea05dc64f55b982ea56aaadbc1a703c5050e0a38143043956d62cf85a10b0e2e92ad9c47500960252ad8c1e9287206a414755af88ea55baad6c59f0b4216645cf55ab8f2a546e116951aab5308ac1e2879106da0fdaad3c3e903560872ad2c1ab0751568ea5286d0aaff05ecabf55a185ee5614900559f815a5676337828ca9d308cca7455058e525412acdc1ab2891566610694a30751565e111878d2b2b031ca9b465b916a554232cc6590bd6196aa13c0c70446509c9c5d38b022555760d5955cab270a041d4559188a6133aa8ac2312a2a0452a60c5c102ee53042eb558f80b6097aac6c227284d562e391874eab131dd437786f5289615f2ac3c87711551d362cd822d0e99561609e82ecab0706142a1474da97a53143a654c98f1e5322ac0c411081e15eaabfc6e3067955f6367815723c121ee3f8887a8fa31f4408a557b809a037aabcc0d30f9e214aabbc04f08550a1639c8285075155261f49548aaeb4c848da851325f555ce024808f80ce023aab8d4c5297955be025939aaadb1f8441f83faaad7223445455338d2203cca9984beaad3054c0e55567912a229a1fcc3f9039e55963f48842aac7545c20f55619112557e45285d6aabb0a04a1d417382e605c416e881b0f5d556e0d39559835200baaabc1ad03d1555610e834d0579554e12b835a90eb225443a5551918a1aaaaa7c1ab287555363768786aa97122434b84beaa931cd41d395478d7a1e1aaa2c6970555550e11b9438aa83192ca9fc8bd0ff154f601f80d4aa771ce41d455398f4e1fdc12a553781e21a4ca3e553583420ec40e754fd879653f2a99c7d1022554c615080e4aa5f09841ad952d8efa0af2a95c78f297954a61e5950e873306843928398aa4f19bc14555258f22548e1fc874f107b235c41e552184e60e6245bc8b7111a14a2a8fd4d70d55547611880812a37175ca5c8196aa33) (ReplayFast.packedGroup 6 0xfb4af382690c3e0e0cb13448d8df23ccc1f583ed2bce09a4b1e861f091a3f8c7198f7708ba5504afe448d9e660e0e02282532c821fe471c88bd067f117c9a5412f82da3cec77f823f07060be42468acd0806011412987f70ffe1fe49d888170f8a214445e961f08be239c47d85130a0e58e4b21934b0c921bec37e86c711661a34097805d2c9610dc21c8085091603ccae684bf10ee223a097c35f02da3ccc1ee8e071ee23b047ae83230cca3dec7e088f5071e20a416f82db025e0cfab21c3eb07da187c13456399e6658e4312900f2c5e0c9ab1cc45f26961bfc7718f9d00ba5912b0fc2f91dfe579c79983eb07ce38e4b2083892c852b360b68f3b2c3e2b34129561f8ff222f40b68f331e763f8c312961f2c72192ab29c32d2ca20c9ab0fc3eb07ce1bfc1c48f96891b05b479d8f332c3e05b479d8eff05f21234460880104a6093c02282932c363d5c14a8fba891b1234b13cf3b20052b3601b9626891b05b4799902102da3cec77f804505f2094c3ff8851083a107c3fb93b1080608fc31296410c922b340a585092ca60d7caf3848d00ba394a246c793086e10e434886df2b76239444888790a4e07ec0bc84bf091a1ecab29c16d1e760cb41c14acd82da3cec17c8eff2c82189402282530ffe1f143fb93b1159a579c729565187d20facb27c13d05e92b363c9805d2c96021421b843904521a44408964d06e62b32b26c1772b764f069e081929023507440888f69dff3bfc77c53e78e8e1b6279fc66d27cd3bfe7998eff1e320fac1f695e71c3a099c134963d002a007c01085f50bee3bac1f483ed05223b9c122805d08b21894201964d10924ec421b84390972147425294471e0a3c2c3338f3eac9b100c47d88e71e3e143428385131e2a3c2c75484fd02ca159c0f08f05095a3972af7c7730f021c5a45fc56709ed0e0e1c195ef0df23cccaf38eff1df23c6422c86251c3a00e402e9605117622fc9d887c5086e021425c964982161362afad5f517cd57be1f583e715a20e14777438385f23ccc1f583ed070640747f1902108060114af786f92bce38e422f82530ffe1fe442888bd11f64d2c28385130c3e403c760826f027e00540b455ef9e660fac1f38bfd0dfe0e147ce438387065924af783eb07ce2b441c28fb0a4d3144c934564987d60f9c1c09648ac830114b208252ac970174043564988b2189402287730f021c5c5fe8ee32bce590c02e82530fee4ec4b22c4390a3a1532b21ce530dfe38a2b1dc041031e576a7b8d61b0542587474084ad20110e0e7fe96270c4a0fac1f3803708ba094c3fc88bd0c960bee37c8ad1070a3e5a17cc2f72c760bec77582f907063bba17cc2f91de90bee17b8f712c860becb225647802a00840b4564587063ed2b21d63b1f193dc617b963b06120c547b8838387d60f9c1c156418ff222f4b02563faac6094ab1ec3e907d60fb4133802105ea17dc134563b87d20fac1f682ef05da17dc010826eac3f587c7f1963988ba589ab0fcf3308b2117cb0f5637815a0a42b1ac09f01a5589eaf38e32ac3f579c71c561d87d20fb4b07c67901720a42b05c89111713cee0b683eb07da3cec2f58268abfb00dc18487beabd30fac1f388f2a87f199c24c505d80324e527a6c5f509493cee79d816c9e971844aa087be9e8f1c7c9b84f438972042c26b4f3f8d7222ca79dc3eb07da4e5400a82669e6f1ecc3ff4f3387d60fb431d807504dd3b8e7d590630dfe4172756c3eb07da4ed2731c0410626063cb07447b8cda4f720b6c16d1d5a11ec79993a71e8511ee23d8f471dc612c47318f2787da0f9c151961c9dc711ec7a38ee30a1a3d32771cee3008a185caf482f70842214c4008f269c470a8c073447bac3e05b47568ee32bd20bdc10a87811c463d2cafe8f330c2e011412a87ff10a211ec7a1847d1e7e10842a585452c5e3cdc79d4f3f9c463d2c0b68ead2bd23d0c23e96270aa61c4c1934f3b82da3ab409f945f2c16159c79d4f3782da3ab4afe8f332c3e3b8caf482f7008a185c12a8f430ffa230c3bd87810d623d34362813f2c163cec2b385b30e7e1b4c37c855288f73d0c79b8e231e9611a423d4f379c463d2c3bd820f1e863cfca1f84c31e76160479b4f3f9c463d2c2348f430ef6083c00f8f3f0b0258c626184d29e7f3cdc79d84c309453cdeb0f816d1d5a3b8caf482f7274e16d479981bb03c2185c0228e6304aa12b4795c0a10ffe1f3406a4e23ac3e05b47568ee32bd20bdc3088f2b1e7e10247a193a71e66011412a87ff10a2388c2838f4c9c473b8c022861102da3ab447d841f1c46115c22c80491e6e01ac0494f2faac60952795cf432c3e3b8caf482f70c2205b47568f2b297e3ccc02282550ffe21443fb93b1027e3cbc20e960b1e76159ca2f84f90bfa147429584a11e6e12e4219c62508653cbe0b68ead08b2117c79b8e232bda17dc797560b82da58c47564f2b82da3ab477186112c3e57a417b8785043217bca25945f0ace3cec7958f33008a09543fb87ff27622144b1a8f432bda582c79b84cf1c46116426a841d023e12b47315635ac3e3b8caf482f7008a09543ff885102da3ab42f7945f0ace3cec09f8457083a58c62568e632c5301349eb4f2b842a1e0402893a7273611842a1416d82da3d34289850b1e863ccc79f8f2b0fee4ec4b188f4b2c5217bc238939b2b5e0064711960b288d)))) (q (q (ReplayFast.packedGroup 6 0x1adc39282dea0db01d4a7b50518b82166c36485d3208f51c4380501d8286511a807c06304b9393e05084af1c9d3fa631784509e770a6c79d4f7b89be160c7bd4fc186360a6c12a4fa5863a070c9e84f878e5e15e27bdc5790aae12bc6e24f738aae37127b8c66f0d053db6157959c9e770c640e193c704a93c9633684a49e3f19e4253409d881204d404e87a69e2b16cc0d685bc9e1716cc2de8eff835a1602775c5530dd2152a773c79728fd3b2e313805b04b916ee0dd85ba9d83189422e805d086d3ade1a0826c9d5b189cac74ea98c4a11743254e8d8dea56fa743c5ed0bd6130c228801f09493a0602282549ccf00f401b9082910704dc18082df1106095272cc02501cd38664618d7b85be200c1df86d89acf00940714b538c2a1ad412982dd1107205c3fb4819824603923fac1370d7213ba051c0a301061fd47dd8e75008a185c7b98eb7060e094c3fb84031d5a3d5419582d90a263f7216cc12f04820fa41f583ed19ea341466e82d91c311fd60518083040e083c7938e7b1cd639640f180450c2e0c0440c82550fee1ffc40087db065604ac201883911062d4c1c787f51ccd2d4e1f48be88feb04bc12083e907da0f9c16c83b119b2096c12c87f50f4e197404d82909107200c751481985260a54b0d8e6690170fa440540a381063bd477580a3060a3c7a051c3e91dea020c7758ef91cba028c7568ee710170e3c5f440a39dd63a047548b531e3e3a1c309804d05ee3bd43bd83e90ee60e3c0518129101605940f087571af5202e1f483e70e8e3c540f08b6b0796359a051c38f0d6a0b7c40e8819102e220c40588d301453a1e02685070a1a3c2c78a813f27ad028e36c873f0e8e3c540f080a328623c1423d85550ace13bc7854e8182960caa6ffc84507f5028e1f483e701462dcc1e48b6481470fa41f383c707a635ba02fc2410146017c0094b539d5a3b9a41cc3e907d60f9c6778cf107622d4a3dcc7b910a5020e0418f271cb91abe15180e2858f0efc6b3415da72209720adc3ed07ce0b22041c0830c2e1854801408381065882052c019004a0382041c6af0106048c72c4083825e029408582c7008a0c4c12987ff0ffa1f6c3e288c3010605740ad812f008a042c18982530ffe1f14041811d1ca5056eb178513023a391409686b302b61b5c1f583e706d60dcc6a8415d808a0c4c12987fd118658bc1f583e71d1a142475186b328da1b5a052c2c7008a1abc0ae962f024637fc7468e591d460c7c05242c78d5e0574b178e051cf63fbc75d80411d020b1c8018e87014b094c359850b025a1024097824107ba1fdc3ff87fd10fa1f6c46184ed09de4f440ad86d70db21b7c0bb87230b2e068c110878b0e064f0c472805b107207fc3d380a50ac93a1e08580411cf604bc12987ff0f8a020c08e8e328107016c0c780829d030c7c80146af82ba0fa41f596512b0a17dc2fe85ef05ee1abc7fe8e7b1f763a1c7ab8295049e1ffc3e28eff1c6600dc163812f00b6042c04284570ca9388e1d986d29c33096c13b88b2858f0a8c16346af87d60fa4ac282f7008a1abc46dc8db1002094a357c04507d60fa4ac282f72ca217bc35885f72c5e386474e8e8d1d46141c36b82530df21aba70cc3eb07d2561417b96510bde17dc09e962f1c323a0437c8ec10d620bdc36c873f0bde17f47114ec1808a41cc12986af8ffe2144357841e9d0f0fa41f696369d0358bc1f5813d1c3201141f4958505ee59442fe86b10ef6083c12987ff10a2108436b96290afa41b49ee84ab207538660268e19009a141c28693d7208d388e15186869c33414428093d720d91abe22b8656870b141c7d2415dac5e0fa41f58ec1008a0574b28813d2b0a1ac42fe85ef05ee0c8c3df87fd11861abc1c24e138f2654da357c04d0ef61dcc0b281e10eae19fa1c2ce8d1d4639bc28386ff0dad0576760962f02ba3b2c72c83850a0e3b7a1c2c045080604bc31383eb07ce3bfc70c805b08be23ec424885310964e4440088bd04be1efc9a5836505ee1be41c28eb282bb3b040228403025e189cb1782411ee21efc3fb87ff0ffa1f6c42888c302ba144c9ea88fb083e115c22c8e130d5e391480780471e491abe43e812d0d664f440ad88b309da13bc36b86d9044205dc24787230b2a237437f86af032d384e43e812f04823a347098e81025a1acc03588b309da13bc28e848f089e130c743415d9d4605747568f6c82bb01143df962f20a21ffc3ed812f0c4e0fa41f5812d0a1205740dd8f3b05ea00640128e229e771ac479d4f71863e3c9c7514f3b880604bc12087f710fa22cc27786670aaa11ec81d4eff87da0f9c08e82a305993b067938e7a9d5b0fa41f6866f2c6d393e2ab849a9c731894324416d84a6545c20e412f82da3ab40974e078bfa0a42566c09f01423d5cb0e8fe891eb00e420f94010109216e3d8885a911f00e4429884b0f8e22f4043836b269520a637f96048fdb17d434343838f8a592a097cf3b025e0be617c86110c1e3be217ccffd0c2e3c62097cf3b02da0be477f812f2bce0e0a363c8230fd90b1e1f683e7058d0e0e799901d1ffa393c22d805d008a0fac1f683e704ce09a4b1e801f0bea187c7c382c907d20fb41488f6b052609547eb87f7071e4eac9d89431086e40d425c84a4825f05b479d8eff05f20e0c097448d8bea19fa1c1c16d1e76123437c8f3307d6) (ReplayFast.packedGroup 6 0x14a2310c43109aa0044258803f0732183c2808421109221f42f085dd017a1dc42e5820904221dfc05085570fea13a4277800d025218847c88f230c46395c024847f0aa23d1438b4623909622f442988010f8e12c401f860f08be0cfc3df86490c46021c3c983712c9918862f0843109aa004428084b1007e0e643078421109221f42ab84ef09d204a49d980a1092e212c45e884f1142230c42987cf0bba16bc31086d10e8e0cfc71846218dfe17246e995d9160516be05081638b9601e402484bd0da21b5c3a182f702c606ec06885af01e6545225ec6f908fe1542008d61f0732172c7f690071fe2183435985030c421be42a8847f116e004425e8efc8023155c2038e4f10ce21a444087f3002213ba45bc5cb0b9a189c31287419e6a518c7f344bd8b7e380c32f83990df61bf433187691196177401e84570a061acc3068e37097a21fc45e86ab0c9112f632f85bf0cc622e444888ad08ae155c25780a10b92173427484ef001a05e409a85290c46175c25e8dde8c4707040878b0101a11886803961f1fe2140c35983990c1a380c2df8dbd1dfa08fc31085dd1bd24e8c46a46218a06155c359860d080e393c4338869118622043f986d109d213bc31086230c4a1d043a18179116d37a636887471f7d36f6803961f1fe2140c2ab839901421dc43bf84571b7a1c5c8278fe708ba38dc8358f350482018c8308f791bd200f477e5061809202f41048211027a3d12827d61f1fe2028405e85cb041208442e69463089e3cd400a8055004201ac1208e37006637a47bc8f45864607a40b14de9880e1fd409b87ae89ab13547fb4dbd8b9237a22aec55d0ab651fa26ac43107321734307803f209e58dc429880120ce3d148308e4900b636f4a7b84d49b7b39241cc860f08ae36f2830c0491e261efc17b8309275e3e0a7a2c3990b9617347a2946320c241dc7a2906b1c92017422c860f0b9a135626a810b11e941de2e585cd1e8a518c80b506b809202560348094a0c34f54242504f8a1a419a812c5cb0b9a3d44a319024a073172c2e48e90a00304f41794f4986123dd26e1c12509b536f62e6964911e913962e584570aa110c6218803d1e2d10c6838961f20961acc1cc860d206602847a496271ff6141c25685cb0b9217346e18dc51b7a10842728493086221227a4c23f1e2d38467a49463203510c69d9840709321e9c4598055086238427edc6911f971e643dd85d09f13172c23f854a9e3b3bf414d8fbe9dbb115c2a54ea183923f2a740c611007a09523fac5570fe9384630f94132035302e30b8e80960353840424a9b985e0d9c605489d9162174241ec0630c5210da1ccc5cb0b9241dc1cc883d20024f743099039095612b48358ea1160216d42d981bb03c21cfc76e80431e3a225c82784112812513c7c486b1293d225e359962927a11ebe44087ae9063172c41843998732400441ec5cb20c220c6238854a873341dc580954107311adea38870287330e6437c945520c10e6683b83990d66595c3098421109e230c36886b70e7e2a6c83546b78aae4f7481c4399acae41dc3098421109e230c424881710a620f470885cb0b7e1724827841128123e247ed805f8d6a1f7430984030616200c09586d90dae08840d186b705be0b742cb8563077e05d444b889d104620c43f895c100be0e62b2dc177045a1e3cb2cd4bb2979595e2e48dc4ac8b01aca094b018a26141c5808edc88cb172c2e684648f631ec442747ed8bd61fb278ec31f1e39527e18585c92aee59142d985b520021cfc0dd86130db2527c401446580d611942275655895a1082b22c5cb0b92144c2859001209e10ac00c84f8a74f1084a8b8e809fb7587c76e4b0b8b9617242e684a3094200942fe84fe8a4317242e680b90cf212a228fc73f0b6d12f6290851f097a12eca3f40df803e037a580d61f209d2a6e2e485b2952f17242e684a30942005c2f69394907b20f42e48a9720ee41849d390012c3e2c4c283904e952f4f7481c883d16021734b0f8a9709c2413a41ecedd27ba40e42e485cd20ee20f4abb90010a262c4c54bcaff09122c2a41ecfdb1dba082410885c90b9a3a840f181c3152a2a6c2448a968e9720f43a556438b961724a78563d808a58e69fa8420ac6f12c42105629a93e1b62aa2c0f72a8911be23793c6ac4f1874a5f55fd844e2c6e58d94bcaa83011478e54e18f961f0258dd4cf0d591eb606987cb0f592c36a708840960317342e58b0d0b922c6c9ee8b01091240e2a7bc4570b9617348308e4908be11747fb9017280f113c22680150bd64e623c6c78d1d2d4f560348049280d3a4609f84fe8f1b39e4a7b878d1cb65504753831d17e51e36b0f8e911d424f5430785cb1d4e57f4283841f0f1a212ab0fc5cb0b92548aa7bd4f72bfb011473054f7a9ee3a82adfc6f928a955062898ea6a9ef0bdc30785cb1cc2094c3fc878d917a53dc3c65523827e13e2a7bc6f90a99386635a812b083e2124429884f102e1f7470c54f188225022742c31f04a5399674294631cc94f762e485cd27af19b425053d58b96173422b845f08b2385c74293c780d6113a3c6c60f0b961734b028e8528c63994313864b08ae117c227806b1c2d1d463c7875087f316ac06382230f1a0f2ca7883f8a7872e7c2c48b9691b31cec0db83a8800f184c46988d9102e2144003841ea0e71e4439195228d6f)) (q (ReplayFast.packedGroup 6 0x123c24d961f008a1d1c81285070bbf58fc2ec85df0c8658023bccf3900d23ada3adcf7d28c63ca23a3c5cb0b9a3d04a3190128e8711e43b8877f0e2e4982393c50b20491bf62e585cd1c7a518c71246fb9f86172c2e694631e611a562e585cd1f3e518c79646638b961734732465fa7221ef2311c0452c7d126e2e585cd09351886056828c8bc719bc01ac2a10069156628f85588b7f172c2e693c68b5f1f1c42f455d8a0212ac7b9455b80b6576a2acc78d1cfd047608e9362891f004428f8e5a891717242e6848f091634ca291c5c90b9a02bc254451f8b9a048c26c406183c20182273c4591fed1396118949c89ab0db40c994d507ed12ee02d87aa80234f7400844378092515c0b4442188be239a20dc1bb0a3d079622f888e82f31b8445a401183ca589c0088179007a106a0bcc4bb02f2587c78783992c4e10dc77b84211e46213c28386b31186135436b83cf0da1135637c94551e2505e614d84bb0732589c21b961f08420e6442588bd0b96173426a96051f86518c7988627067e38c40bc8fd089ab1be4a2a8fd08977589c78e44378c1e1834803441b807e3bf2008c01103ca106c1cc96272c3e12ec14f8436886319bc147441bac3e00f41cc86112c4e106c80393f50841106e01e83990c22106cb1384310842214c4008e8109270c6c7a44431807a0e64308823f0836589c3b8877f1fda3fc445b8f79080e028409b86b906123a043fb87ff102e1e9c459885105be1974333838d1eb60a7c47c8f3500b6018c71b8fe7092605e438a441bac4e0e64b21841b053e12ec11f8611007a13543fb87ff10a210847f690071fe222dc7ad84070d66199c45944218732108421890290a0e40fa218c7710b961dfc2568431083a3b7438a44d5807a12f6308937088431734b2a841f0842115c6e144bb8b96173477e8f231e1e3c2477484030c1e00fc35985072caa090c33388491166126e313862508df3b94a318f028837590cb13841b086f3bf47918f0f1e12141c2568cc4886312b420e84e508dd10868148fed1c8640fc204850711f5106e1cc9627084210c41af96432c4e0e6420d849b085a10da24dc3990c2200f49b887ff10a22f141af858309260df45db849984661e741fd88e92921124ea2a846f9fee40bc83390450a0e595221bc5cb17820b4c5d986e302f657ecabf4431807a0e643089643042e1dc43bf835b0e2e10c47cd8fa71f463ee425685072c7110c63b8820917662f241b493e5176d1086b2196270b961734a31841b807a18442e585c926e22f0c5e087ff10a2106c8148fed201a138422c841e883717245e185cd177a12245dd425d8f4e139c45941e583ca00420e0c209042207020f2c209042202f40e0c1e300c317242da40118732004476c8ec903823b8476c8ebf017a082410881e500c23b8476c8ebf0a1a12bcb2b406188361434306803f2c6e213c46188492762101c70085cb0b7e17242ab855b1d9e1044a048eb1048a1ad412e86fb0dfa22cc32f84931172224421085230a4e116403084368843172c2e68ddd0b162e4a20dc5cb0b9a189c3128eaf28c63b1212ec6b50da21d1c75c41c19daa12bc2e585c90b9a0704767855708e209747628dcf1b7e10bc6d8425d8b961734a0341c18b961724a2784f90bde006441541358b96152a008c431002204c4b0f883120ce1de482285031ef504c6418902e802310c41cc84d52c3e0044201860f007e12c40988135205240fc28086b3084221240e088b3047e3c220e0c5cb0b9a189c3128f3d28c6403209ac4b1007e0e6430784032c3e172c2df85cd01421564705905508de143422f88fb026a2124429884b27624e449d987c70f9e22f424d84990382156c25d901328c63d04313805b1d5a097420d864b0c921b8434981750dfa157225dc62500ba12ec25e4559896200fc2808e4f27c21082237d61f1c8e058e23f94cc826310c426a8011096200fc1cc860f0806587c2ee813120524154050865f0cc61434210884910a6213c3e788c31142058c7238179202611642ac806308de3d022acd61f02f2404c9d89029014241542f185e10f4e233409484930b5d058e258803f0c1e1434210884b117a214c3e388492762587c70585bf0b9a117c0b1810b09b6119c809805d097b10e432580870df61bf4b0595cc82c712c4286803f0c1e108442987cf1d42034209ac45f0c1e015c39341318bc210c426a8011096200fc1cc860f0b7e1404210884910a64ec443e87cf0c42382481f81631c86117c25e84ef001e003409881350ab21a540e086230e4f043447a462390f612fa0e0c4b1007e070408780d08ab317242e68ec10c4636d225ec45f1c1212c401f860f0a02108442588bd10924e449d885dd0b9616fc2e687270ab212f4760900d28c63cf402d8ead04ba106c32588f50c921b8434981750dfa0434087947e897b382425885010b7e12f46e3462388ce403225ec6950e4e12c401f860f0a02108442788c30bc2162436886fb0dfa22d445c88a50c4607cc2eb41638c4240fc21884d5002212c401f83990c1e1404210884f118617842e581631b8e162425e86d08c4721e425f446f88fe41aa0bcc5cb0b9a11ba0b1c079096200fc30785010842213c45088c310a61f3c424887d0b92173427484ef001e04a40bc81631bbe2c3c116819108fe1f7c3f08db5111222a422c85d70eb6) (q (ReplayFast.packedGroup 6 0x3b763c586cb0e013b3e3ca8ec9845a175a06fc01501bd3b161b68bb690bb0dc45d847b5900a21743da4ebf868e09b2733c2331ccd3ade1158e669d630dac5d94eaf844e1ada750c15503253a1609e82f09d03524447488469ccf1e74a7588469ccb510c04246b78d6e175a5a3c155168d398e37087029cb70c8c0f14e438072390a727c481012d390e042940111cd38f60d583a69c6323844644e2590a21082705cbb717960ecc5da465f8072117c02d8ecb0cbe0212704c23503c5380e61d83bd182d380661d83d3165137a609582dc9bbb2f2c59083cb176d373e00f828c9b7f100c9e448838d72220a6dec22d298113b62c284ec9b6b00f479d4db18f1641426b6c5892b79204634988109a67183cb204cc5862658ea3a6c78f0e992e4e3cd950a96a70ef4a694b1d8b5255f2587d5e727491d6e315875a8e8305143a046078462181a2efc6170bbd14562c58514823b010408e4b03807e5952237c60f08dd2c0601d8fa495e700fcb1b4a9781ee552a47dc1a52a2523e61188d6c91c71644a6845d38b82174a443c617110d23561e394f4918300dc25e48b7808a399a457c22529f9228620188fa912f090c47148478f3a211a447c2a12b3d22262e49388910f011420e44218c1e1082247c50b091d21ee2b384a690d31614a48484b809205a2415c04504a5207637a95828feb18ac31687868fe71b8419e47df85022362260d4bd2b0e13023e7c1ad0af91e36039844e8eb719a430c86088e8f01bc10e474386f609a23a0c211041e1c9eaa382f28dfb173407f821c8df708ac0c946d7848e103431d872c8d3316748ed46958d2a1a64689815115e51a660ab815315a51a565498b5702aa2de2331c3ad07622d7a321c6990c11181e078938b292d17a607986910981179605b856f094d177e02293a68bb302b414745bf8f3e1c52292c587292d148e11b93e48a2b068c0e744ed91fa559c2e844e3844e07320e7c227039d12a61129534892b0da41b38b1c891f010418f889685bb1ad416e448b8f2a08b4ab095cc88df1164a5843298542038a0c4c12509b1053e9e18b98823b0c4c1294095847e22bca0b88e2806b04740208611047e025401a84050936172c2e485cd029e3cd4803831f0a163fc4208940909f2513c7bc8129004a00842fb86b10bfa12a47f681891c6e514419793e905ba206c2f482af0cce3d6a0a7c11d0082184411f8095029600d4202849b0b9617242e6851308b2519c7a88411281213e4a278f910252009401085f70d6217f418384a9207e053c16e832f04d90626308823f080a017412987f727621e9c45984951d81053e40e881b10a217a420e832b0915047604a8efd0a263c8a04ac61d085200d404a936f023a20c4724411d829641e454b8413023a20c4789411d80ba11742c18405093608fc308811d2c964f3c3de87c70bca4ec446087f91d8210e432482530dbe1e4c18f83190626053c38087a711ca221c28a84e3116612547e3411d8c2208fc24d8155029a094c3fb87f90f4e22f432586f928aa40bc0508e96812b20c482d851120cd00d601a85cb0b9a11ba01ac63f012a123c01a961f0e8d00d68128409012a047431f848f006a1bf419487ff10a223ecb138188865300d437e80370c221e3412941898b9617343a0411d8c7e0044331848f2c3e1d1c2e685cb023a518c81285072aee3f9a08ec63f091e587c3a38f39204a141c83b8f3508c604d204ac095023a1c9c3a3411d8b96172427c944f204a006401085f70a26504c2158fe6812b047483b80350dfa00dc308832904a61fdc3fe881710fa230c73196070a461a540c480950eb613b42df852516a640922dfc5cb18c51496a57852489db1ae416e84ed2b9e1b8cafd40958682181c81280952b7e1b5a08ec12d025604743a386c30eb5148e79c840d006a1bf401b861104a61fe445e87fd11861ffc42885cb0a46115c2a886f9204a025436b45238936172c20f864b1e6a1be4231855086530c6437d411d8b961724094812d09fe1d1a01ac5d90bf2409404a803508d616fa04ac5cb0b921acc35a874728121d6a01acf03047e3ce4812860d0bb217dc2fa849b0c7e047404a8011091e198c81c85230e8e403420488b30cce00d47af40959e06409430687710efe18fc0a58041063e025434a87170dfe2ff412983290ffa590c46187f30e8d025679c8069204a3c0c08e8817063e177c133860d0bb217d424d82af1ebe190c04a8fe68c8708fc2e485cd080622cc33384a12019047630687f7023a01047424095812a41da2ecd6451e061f3c3ad85d90d2a591432196450fbe1d0c7f347df8f9e1d6c30896430e8e591431f804504a61ffc42887f50cc600443ef93dd20191fd62e6811f09b11d0e3e7875b0bb241dc31f87428fe7142c36b47df8a1259523e7d6451e7201a410b877f05a61f3c1ac826c8f9f591479c94512a063c0c08e8041060e18441528f390f9e198c1578f5f052e027c12a87f72756205c13d85e10bbd1f3e79c877980d2011ca02411d9e7218fc008848f023a198a2ecd6450ef1126e2ec86250c4e409424d878d86361bea3adc5cb0b9a1d6a321c30d1f85025623c804b0129176631285d9116e189c41890768bb3189431386430bb2144c81245d98c4a189c2ec90248bbf0cbc1a08f7d02560b722ecc6430086126c2ec85de8c87189431385d90c7e) (ReplayFast.packedGroup 6 0x5122b4bc7850f065a34004832aad2b10342058484ad272a4c115822515395a46b4883b307962db2b48cd7d07622eaab47c2812b495a367d182f4ad170bd41955689896a5a1e43688a69abb12546ae4fbf8c663efab42c671098a1282b41c2312d05358e1dc8d62ad07031c2d094dcad03503c746567f80c6097a3aec5a90eb9506e3c5941aacfb18cc351567b88761512b3cc3b707722e02478c58d11e159de334867e8a33166428c56758466175ab39c67d0c1159c646b8748acdf3e8c017566d82aa1b3c28c48478f3a211a35bc7950dbe1adab35c14909f958e61709639074d59a622480769e8f3d1c043566782be078aa00c7770efa50020e7c1a1039d459625584b122c94f262d193c89cb706ac72d83a6accb0b941934fa38f0a1e0c0a08fa2acc72dec6b483bf1b511a9632387930d494c368a4930d095a4bea684cd091a3635ac1db8b7c9b4b1e543cb8da4acc301743d54dab95d20da457d4d5f9abe36aab2fc0370f520932549c233044e08b4549565da63e4bec22f90ceacb318cc226565781f6060403b56498bd65922b2ac30325314a56965919d06164a52a38d4c128e12dce1d683c3078a2dcab25caf904422dea5c1cb830c661212a7cc61929f159262f686a28b2f16ac2cb8dd29a1359245b083b11a1159261e183ad16dd591633884a4815302ac054821c8ce719cc14656418b42312ab1fc0b5043958ee17094492c73082c1ac5637802a007c0735629830a52ec1ae560b88be421ab03c04d273a039a71ec36b1c7935460ba8d50ac0b0dcc2d08e80aa27054c2d4878f2a251d3639283bd0e9958062ce9226a8271b2c3ca9412abf7162c0d193caa04b4094a5e55e782ee1b7ca68c37129a138f63c5822102a6237e36495bc904f0ba471e48218b3a544a3f1c7f3104e208445687e311be174c0c985110e0155863c79560a9bf18ac32a48ef8b3a054c11480810ba2537c45381f711dd576e27886c4abab23642da55cf8bee17f435155c182a20f0c7a848f18b8e23ec39488f09ea308847a883f6ab7f054c11583cb0b520f7c7a8c83f10861f843f48f50ab7b05d437093a2ab3f0db45fe558b8bce573259ecb3d16760ec46484b3d87860eb459e558786b20d5c0c093e8836706cc14655838f1e05442d19512aaff119c2a2557d82ea52baab8c6df2bc550a60d083b72851558611681550b365962aa5c22d1b6123964728192839b068c0e6958aaa8319a434055358356546e17083a6aa2b091c1258356aa270884a5e88a9114e1f843f38f519ea2064aa09d413297923c644a88f0aa1718ac32954fd8f0a1e0c0eb81612ba60872a7cc62b0ca153de33486828d3b00dc3d488c08c871a7432154e385d20e9aa70c78b0d921c02a6fc59d02a61744a5c8190a9a70f4459f54d182aa1b349d154c3809a0592a60c411081a14f2a5dc24b08221b0c304546783b2039a0bdc6e302f61ddc3be888d1046519aa58c31d249952be1168153297651baa4fc45500e60d72a4ec177091656ec28595d4a8f348dc22d9230958f191c5e34a8f968e2afc5638157151d51c63448542a8cf149cabf84df05a61b12a21c1ad09f950d63c794348953033425450478f2a1b342cc9046908f08cc1e18846a86b167c2e754178d9a1b2c6364eaf8dc21e5475754139152229c47088d70e021d84a1a4515844e14520e7c1cf0ba114562e888a7019a1f9c28a503f8a8640fc29e540981620a32a03d4470b01501611685990a26489a43ac8fb10ea2a5aa00c581041615129eac22d02ea489a812c8a7019a1f9c81248ef8fce138a0e6c8ef03994f3e36586c917e54f26ab8874e9d6f0dcc75b4ae1830a2b829e1d3c306e60dbc55f53c395820dc464953c187962d22823d0470b9d4ebe2cf822d0ea14e9e20a84b683a3054c0e853a58b6253e29d1d3c10e014e263ca85d6a4c3031c5a05227a97617427a4c22902a2031c7a450ef85c24faa86fc18506b93d261e88f488ea355c43a850dd82f6149a86bd0dd21ae2d8286ec15102a634f286bc15517352d1e86b8b471675435e0a88153192941dea3c94bca0d705d40bb8c0ca0c30df438b4e31845a08a453147058f2a32120e7d3ef039d16be02e96090b5e0212352c6a51c621c12731c7b51ee523963f188e51cc5416e3c7859b29794156170832a9abf0dcc1b38d5ea0a308d437e504f8b460f2c740503f82fe13f281cc2e1289140be170944904160d72814c1750fe5409611383bb29bd404e2bf85790362511a423c5a12986211a807d4d50df5403636f8528a00f1e642eb4ff182ea064a6cfc58d1b3d3f0e3cc85ce9e3b191c7e14aeb95d63c727f3c45f08ba489a7e3c009030d3f0e3cc94e29f7f10ec3514fa58f3a546a7d1c14504393df60db81af09f93dee01b88c108ba01743d44f79830a0d6a0aec15d0fed3d7e0228f5e9ee718a48074f5fa7ea221a0f7c03d2c6a1fec9b841d38e2619620e8c1d103de074a7adc04126e1066624084da832b06640f881949ea307dc0e64f45863e3d127a4c5a32b1a4fbc0e94f458a26177a7a0c07104d93cf655c8c3706ce304279dd40f06b93ce63ca86b6875706dc1d54f3580ea4fa2798d40101153afe0388ebe9e5b016c7214f298dc236c278ed0e921ba435a784d0df21de116486d4ee980e614cc2294ee5845a1b840ba87950bae22a43f0882311c21fcc0c9830b0e01))))) (q (q (q (ReplayFast.packedGroup 6 0x443a890c29b052a4484283912882db185c022816ca2ab142c8aa511d9b060f1c5c450fda1fa0a648f2507da23a41f290dd3650a12478a88ec29505364472880d21b22013cbe0228f2ea2fb45f4b629180a2fb141c289917cad6f184c0218513294e1b6a003c6b5000e1b62b3ec7990f771eec7e1566b876235caa34c22b126947d631a82689aa705dc6a94dffa8d25aaa654cc29188e0dcc55540959bfe0254315969b0d160cb42a9962719511e0e8fa96aa812b1dbc3c287830eee19a426880951bfe556433e950b05821a8ca2695cf024e046c14f832d2cd6589cb3e4dff86be025416287770ede1a2c3ab85832d6e30d463f8ab72d4e1e6c1158dff11a15ade24c8aa92a3e30dab57c2e128e505ee608817b18e55a5e746854c9ebf12b47af568dad7630dab25cc290932310ab00c61108ba01743d455d5955a30ac1b38c06aab35a6c23e966eaa13089c0a996009f4730ac24c8c50812b02543158fa30d165b54654c4d309922bac65454fd8eee1dbc3ab54d98c6613243515227845a489a654cc43188a547c5554ca39952328aa34d4d90d4d50fe61a8b33078e2f127d1c0950c563e8cb4d8552a4ff30a45dc83c7165547fe8fa94f2a113321461b837315713e8e04a8fa306fe154a842d64929ed4096113822d15193e8e04a8d5d85921a8426947c1a10a116484440d188be116c9a740958eee1dbc3e084d129ee17bc2f896490c3a186407e81272d5e0acc3ab8095064e5754242877d06b63de48ff4095a9ee1344b2496af0efa1f0430c85bf058618742f88095064612143be83892d6e01cc0c28b82812b1ddc3b794f70eae1344b2482b32d5e049c30e87c10c321df42df82c301fa0a942f985f10bde182c22b81230e7e0bdc085805306563e8c1c490250376461c7048d5d2d0a06a4017805501a20252812d4f706be1ddc3b787570b061df430c85bf0d1652d41c4902f2c9640943e551ff80e62e0a8fad4d92d4d4446053943e812b42a484390b5052e025265ccb4b197141f68fa82992205407614d829522211f2e8a4921f052e49fa3e0c45702461cfc17b810b0eee1dbc268847d08ce11c4a7b860b0bde17c42f99649054a03f416195590df25a6c2a3835f06f60adc09382b3203a51a40dd91872a9e1d5cb42968d2d2e160c19594fd030e0154068964b2dae1f0414d87c3852a41f23e0d0c7219234cc86940d18f525b7c01987c3010a1f043e591f7013e033c0688299243547de8ff91f50a0e47da90dd219095a486aa34d4f70bde592407e812705660b0ca34416782ce3c92a34d4b50f0a1ddc3c1876f0d165b6c3ab85830b6a2364b46969728d20cac0a58165002a061c10e819b2dc203340e587e7114e174463f96b12a115b8662996a118a1556626894f72c9203f42f781272d5e0accaac966aa1cf143428090e6adbf440c886865f21f959ae3bb876f0efa1d5c193854d1ef25756b46954f2ba95426b5095091869556626896af29ee5924161877d2ab20c8c1c496dd2d6d592e5db84991789556623884d108ce049caac501d8f0a1e0c80e5559a9ee048c02996492d5e0b0c07e85f30be20e24b2b964b2b6e5564704564b8efa0e24a7b80530be21e143bb87830ede5b7c10e835d2cd6592c3ab56df87125b760c2854cadb72a34599951f16695b6611c8400adaf428c83d909f8532427ab6ac61d29ed5abe31a96af056e5b3e11c82c8aac7302c30b80452ac5494eb678388a1c3184c9294095a15242d487590e1012a425ab69caad18aa0dcc61551a3a33e46ac28391a296ff04b42848b7eaa2f302ca8b8886a8c351844ca823312f159f624284d12cf95b4619696cf86820caaa46c50728b551a6a348bb716422f14a468bb4ad9b18d49f456cb8c4e3d2ab64c03928b54baeb6485130a124baab64d2d90a164b426aec7850f06050c27e8d5d288d5b1eb639091212a141c84e56c7ad8e144c28490e6ad8f436c28590d4ad8b14249235469965e51a461756c38dfe34ca72cc0191cb140965a696b10f2a1264b5090248f87021447a87c3246648ac46196c18d661b628bdd22b22f6142c91956bf836e5122315c62b2d7b186432a56bb98460ec459a56b98c2212eab5bc32706ba0e22b5ac16506555ace3cc94aead6330d459983b118412c6e3cc8b1aad5f0adc164826906f21002572c36915c95a4e02d87a8acdf1dbc3be87188f5300dc3d482529e63239c01c8f30acd7092cb3754f58086144ca2d4d618d8659aa657c7fb0499328e6518b7a96eb0da424c4b4196822dd465783bb1ac152d6b4994b4839f089c0e74b0d8f362c34a7a4ca39ad20eec65b4b678b1637125a0cb41078e0ec46514b4196820ebc5b3564b836a16d26a7c36b1a9d56f61b595bcaa3f1e64116951ea96b2a4cb254d5d8f0a1e0c9e68185296932ae43d854496df050c27c4b4b99562d2c1d78b6e81cf006c01380e695cf09ccaa24495892a35741b98ae6ad5b068c2c584e2ad571e6c1fd56a98c2e3d7ab51d6a30a995a9e3cd86aa918f21b446356a59f86533ea6786a8ad4750042da54eba9d62152b4fc13d02c9458622d9160a04b362465c8b7d2d3e40946b556a18f32547a34cc1530d315a7e6c485a116f95a761109568995332a45b683af16911a9e3cd86a6ad371dbc3be8716ad335364a794cab878e0ec46554ca9878e0ec465441ef852e07ba0d9d4730366) (ReplayFast.packedGroup 6 0x1be437f8ffd28f6120c2368e331fc618a4ac7425b9c460dd2120c15b05263be413e838f1eee020c1f583e92c5a3fbc01e88a30ffe1f6c5808ebb05f60bdc1918f97025e1ff446187f727561acc30a8409159a090452282771166096c13d427787da0f9c13b8bd284fb0bec77c83e907d611947bb962d01063fbc01e827d0646178475d90030ffe1f6c580427d87d60fa42328f772c5a3fbc77c8083007a2b3417d82f702b60a4c09782411c0a0f747cb824d0fee1ffc3fe93ab0f9a20d413c827d05520a9c3328c0104b20cd4199809d20060f540df81ff11720fc43a283d687ab0f6406783d50e8a08bca3f4c0187d20fac600446588ca056c77c85e1007a0a8c73d45e19df2228c80144658fee178440b93ab05f60bdc0ad829304fa003c23282de8bc31fdc40b82fb05ee04bc2f086610cca0b6c19c83e707d2305c70283dd18461e6c32d42fb9df20fa417d8e4d1f760c045f44e4d85f6056c7dd838f1c230a7c7ab4b0b8a165834b0142fb82b60a4c77c83e907d60f9c7bb90032c5a020cac282ef1fde00f475d86b10a160c7c17d9602948b0ecc1b486d28f67189c324452187d20fac19182ec88cb1ad48014427845608bc5224405971237342d18dc68487090c04f87a6806b3c5c28f84271c9a17242e685211ff600d481984a10bda10a201ac4271c9a14847fd80350c223b6201ace9b0142109c72685211ff6119480d8405007a5c7411f93710ffe38447c287b300c62c2c01a8ed9abf20e62708d5f900212c2e7c28db51fa9148674d803d2e3a185c9b887ff10a2148458193dd2065148683885130a0e5c7c76c44279d3600f4b8e823f0b96172470890710c2a5c6c21390330a423da404f93710fee1ffc4288b0b1ff6100cb90841f0f4e141c09484f920952c2eb8e803d26e21fdc11f85c90b9a128458584a30cba17b4825801708124e64459847309360e627afd57911cd109e83886151d3602842038e11007a5c7411f85cd26e23d7c3fb87ff1ff61e9c3e28f851db2004430d842702165c8a213c08508ae109a7afd71d0c2e5c847af4e118b96173402d805d1c215c8e23984daae43115c2e585cd08be116c1cc970b20355c7eb0f904a91b7185446d96c0ae3b3f5414d851f1d353e16096812b1f095c6e35a86b31f0b3e14b21904a8ea31e3c3a852e788324bc497385070a164b4ca5f91a4ae3304b428586b309dd4666b8c919b0a0e4662b8cc5130a124acab8bc61d2c5554fe30888c12a7e3aa20aec15d26e123a686b8ab8912b574447496aa90d31614434956711f9222e44a888aae2b0dfc9f2469f87da1a7c3c35713846a03740f454dd844e5372b85c62f089906d60da970aae230df4291570f836e1cec1d3570d8dd2151ca1e570b836200ba1fbd56507ed009e0138608ae13084c2a257078e5e1602a86c1b72a191cde39987370c11532e30994caae0b006c0158164a73b005c9ce5703855e3cd2b80c2c11e6941662869058adff00fc24b93e10839029e2e385c3014e199c24e56fd8bea1a0ab7dc52b204d55ae01081648d5f02bc02686ae892f171c2e18496a997141c20f94cb09d3170c2e286b309d110ce2e385c50865125e050849689d7170c2e2812d09d551e69d89608a51700cc04241e58c4e016c42481e52722563a943d0072ad614a2930c3eb0dd61e1a78fc0b91e3d429e03a90a6a1631ba438b4d678032359a856d2872516117485850a5819249827f3d0a51fce51e2853c63b08a1429685690a508b2429a32bc5f50bda195ab7cd54705dd580e30a9602adef1afc35d8786a457140c91552458a0e4912b7ac4b108415bce318826ca9d71c8c2c787489f5b057c0b081049f573eb47d5821ca8eb1e74a7545e782a6064c2f38526a7bf1b9c372860891371e6c44d947527bd59ce33d9672ade31e8c1bf8522addf4b9c978850725a557360bb86df0f2e0fec41f87e1111a238437d95cd0a161c02806c1772019535ea6b93deaddb5354b5556e98c9a5ba2b75c7750a8e16faae8c7992ba15ba6327872c8d5b1d943564027804e129aa96c599093113d63748542811713d42c040898116000404454178c6e1e1a3a0c74124014f16a0b93c4a6cb14042869364a78b2ff463586cf19114e0612382bc996b50dc15e4ca7aa5a0d72227c50f23bd01be037844e82b3010412993c502b1325665a9381192a0eb4653538187820ebc6824cb5996a4e04689521ba4364d12b73c69107e95b9610681e6adc7081410680dd1c12599c0b095d2adc301449cd56df8cea1282b6dc66b0d013cee0c2881d279a3cd479d55078f2e53ae11994ea87eb1e6ca8383f4adaf18642fa866b281a194a79bcf3704995b1614f8f70abfb1e64afe56bb87662c9ab4acf151c1216f260ccc1916560ec46145691965230ec1df8c16acc75a44b3156198f321e3c6d654538a26558a247c615091d4f8e2c293e285070a0ca294da58f263692814c36b20511efe01b87be904f1cd441353a58e5e4e927bcc6f51ef13cd631d8f3484bb102412e49bf86c2586216cc9bf05b155561f6955482e705d40b94b83ad2a2e0ab14c6a105914d562c18498a3ef4cec8b684ad26a947965968c1b076230aa8a6ca2b145e13845115129ac524f3244fd2fb02da487a426d223229a0a5c94145ad8b5a227c4264de78b2a16846f34095824a0252890d07d224247dc14c91070a0e)) (q (ReplayFast.packedGroup 6 0x143c86a53ed835a560250dca1b15614e66206840f01e203cc9cc53e78e621d5a50dc40d082205d40bb8a1aa78b0ecca3b53bb82124eea50dc9d91d1a286a9ccca11277626c29c4c31b240d4e060d3815f03cd4dbe35f84f6a34708b4a0d95c72051413e8278c509a170f2c19b4b73866e2dcc685515386f643ba181c30306361982181c30323020c148ba430386060c7490545718f0e15c44df51298eaa1d4c3c350e189863c92827cb2d209e315a86fc1a10b420eec06694dca14b0ecc3a750718b0e2fda831c4ad0ac92e5e2c385a10b322e5a82bc5a3044e532238ec79f0a961c72825d04b220a00fc914504b807a01148a950418ad21cf2819c59f0b3231b2815c36d06c6300a80dc6690cd61e1a260c0f70d2e1302801c59b18ad3ff61b88bea9ecb185c7b24ffb88823fbe37a91288ea31b3c3a84fcd862a0c349904fc7987230941d98c888ea3166c3a84f819ade2ae257dcfef22fd2ba65748afb06ce0d8c68d4f65808a4fd420f4e7b8f4639ea6b7cc8506e22fea57dcadf06c22bea080c3ed020202dc10e4d5787a235ba574ccfb15d20db46ab4f4da2ce141c8b84f2f851a0a24788c677074d3b9ea5386d89dc71ba42a04ed18142034a07cc0ff01f21292749c18508a9188e30b86229c1f455c0b691089b6b16847e54d1d8832194c97745d98cde0a842ec4cf58f32535a672c231271132fe5dc8a5301022a7a648c6f521bd2c2e2b38d6081d313140744a6ba14a29aa580c6750ada129a579c4c3214d26feb7b84fc91d7148c167456f8ade075c2da48a39d0e130c9cc8015002e3d3422846d389861142363c87d09dd0e0e1c187fe8ccb0c2418d831f23291986330830706324a8a330d1bb0602466a30dc2f7278916ee992851325f9123e2ce849887bb05d4363902887b3088caca43d786ce1e0a1ead68127d5028e0518fcc8673186cb124337ac222dccb3c8b6481470cdc7689063063a028c1ea83d68147028c120861d26de1cfc78883371da2418c18e8339014609041f48207041e3a4c0f181c316aa123c820962f1f0233941c78f6487af0cdc768833907d2081c10783e72c263a4a19ccfcd06720f56051957704810ce683183391f0258bc82080a304823a4cb138ed100762c043ec87fd0e063c4219cc2d306560cde0519627048105ae05081c9095e0352099c10b059d028e78889bf1f02011430b8e0f025e0f7483183090d6a028c0b58fcd064e0a6c38187f70ffa4eac40b88c3106a0f5439f86d30b761ad41c782db197e347416f83d907ae0cdc19c86610cca0a9c09981bf1dcd0f56022829b137e3e0435a830907d60f9c1ea88eb2c050f561ea85bbac463d921eac617008a1c0c3ff885105b2415c3fe88350f9a1fdc40b93ab053626fc7c086b50612383c09783dd013e0e3c16d8cbf1a3a50c416f83370672198433282a7205604cc1ea8fc70b75202e30c867e85b31434579416b9e223a4c7e683ed111e3d944df8f810d6a0c240228617052a228c1c787f70ffa220c9d588c3208250c4815866d08f658cc7e393e720ad028e78889bf1f020c241f483ed014605ac749888f1eca3f3414a838f054632420b5cfcd05b2141c820813f137e3e04184804507d20fb414d87030ffe1f344058f652c1e19bc148902b002e026c256816b0376035216cc9bf1f020c2402286171f9a0a6c38185df0fee12b4815961d05b23d92051cf11137e3e0430b84131da2028c289812b1b6926fe1f483eb20c626fc17b831f2b0a3b424dfd62f2082418c35985070826020c0228617042a0fa410c8207041e0fac1f683e71dc6561417782ed1da217f4094802519ea344c14889bf1eca3eac14b8b0a9dc758bc82090630d66141c2098083008a185c3b987811ff6594419185f70e323f3414d8f2f2c06115ca3d8ee29ff758bc82090630a0e104c04186171da204b46dacdb51f993f1e283850d2082159c82b4fc18b96553244cd54705e921de2d39428897f17bc33f41f389121ca40d288fb1f8e22640f98877097d2c7e15a93e88a7714ec22a47038c2a3f0208bcd5f163d044608881f3022d1ab63c9883f1082238446586ad0e053fce1f181750fe13fbe924851124993f8e10583a68fa3161c2448fc6845f08bc07987d10bd13f56377835b06ba0b941c54fc7a97a559c2b24fbb88ce133a7cbc73529c53e163d1823927c93dde3d1971491eb016c307845f11e9373e13482670bea373a7b4c7a30a453d5ea6794969e2f1e8cb884ef9a7da2a5a357c1ad274a16c40f386af03d13b6614480b12c7d3aee1bc8f7885b71ad41c782da9d370dfc38d4e7b86fa1bac38e4e4d8f325084ae84e33a5d6468a711cbef06e23152499cd611d1911e623c956e926324cc498802e9613388cacf8b089c470dbc1b98ad6832b0654115956c8a9f1bd42a74e118c22093a702d6492ced300633684a6959b08acae64a459f8e0872459cd61064d1fee30b861125ad1d1630790e08bc331543238c52890700f412a87fb019d119630c867f081317d42f6865287e317ec2f9865286eb18042f9867e866b17fc2f8867e8667514415e42fb84924e0213ec81d1e6a3de213bc6eb06b1096eaad81e284833eec0ad8e11200609f41c78f7701063be401e83eb07d258b47f782fb05ee04bc30a88a30d661fdc3ff87fd27221f6c461882d16023aec19196511f2e17dc7f9824104b6) (q (ReplayFast.packedGroup 6 0xda4b1d89dc882f3e1c0bc89ef130616340bc8603005a17c42ff840d08221a0c15182931106138420b89ed1d1a0bd2441c40b081e10449a99335095a45a220bc9830b1a268c3c981790816103c270892707c61b8448c92ad265e4c3c91f904b082e220a48cc5c30abe12244f59429123226aa490c9c3124228b2493c40d082227b474689ce92430dbc823491fa5fa141c98b491d8eea1d5a48dd34122b612bc99849198d26196a488d0a5298a5242486c2292b7923361b5954a90ef10342088e8d0a9a58ca1c6c7950b9d088e8a184ab228905e619a8877044605e47c38583082222244d1838d12fe2654a308795058a437c4b1487782f21044444893c844705e47c385832ade066c208888907c2268c1118957120a1e5411894bd1162233449385c1081a10446de8ff320f5088e0148179003a55bc0cd83e1134600b401189110446282c48c8795044e51bc50088b11262170420684111b7a2472111c223005a10440bc8889003a0594ab78201071a180c48d89790f424f941bc968a844700b42088179111200740b289111f0e160cab7820d03360e344d1840d081e5734b51854d099e3a3411185c10f2a089ca3788a711621f9c43b892f1219088e49080c70445246e1d88911005205e400e841111120384484840b0822031c8a3491182f23e1c2c1956f041a066c1f089a31442246c9cc879514364f2a1ecc79307b1242e11596aa8fdf407487e47d189c243720f9c6910d26275ca1489a882f328d41f089a3081a10440f987d11406282c5069613140e24649f185c10b0a1ca4a4b817914091f464d1840d08221eec4d794290fa2288c5198a2f137224949f185c1034a03c41188a2b19ca3a3445889e51fe624e23e8c7bb135e50a451a83e113461f442e187290fde284c4db865a8fdf069439485c3285228d41f089a3081a103c2c385cf116222b43f788b90d161a4c26789b1121603ac9f1823113523fcc49647ef8dbe1b844d4938312211f4650e8a2d136a247c2cc86930fdd1eee25c84d883e758fc4d78a110fa207cc34bc6910d2e26e20f9ca3503e628745168a2f0b321eea50ac40d08221b7c3708a269423171c51a83e1134610342088a0314162834b098a0727c616143948a0502f23f0a3e8d63f135e171c51a83e11346103420889bd0fa2280c5058a0d2c26281c9f182330b0a1ca450285d302f33a34452817913a91f464de963f135e28d43e881f3145a28bc478c2332d4107ce478858703e523c61f089a3142623c451047d18ec61a445198a2f046606943e849af946a0f844d18a11142e286450a85c127c6161439489d70b9e1b8445688b90d2626bc5ba89bcac7f13442a9963ea75b4eb47544515878e1452a5cc40d081e50c24a6d4b90ba5233607980f1129a50a449f485b8c1a216c4665711a5c60d72b83c22104522412aa6c1770df5284e20684110dbe1b84aa649d7881a10444eb8e8d14252446206841112215a065159423135126ce16289789353103420889a91d1a26cab3fc201075159c6206841113123a344b74a27944e3a344ee565bace2229a51bc79d0f2228da35cc3cb28ed04de35c8136ac7b134c26e943181fe133a4dbc6910d26285ca1489b6940303cc0788a00a85f1a4458d5313895a4c4a303c0c70c0d4e3e01680230052007449851cf891250ba84cc61716052526957912f095a4a9a415c2110f0d155e20584110aae4264282850f2665155e205840f082247048e791d323b6155c280894886af185c41542df8dd60d5a09bc137071e0b7c9c79430aa7306ac1d151f7847e00f40509538944b185cb1e4949943a3e1c9f689491449342e18d831923bd2dce6858b729fc747dc7f1932d095e455a94bd29706124bc2afdc78f2bf558ceb19963f824a2402b19d45d1201458e91e84ad22113f8e25584b122c5240648085f1081617e420696330caa2baa1aac2e106ae0d543ba8fe2ac6724044bd56258b12596ab0ec61726e1584e3498691140326b4a148a00ac231dd43b58718ac1f1e7c38c4901933a2654a6b87992c1e59d4ae885d712f208b41628900ac1f103420584850c7e533a314c6292cfd57e614994d6ab9b102c208948ba9164cfc8ef850926bd4d0e4d2896726862672ae3c3e307ca26a2acac6932d41560610581691c1155e62c38874aadf103c2089706aadb03c4ab4c23102254e2e118938b2979559e349967c91c71a4c7e546658b46089c3c788e32ace52f2330c6650cc15376a6e81e2926b0d2413647ef84623f2a111c223142e27cc49a8a210b8e03cc1f081a12ada1fbcab4556d881a10440ba81772a9b27847468a28923b28147f98e8d13a924464888e8d123928ee10093e4946b553451a8799147555363c98795146553760d582f4a10308dc20049bda9ba25e2497c9bb137a24bc0798ff2a0f7251474689508f8742043e1907a9f0f103c2088f86a9c71a44b5054dd857e535e2f885ff0d0525264a485a90b4628824a4c94f0b36255a048c94f01222522a60c5470dd25302a53c2e1064d51fe98c93230a024bfaa28c0c709c950a6350840d081e04242675421a5aa4ba428392f4a837081415e53f5a5e6117c86150e5a6ba4cec2839366a133102c208935d267614248ed50959d1a152a048c92708ae008c205801d120a0244040909521ca43642849098a1cb14142809090a12b102c208909521ca) (ReplayFast.packedGroup 6 0x347a117c5810af61cbc2de40e181c20f141e18b9e81c334fc1e58b5c805300a4863845d25fd00a622d845921a50076014822f133a00744db94690f0500a601480e0845f57e44b184db085e03864de80e1045e24aa070c99509c226544c1892b082e25ac4ce879907de26f4137801d01c251bca57817502ee5a02070c0e12de224f22dbc22b2dda1bea2afc613083d105eafc84168a2b1e64aeb4417932a105c137899d0f3200744958989130605dc0aa95d6882f105c4bd44db885e26ca20bc4570a2a136ca148417121226743cc801d2ba208c445587d30abe0454078892c882f115c20b455f84620204a54951c8aaf11749664515885e25e4162896289c325e4217c01d28e9105e495897b01022422208d0bf08b24312207c45b08be4b7a206c6e30fa1102e119838d879253b219ac6931df25a9a00ec01d125500a64bc82c529ad00764ce801d132a08b480388ab119600a41af8335137a25e4b6c9342803b00741c68901081a104484a401d932a102c070826f00520d7c2078f85003a25e41b389cf13b2279c1d994b2881f08b4014801d06be1044b6c897906ce273c4ed89d909da523c4ee88891289102e1c6890108fa0384375802906be02442058a37003a25fc4b98995134a40cc488440b81c23e144bc438d824a00a6a2e802884df5304070402980522402048c79f0e2d00a604880e10a8e00741af841104de00a44bc89731312260c4ca948f10d224f44c693ed1112160c9e289a4805303841f787a3137a00a21b4c20327c909be1af80e1066a26f44bc8f6904dd0cd61b3896e84df007404880e10a8e5c1c4b989091312260c4ca896f12ce24f42e280f1034216747f9889c81230244117c90912f6259c4ce8229010203c408a87d3115657444ca4091a85226f41b389812ce224244bd842f010208bc4ce402d88be4a3200ec01d06ce25bc00e836d12d60d7ca53401d86be03844de89790f464f9411c802d003a24240788966805b03843d18029a7ca080ca498022803b0d7c4de8979005203843d18523003a253cae389d902ea2654208840f2a1a2694afd898c80471bac1ad401d86be00a4208840f2a1a00b4205801d02ca008c2af85b70122054c0bcd1d52386141c6564091805a00740b280290822103ca8689790b6e155c07087a327ca08e410f89bd12ba24fc4a989570122241482d8547115222944a8888d27e613840bb85270eca1b8c47b894504ae0d52011c02d003a05941af80290822103ca86840d00463a340bc815504de25744a989510d9e13848ec426f805a00740b289a50b722c720bcc9cb1282270c4e08665138d008e301802d003a05944de8023081617e420882f104de46140bc8363066225048cc8153232d05e6016835f005200740b2840b0822279c4a289bb0d9e0f446eb402981c225e43d189bd005217fc39893e504020ea414f828c81c3268c28a80e106e60e32070c179127a0384501833506d2566c1698515082e268c34b86990c0600b400e840d082205a417896972b991a6619a83690e620384a9a89d48d2f08b43ca86e102ea1f8a0bcc0e102f227a40168515003a06ec0b28417045a268c3ca80e10816103420784112a1a280c2da81530b3a1a648ea91c30a9a141c74695bd13a917c62c58498871b26f428a817913460d7c1b5837112de524c1c6455f8abe16142ce89528abf255c2c88a2c8a2b03849c74091805a00740b28090882f0384505436986d226521f1c59b09310da643b8368871b25cc1aa896a86d305e44b989a3082e26942cd838d1152238445687950a2a171c20784112a1a157c1f186e129c20da44de869711721c8c4c6455f8822103ca8689dd0abe268c3ca89a5082e166c1c688a711ae53aa2afc9a3082e1b242af451581c2282c28a855f81c2283a28ac9a3082e166c1c68981285203844d694231419105e0708a0283e7141c9a440eb8dc22332070c98302f2268c206840f082207cc4fb950d145e170c2c68a351466105c8a68e8d13ca0f8c37085cf114a22c4070855f0ac2122445a8a190d1652e4267892501d624e41188ff281c3268c4c181f3146a28cc208840f02f227dca868417229a28bc2c685cf1152238428a8823081a3a344f280e1081617c4997441783e61034208841714563a344f28a33146a03844c1840f02f227dca868a2f0b1a268c20585cf1152208c4708515266a17c62d9959b05a640a449c4515881a104474689e50dc224e40ba836b280a1c0220bc1f31466268c245893881c307cc51981f30822103c0bc89f72a1a28bc4ad81a3130616344d18029081600743ca946f0b6a2294439841713722a5c50c851501c2249444180c722b214249c34515930607cc208840f02f227dca868a2f0b1a102c26889ff082a154c99d44178822103ca868a2f285226f428a84d90582269a19ac17912e507ce19a81f30b0605e42f896c5123216d4aa789f32cfa1a4c34884169233103420784112a1a55bc4f9820d2cfa1a2c34884cf13d5105e4f59429135507ce19a89830be217fc20b96c50d060a8c48c858d03e6220a48cc731124e25e4aa78f871306268c50a89530b4e1d5c3b68919124124be967913c83e717c420b87312d8a249c4bc954f1306268c2c684e103e5249e3d0875683e7103420881f3136e28a44ab8e8d044a27841b4878283e71264b3e836903e52466516849906be)))) (q (q (ReplayFast.packedGroup 6 0xa9c52f4489905e07ec2928c1f035607dc0b788930b0e08dc1f385650912316c2e686fd043a297c08489268a4b24dc0d287290a4a297c16282c3178224945ee4937846e1e845fa87011eee2acc6068c7518e224ae116823c9253041c0174525846e042c3578c6f0a4a03245e082bf124f31cc9c18bdc8a4b08c408987d3115614946394925876a5482491c3c728ed248681c8c0c859b42041664329815a0ca2376c53d103a1bb417849198c3a2bf2277c12d09dd245e2fd86310c5e01dc0174913844e36d2488c30d049d243e11f8f36921305541b68177201e0fca463d3a7118e1aaa445c59f1f951ed63da86288c6718cca0b440d9116103200ec01d2ce51cde00e8736836b00740da425b803a096a483c01d2ab5241600e96e292070074b7448ff803a4f7a478c01d1f5923b600e95108c870074321475b803a1d6a451c01d2ba5225600e95c49077007467e482b803a4db240ac01d11d9204e00e94148e5b0074396417d803a05f2344c01d0d1100be00e802e8c13007430447d182ee3e923d6cc9107111ea6107882a8677089c19d45938b26473a353c6930d4d1da61f78b7285b70c1416d475d895a5bfa3a2c23311291c0e022961c8cb71e74b3a453b8c6e14ea300c03d0e050b6630982d88b5f185c3a2411d8c220472213c233084d148614f8f6c811706c404543f18dca16fa1eec79d2c310e5623088a2872704f42904105803a0a9417d810480bf170c02f4391845a527219dc78f279109163c793ae82e709140b94325808a36fa16bc2210eb90b561b695c085530f44ac1427588ba16ba12cc5a71bcd03d61d6967881cf069cb33402b86e23b92013c0f504ea2444073837505f60f94125824704b2227406e8027274a25d44cc896d13161a4c3cd8c910056170c3948987064a2682015c0e7049600ac123801b0dd60b7c1ae837b2b01096607a82d705f625d44cc869307ea0d84154896881eb09d4085891105ae0bec12582470492266407a833b04e6495493691f304b20b544b4890907e2268494186110c8e1ea409290ae867709d4162895e81eb09d4162891105f603d4139895e81eb039c1ba87a112da1c0416b802b003625a40b480f4864b1b7c32d42d785ae2272013c01d06ea039c30285f30c0217ec9be8027060f16c4b8942d784ea0dd412482c5049651cc17d899912e225d434983ad12d20aa43c1822b12510aa6125835f064d0a9e064947c84eb2664483891301ce0dd411b86af05f6262c4be9383132108f6767836b0d3222a207ac24b049249b418391f281cf264411e8927127a170449282c504ea03d4073824b04920dd4a3982fb07ca27d44ac892307220e3c1db80f11392242451c83dd126d08f63cc82fb0d26249c49e892507de03d47e582a7047a252c0e49536854f249c49e82fb0d263f2c2d0893a84eb09d447880f5049609241ba947313e225544ef89fb076e0a9c4e2427591e203d4125824906ea51cc49d827513ea278c4fe83b713920a9e1bc832484eb249c47880f5049609241ba9473054e0aa413a890485530bec1528132854f249c07a80e7049609241ba9473058a25b412582471922241c3cc82fb07ca03c44b8898712520e446de40f5924e1f444c880f512860a9c4e887e313a50a9e125824906ea51cc4e6894303420b1448789e30f325a0c4e940f5849609241ba947312e20bec07a8693133103d61258247054e495c16a80e7072a0e4c17d8927132224f42e083e501ea0aa41568919102a204c0ff833b0ed10aa64938991127a0bec078823d04ea240c6da892284eb0b14490423d93f20b1448b40f58496091c153925705ae039c17d82751322249c15480f101ea091c8f48293047a0a8c49c9115007a1f8c47f87ac855353a441d82ac854f039c17d892713220aa415382fb127a0f9449d8999034224ac0ba8928927b08cc1188227128e0b1448149198f3a1e543cc89fd147224244e447d185f61f4448c89fb12aa2e4c5184939846624e417d49198fa2246249cc95912631a4c8ff492185f624844a34915844e245248cc91912e91f4612582471922249c124837528e60bec1f282c512e224ec4c88999130e24a448381a10f3203c46de432586ea092c3e88324925b089ca0c48dd8b162372493c92712bd24ae3cc85c10f6e5542493c0e705f609cc48840e7924a039c17d895f1322266416286930f32241ca0f93f32aa1249617d88f1128e27ec490c22713fa24544fc48f1922224841d8895905f61a4c47889549243264448cc93b0fc625f248ac6931b69244e17d82a5059d039e0738911849609241ba947312e1039e49d83bb05260924073897d019a446a183c307231d2336465941c916b08dcaab42fb9322259445a80fd05f61a2c16182c11332257c4ba88cd046625c41d791fe92135bc4125837f2e0a0c9245ac965116a1362482c91512260ec448149018d221e0a47ec2331f952336125824907460e94106877705f522e610982bc916b042435082fa9117222c47e489d8be6180434148838e4a549243bd32524420c2495047e38b4251da3e8d0812e091c8e125824928e51a6e34d82bc8e030de429146fb8eea1db451d83a68d3305d43f08823032640a4332c14b2b95180e35096448bff14ac83645f9874e0e8c33b862089c31df43b7871489b71b9c31e442f840a5b9220bc5910b5216746fa426f877e) (q (ReplayFast.packedGroup 6 0x124c77e8967073211b47818f2308b6252ca7a4209a8aa1be471084931d56085c104839908da201c7818f231dfa252c283845b2d91082631f814b002225a473041c18936082441389651dfa152428f8e61038200424b2c51f0936398471088270412124c4b286f90e260e640088f2308be252c28996c892cb5154413449b92da00dc4138209092625941cc849b28aa25ac09a496d8a3e25b40e0c14b038125b628f8e17104e08244b2801092d7115c37c8f4a92d304c4030803492cf124c77e860f08be2dfc78796431e460c2c77649658e265152413c8270b9a13624b1c7f9117a38e2413c2111c923c4c249810b12c63fdc41384732c020e624b1c9591c923c4c01b906702463a5c4b187ff10a257242838513208a587c76a49638c023f424acc457042124fe7108e37008a24fa10dc5ef0ca5085e787961f1d5508462e684d28413086c10b82090422256422b896292b3082410b821b042225644b1c1351f552566104821712c6124c10d85cb042217247d584711f363ee4a2a86f912b1258e7798e2d0436085c2e5820904223eac4b1854c8ab700dc2ad49639d6a587c7d3803709261be44b1846d100e3ee47cf8f9b0d66116ca464963806e124c1cc8011093639cc7a5957708be3e6a185c6130615257e23e871892b7395c72385071c6d2566a7a86b10d6613dc7d341c18262070401a495588fa196249fc4931c6e516c72b45498b961c4c23b8548892724fc7918fe10632419c2498f911dc204f44aa82f7026200d4b0a94551d4e1c4c008493f92aa172c4ac895b127e3f424aec03700b6021a4adc4931eea3bdc18f8eb9027a0bdc09880350022585473c495989260bdc098803506360c747768eab027a256400896151cc1256618d89550b9624fc789495592aa3ee47ca831b1de5255e012828e8927124c18283011e45124e16984931ded25564aa8f2306223bda4aac315061a3f82185c30b24d1254e0928e4e928f086c10b82090422251a249c4931fc20c047c849518c6219524a7c589166111b62e585cd08da5c2a4a5c6b30d6a3c3cb218eec928f3eac724818f1da9251600a956a83cb079421049438d621acc35a944f1efd24fe389854c826304c449f8c5092832c246c58aef06e2343a49fc5c90262312c2c28c4e927b36142c48d8c926f24dc6e98dd90b1e371a49bc9370b3616146ea493b82ee575a49cc927172216245c549379b9a16246e249278b16168c6ea4921924216745b34921971616145c445598bfa17bc34141318ab24f7409845598b9a134c25584af0ab2147c73f455988e64f7409884af0ab24f7409884af1242249630e93da9243147c74b413182623fb4258851f1d1523ee30e8682904f405c2308ff68fdf13f439587568df7167c24c43698fde495488a829723d10d661bc86fb2c720d643b583688e8f005ca3247299e6a2072376d3ad2c111aa630b80450a0e3b9a33cc8d905e905fe376817f0a7d193e2cf94768acb23043fb87f9272222f4756832f0ac9181e2d086068acb583432545258c321a02244c0730e8d0696327864d0c1103660db873b2a3502e605c86790519000e0018c310b0616c46388c6f189a08cc6399419114a224c29281a517ba557406c8489183d06960018c3118e208cc2c188e318e503662928003186231c4119858318e6506445288930b6231bc63180d9021255743508c1f034a1ca4a828563090e137c26782c109ba1184233948a8a4b000c6188c710466160c63994191162211406c8bc129d20ebc60f81ab05a2048c704448991f6316a06cc00318620364638935515660d7c1b9836718ea30343cf86eb2c1e07c638b847d0a9503662b2852517822acc0018c31130e19f424487570eea1cc43968c1f075a2fd40b081f106be0dcc1b38c75181a526c1ad88ed01b24b8a0f8c489230e1d5c9b7962718c607c4a1086a90aca000c61884890eae1cc460f83ad17ea31cc3cd8ab302960dec60681752bae31c2354c489230e1d5c9b7962718c607c42a690e489131e7c63a848918e1159663881f1000651dc6184525989a000c6188c7103e22acc29281d728ee4d541e083af06ce2fd44908c1e8a4b159463881f1000630c42a6879f0a4a261c3ab87750e62240c60f8091075e0d7c740456583e2000c61885650d520f041d78bf5183e566c0d593e720720c8c3cf875991e64bb2354c1f12639159663881f1000630c4a3b8ab318c607740f081d70b62000c61883c1075e2fd460f815f0e62209c72d903909fe4b9c1b38c0c8a4b07c46208c630a965b8420a933b03c2455c97d829b245907c66388ab3000630c40f8833d18e91226559800318620cf61b9950683e31e7c6318585230e31ba001c057000631ba076d2250616480a001cc710006313202bc7a1230d000e001822d1565000e2c38003115250646394003926e42041af87e100061e5463a837d1566303463181751d41000e41187e10b0e24dc840835f130a52f445288a71156224c0f8886d0fa6232c19e848914be31cca118bdd057e2f04064938d02263f2c35484b703f2015c07680030d1e1a34307845f0ac609743de8849010e3a8420f4489858631cca0e8bdc867b24dc840835f0eb21d843948c1f2b360b4c19e8c0d1e2e31d4559822d29a2318a0f8c82f27e607ec0f88525183e1cc4aa7827109121d643b182ab17ba5a3c1618bc118e6) (ReplayFast.packedGroup 6 0x1bac5024b159b26365c5588d9b2c4a3652589cb13162a162458c4c31956e30d41b38c0e983f00240b24c0d8b3a166c59c45919242374c6e38591171924865cb892097e32eb45d28c50975b2ea45968599165d2ea62ce9640974b31e42ca8b329727322455e8c3b18da31dc5c5c37315992e062d58b3296ff2ab462a8c512bb231325becbef17d22fc45fc8bcd2af22fda4f2c04321e11bc637889e496eb413c6154b7398aa2ab460395b918a12dbe1f4819696cf16145d24b3180aa4fa258ec6171e592c3e69584991a1d2c2637a854c95f330a4a778c4295df2fb4614836118092ace64194ef1875297e62894ef185529365518aa906de2aea522cbff157a0dc46444a3b955a314462a833d185528e603b8906946f139c1954a3587820f341e78b8094671b041934a318dd2061a517cbfd15ae56ac6954a2d8a6e0842515c0b5051d1ce639c87350349285e30c8a16945318643414a2798421c946414a238f2a1e2c6fd4a21a9162ac250ec781042a150a50dc53f0ded286647f8714942f200c34043ab8e760eaa39ec8030e7928562f58454938b007c4e245518a621542509c01108a928462e59446941f08b4a0948318f4620c2506c01108a5282e4a18266940f272c1084a0586f61c5a4fbc15117dd1f064fb87c108be4582501c6eb06f60242500c79f0a9127fe72c908a93fb0d9c60a49fb967230ec55e8c891906581462b49f988da09b24fbd15122b6117484149f5869208420bfc1ed02fd27ce287817893e305e42898cac93df19ac39a860893db3f04378860893d7168c5ad49e98bfa0a3a4f3c5532162152a4f2c4410c791d461168750937b35544de8da68a7314e40cb49e38b0a166c6d149e18dfe1bb24efc7372bb52776284851322d5276e2e589d98286511a4ebc9d70a1e144496c49d7a5aa144c97a49d58a1a469a4e9cdeb1bde168c5ce49d1975a166c5d449cf8a26144499d49cd939a471484d845b239527364e6845f08b2424a4e6d09108ba46f24e5c6f30dde182233ac67504212726854924b138f117c91649c5804a061a4e1cadf1a86122c6a449c18e161c4410849bfa8f60c2c33589ac937b0dac57c49bb90061a0404a89ac93732df41dd8d6a936f4b1498f86ff264126d622f90b4805b42b44da802d216526d622c845b216d26ce47f8716932303340648a4c805300a44c892f6936345bcb0591568d0f200c3ee86868bf31bdc3ee40ad815a17e414449af816e3c9249ac639126926b64c486809357095c09784e7069e200c30440ab8156519a4d4c52f1349269e29589a5845e16d24d1c26d120e05f40cb49a18eea1dac38b499d83be07640cb4999a4a60e2a4cace01078e0f2459c4991a616117c864498da5960c7c8ce48db8a16236a4c5c3152d85262647f8398930f133c26c4985ab9e1d6a4c1c317244902a605480e2930302bc071497f827a00ba090c1210232065a4bec6890a8925ee47f8979812a0e624bac0bb005d045e6af8dab022d25ce6c783671ab525c63e4911092df00f4768496d8f021dcc38c496b863e4c824b4c4e705e1259e18d8301256515d62ba87a88aff1cdc2bf43a187420a424b2c0b7094d256e30c962a92b30ebca77466191b23582076c66101da45e2410c15506da1e741e1882086b30b841ac494b820a0af24a3c2af0171250e038806d032d24fe22f862292733de427d4899804a05a20bcc1791132476428691be9133140428191c6909f02d40cb48318dd64182413c237295515f618f94528947129425186750af9204e40a880a8913186440a96da80230044244408f8022023a319c0110c65201e00896f88203004408048038022406a2b8c0110ae11fd600889be8fbb00448944787802229123bfc011276d1dc60088ed88e4f004444c469f80221a7a354c01116dd173600887268153004405445cb80225bda2e4c0112dad152600892608a3f00443fa44e78022551a24dc0112b4d050e008814289270044ab9447780225552237c0112a91019e00880668577004415d446d8022513220dc011161d0fde008940c87330044409430b80224ef210ec011274100260088008842300443c341978022087209ac22507620fdca42413191fe1c62030c01103aa4e82007c00f000a034a02fd5b5127100d601e803b22ed0046236801108ae11dc20985cd0b9604d49e3901709ce126a008c135042211b42358481202e0e6402f90450022065c8334011826200d476a801100c23a5a0cbc4770a0e183c2378853109e1f74461841a80bf084409a846d09020e6423590171c1a11dc03c84930b96172426f961f2c86419c76a8f830086144c237830b0d6a2124429884f29ea205c3ee88c30dfe017c6f488032b7205d41108df12b16065a20dc4770a26010c2498131006a17249e8841b2d81126e4a98398861711dcb21906706163e0a23bc477026a173423a8dc288ef3fdc236cf89026908260e181f18536120a0e0c5f70bde195209ac1f11c92515409a86f912b207c40e0835f09261dc43bf8e570e2e11dc71b82092c3e590c70d894329e908260f88e5712b2391c4ad86b3127d07c60e0820906be1dc42e5877f03e25152104c1c106be08242498131006a17242d985b520ce25640dd861508da251c76a95dd001a0562236c73f0926587cb1390451fee085e35986a884133c4c71081c128aa08240c788310df2))) (q (ReplayFast.packedGroup 6 0x2daa827d17d22f5412e33e801d107618f20becd270e8e009c0249363064605f40828ca6a08b01240ee81d7011d40763bb82bc92071ba404a879f1206084280dc54710390b6e3fb881705b5405e30c864d13592d46349869116a12a560ab815515293c8e77c831b06024a9a77cd233060a4812181c67b1e4503b618180ec8fa33be43e8500fa54a4ccc996813725113ff6986889e9ff71cf40f1464f98da30bc3278c669bcb0b941954de38f4a200a14ec0cd053916266f285891bc50c6610583189fef17bc33c4fed8cda179269bc5bd080a39fa0dac1b50b011f4669b8d3b1a261f4456c4fe1985e51d46334d8197fa2f9c1b58aa2997324cc2a64b4b85e6573c2e64141828236024dccb4b137232e27e8cefd0d0927ce39b821093e300240b4417993e205e428889f29f231bac38a4e239c462ab21b0caa506c22aa2497d2cf125e3e4425591369f870eb46104dedabea348e5f5947517f1343669194751a19375e6f68e8c8aeb15d46fd4b6f828a05045b782ee8bc3178461e46718ce2129a609c363182521765e4885d153d19d63d08dd68ce319c433a4fb99a7612646894ec59d8a2a7a7d6c23529550aee34f8ebf057529365268fab9f560dccacf4fab9ffa30e27d3ca01070127e62a489f89bff1a4c6ff4fa5804e0e6268fc3d3078e347a7cfc2c50d053e6e1f586eb100512362f5848c9f2b16fc3424f91a59e44ca7c4c67d13653bb60228eec9f0f3bcc4054f83a6ae12b499e4f7f8ec654927bac79f13653db647f960e9ed33bcc5144f5f8f3e1d5a7aac46b130d287650e89ec940f0fac5034f4b920e25d279dc2e12d7d3cdeb878f1e9e5b0fc400e4f238cfa2e7a789d16d0386476a787c0952ced3c0e33d89cb1dfb02543ee4ef9a88e522a77bc5b103d53bd62e48a2893fb27f461d4e078736381c17a4c1b983630ac1d98c56961715349f58b0b1d193bce2fa85ed0ca9279601f89e49ddb00f402090f69dcf025431e83989dcb06ac6564ee18eea1dac38a4cb199962b14658833d198d086e2fb821a9db314049af4c09955e30241b38c2c9dab0ecc6104ed1954e0ecc55e4e679d6a30bc7338c669d7308d40f581e3041e1f7439e4eb5983a30bc1d98c6c9d5730bc63683cb165d3a9e9dd84d89d43545c286924c973f1e7c50c4b6b96d62e7c1d98b789d2f081c0f14e8b8d26547a73fd33b2a2e492273ccb35190e31fc19d8c229ce717acb7e44bf8bfa12fa693c01928ad2bee57d95171c9128be5178d2702ee2b5a6a1d56322c52d56925956326792d3e5a78b55245e12bc8814b55895612b48854b4fa20a48a4258923e8633080c0f142098632082259ec22d1d411a5e1b586968f2b1e2c3ca43d784560f5a12dc02704b5179e11085e687830f0459e4a35946a2d3a13fc63704fd0f061e08b54902719ac40949278b42249a481c9032dd50ba639a82e894471e4c51147338f424f9a360c6c11a8514ee039853a81171ccc045446d84ae11b246fc0391ebd101e20391f68f2b0dac46f43d78d260f5a26ac22b09a9179e0bb85e687231e541c848fd8d2223f2730cffb1039395e2d095fc97231bd479d45c98cd2172244ad51511291e5e5c887971731393e18c831b2355392699d933f0a224702723c8d929e138de18d8305241138b661a87a797f20db455b44b389665a1ca5e441f8f4e212420f49f38a0a27cc99c4b75ada62dd2710c5f5003e4fa270dcc3519020dcc55b4e179b360f445bc4ded8d863df4a074dbba8961602476d51511d9366666c8d011a2e3464abc8d10962f0dc46cc49bd86de0db458b4495892a26f24b6c96d1311316e62d81969b0305140cb42e985d20e9254dca9b156135c601388a2970f2cac62483cb18512db66b88b8693fb27f455e466396da198c68c83b71ad1198e33183c31a0d2db65bd866316d935c6b4883cb0762309a5c3cb392d762ca23cbc5a70b5637b23c8cc83156e319c61a95bf166504d65c38dbb1b0235c43cb81348e974c7c90f90cf2c024c1a1efc7910e960f7a6abcbf919060f44599426f84de340207ac0f51aad380670090d09c1b166c6c64df18b3e37c2656c0b5052127c665689f1290605e25c8d5ad1721380699192212a7e4c226fdc1430fe92e46202859b0b3a2e426f8c78f298e50d26f7c78f2cb652f26f5d69528d532ee2cf85991b352b2e9e18acb2b3e32ea65ec5530145326e9fa92d493db27b41084b3b99362cec6494b4f969e534c65e433b877e0cea66accd5196d37a64a193e89bcf035c06d802e8e7b06b439e4b3b87962cea6ebc72f04212b26a3a8ac8993f327c0c94cd5a78233526eac15f02c200ba39ec20f0f5206ac39e4b4f878a0f0c5a74dcd8d9a2efa6e2cbb7153e0d9c5d9446d825e11b26e1cc9728ea324a6dfc633141936f62b685b28e531ca46484909845624226dac297215d36ae885829923f5369e14d82952249368e9629211053644ea6cac20b017605f26c9ca3516ae0f245b14c6f8526586c6374d8f920e1e1a6c5c3bb16ad357e1e48abc9703167c5c04d5b8656355627d948a9a870e7c0a282f499fb4afc85d920d2c024b225aac3af078e2d52672d131241a0a5c93841af875206bc4b483a498ef4a048a58297244131d639d94068f971f2c63a9123052a442263ac299053647e2637cef51cea0a5c7aa4c5b836a2592626c0251e492c66a6e832a940b) (q (ReplayFast.packedGroup 6 0xbdc14584ef0dfe191426c84b90ac242a40c88111022a42d4127803d025a03bc12187f68ac33b0442f880111824932277cbc5178e533cae8443981be2a7c0798eb102ae0d645e28bc714a65744454888d114a21cc1c882cb09b21a849dd8109196903ce6fc80f2872310b480685e9178210ec5de40f381be2f145e38a532ba2229443988a911c22a7c860807b0a4a4bbc32286411f52115c11687990b82055c17b9211049e1fdc9d8887d1d4e118496d84391d8205dcadd848b072224ec07994e50f6e1acc2b084ee9d4f037c5e28bc714a65744454888d153e1494242842d201a136421d8bc0900b2f1454f8bc9067a2eda292cea71b36055c30c80df004e14941e780a32cde405c33684572c220bdc23981230d0a28046e292d328222012753cdf91b370f3c051966f059618640138525202e19b4609c4691d4d2016908951725a514662ba819681bf201438d81570a32201414580df0f951466609880481bf59bcb088c1301be1462609c0a32cde18640138c130a4a19bc80b4805900a41543e58a158cde23ea4e3c9cb06b5227e4d8965d1b36227c14c845f251120160ab8805051641543e5489fa2de4c7c14c9290900b41541e78157100a227c50a845715d6046c6fc82c911e63de41aa878d2c52176c4e384310bd653ea3c6cf79089a1e3431b835a9c1f56743e54a15913e055c1e79055100a1f2c6fc88f319523de41aa8485086213447b8801f1429227e16582a505a2055c1e79055100a0bdc44f49c79ee253dc15e489f9c1e227c4d8965d0536271c854489f9c1e227c34290811c4a442488b9171116e1bfcb654e25819a03245234e0f9c4a4c7a44fc89f1c4a383c14d90a9245a197c8f64e25a4960a6c8b74805a1824bbc89d925d25a6197c15282cb1bf20b2232fcecb0cbe20140648e24a0ab048c168868521022062815c6a11ed93e061b58c069edb042415e4e21947e299c1b98a5a8c1354ec304428b855e373c1648359051638841444e5d88020804a1d4dcf855e373a70bc2110c661bda22ac4550909347600f81b91285037e3d196f10a925bcc9da82c301bd304e2ed87a31f0a4f94a0d82ca954b561c9da49ffacfe1c9a3dacf5f0d09149632c8ef31eda14923a8d4c3273a04ec09c81212af51b6e14c91f08dab050417a45db85a2176c16446b791b256942da45db82360af228cc12305a1094e36d85db0da9055e0ab8a9f02ae2f1c35b825302ae217470b84572182484497788c117922ec45e287f727621d445e0960925b600ac7678461176622a496993cd110a5aa47b284df0d9a055428c4751845a1e4caf38bbe8d6f094c0ab885d1c2e115c31f8bc917622f1411684191a3a50b4317925d25b600ac35b87b48d974204168445589a21152205d00124010f3e2048a2882af094c55281570d0a29348408b250f422a8c5fc8bfd1f020f3c1dd93e517d208e43998a550b0603147ab84e50dfe063c8b889ff23bd0f3e5269081164a2a8c5f9809902a646d20abc253154a102c55d83cf149a420454686cb02ae2ac2365c6cb0ea24932365c31518250f3e52283cf0d964c82205c253154a29341b8840b21022cdc1e68151013246d2609c09923bd1d4618a809922fd102e2058371148a0f3c3a88c6a954b094c552842517cf2ff45fc8aa3067a2faa552c253084a2a8c5f39081164a2fcc0a98aa497cf2ff45ff93cf25e12a9604c91a4881732041b88ab686cb102c55d83651549102e1b88c1284a71c6c31f8e5d04a62f9c5fc96112cde40acafa8beb1402102c5ff502b97f61a148408b2517de1684b524361a0560d825f3cec504a743049088037084a2fe4551825328ea2faa129c42524221e8c5fd87990df25844b3792f10a9218545f3825302ea1ff446186850e7e420436d94af16493f3615986729cbb2ec472e8bc5153e385c5e38457218248440518bb12c2259bc9789297063e469409e8fcd176e1e8c2a489689f9b0c7c30a831b0f321d1426a80590f55395e3498e569cbb39747e687a30dd61c6229fd3cd270a14f429f86391e81412e31786549f9b2a7c1b18bb29d8b3f3490f8311249926364c6920c9c2f385c26e4e6782820bca72ecec51761385e0918e171ed21c6a70bce17149a397490892c525e20c6c5d84e5d949a368a70bc4dd1bf308e420086849b4b167cb3e4d9ba10e433c14c90b49b2f35e42de4d8d8e4e0bd42f796769af352840f54d759732365c1d88d789ac75aac1fd8da51bf12d9e20b859b16cd32ee6b18d8c96d7341c1d98d4a90970eb41e28d748e731ce41d247d181c2385c6894543825604b49584189825e397402296cb1d3905f609282d1031205f4092809703120e2c23583890a86254c1af90552da20cac1a282e51cce009c82582ce8a870624092809708fe11ac1c4881d071611d46ad817d87160e2409282cf053e05f20c4c125012e11fc0c486e912a611ac80d8381004e1d1ca3880490a86082c29e8ee1059e564cb16832a866751d465d4189824a025c23f802712a60c0c09282cf053e025c235847f08ea349c1af807906660e04425818902124eec26282bd2c560d042f780ed0fa10cce09282cf053e025c235837b031204249dd84c5091a0cca163d05b16d60b1c6cd4c4998920f2c5954ff7a92a1d5a6b4cc011fee58aa1dccd69077236a2773cee70cfd0ba617481b8a0c31b241ef505babc2) (ReplayFast.packedGroup 6 0x5e2378c67d0eae1ddc396847d0de1355e79a8269141647d431c820b041a15d42a24d458b3216346a240d5858a0afc06a90b68c3742fc85a809902f1035606a82bf07fe0ff41f38063053e0a8c149838721a642bc30d87570e661cac5c88a752002270a30dc4bf08ca186c4e190c926424d9c85a85991aad42be1c3854d0aa61bd48578c91100642fc0bc8e8d013204f47df94390b9942fe85f8d60a16b07aca1c900081ab0b1415f90b706fa0ffc1fe829f05460a4c86990b501da02640f481ad035230044e190b501da02640f481a702d200c40d681bb10ee0d7c38990dd0fde03542cc858d18f1437683d85a52066320a869c2bf058a42ee85d8ab0a19f11f40e950c9a1d6493499f936908be5aa285fc8d9281d42ee6338bdb18d238c4aca50af9e6a0d0474680ed027e02640b481e9035a4ddc00a96cd1bf5316e01490b31fcd21de62d887681ab03544b390ae81ab51fc89680d50f9a1ffc25e90ad24311b061348a0b0d8211b285bcbfb17f229547268bcca16b19840bc8099287256124b3c30112ce0c6c28092a6a1670c0418d92ab257654fc85c50af9df242b62868501248d41ce63683bf183903866898b5d1a7e34e411280e120e53cb66b087df281d3a8687a84ad236138de92191f9247a04dc9034daf895a47426bfd48b17e535a6ae78a3689ff47bc41e923885d30ba427f4d43841649aa6a0c5c910150356b0b80d5014249f262dce3724a20c0495c49c393860c1662d83052711316e95b83012499270e990929f0612487a031c06308ae270a5b7c7750efa1e044f649658cda2592517cb6f05e1018e03189c382fa0b1404b406382fa018c23f846b103a049414f82a307fe13641be87471a4e2dcc21b83eb00f20d7c62d8bfd145e2fcca4584df1422270c34584c51fc6160cb3e8bf898b70fac0768a75068a312c62d84c50ce223642e64c5ba61a342c884922d095a48f25c2cfe30eae1cbc3384b7386f205f2031c0632999211e81593852775131e6db8daf1afe211c5c2406380c605f2249c3ed09b2131c9dd4063824a11fc03c82a307ce0ff403184930e8e516421b81d72de206b46008fe316e52d56750933f10b7140c9994063857e5794240812508d611fc42d8d270e8e018a57dd563221212c4924406389b212e417b83fd053e0a8c149832b0cc2522c6258afb03c606b458c8d7918021ac439f8d4316aa018c93346618cc258b257dc293053e2bec26c84b907fe0ff41f382a3165e316c2da8d9711b219e439f87270d6213146a18b552312018e9938063267d316e1f38fe3098a35a4399872695f7312c57d948b0b6a2364b16485b90b60e1a263c66d098e316a57dcafb189529d66aa80ec90b70afc1ff83fd07ce1204092847f004e0a8c693871521521b9437386e91e5a511ca458d791a7e33745ae8d3d14ea565c69247959ac20caa371cc8114c62adc6078c8304521e52031c06310b5179e67c8d4115ba2d7c37185e6a15313844b480eca14b061437a85191d192e366c3966b1719426e65c93eaa12b076c054509397d22c941d88bea9e130ecca774957a43652048eb85072389034678480d1265611749a2439d8cee0e744ab87268b031cdc2c0509198a2400c62549dd93ba45548ae4da9803e10c252dcb29018e296a66acda919a92d266158c5118ae2cb462583cb290d29b653680c7169136a68488da907a62dea848c3c9078e2eaa845d08b062e0bfc8ca508ba3760bf49514f8181e2509a53ed62d0e763582058c011032e02c40174a6b89ce0c9a427c0b1109d182623786089323264453e45578a62385a208cc551f022ab2207c557081e10424c8c99114d5421e2638196a107511c719507b97de301c5568c5118ae05d4ab08c4aa0cf30d41e28c82887b10f4223854aa0b70f24a595055ae1e16ca712ce25165a031452e4183a9de2aa2083c183020d28ce519887c94b33de42a5402b94ae299c51f8a63045a00aa4ebca63148e29a419d8a58805708f40154107820e59a24eac9d7233e27548d5402b8056295281fc59f1bdd155e96b85572179405e01781031f53127c05d4ed184263652059c0b3032d3b1619d8be49d63569446c96de9d4f0c1418e91929a3b30bc24c8c66997f0f4c1de8b26996b1c946f8494f8b46253a173c283074a0b9c1d4802f0416083403b4c4998522cac61f8c43290e312481c8c18936b4a444da928897532cbc6178c6717521262247cc4b18a230ac2478b2c8be331446158b2d0be2313a57cced11551293e16f864093e71ba427a903f042a27ca4b0c5cb09ed21f6193964f06590d961b28d808f6f01d4476478d98522fb41b78c468c830d84afa45e9990230d41b78bf88ac34b4cb5492108a4b008468e44ef85e603b2245c48b019a0324527448b9712031454044398ad20842212c26d05790e46853878c8517050417841579d8a109208ad27f15f103ce13082c881bf149438d80df01e62012088cbc528ea2eda079c52501be055c5e28a9f178e2f242e0879901e62ee43238ec925de43a44528eb1197e0d64b6c82c3176a2f2c5d7827d0d2655c45e040f381be2f1454f822d178e1e642e0815701e63ac41ac8bb502225b641618bcb175e09f43498bc10dbe578caaf411181e610e406f8bc5178e294cae888a9111a2a7c75888a510e60e4440e8bc1201a122c0bb88ab0fa61f84116896102ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac14f832b03720e940af8161088e0dec09f881f029600ac1af8baa888f0a8c14f802b00fa04fc1d29377004e0e243d28417088e166c5c9444780560e2414f807d027e0c841d2441787d64f3437a881d192201d4135802f120e15c405d43a5887a303420b41b9865601f409f843d00560e940dc443da642143497d43a58cf619f4195807d0056018c013829f05460e8e971937702be05841d1879f1ebe23fc38a87770e5a204c15e8917059e06a4b8943a380fa00ac0318389004e19f433d89cb05464b8c1ae843d003a1cb4362944526ee0a7c1d183a4887b009c1328263120e5c4c16743a5a89613e42fb93a5035a5c4c167826127fa13721d1c67d0cf6272c40e80750c7600bc483801d0176277c26184a0837306e47af872f124216420dcd39d053e51cc1af8389171e06e45d68b8d0d9e169c54e8acd174104fe09f802b05530d7c68e413f853e01f48728173263a00ac1af813f055242fc43b83a305b72dac68c42a985460aa40f5829f00fa43940b9931d00560d7c19182db07474a3c24c92b5071e305a16dc13f053e01f48728173263a00ac16acc831daa30d2154c29f00fa43940b9931d00562db409fc07d21ca00ac013829f0cfa04fc1c0838b217e3d7c396872f26de5094394413f8cf619f403e90e5263a00ac14f813f06463554857834329762074935844709a504fe195813f05521e7c7af872f0fdd0aa614f82a307120cbc8b6928f24924d9c95a82db0c0105ce46c8d6102e506e614f94730e520b040dc4195832a16642ce8b5a832b2d7c2d38d2a82e70e941d186bf1ef904062dd91b680fb2d54015835f05520b5403e81010b32161451d8711230e51d46c2410180fa0a8c16a81eb02964b8c14f82a92a9e19f45aa802b004e0d7c24c81010e221c2c3898f5f230e1ddc395872d28be05cc1c08161087a4e142a2819527aa354c913419595c62bb457b840d15e905ce1af849906f6186c43b94251a3605c6ab38cd8820301f41af849905460b540f5814b03760aa439f8b550056018c14f829307160e242a6855305ee0c8c648944502020f6c86892a1264a4a0497e914b155225dc01c86b5013e05cc9134101854607ac1918c910a3a009c33e867b13960fac0b0815f05ee052c9bb92e300c60a7c1498833106a4ec43fe8171059e098413182b7005e241c00e872d017604047e086c5043e1e2426f852b297a22a44428517181642ac91a9609249d05c641a87fd106e214422b81eb064632441f582f702964ddc14982c1012a5c4c11a8f3526fa3a3485284df0f12173c45488850a2e16bc60590ab169e239a03ec2a305aa07ac0a582a90cf619f45aa802b053e0d7c0b88bab00fa1c448c3819503d63d7c395945f004e1cb43bb870b26ee4b8caa7837b0c360d74a1286d7059e3a34b89937d099e0d7c5c28645160a35cc6e883ad121119162c68b4f1bbe37cc4b396e6832b367c6c3417185460b540f5814b05522d54015829f06be2eac03e8f5f06f61cac5fc861b10ed01f655b8c3504560a8c0f5814b06be31fcb55883f0fc2064c0b8879b032a01640fd88411196210c3ea80270cfa19ec5d589cb131e264c62892e30716154c64082f70646115c1ae8ba3059e298c131807d2d4e044c356801d0d1a1a3c06086450d6252da5d1c29302165c4cb2f937d169d2e161af837b04c62b746a48ce116f708ac513c6930f0528169a09173095a4d6a16ac2a916aa00ac14f835f296a0b545d68499155230ac61b8b2902a61e64b3e9419295e1a4c45381f717a61f9c0e582c114b50b5661a8b3318a22adc63f85a702a61e6c5d58f5105aa5ac4b578bf88d9f361c2d38b7a8b2316442c685a717450aa65aa802b053e0a8c1af82a903d62e141908a2707bf0d7c5548c3718760f7c116967d0eca1d8c6f796a51b621b3c31f8c3917d61c44502461ba6ee07ac1a0861b200208d4ad2901d059d2e1615182a903d6052c5aa802b06be2eac3c88a278932207e2cc90028f232aa460193d507bf166470642a996aa00ac1af94b507be1e445d68499155230dc61d8b292cfa0aa43b28beb1b620dec61c43df86be1e445a483dd0b3212645c2432186be2adc6418c7f186a08ac485883f103e0c84a9c8c21144e0ecc83083df19021b3c1bd8bf88643052c1af82d306462fe436783c50641301e616822d29c52eae6078ab718fe30d40ba85b6970b2aa4594957d1805105eb3188d9082e163e5d5858f17452d56015835f1fc109666e38d751732236412c46e38dc6371a0dccc91030a009c33e867b13960fac167823b04c60ad400e8009032e277c0dc44db893e136221ed377004e136c15e843d059e5c4c483844509a51e5e167884709b110163cb840495032ac4aeb94751aa11cf6398872f1242198a371cdc91b061d1454040eba056136206ac34127d2591c076402b853e0a8c149835f07ce0ff416283ff057e035417b837906fe03ac86990af0656052c01587570e561cbca2f86e30de31d5c3ba8fe3170a02dc0f4939c8dc743945aa845709b91b061348a0b04ce47d431c86c10bee1cf400a80212d6903ae06a837f06f20afc1ff82c507fa0f9c013829f06be15342a98d5721a642bc195814b0de200ae37180eb206600ac1188c07190a321c7948c10980f08c42e888ab119659f43cc941d0eca2f8c6d88be481d7301c5568c5701d63152857c3230cc2) (ReplayFast.packedGroup 6 0xa8c149835f103e0574191855b037616c40eb815f02c21cf42a58575059e0fb481587ad27ae1ab605d86888aeb207c2c18027053e0a8c149810b09a6041c01780bb0986120cb25415d903e0bdc83c832b0cc24614b63904f12ae016c25096cb0c4e117c0ae8241054a3bf4167455b8ea619ec33e870b0e22009c191939d0ab60b3c34f801d1026152a2adc753012a3bf43d48219042a134c2a585b50ab64384655455b899e14ac117418984120dec015835f031215d414f855b104914fe2c1853e8aeb0824388818906f600ac14f82a306be10e43f796950ab7160c0a5853f975612643c8444d8e5612b48834439853e16cc46c848d06f6009c12b8ebf04da04bc35680211b1a0caa0c4c20900560a7c33e867b0312009c47f881f0fde23fc0518efc831300ac104867d0cf60dec031829f05460a4c389802711fe207c3cf81890fde1d4c22b811b012a13443d480bb27ae16c49ce855a8313119c3f788ff08ae1be417b810b1dce134412082f903123c9421c9009206a3c14b008e3e8873028425688df2a2e387209ac135093230a2104c063005610e410487d5071211341f58659091a20fc29f832b06860d142ba453f87120fac1af853f03ba075c5068aeb18822aac6238acd185120fe031802b087208243ea83890b7a11361f58659004e0a7c33e867b0ea61d544e58a071dfa0b3c815869f10763fbc6f282e50d8a113457595230ad616c462447d588721f54015482586561984a4547ad83ba1eb2356c5bd1e2a0774356481f84ae04bc77e87dd056e0b3a3eac257025e0e241a483470ae91eb60eb86ad8e7a065a2bac4dd09a6049c37e8efd1e29082621c855281a31f04068802d1fce00a44e684dd0c2a027c085820889e713cc8078ffc89e73d347fe8e372a2e12b49a8850726b1110626c843f0996130c4ba44398aea11942ba84410d5a00ac0318027053e0a8c242848d0872356c0ee81d702c21cf41c483eb0022065c9fe8d948873123425f8485004e110c21c853f00a60caca45825b120e358427982350dad14fe19187ac88734fe429f8f331e6a0ad475f832b26f610e4a2f457588821ab40158063004e19f433d87530eaa1f54a8585748fab009c242881f0faa356c0ee81d707120fac5038011170511063568027053e110419595752916356c0b986610d860d0c935801d16d9110601584410b7910e69c283490a7e09ac21c444186461ab401580630cfa19ec3a9875508822094a5680a30a3d20963aa8753004e0e244a28b83140d207e9c2826b140d110601587550ea619ec33e8027088252b4a85862f14391106013867b00561d5433e8b6f00c61214220801d1027277c2da47d59cc20e2236bc5b309b2041c80b46ad80561b5c3ea86ad07125b44151829f1bd61fbe07582ce8fab009c0ee81d707120fac39e96dd032d1cf648288f1059d156e17b907906560b4c33096c7209e46144ab805b049a1284b65862702ba1fdc3fc855b272222f4ac7864920521e4c46688248e5748ec28392408dc71d543a9867b0cfa119c26c854d0b6a1ca45b786c50dc51ca633e84f10a5a1b8e00e86430c791b5e01586ad0b791b3e2de802a8d5b00ac33e867b0ea61d5435682cf004e0e2450382b710760b94648854c8d5b009c04a8575940e0e2229cc5390efa14dc50845399006536450885750a711916013867d0e5a1d5a31dd21925360c24980461b9a3233e46708add07ae35221cfc197073e399a250c5af0c2a18449a242c7858e10142c443a3874642b4250448398b61f047f380d1005a027c30a84828b9f30145558c4518520f5c5ea45bb85da201c1778141099a573a2c8c5cb289516269108f6525f915c60768bf2889f4d9422744f989f216a42d38c5689f32ce42d28b2c874b0e94872443d89f22db421e44f996da4c72250d22b2465113e99b850326890ee6246845287474944922922e860b2db4700425996da04fa0dcd36b2682141c9b0413f923e4c9203ed0e721aa140c86d402b853e0a8c015807d027e06e412c83b9217e113c0f5814b027a0c1463384a106be0e0458993cd074512869e987ce860b0a8c0f58393027a0a7c182838a889f096409f8bad18cd111e69c85871a49105e25784b125f10ee61dc82a325c609640dc813f00fa00ac1c0838b0dd60d7420b8c67138634fc2cf8d24882f3d7c40a85be877309640dc813f075a026407643ad9a762d742d08d24874b0e94286885a874b3b6499f43339a8a34a42c28d2a84b301f409f81b900560a7c1af838107160fac12c90bf2916026409e8305066616142cd83a511b206ac4f18df72e261d1454543a5897e4002199c381053e0c82182c79f1ebe553c3bb85cc84b310f414f8259066654e416d85990b360c1469742db85b60ee41e283ad1af90cce04c80ed0329096637582a31ebe16fc39e88152e2106e601582a30372096419181eb06be2ea212cc1b9027e01f4015829f05460cac0a58259080a057c0b0833306f60d7c63383dd15010cce9bb814b004e0d7c1c487a5082e319c1998ab1074606b4b8986e287472c542c4885529aa553212cc32b00fa00ac0318027053e0a8c33e867b074606e409f807d005609647af872f17e1096614f82a304b20e946e58d83067a2bfa1d2c5a116f22a6419e8b9c84b309646e392fb096245220dcc13f00fa06e41918e490a1a113a0dcc13f00fa)) (q (ReplayFast.packedGroup 6 0x1372001c10700060e02015c003020e00ac15f8380805704d4104802b004e0a8c03186190e1e11a4384864d01160aa46a0895b0b6612fcb3b82070ef63bfc4f9944b1ff50aa6045813500c6193438484690e1e1864104802b004e0a8c33d87530b620074154820f040e1e140f18a1d0726548c36242a9804e04d4031829f0116553c01587530e1e000c104810707ee261426882cf07fa16ec15443dfa55e12b48974303a626453a154c9c3216d022e09a80630c9a00ac0018107004e0a7c2de85b50ea6007446c808b2be20fda12bc55f0c26568a045c027130a1314268808b05da026407690b680c700ac09a82090006041c031802705461214181838107fa0b141544209841204d4388870b0006041c1c083e7058a0ff42a387130056018c151829306be119c26c82571b2e16cc25f8d590aea512c1ef8b0121761be485b907b089a44b431d9101095a4c0c988953f219511368598ef9089a1cac28384ad221d0f7e4e084c51dfd095e013829f0cfa1d4c2d887dd2a9e133432185bb0d521b12104c1350e221c2c001810707020ff42a3802b06be026416283e70b06009c14f84d90b7a16d433e87530fba236434584cd0c8616ec36280ed09be15ac5f985e7032e59f40b78adf2a122d8209ac003020e0e1a068c6192095000e12b80d100060b1426e40d180060fac01583df026a0344031965d00060fac083802b053e0a8c14982cf0412042c08d8127092606ec1c586f90dd63b842df95a51e2a123425f8a0d1cce120a249c3eb0b06009c14f85bd0b6a19f433d87530eaa23644e582110cc63424345967c826b000c1f5802b026a0f7e30c865929be3bcc37587dd0cfd04d60688003020e00ac1678135046a0a8c1af811b1a1a0f7c7d681e32b6e5a5407682f304160d041f88fd487bf0fac0ae8343138504d614f810701a2000c015835f0412160c01385bd0b6a343433e867b0eaa23642638a1914ea052c09a432187d60ad41a3815c81a3034412bc2c1000613720aec1dd03ae065a068c00303a6041c0158063053e0a8c1af84dd058a049c2a584d309ba0fac01381850dea1bf478a867d0cf61f74a6c86431d1a42fc27885b503ae03440768d0c8007057400182c1057e041c015829f07d6160c1af84d90fde0424350834106920d1c3ee85bd1e2a54e40cb81dd01da3ee4aba82db09322faa0aec00305820fac015815d0e16119c26c86a1277627043ee8dbc82bb000c15f810707150356130849280070fac083802b00c6009c14f800301aa0df437582cf04121344093815d0c3217243268d41130a26220aec4850b7e123478a8a1281ab000c083802b00c60a7c15180d5097e1234a56815c84132e440b993cc82bb16cc46c8f1508ae0fac149848507160ff40088d9717224ff4800944b138613cc5f940d587d6018c013867d0cf61d4c3aa89cb04225364a8584848007041c0158063053e0a8c14980d506fa1c4438587130a8e3e6c10482cf0216115c1f5858306be046c268812704ae05740019695064212641ef400386be348c1f585832a9e000c2d887dd0d52573c2b28e6702960d740b7869f093218d44848ab68d3f2aa49138c348c6b12647e1415d87d60d1c0cb8f150ea6057212bc0990b7a1f7435195cf0c6a276412b4575802e22622b2d18512ae5b1c82786270942159212bd18512ae5b1cb5c904e81ab0354083829f08ce153464890bf1d19035608380d5005505763ee846d0d4503561a48f3504ae0fac2c1829f0716153416283ff1d1a200c0b9815d042211b434580d517fa15d456f8d4919c629e411685d129ce23da2bad67d0f2633844088a7682bb1d4c35f9040820f0574162810709b9156e13491f50d8218e43ee410782ba0dfc1f3802b020e1864a56950b1a8210e631687dc820f057415f82c5020e42ea154c3e70872365a083c15d057e018c083848500560de41ff82c507fa0f9c14f882506460aa421c453fa8be15a451685908873136478a843f0876132c3c342a988ae0bdc013829f05460a4c33d875329b218cc108801d0d76136426184f2820f433c0ae837f06f20afc1ff82c507fa0f9c0158063004e0a7c151854d1aae041c2de8f150872365a083c15d057e0ff41bc83ff07ce0dfc015854d1aae018c16284d9020e009c14f82a30cfa19ec3a982a913da16c4b4284cd0a7e014c12d453f83ae058435681968873057c0b086d68553009c33e802b0eaa19ec2a68b6f0b6a018c151846709b21b8c39483230a8a014c1058689093e26a20aec15d005608262c182a883130fac33e8f0282bb00ac013829f04120dec0c4815d104a156c0af816108720b3c1f685750f5a3e1c24684e11d7e252a21cc02b053e08241bd815d104a009c0a5835f087214fa2adc20902ba062401580270ab60b3c2de85758cfa19ec3a9879f173e23fc34f86548ab708240ae802b004e16f421cc67d0cf61d4c3cf80951432028c1fb415d8ab60574104870b0e2206240e9837b05ee00ac031829f05460a4c25f848d0aea0b3c15283ed100619fc30586cf20f20cac330904f2d8e255c12a87f727223b2c21c91848d9f057410482a3053e018c015837b0312156c25f848d0aea0b3c1f680270f5a3afc81584d28aeb009c1608235120a09a40738b1903ae0584269854b0b66041c7d4802e8ab71b3c0aec2090e1606240e9837b0df200ac0318027053e) (q (ReplayFast.packedGroup 6 0x589c141876b27ca087c10282e90eee1c8410483f905c21cec11e805f06de121c2f342e98ed64f94101877505ee0cb4193962708ae1364104943d07f21cec2dc94f100be0e942414283863e0a7c11d82bf05060fe41d488d9040208344b293e50ede179a141c31f08ca0c9c196813d05460a7c11d82bf09b20a0ca2c848485070bdc149845708760fe41d4828311b20ba42dc83a50ac90fe610489d71cf23934395431f8cfa0cb4a5f823b0802080c14f8e5d0cfa0cb419382bf063e1dd43978a3306b650b49b18f35197212121b7c2090ba22294449836f165a2374627436f8ba2229c436853d09690c7e11d84010406080414f8e5d0cfa1e8415f83e7004e0c7c00e887d0de611b41ad431f8eae0c9c27395cf0bee1b0c01384c50b0216d2171c469099d0ae617182e5087908ee263823b065a0ae41b7920109b215bc14f82cf021224a430e85bd1e5a0c7a1b7c4c704760cb415c8d2312820fe452a42b9847615bc167829f098e0a4c1968a4d05460ae426c920102121a842f3857d281e0dba2bec8d912ca50ea15cc4570d5a295415c80c721e6450487f857d08e244ca1b7c32d08e2179c243836f1c663f822b7c4c70476055c1eec32d17cd0e7e5f78bf914aa2fec59285a128a108ee11d809886df25042f48a93175a1744453886d096a296c38494ef06de424a15cc63516bd08ee16784c7064e08ec17087290b7a0ae45b68b7513f62e0496342b99c364224b698e2107ba56b4ae888a716da51dc46b869e84770fb42638327027a08ec24687a51b1a0a0415c423b873e131c193813d292a0a7c11d94fd0ade1f7ca1d8283180208342f3456f90fa17dc15cc945107508ee09e949504760fb43aa86b70a9a4e74393856f0572180c4d481968adf15bc3cb439f873e026241dc26d0fdd1a6e906956325790e7e16784c7064e253c172813d004e0e7c30e80511076041421e848d0f4a19fc14f89ab0d350e7e1cf894e887b19f400e883b04c60a7c4a5439f898e0c9c17087290b7a10f41cf494fac4e51644a293f1053e1fba4a4c6a109b10c7e3218179080a0c7a494d6772c56179a490d20d25964af43668f64923f4dd4963491d86260c3418a91ba922f50bc688407d80fa43b2220c02708821212466d0ff228244cc10b91389173422c94a483f88e2000a394c4c70cfa19ec01389cb053e599400e82cf1076098c45c835a8daf2d5c1b98a908c8b346c1b98ade85db0504176417b800611c40bd88250432165e85b8595907e342ca58917e84330afc263417b904a05ec26387a10c8a17dc39983790006187410c832a82f7131c1bc882502f60cac14f866082f7000c23880030c3a05ec9ca453d818e1ca4aca8b3482f7209419587530b06131c1bc87a10cf60f9c00c85b5053e0afc35b86790e4e1af40bd8fbf0a7905ee34582092cfa05ec55c82211669150e2cb85948a17039c1c04137a5264d7c9ac8137256d101e36b88cd0c2a142c2a1934721c6459c2039350921353fc00143d795ae33cc6878cdb07ae34b247bd3fb28c60af246dc01900a25a2a466d17f23ba425ca9f91c8880f01742034899a36a4c5499088db243d131e26384dc863f46dc910831f2649131e00184c72e2e118426c93bb059d02ee0d480ba90b7210417741afae2e0a7c0d74219a0ba0bd20d7c66b08c21f44106821304320ea4401962d143501fe33583e900fe06bc420c3eb068a200a41fd1b512d6487a412d6270005131e33d829f004e000c30e847108e62e7cb1384c6903f351c68b8cf715b60f5c66f47d18fa21372279d385277613ca409cde30cfd10366808d1719e2103468a481188c211c440e47d5a3b64d9c285935c8207009c230810309b10fe65ff8b2517d60fe45fd4663aa4606b433147d188c2261a2d7d5a52001128625085af2466183491847ad96de151228cc52f0a5a146229cc3e905d90c0618d83011291050e0a185388f23517c2a24785a22e398c8af45959bb216546fa41cd947e29a45318a55148e29847188151129e1e3c1e881cc8907120c73f476982c21a240ae43ad857e42da0cac1950759096e11b825a8e9f274c4e8859d0b5237f23a2d2fd095a4c3a395cbd104123b1459147299646031c5eb471182c2363a0bdc5d111521a2c1af83791f9605ea11ec23d14cd1c3e3c986aa847b28fc11e8a56841308246284709966e031c533453f8b9614fa371c1e9287232b21c7d57501da348213cc38f04f11b5e71b921e8d9f3bf43aa8b6e8d8b565468d46c1990630ec644833d15791afe0ae89448d5b34b45398d0f0e8a34aa354cd991a1d1a7e61d874f182d198ea2595230bee15fa321c7d101ea05cc0bc4635a8ea2ca22f3cfbb09b11796106820503c5132e26584848acb16f420284831a6d0e7e6368c67185e54a4597433786860d14137c39f0f52065a07ac26f066e1da407a44f39e6a099c8fa806d099d09be3b4826f066d0c0e880912d0c7612b418183092539040e08184ce89e33f8c51d44cd96a25a82073c0e71631131e1c583892da21fba081c1031251124eb50869317a5120e57d933a889b391ca0743f582821c9a104c20916650f665cb8ba48727161c6ce893b15ed0aa6a3a8d49144e3382104ca6318fe2f7c1ec8c8082cf1db448e413582ce4f5a083c4f7288e3134809408b8d261a445ec40638bca421a015c69307e9000e00182c50056) (ReplayFast.packedGroup 6 0xd76013805f0d0a39cc07583210f420f9c06a82370e02461c165817b06ba13621b2c29b20fa0a54255911e86bb23c49dd843b087e1c420bdcf1f02f506ce33781b32a4d0cd65648ac08563031c5dd428797b6312c6328c6918b20cd461740eb81aa03ac02f835d05a20de434287a11ee21874337961b06560d941e78e730ab2115c16583fd1b9e0acc15882a5073a0d341fa826f0eae1bdc143839b08d63d5443d851d2806078ca458785073f122c5df439389b20dbe9dd82ca86cb0354195805f01d639cc2ac868508ce13641ae961b0cde0b441bc87a105960ff415993bb073a0d343ab86f70a6a018a1aec4d901aa0cac02f80eb06420de41f38e730ab20b2c1fe88470212050433c817a869b0e7410840eb865a035606a80eb01310cce5928bb107762fa2190c05f05a109be24284d9099210ec70b41ed8f962ec206ac05f0d0a15641908bb101d6039416882cb02b603541c3836517e6368c2a684710d0a10041008e731c6607b4295852d09b251249dd86a1286e19d40bd40d580be1a1416887a102b60b2c2ac8321176203ac072833307fa09bc06a854d0f963dc4158861d13b235fa06ac6f51922200c15786830c3a0352199c05f02b60b2c16880eb0d0a100410182050666037c03c839e8667153437a93eb1ef20abc15b90bf0fba179cb3d8134864303b411e84d9070e0e2c1a183450f420c8206ac0270f96136423f84672056014c1a380d484df0d0c1a2826f09b10c861f382cb07fa09be350810904dd0bbe337952728120a2c0d9414585e20bbc0a2943a863f0f046808d8b19250aee0648a48816725940598c0083b30ccc2238d3a81d7017c07581d9009a359c0b441d980be03ac6b385590d0a0b44165815b21021e84abb8387230e13f418f80ed03b205e45f941d9a1020e1c3d0823703b21d4c5f9948b0a9a324437a82ba863f1e8484082f30686210439887332b3226720d7c5992d12175a075c05f0d0a0b443d082370d5e056c0d7855901d64ddca7e8167216a07a440189650d061874a2f831f0bce0e943788d24863f179c4e140eb8d0a0b4484083870f42056c16585590ea60c842ba831f2b3610c4075431fa00221041a1959902b90c066d38c7685730c0c1808b4e84772afc64b833d192506be11d8387035d08ee18c85e503d6017c2ac868507d606bc1c58237104e078c73382cb035210c46538349056e1f720d7c05f011f1b2c342405f8546023c412805f039a07ac2638827046e0fbc1f380030c3a0de417b81bb0526115c013832b01ce58b425f873f0f424e5415f8d690ab600c425c81af11320f6c2308833106e20d49d887db0ffa093427f917f27a2490a104d37725c628e40f441058bee1bbcac3408f80be023c8408209039a0584013829f2a9e0c9c08282b910fa58b42fb88890f2e05ee9eb8c010d4208ea082c17b011f08240e6805f2c4e057c0b08027091a12fc0828523057e1db43b5876f053e0a8cad2846510fa023c768835b27d220ac2f39498811f08dc1f3866d26fa07a404784410a9a2c2c79a8eba820b12fc10481cd00be057c0b0829f05460414167834d063e58aa1a6d2e326ee009c05d802f069a54bc43e434d864e0b843cb431f8bda4b8c25f9653064e1e94246816126fa0c7c43e834d2b120d6c13084db11290d369eb942b0d423db41a78210863f0b84ad288d91d621ddc600823b84763db2082c2a3053e12fc0e696530412017cb13815f02c2009c0eb85b311b221f418f8619059e0414822815d2dba110218fc4bf091a58ac40987370dea36ea104c32d039b017c0e68209098e08dc41282a31af1082610483ad04122f9a11dc01f04d9082602f81cd097e08ec90090011d0a0c7c2468027053e569446c876b13de148c30e835d053e12fc900965100be0a4c900814b08ae13643f78109069a05740ab891f08ce426c1b78a230412419c490436f947632242cf8c8086bb073425f823b2402400402f829f2b4a1dac4754209a8ea082449e431f8476073402f831f06ba0afc526435d853e12fc2468a4d0a461db43b58d810b5e561a18fc05f039a12fc11d920120020a7cad2876b0a462932187d221062a4c9211dc23b057e08f45f342e99a5e343c1d98d0285530aa466c86c51a3108f611e8283923a0a0c4c1917885070c441879180847b26347279217063a45da11dc05f039a0a8c16782371af1073602f867d039a000c4129395002a131c3d083e7054607ac3a982372b6e0c6414f954f057e19f433d8027070e272c50396cd06ba2d2c0d78596839b017c8408be702f60a7c0e6805f21022934aae867d05264804a07888902ae480480085f70d7a56840a5962724020fb422b802709b2119c3f786a107aa26ac3ee8789123e08ec51d8209190108ee51d892104123f0c61a4209a8ea0e4a0e6c05f039a42045f341cd80be009c26c92010546055c0d7c67d0cf607ac77b83190eaa15346b08b6f2cf505ee02f9081059d017e02f861d02f608ec15f94bf08e2165a02fc23b057e08240d7800302f60a7c2de83f9075a236402f891f039a17547118a4506e23d2459b41af800605ec14f823b057e1e8433d867d08020804101943b035e165c01390b72402503c23387ad0a9906be04c817b847a000c238823d02f612fc11d8379091a0ffc001861d0cfe59dc41281af065508f618f8327065a0a8c11d82bf0526)))) (q (q (ReplayFast.packedGroup 6 0x319c5978c690b5e2f6a31dcbb7177e2f145e08bb510d22f0a31ac93327d5188623895188877188405685fd145d0e7621d80ed0c690cce96192cb0a0e4af2186c333061a0e745904635a8e60c7a2bbd305219a4874b009318870b0e147da44a78aee129a304ccb3168a0ec465246038e5e404a016c02d005117c66eb93ea805b00b414c87c08b730adc4fa4543816a0e6c4f48e66887728d421d40c18b7203042a145b99a5e27ac69545af844e565221dc43b167506de0db947716522f4c61b8e57185516ae61e8bd51656311448a8c428b1f32841db8b3e8b0326d40f789c88af741b415e902b2cb115c630987b086bb0d7418f45579fce1f0414d80288a872d8c2d08d4a8a73346c24c8d488a033174b738c7e89db0f642f844cba46e4d3c18492a8836f2ccc5ef8c35036e31fa263c61d0d0653dc739939b0cda0054ac844b397922b1c5dc43ab8c3a5b120a0c197028216020dbc693161902c61f481b701620eaa251c84b1975077e1d783c9184d05fe40e817e815303940ef80a888ef07647dc444f9e4618ea21dcd1f1b2510de29c8968884b0394026909487fb128c2bd428b80fe0b44145807f07ce3bd21f8cc930932325a1daca71093229da145c05f080e10942df879f1f220ed437483f12be60a2c6938437288e42a46bf428b884a1214216805f080e16fc3cf8f91076a0e0437486dd07e257cc26c84cb07fa0a2c4e18aa317ea2fec5fc906b1c624a1a212c05f080e01fc1da85470e160b443cf95f306be0df416584250e663d7ca7e872f26de201c21d814b089e21dc23b83a312ce18ec2868501263511de5588c6718c604dc634444f95462fcc5fa8bf717d22fe471884ec887705e42b8442592921f72203c07f0d090ed602f807f06fe0b42188cbf106010c3e335855710050c361e683b5164d09662f4856083e72b9457841dd8f161d220a7d3cd293d04f62a1814e8183167c2d58b5e80ff030409e80030c3a0ffc0ee802700be01fc33d8473143104de3cc893a80ff04f402f80c107fe07741f38d410e2a1ba425f829f06fe000c30e96770cfe01fc42d962b0df20a8c1499627272a006450880ed08c22fcc02580ed080e04dc99041dd907e03020dcc44f037104f626380c0825319ec4c440c180be04a43d193e50406080406096f1057e0f9c0ee864d0c320a7c013832d064e251409e9501004607ccb3b86091b1904a60ee82cf07da193430c8027025207ce33d9559131104a60ee8129059d077602f802703ba26842cb8f5e83bb0a7c0608327065a04f418682cf2d362684b138027091a12fc0ee81f305c2564cad2820d128a10920f9c327065a04f4186871b0a8e13ec149845703e60b1c27c825883e70c9c196813d061a0b3c38d854709f65a6c4d086f90526009c39e87cf057a4d8c187846703e50c3e6258eb50c9d07ce0f985b9126d0776193832d0b7a3c5435b873d03ba11dc43e430dad362684af787a3106227fc9f242db949a24bc51d41cd923e0c3c188830d24a104062c5843f24020fa427340c1839a03043d18523057e026411e90b68183073401380c10cf619f43cf88ff12be26ca060c0c1087608f416781cd05b60a8c0f5829f052606542388457020110ee06081cd05460a7c25f848d004e0264971843b2002480413b8dec887710ecad28619134103060e680c1059e0b6e38d812992b6304a060c4bf091a0b3c0e682a3053e0a4c2d987df0b66151c16783ed08fe119c23e87ef08e2136415a93bb093e121c45f80c104da19047a0858b17e61afc71940c193425a6c78a85bd0b06009c13085490f12180c11e907900a6078c5f782db005e087c2c785af096606bc09496c7209e100c0608aa28c07160c800920105b6180ca3b8bea8c072fa45ff83b317d517a6976913b09624b4a2ebcea1235917560f5937702be3d2a2c4c92f24265aa496a41018132175408085888bab026432141f383e60e8a2dcc5990b1a16946fa41f380fa06e4a9f932903e64d322d7ca7114f64f14537440b881608f22cbc67b0eaa3e2216dca7715ba08a46a58d191a0e0b6c44140c1818201ec487458f9a7e34149e28d12882310444b94061841e01821b8c371141d162ead0823c8a87249c2a14581816a381a183c1ad060d15f61f386748adf0a8c40c456581ba3eb2125c24b12fd156e12389a28a7b0dac34c44ff81ba37aa26dc24b13550186100806089571c8c00e448b804e0072241c1b718e9053e0a78b670b1d1106220914e88cb31f42c58c80888f198c2f7944a88834a1414b922487b759241ed443f847a3a14900443d9da2271a21dc9ef2b4910461b98d4e87f35654a718c8c86030c046d58c7687b753f4aa041c784de07240e390f2879f4504965829924f50eb684f90a2873b0edc5da436f920e07a21aec3cd07820ed45b24321a296434497e92630cbe4c8a137d19d258e071489840eba6e64b6206ac39d19c9017e02f835d01ca03ac1909627029603541b79459079e136434287a107ce156406f848506be0de4261843b04de1d4c7f18b7e86df017c26c846706de1364262866d090e017c075835d01ca1a1419087a12c4e0f9c06a82f70e7e115c9ce854d18021cbc33a87570a5a14d437a858300c6087c1fe832705a60eb471288cd07b61744453886d096a10421edcc81181e0dac55b43ad977e2ecc5e28bc90d2e2a7a1cec29b0db5) (ReplayFast.packedGroup 6 0x242ba96470ea61d543be8169069619dc1a1434b86a23a121a1c77d068610c411dc9c30f9608ea1a2c08f000e38240af85f302c2228c0518337024a1a1404a8e0902be1d4c3aa82351dfa1aec1a28e5b01bd0d161a1832706961b141c485db1b5205a21a1c35107e9001e34285b10e7e0cdc04782350216187430c85f30bde182c106820f03ae06a40d581a7024a014c01784fd2916001c77e832d06560d140734007992a399cb2e838f01da526423b8ad91a260d9c0034337811e08d430e85ef07ce048c19b85830d0a0b0c3d085b102360d0c0eb81ab034e13f4a458a2106d2399c0768d3b1a7a0f0466e43698e02039a1a1d08100e6382219bc08f024a037c03981ea811f1874378808e865f05840294323866e28ba188c1eb038a2c820c3d2c125864b1c2ae92bc82d31524518416582ea0d8c59e408d809208e41f3808d13e101ce0398168811b4ddc04c4073858a02341f3875106fe0b14039808d06460de40c380490a9a4e7c01382c304720f9c9ce81650d12002409d80ff0cbe0ff418885ae84ff0f641804073830e0234191837f06f201241af939f02ca04e409d827f0a8201ca13fc2b90eea059c16283a704fe10142d78cbf263901ce11c83e7009202340b28009273a0b0c08c82c500e5023601381870092057c4518123004e0b0c1bf837904720dbc162832f25c615342a98443011a01dc7398268865f08e40f481a90586383c2d741878092052c1f3835f0b0605a41bf83230586061c0af81e10cea05bc162832f06861f2c33b952686872f245e28289153d0cbe0c383e7009205a40af867506fe153429a83e71fa10ae615c87990e090ae663f879319010a26116894d032509fe6418abd18da2ce4abe8c14830f012411c83e7030e05920b4c3e7009208e40b4407382960d7c707807282d305a40c3c11b001104de024823907ce27c2039ca9f026e2f02024c049002e013416182c51c1e061c16282c302960d7c54f8bc7175e2ee43498bc5045a145478e817517920df45d94049842e061c16282c302960d7c0248a9f178e2ebc5d8869300e60df45d981750a2a2f12039cbb917922f1c6e686a48093061c0e98217058a0ffc024804d00a2006400a814b06be154c1be870b051201cc2ab827e80e708e407f854b01320b0c1f380730a56130c26486fd02ba10dc1d081ad06020eb40ec82b9089e312c61e845f03710a2613f85571ce6114213fcaab188a301462181750a29085e0c382c5009201341618051002e052c1af837906fe058432c85531c1e2ee42598217136202e47c18440842f042c5dc84b3177e193c2c04187858a0ffc024804d058600c400c8017002a08e41f3810b08ae13043e0811b09a21ea423e827f04160a241d68e73210a1a147928de90e7e50ec1b4805b010a1ef49c882170d0a42141f385cd030e0cbc1a58ead0c5215f42658b7c830f061c2a383868513082c14486731e5e11bc1918343145d09fe11c83e70236065c3d4847d09a21f0422b82c50092013416180510062005c00a810b2b3a39cc2ac90850d0a3c941d693e90e7e0da402d80850f8e214c10b809903ae126c0d690b516fa128422782b90839085e3d4847d02361f04260845707fe012402682c300a208e41f3810b05ee0dfc0b0854d0c8609fc28c9121042d1f0616282c30f632ebc5e38a9f1d162f123d4c7a909830b14161842d0f622a7c5e38baf178a1e6411684d117762ef42608599177d04de5e3813717891ec623382c5009a0b0c3e580172b391eb62e489ac8f530124162805107ce3bd4242479798562ab41b68bee8f174b54a8b92128f13293c5264785acde542a3bbceed13c91a9eb4c86a68ee3339c1b38ace8edf1ba44be47498fba0facb298ad08e7b00f465780ce8e77196433e86550c5a583a39bc29301bd1cd69bf92ec89f330c45d5440589f21012395c09701bd1b4e31784690da51ca601e93708e4f00dc7a3466192721982039c53300e51c8e1bc8ff706551c86238828a8e131c2438ac07f12111c2626e82d106fe017a37bc34904d11bc614584dc8db759744d8829b13910eb63e183ad053636d2362c9431269160625085808d3f154cabf854c8b5f2ecc5e48a9f12562f121a6c4b316422f245d98eaf178909fe6288b2d17ae16bc6294141828209fc1a643d7984231745ef887518f105c60b883d70c36161c40f458f855215de2c78add045634621aed4e306b9110664e8b4319922b14665817504421e4c4724217894211048808577042e1a7a35dc23503d2057c0b086748d5b26e41ae94e3194507160e290f91e2507168da9149038a4c7221dc7651e710546066815121e90bb61768a2f03561cd421d83a8800f1a7c3119203000e489234fd21924be5a4c86346098c3a000a039c073030d05c60b885388b1f08b41198ad289ab1e6c26a45438686150c0cb423b84762ff20b8c61b093205c21e0c22d11c50d76304835d16d20ebc5bb435d87760f1c6b2431f87820d742c7831e8c6f14bc4ec455193821542117c7dd0b6a14b411745378a6e18dc35d86f68d33399432546978cb23bcc2fd86190c563e1c47f87dc8cef566c82a46759ae20572331cd6901cd17e62ac8e730bf1197ea048f110ee1193e20a933c8b0316044d8446588ca2cda253ca0522ca246a05bc4cf016e129c3d443a1816a1ea433b83a08bf717ec2f986548c87)) (q (ReplayFast.packedGroup 6 0x43613380410526087495d920b1f1e3e2c16d8265013b23043fb93b1006e08fc02e8f7b2a7e021c7609609021e04343c986df02ee027446795c2813b22440ff809d0a4d0b6e02082a3225d099e0208293043a4aec90581ed21720994056c611118211744b140878c22117402e87268083021c10e80ad217257941648041106221740329298815b087495d920b1e6a4aac02093ff1ef501060208215225d021e1958087217201a4a81936304ce0b242f585f516e65b64340408785ee087495d920b0596042cb008264808320647c68041240203b40ed81d5059201cc5058347084901060dd920b25463e3402081db03aa02b49378295010e0c9c5d8418d8dd60242043c2c917620de450540418ef242e410e92bb24161efc3fc88bd017a18448cd832b0082063479a8bcd25561174b008e391c263aa2020d20b008218443df81590ffe00343e2808708ae117ca8c92a684cb3cd4955421daa0201c43188269043a433c95b421d84ee255495b42178142027c957894724dd0856033920a841311f406f41ed82c64ada0e2c125277d019e14d92a280cb533409295af05150186a058065002a01840ed8066836b22e47539655235505c67bc8f3507a905ae2f384dc82d32ac40b489bd162d05a65fe83731a25057e60b9475184101d603a80b3299901d605984dd0166053c09c8003004e0a7caa7815f012a01d43aa85970aa6062419380a309ce21f203ac0b3004e08d406e82c102d2057c0b084d3029e000c18388b3012a241414f90810cf619f4b89836f041e4df426780750892112c21e854b131223cc39a8fe082bf02cc06e82c1053e053c09c8003210219ec33e80270526057cb89937d09a612e47ba8a4d125e178497992e5227e4b248629279272625c40b5415f8166053c09c80032102009c2cb855302bd05a6059814f0272000c840802728d61d542cb832d13ce057e52681708167053c09c80032102009c03f80b328d6165c160823d065a05a2059c07f024a01fc18380dd046a053c09c8003210219ec33e80271eea057c3b687730eaa4b8c05982db25c622cc34f84f082bf009c09c867d0cf6053c0018f7500fe0c1c06e8235036a057c0b08905012a134414f93d711660c9caa780bb005e0714503887d07ea1af410a869f01450716013872d146611141329656836b01fc2688027027219f433d814f00063dd41609081053e553c0da875302d2009c900858b2002573c50341b5853e553c1608307029e000ca7e97130e822df20a7d627029d05c60ab858e829f53fc03f82c501ba08d433d867d0272009ca35814f0eaa0b0423884d1143216540b481890cc505a6526858e828b109c1fd4139854618640da86530c5e18b432c84572a16086ca16840902d20ce40138293000601fc84083070582517c09c87530fba1d543a48a072ca610fc1208eef070a558a09cc125046a420410d840925c604e4371835b02c20514568920102e106d60b48339004e1e7c33d800311fe06d403f86550382588428f873b0e5e07120dac0270cf623fc19c80030f3e05a41838719036a009c33d88ff0672000c3cf8719060e05a40e2847d0381071633d8027003a1d6ca2f81a50c5e1f742a592e30a8906d610a847d038203443c8854a82d305a43cf814f03d60ce4013867b00061a5c47f895e82d307ac0a786532a1610e20a7c20f1d2d050e02d8726828318dc0cb4139804e082207fc139024102c601e8f2b0e51001e30e80070de202c4003872a8163186438d805f000f049400380de8093511c1d2400781fe0494024861d0c3217bc2f685eb0d0a0254091811b024e056c164814109a2121400385bf071202c422a946311ee00448178a2a81630e2404a87dd030a15040cb8f7d135e28ac3e58fe31775001e0a0868502b603fc02485f3000e240c37a8388800f1a14093811b02b6050426881250c3a1864242853b032e03fc1648049012a001c2f985ed0bd6115447b8015004228ac1cd8167016216d20a0c0ff02460d7c09280070c3a186408a86db022103fe0928049000e17bc1f3823901be0dfc1bc82c306be050c0a78685012a1e8409180ff0f960d3207fc0ff017206cc0a09430829f134c0a1c61d0092049430c80df0d0a048c0b4811b05861344b24848506f20dfc11c83e70be6050c3a98efd0bf214ec29b8443032e053c7f681b482d3085c029414f8d0a001c024812501be0b0c2689649023616d40a1c7a106f208e41f3873307ea01cc195408d829e0bba024c08d0d0a1d5430c823b011e0f9c1618143070e046c093814f000e0124091859503d9053e2a181b28287001c11d8619011a1a143aa808f0236049c02482c302460f9c2f784e11cf60c8c17780ed03d901261f380490439023e1c58f910701023611d808d0c323b843da408d811e001c30e8619024a048c0468143038a0c442ca86db16b1050e30e808f0bde18641f38239070e0ffc161811b024a17ac26884850d0a0f6c79a814302ce0c8c0a7408f8c3208ec1c583810dd63e52003c68502d2001c0f58169000e0cdc04786190be617b41a181ab145604949be816729fa16fc06f82c907160e242ed816104c217521a1c169000e577c047423b824a037a0b4c123011d001e0478123011e046c342808f000e38241a285750c3217bc0518753066e08d40cb81690fba16fc7e686b7200208ea0b4c5ef0146) (q (ReplayFast.packedGroup 6 0x42c09282a3042e0bdc14f80750526594c1938efd0cc21e2c0758b8903921a6a13dc64d12f509e688691fd0532213212fc6690d45050e14f94a281d3119cb1840ad88b63dcc3dc88e6810f1cb4185406384be4604043810b024643ec031829300060a7c16091ab232246ec141832d013e1cf45fd8bcd037e56545fc4063a302021c09190fb04be471c092909d05de478c22f82790bda39cc34280ad028609ec0938c3d095a018c8e882b701d1018e1af825f238e3b7c25684b123a24784269832d0fba018cb6c835315dd09e612f91c704f21a0cb54866d1b5d0bbe13d8edf23be186444e8e7329ee26fa13dc087024a3b7c13d8a2908fa172406f427b810e048c87d8125213a042c8c082ef23c6477c7bd84672399021e04390fb04d70a8c027408784d642748c0831906be097c8e38617008a021c30c96c504f246449b887f727624ecc13d847d00fe037a13dc25f238e135c4a884b904f6462c8e6845b1079021e043832380fe1372043d18104d6427418c835f0d0a1374168908105de097c8e391e308be477c46096a91642119c3ff80c7239a1f14043431984be1bc48d543118412254213dc25f238e12e426191d1095a44420a6d1110f92053213cc2972d8a464212fc61d27b6477a056d1ab0286184412f8293053e23048dd91910fee027c9d58279239a117405642799e6a4fe415282790061097e308814304be473422e82ef0159002e721800b11bd09ae1888096815b017401b872726e21eaca9f80ad04521fdc3c9964d28f1097eb8191911e6a0a9412f909d04d6478c14b809f11821fdc9d5827b112e19748e884c30d060104003426b9dbe254c244944504d61dfc1fb80de862311fc8ef425f82c6477a0a1d18b0622477c0428925238d0216313805b006e12f43fb939104be1fe445e87ff0f8a184422f833f010a1ecc0a1879312190c46149804f21f60bbe14d91ba809f1a14091856f009e137414586ca85cb19b42b3887b2d0a009427e87f50bde1d54b1542dba8023bfc26787752e110b3630c94f90ca210e424642a1a7d6136c7bc406fa0da40ac037857a81d70a8407592f485430a84974850725a90a869b9850325a1099e7ee850d1fa5099624c8bf884b718643f686510e1a1c1c50b424d849a428490a920f11ea479a126c7fb1eca42f425d925a848f04bc7778e2905f212ea121c10329de386c280410382062aa210ec5db024e19bc427828e843324d42ed4217a0fe444c87f8b1d2265085604a8a6a83ff0f1c5ca8901174d07b62ed80950715077e04a8a36831f1c4460f415989ce0c8a0a6c03d052e58d208ec5992cf904365708634820b077c7054103986e301c61a40af85ca041204ec9c5109d024e3ba876d08da1bda03bc5e504b60c6403b4089858201fa033c32d064e01340f0969e801b003403d815880cb115ca7f4061823a063c38f8088809714aca23404188ce429a018c0310ffe1f343e2804124b2482c02580610c3a56bcb6290b924de00dc02d80650216048c042912f08ae027cb7080cf2336070c9514065ab5e42e4027912f29fe01849058f8f1f16118423992ab25760274056404f8546013ca8c89191ace5b54081404b8082012c8978123054615bc34280af09ba1364145902b0599012e95380672576012c08584dd08fa4ada025c0672576254c85c920b00ca49bc14b80bd00621ffc3e687c5010e012c95590e1003e1b4a033c06524de00c43fc88bd0ffe21443e287f700824964905806703da42e2033c627008a185c201939108be016c4ae8ead11420cfc9458649048608a437081750f260dac0a693a280cb02f401887ff10a21fdc9c8804124b20a7c04992bb00ce4a6403290b908423b2c1ef82a50171019e14f920b06be019c951832705362ec2049c66f053e28a2033c35f240100c601892bb2416024c897803d00ce1c0c12692a708e65b840764067a416024c033912e812700c495d920b272e4a9c0868702806300c4049912f021b4a8c091920b052a02bc9374093842a00c2030c293241655dc8978297142a49ba018d20b0c223e3438188c11c2212f43948f5b254e42e417b8031225e466c23a8061012502be15085d901ca566c3424047808e0ca2043c05d08b64a2a025d12f24164abc1ef896e8083010402592bb0c62021c160807f2d79021e0208f8d048e0adc02592bb0c6202bc30c87ad2959012e0258087015f0104157926f24164a8c1939201052a2ec2025c0872416012c85c8041055e49bc1528293058223043fb93ab112e4abc0ff807f064e48045f640878082021c1608218810f0104157926f2416043410b920b009642e402082af24de0a9446087f727564ec444b80af255602b47bd80871d8208a4a9940afa416012c85c8041055e49bc15288c10fee4eac44b92af042e44bc05790e0842f482c02590b9006e184402082af24de0adc1528f8d1f1e3e2c10b82970e521fdc3ff87f927561f3445e889704f64abc2ee81ff1772192c32486f9013a1a14955938506921f7495192b90392033c085805e83ff117c22e92a7072a4aaa025c065240201941938041055e49bc025920b1762043614a92a280970104160807f012d010610e92bb0082043485c80692a063cd430f92ab0526482c308806525324a8c193920112222a8c3fc88bd03fe024c5f6804b08b24a9a0ffc45700fe192c16286f91f55) (ReplayFast.packedGroup 6 0x1f341f696a908b6026c1488081013e02847ae90e11ec1020612096a90df20d5c3fe882d0ffe1f34022863f01a654f4040810f03760ddc1f483eb07da0f9c3b891e50d4e2c1a04dc32d013654f40dd939c847318c4552417f82fe113210ec5130c2638620a8c40300ba116c20f413b9e6e50da09bcfcf01d23f1207bc0430a2602aa05fc51301ed004e05f807b002504ae3cc938a82331f54288850526bd03fe72489cf0a1e4d9a07bc61302561ad46bd40b5882e1d12055c5710abd02a605581210151025e0be80ff012d024e36c94a5114101de1e9951280a70b0c162823907ce046c07f84d100e603dc34290850f42014c03b8159026e02d41fc8092816b0f9c16282c301fe01cc26890850d0a1e8402980770472046c0ac813701ee08b40768abe812703b464c4077858a37e2029c2c50d0a5b6407f82c50d0a1e8416184d1210a39cc2ac802500e6046c091823907ce056409b947300a6024c9f48eb90afa1492029c0ff07ce0b141618125024601cc34287a1023208e408d84d1210a056414e8467026e014c012947301ee01dc05a9025061a0bac55c8c5302a22cd208cc2c5024603fc2388119053a2eea08cc0f704720b14161812301fe13440928471023601cc06f8137023208b42ca8bfb2b2a2f3208ccab9153e2a8455787990116244c3558a8d118a52ac9f9811881ef0b146fc80730236048c162813717f22adc5e28c5101ee2ccc1e6815081ef03fc6288123023601cc1ff813709a20b0c11c827f03d6078c2c181ad07ad01ce0398c7f00e61f0416180f706b20de4b6c8bdf19062d4c61040f780e60b1455b8df906be01cc09d87c101fe1344161808b18ba2f7c6288c0f01ee05d438788c9119e2314411887927e61fcc54b82ab05a631e4139970f184101ce09d8073045a0b0c07f84d1043a5b641bc82eb04e101ce16180ff09a204ec10e96d906f209c409182ed200e2abc17488cf10f22ab45508073204a2a5c77b8ab485db22ac4658aaf05d31a443874271957224ac608421d82761f0407f84d105860ba4116827105d60bb41788ceb19d2087467642f19d9e22949f9954504e6308a176cdc11bc208746bb42719d9e229443993f3045a0bac62f8be118a6551454b827111b231ea175c08b2d410ba607f84d105862ab455c8abd01163692173c27111b104ee173813b15750b9e09d82c3190a32047458be2853b00943e5411995ce2a9a07fc4d3058a1a1408c80ff058a009409182c30f960a7207fc553058a0b0c08c823908021e841f3837f06fa2fb42d5807301fd0a766608ac319863a2c645427f8a4601cc413413b86fe3e1208cc2c505861ec416286850f42046c09183e702320094b6a88fb1232131c3e588030a6250c208cc2c51ce65af401281190246049401684c9113e08e41628685080201cc01283e704fe07ac09d427f8ea615443ee413b8d0a059c2be827e82330b0c6288bd7155a3a2c62940ff85ee03b407f94ab0b7503fe08c82ec80e306dcb4696a52d6100be038802e814b530c09d80ff0149047e1e9829c822b166c08a4047823e011a036c06d163d0ac62098776855b009419441438cde050a146c02705cd09be42a8d628493009c1b7421d877a32d20ffc0270e71071e25182e8836722949f988b107ca1fc4156816f2aa5063e1bd827c822b08b4a95410d9c4a2c841588a5281730b44012c025013b0a7c027c0072d8900960c78025053e0b0c02780b906be02742688103048651d4a1f40b9809e154c0c78025058652d402782af053e15342688f79020623cc088947503fe090a04ec553009f02e418c879f004a0b0c159829f01fa0fb40c7866f075628a42ac90b11342063404e810d053e013c092812709a204540d98dbf081e155c6e241b387360c9c9008dec821b06343cf90b123d6049c08689d92a1904365f88961066d027618c80b90cde0a7c514818d0f3e42c401283ed0862049c04e40b98632009415782c305660a7c1f682a5031e0d7c0be89c10e261cbc39887530bb250dc1d58e73017250c42688ee9043902e6a5a86ad022213b41904025853e009434240b5979a2c945518bfb17f21a4c11096a0804b0a7c012408d838e09bc89e81c3234d009601295270e660b22012c66f04920fac14f828d2a4e06cc05a903905d6009433794092d9e0232012c66f053e092414681b3016a549c175802501720fac0c782f1024e043424185b485e31d4c2da89a7280d092614f866f2c360a3412496cf01390926b0d866f051a00940d980b9031e092477e855905e1092605a877d045d063e3378249046a0c6403a961b067e223c772828d2a4e50247048197002e007cacd94390aea3f441708535031d0cfe18c80752c360cfc1a1875305661f745008b08867f0cfc1a1c31900ea08d433781232b610cfe18c82c30eaa01d47b8861d0b62160c07e961b046a0acc3ee8dfb1dd6134419b870b07110cde081833709f2319c61892ea866f126479e88fd18110c6614f868485df5b6416442b782b63bd210bc21706be30f403f8075058a123a10bcc3d00fe0b141608217044a30ac6298aad16f62f5a112c7972da6280caea4217987a11cc31f8c3d00fe0b0403a82c5042e1e5c04c823d16b634b46878cdb044a37fa10bc027187a01fc33e867b1e1e085c326847d12d9085e33e8c3d00fe0b14329821b2da650b43168c3d00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x347b780a710d6200446082951fbd003679083df200a185c1ed8ea508ae00940b682ad051606ec0268fb700c60c4c662800d00c10f7e1ed95771d490f6e79084570b8a00f41ed90052b5e11842398e55204641d4219827510be216440088651182032424b43db8c2e1d72153c7670b8607d40fe875f0b82374c6698a89054e37ca1eccaf31e9d0f5e0b19064878f171c2e2805d08b610d21bbc32b065a0dec1bb43c189a201fa13bc64104ee29321dec55910f90eb609184dc874f0b041c6439b871a0b045ed438d87362efc1c68c6d074e0f1c1d78b2f183a0094aa743a798ce2ac41158c69074253ca1c6cc67156208ac1c643a1908622b432d439b80a630ba1ccc2c101bd0e3e12396bc870b0a5c44b411982321f54031850323a50e0e3df8037070502a661c94751901003e00780a884f7003c13d4377801e1b5210ac00f04290b9600782e486e7003c828436f801e307a12dc00f04b5077e00781de810f003c04342cd801e0b321b4c00f0d7505660078158845f003c1174365801e16e2187c00f061d0d860078de88253003c0944357801e14621a9c00f0ed10d460078590869b003c35f434b801e1b3a1a3c00f0a7d0576007815c868b003c1fa4343801e399a19fc00f0a490cde00786708663003c4814329801e2762190c00f12f10c460078fa48617003c7e84309801e3bf217cc00f13f10bc600789ec85db003c4e042e9801e262216ec00f13590b0e00789428563003c34342ab801e156a14ec00f1375048600781208023003c0084291801e18ca141c00f100509fe00787dc84e7003c3c34271801e1dfa133c00f0b95091e007851e8483003c1fb4223801e0e62110c00f0615002600780088423003c1084197801e065a107c00f13b5050600781408267143c0994181830221f2052c00f0149081e1108ff083e73c74323843a83df182433f41d383a6079604c801883a706ec4fb8aff152a2b5a0b6c0252a61056e03c80de8267143403140d388b65982056c4c509a5016600786968033016400c94cd211d016600c908f2b5e09ac02c8019211e034c2eb847f012f001c57e40598032423c056919d012e56bc02c40978032025c84740ad8032423ca668019211e115c05695af235902b68bc828302d9006600c826b21e900668bc8133015a46e48d6845f00f2034c0ad91b709625aa400c8297163a463c8c180252771056e05691b9235a117c05e8063236a056c14b918f004a137402c846700be08f48d786f91a65056e00791ad2d523d942eb850705ca46ca069c00f015a46e414982a321ea45e4069908f11821ffc4288133235a108445096f50bae46dc17291b30a0e018a099c61d27b646d2056c339235a02b48bc861705460ac414993710ffe214400790f5235a46d423e869700c60b648db40ad92a6423c30c8afd067246b4135810f0bae0a94099831101be460c23e80d1235e018c30980ac8033104c8478019230607948ce805902b500668bc82930216006487a82972772463a00cd08f22f2221c42988010f7e0a4c42493b30bc6463c085801923621eec888401985ee260423d80190ab22364277415ba11e117c61e4133a11e01648d680d103a646bcaba845b187d01668d684570516042c092908f00b246bc02e813322f2185c7214133851600948c7800306be134402981331e7e43d48bc8297022104ce0ad828a80b304cc007828b0006049422b91ad00b23bd48dc405980a6183c84788e710a6200408591790f7e3cc47218c2b18a6016426a41338516000c099815b8246175a099c66d0d06119c003412f801e1bac0138a032c1e1cbc3ad877e821f0b2402982ca816b2d3c1808365016a088a074cb35018a2f1a051c75b2d3501c62c28c4a801f028c00795ef00e232f2007c0e900e24e6c00740e9abe6003c03883e907d6108c2f788da81470ce40074083882207cc5884071801e11c4051400f801e090417c9623010603a4b10815b02160a4c1518071021e3a72038c079025e09041f583e708be01c4a368246821f04bc0ad829302160fa41f5878107ce3f5c7b58fb11e32027c1b095e9097607bc39e8091082a41ca074c00302b5020e041815b000638a4069c1250645020e007835f2bde57a2040c22b126101c602d80390c1e189c22f8698801f003c0698eef07d60f9c32080d300e211f405140718382594a007cf27025e0fa41f583e7001e3a8c73a80831cd60c240698e6f064e0cc441c8cf119de0ebc1d98c8f027233fa007d5f707d60fa4069858b010218fc1208e5306ae1ffc42882d9001e12b471f861915fa256c09c863f07d20fb41f38070801f0fac1f4858b06ae1ffc3e687f7102e38bc14d8e291ca604bc1f683e70bbe141c722962f064e389c1988cd705ba33c467d889b001d020604080d3a19e028a040cf2701020a6c637408184820fac1f4858b06ae1ffc42880450102188c84c845708b6028c5f996530d6257fc37c9603204203a481d408184820fac1f4858b0102034c05196a908b63c9c31f83ed07ce043c5688ae90266160cb52861a82671dec1f48207041e0f9c7af81e901ea099a087c3851f6a3e747a295eb2c8e3aca069c12f0482185c1f683e7082a04ccb49408187d60fa42c5812f0482185c051847d01021054b49809b82161372040d65304820c9cb1780a308fa57fc1c285fd07d60fa42c583570ffe) (ReplayFast.packedGroup 6 0x942688ddf199a159c180404f8cda1a0c003847f08ce28a42e2828b054e159c83490191c9627847d7404b801a011c01e86130066115c3ae803f00ae1a1439f812d20623f14025855f10a620043008f068097015c0068033008e00f434285590a263b1c816945f2896151c29693a500be0c2c04c4047806611c430e803300ae011c57e902c808f11cc2308457202a187421485c70b8a011c219843500ba3942023c85910ca029c0278f66807b3fd4019800d0b8e17142e0847d08ce11fc7ff8fe51c6a18344f08f99008e1c8201dc26706a2517c2968569042100cea7f803300d6003402b804b006e39f401d8ebd007a170c2e080a109ba3ef4669802505323d6201ecff9095e125c0a6886a806701ac025803d001a184c04b80af0eba141c28680610066412405690192bda14ac2fb860508a6111c4a240ad88b2116c83481c51c95018600686130096025c05785070eba12b4035803b00ae17142e080ad1d9a28246e880610a563b6c22c8ec2815b012c04b84ad00d6015c2e185c11ba60286043868509ba461c04c8eeb0615025e0358057012e009c0304097806e003402b806b012e134c2838e8f007a17142e08e9f02c6385422f8db90a564eec08740978b82287c6db80611d3e117c26e81251c2901ae02594ff006e00340358ff50c2641640578e9480d7003401b94ff009601ac7fa90151d2a184c3ae845900b2417a035d4ff1fea015c00680370076012c0358e94810f1d54342406b8c26001c057850720863b4c34294f70eaa0d1a025c03b29fe00f402b8037001a3a247f58ec70096402c816803f004e018481b808708be39040359440810f17142e094cb2df636e2025c03d00ae00dc74494ff1fd6170402580271f8a018481b84591b663304064829914fe00947b140618c321a1473994f7010d012e01e902c807753fc01e8057006e0034056804b0076025c7f5851300c2402c09b80a105363c1a050c5c1199d025e006803700ae00f4a7f80ad0c1a012c04b80a10b8e170c7de80bf093a21ac400812e817f0034a7f803700ae00f4056860d0096025c33380bf1eb105364008fbd025f180477d404b815a39f4744804b10ce029c73480bf804a1372025c5c311025c64747881b0fb2230c289804300c23a0c2ac8e77063a02fc7368e950292012a056c0ad1d3e18645148e7329ee19ac1108e94815b04bc05690370c3228a473994f70cd60884816412f8a2614447ff8ff91fea1864166825b0e0e39cca7b8310815b02b430980ae815b02847ff86190b8e170c3428a2929ee1cfc32e866b0cae127437c824110ce3e64461831704a5025e28980ae807b19b402b8037001a17142e08a29012e2bf430e86850e7e00f474f8fff1e3604b483484dd1fda1d4c3aa80ad1fb203e4093819704220a6c29a8cd0825b170c2e082d9096214342d6403d80ae003401b809715fa187474385ef0b8a04b473e8efb1fca00f4a668e34807b00f404d8274825b1704096812f0a0e3a3c786901108b23f2414d8cc0825f0534741812f1cbd053601f80612022532c22f94cd1c7504b6172812d1d063a6472f850d025f0114030412d85ca1a1439f85c30b8200fc096806120320b6425885ac825b0b94336803328be15cc26e80f9024e050204bc057012d02be256849727c22c0a030c4590abe202421940578646015c030803705820b14012810b29fe000c09685c11c5a386c3b385c303ea30c463f8c79186a02bca5391ff025e0b52096c5c71f323e847a98ef11ce212b40a6408587160e2419587a510810186030805729fd018616282930006015c006803702160094042812d024a0182096cf531de239c47c98faf013e185418d81c903e101860858037001a0544030812d1c6a39444c58e1e82a319b42e185c1101619647af872f18f104b600685c5094201844f08f1b01a63ffa030c4a1001a171c0968315049e1ffc030885120323a0c16c8fe4825b171c0964085801a171c2e280851df63bc4309812500ae387c02c8f1b0dfe1bb4096c0611e01021601b800d0b82015c02c8125116e02147d98f991c56117c62140858c2a0c5412a87f70ffe1fe49d88851117a016408585c700c202140968fe5203e228428382e5202104b61e38f7b1ffd021671a8e51105238ea030c4c30722302202bc5c70b82011e2688c5c806f0a8c0918037017a15bc34287670b8607d40fe875f0b824e946f9947d151100de23d868501ca015c16840338a1a144c76b400d801a00cc1d68ea48067011c00683d7006e40f40199631204639542e0845b1b6500ce0198f20808f0184802403380663dbc012800d09b900ce04f8297047e00dc81e83d71caa018480284b10c2e41bc17290530066011c81183c710be2004128404787ae39540068af321c2130c7a7801f1fd2021483a4033880600dc81e83d71caa00cc0068509025a011c0a8805b07b2408a030c00d29fd011e275812d0f5d00de006803729fe401201bc3d71caa0034256849710c64ecc42b8849078e108481180d120e90036006903d006e395423f812500fe025a01bc0372046119c8324037808e41d479080370c22115c2e2843304ea4ec408588bb1d521be402f404788fa4192006c3df200a003483a848108d2186472a9023078e216443296c5014e3dba006c3db1d4a115c0068e5508d6011c8118f6f08664ea4053400d9e42)) (q (ReplayFast.packedGroup 6 0x2db4121404780a601fa00ec07f00a6006c00181ef097e0044023866b06be0f041c488110039011e001807f024a006c30481ef0cd61be4160846108e658ac1af848d06ea12fc01283c105260044023874306f6021402e813d1c022db4142828d041601443ca8ee3003902162bf81b10cf2589c19540478006006c0f7866b08c20d7c25f83c100220e0480d801d80ba589c08381191751006e33e867b008e000c239939500362e7c33e8047000601fc9ca801b2c4e118423982c500220e2c1c4816729fa26646f2863d0039011e03f8075058a52d41e08011010a021c31f8473008e08f419681951a7634f4a178d30810f01fc33e867b004e2e7c04282c5047a0f72042c07f00ea19ec33e83c10022589c0428087004e02649ce88b304f63c94a6d94ad0436350c301408780ea115c10b83c1026a02947f14085ac4e009c03f8075058a52d433d867d0782004422b8b9f05820294149825900db42241758e1a802304240928011005601b40439627011e1d543a98085004e026410a801c811f00442de4087802216f4036802b065a08f40848027024a0b143aa8753010e11cc0474087810a021c047c71b17cd021e00e867d0f0a04a410d4085848e0a44242406d80560044084800308e6589c30480250b7a16d49ca82c50eaa236400d808f0312077c46d402b802204240128007010e156434185b50cda23640158053056e023c036832b10820bd4b1681b1134901b6015810900a6001ca7b8087056200440128945043100ae11d810880230424092802b01be0044084802b00a601d42468375097e0b0406e823509a2009408d96110e36569431f895b01765a542c181d702ba0d8403683430f12480416f85390aee186c24c891680db06046ea40118056042403a80530f4a13441608e05091a037414982350b0652b4008856503c608f419681ad17fa293435489b709322daa008c235024a042c22b962703ae0044242836111e609341a396ee80570424268806d000602ccb1381ef00560b14042402b816612fc16080032c4e08d406e94ab06be160c16280bf06f617940f18343035a03b4354853909322dac0158ce0817f037411a850a80db08d40128007010e1a1473985590d0653dc029875305060adc02585db04d601b404786eb017e4de4073410980fe136402f80070d0653dc336814905161f4408482ca8293366c38d4133932a3772082d45f0655033e19581190292358436184fb0fca207417a409f820a380c7054059867e09b201ac035233e18749ed91a4806b00d404f91a508fa016204fd1a922ee058c846826b21e6033c8d084ad0842214c400809f1181033e307826b21e6058c84680cf1142214c4009177013e1ca2067c03508260b947194035a34e05348798035233e12c404f91770266289201ac03529fd027e0a89176806b0534879816d00fe00948c6809f02160a4c0b1908d006a45dc8d3808d03d6033c59687cd09621ffc8cf88c108e646a20b6c16308ae45dc0a690f3234e037c238809d233e463425882972d51053615185590d0a05b48d48163211a05348cf81230ade02746b391772a9e0cb44ea82f3036a24fa0b6c163075a11f40b5c2a301bd003e344800e82c7058c8d24159804a1d1c2904151852e02748c6414d8c4246920a0c18d0c8103ce079835f02820244373969b031a1e7c8408075059208941688a9b1e7a30c48c3802502f604742ed84f30d2230220a0c14106be420403a82d1024a08220a0c0f306be05040a1c13b0e35050603a8f6882771e7c4f340f381e60d7c840813780ea0b42079c35f2102293409b807506be04ec0798309069e0c9a079c027046a42049c0816701e6379c0f58161049104ee03a835f2102025401285da81e7005400f80f311d904de1af908111e504be34a849916bd04b61328bea82571e8c4f3409d853e0094168812b05960acc0a183190f4205aca1b809d027504ae14f802505a219bc00386810f42037c20082010e8e0a3ca24809d804a0b44398866f11f6050c01293e52102087c101856f0eae160c26e809d1452136402f970d2d3613ec0b58487025a0434095814b13ba0cb411e8bf2825704bc25a8c5318a229743cc812b03f24e1a097c87110de1fac3eb88ab039617440fc811314c504b65908b2d165e2ccc59a8e250f3206ba07fc15302aa2d6205fc46d1d7d02be6219477185102b60358bee814314bc2a54097803e1eda035cbf900d62fdc05080a717fe167c04b40a78f3e461a050cbf917f62f343498913164901ae5fc8bfb0b0e01aa04bcbfb00d7559c5e64011824a1214093811b09a20044749819680c32b140638a408097176c02582c880bb55dcb1381ea80af0e0413185da800300040d9404f80023fca025c3650711011e72480ff0266476a020c15901d900f65368cc6806f3a3402093cc80671344203400d83c20292000c00d006e015c0198457008e00f4309804b000200fc3ae94cb204e19b49ec8683209a001c78684672022189421993b10649000622b85c70b8a3a3c28394cb09d2000401c887f1c2a215c23584351d05012e006803700ae00cc023803d0096184c2e28559009e0a2c7388e9508fa119c23f8e9f1d06278470a404f8b8e170c2e084d11bbe376c286812702363a5474c856b0281012e00680570066011c01e80370c26171c2e185c100961a1439f812d009e) (q (ReplayFast.packedGroup 6 0xf52010c11701121a44041401b88fa119c013801b0b2e153200dc0250ea61adc33e867b2db20014013854706960f54568400f86120292002c7530eaa01e4002867b0cfa009c2cb800f0042006c03a96d9296a15341a582f10132026c34580ab00690086005800500f2009c2cb8552801f0c8c002c00b00f21d544f38005004e00ec010854d007a036c06b800e807b01e42ac803b000a00842a685b121021d5403240218076009401e8021024600fe8989119052a43fa01dc6cb000b00f4033913100f244fc03480050c3a589c23c805d1ee200d483f90ff047a0cb489a9119052a2d1c1c14005807a019c8a08079227e183401f80690e7e44cc01d913900c21acc28380350086017c37c86d104ae16d446980050aaa1b1a021c60d024a026483f82f7012500ee033803d226600fc03c80690eaa00ec047805e807744c48a0969b216200ec27d8035225606d4021821c811f00f40339131007e0094b6c94b502e6328c4dc84d106b9019e2ac80e51cb2019ca2384fd0ad614bc090406781ca3964a6196d92aee38cc72c94c3047a160c0338fb880c34504898913322720c7435980f6807b00fc034875500f200f48588061017e5b642ac85b5296a023c01a84d101460a941cd84711c660b94296856b045e0c24345809b01571e0c47440a380c201a43aa8079007a42c405f96d90ab2023c01287530d6e52d4842827f0a5a1bd429a80a3134a19b407c8127032d028e100820d068a0cac0da82a8811f00943a986b701320c2437a887c80c31d5403c803d216202f42ac90810b6201844f3806580ca023c08d84d102ba421429a827e811f3824238808f1c660e32032c9e7004a0a9407e84d107364f5c2338471017618d40328e33011e3822032c0270b060d4c21f812c80c3017c26e403d807a420403c854d027602e403c969b031a0184aa783bc80c316c484087550b0604045878fb907e215dc06483b5004a553c20684d1093234d44808d48807b01e42a6818d2d3601a43aa85830e7e00f40808065013200d437c80bd00c2070c0978f850161018606083ab19c900fe03c875513cd00f62a680792d3601a43aa873f05ee0cb4b13803b007a4b2c9618333257a1acc01f80aa807b1d5403c854d2d360cb401d814b05ee06342c180a3073e032c590803d037e174445487e1193e0182065c0cb165a03245288a4b27aa28f2065c0c5019a2a0c5438a43150a05dcb5940a3ac4e02f4034873f004a5b640518021019a0f3c14c911d24e6141c93a40a3817a2cb459080cb079e0a6493992750d66028a060d2cb2d6e4af205fc05f132102c659682bb1641028e28380aa8137026434a803480f301e423e801080f31d543a9838e80d3002c22b855308ae050c22b87530c5609c4005402180d2009c2ac80a304fe1ba43cf87530a9239cc01282ef01fa0af41d382f91e820054010834d0856420a034c0270ab2028c3cf87530a925b646e24065951e026401a405b83ee062c2714045831a1a12015cb1b0dfe0912005c00b218200ac03495b30056002c860841925a6016c9088617008a049457e815904d60b2c970927722760a942568385101a214420e84570e5500ae00590c1024a002c86095af2422016c20c8afd013a09ac01592e124ee0b2c89d85e9052e40ac0cc806480b7002c860812500b5019697792d30c1e4bb490880b103924b1202dc01709b9002e005807902d5002e02d92ef00f244ec0ad806500fe0ce4005406580b64bbc20c895124ba0304908833925a6185c38187f72762034496d845b01a63d0c41e405b80b60074a7f405b80f2037c969845f2422016c92e8293002e23042b087f7276221849708af325b63dec7a18ec080b701e402d80df00ca09ac149913b017e4b4c2568560805700ac26e405ba5c2033c02d841915fa0a4c00b921101361a72067c45d08be4b6c1ca92d2818301e439b40bf81be005ca7f406580ca115c86080bf25a5002e86092d30016115c05f400ba5a602f406f8419001617a4256802525c2011c7f6866d2c563e7c03a943b18324b12005c00b0c2e4842005c0df05264304085800a817f106422d845f25b6412c97740b3a1ae0792052c1411499023e0a3944281131254b50811680830bdc020823c810f4244042d03319061694633405d88c653fa023c01b0475007600d846112320e4c023801d003623ec33586852daa014c024cfa70715011e00e87090036118400889192c4e033c1c6401d803656bc06f401b803a005e02e801708e61c6a00bc07f008e006c1e08011002e08d406e971328724fdc0248fe314bd01267f18c1a802f01fc02e8085008e007400d848d097e0a4c00884570112049c08d80870012005c375818f2b0e0b8402482c6802f021c03f83c10036022408d81270546011ca5a801d0526004422b836f002e3c9420285891e7a30c40458fca810f021400e832c810b017400e871b0022006c03f84bf003a011c02e8085004a11cc23482c1024e046c043834302fe23641d2813d039a0382043c63f03fe480407a80c1036d021603f83c1046a0374a359713216a50e497193f7035a09dc38d847308d224bc27a81c71d22061a02ec047003a01fc00d84bf002201741518127010a42d49008be6810b29340ab80c125d9017603f82a3003a011c00d83c1002228ec042971300ba4fdc7f1408594761b045c08759294e) (ReplayFast.packedGroup 6 0x102c11e954f0131001e02980850022018c0128071012e001c02c8a03017a01c404b80250096581c1af8111005e0c02025c0850022018c0128071012e001c02c8a03012a1d54025405986be0e2ca5a8f5f0132160c35b831f00d20064547869509320fcc61088430fd212a45cc812f02aa2a72003c0710ab239cc0138097010a0d7c3a987310e5e1cb430e800700b20c7c03084f717e204fc68e4059810a00440318a0300e2009c739872d000e1cbc3ba85590a9a0614233869f19720412008c0711ce6025c042802507020e2404a80110e621cbc09380590bb5004604280951ebe0bb4008409780e2021402982c901fa1564012954f046a0d7c04b80bd06ee029c1a180ed03b204b204bc05300e20214012954f06be134404b82430222057c1d78102812f01c411a805301721344042962705920a941cd82fb01fa156473980252a9e029ca2f93d7017602fc04a816106620af404b863b03ae00860108300817f0d7c800815f0222040c691895922420c0c62840bd933207b2042c68500e300740014063803a018c00182b680c711f4023404d8bde02a201cc03904e901261b58206806306d4018831500c500be0208bad18a100862c1802104d607aa010c26b0041002616481db009a075416880fd004a035c0908009005e176a010c0f30b0653f401380710ed61e843cf82c905a208d401281e90bb606a40218021009209846ea4071a30e0104627807118a101062c180bf010a02f484087a1046e059c06080cb019a010405c954303d206a419b9627086202d2020c0bf010a02f411b858303ce069c217908101821e84a7e80410e460322066c0cb0b0602fc04280bd210203045e185871789032e05f8085017a42040a78002819341c45fc40bd817e021405e80f31fc102f605f80850b0616642c68c790e5e06b44448137060e08d416480fd032e3d7c55b8c3501122e2c638852f030a02f2060c237035a22d405c81e6817f2eb405f85a718cd02fe5d68b32815f2e1c05740bd91e60e2400540b98246137426c804d01720f0407140b981ae1c242ba4097856a0b0c155401d88e2007200ac015012d02de10680b6816317f418740ab86d23822054c2f7087d02961ab820e813b05e41c6406385fe0c5c8ba403180c600c417e81b48113022464040939efe47fa044cc85011232240498b37010601cc5e4408398aa02740448093014a299c1628082814b2f8c0448c8901263e0459b409d8112024c15f80828113024c59b809d01122f240548c39014a1f7c1408465093251dc1e18bfd2d5e23ca052c0a9014a0b3a054c0a514ce02245e48c8501262cdc15f8be30c0e3152052c08917920b1461c8093166e089c04e80a5074209ba052c2c506be293447980a3ac761bcc37784aa8113024c59b8089190a024c59b8227014a299c0629497114e22ac3f387d302262aec0fc80a2814b32140498b37014a22c449640a5908a23540298c3881475a74635409d8572024c59b8227184a0684635859d013a2f241dd8abb02a641da04ec093166e31ac2ce8c25190a02745339497116221140518c39076253a2051c093166e31ac2ce8c85013a299ca4b88ab11960ae415f941d17c502766358c2501262cdc1628abb291e30e204dc79d28de22c442281448127024c61c809d1792026c64483c90149026e04d809380a6028c6448c55013a2f246428237133e299c35782310192024c63e8fcb283213947ab87630d1e1a3445288a71156224c43687d3096e12d4ab4845f2696183c01c849103f203bc45d825d0ac5028e04e873f0d09027603a8c89190a028c16282bf14ce2f8c118809c814701d46448c3901462ff41e280a5a8ee166c63540a381460b3c5338c3900ea3224635859b11f212647e3806f11e5028e61c8233190a01d464482c117c60276349888b18a9026e07980a881271664635408f9152229c3f087e7032607dc0e540898b3a31aa041cb3718723224640874f0d7101e645783cb2aca0b5a039c3d3044e168c7e5876320ad01be0d582e116e101a60e98b2c80cf57540438fa280cb16dc65b40618a8e0e2a02fc6eb05c20d54b1c82c1047250ca02dc9a10ead0116b07862d0915010e04e803f81aa00fa01ec5a300b500ee4268279052a0a6c893402d80be01fc165802d0f4200ec337866d1f36211a01dc035080200b403f82cb040242043d08027136620c44d085ef0eae160c01d82af2876162c43e8b25021a0c345fc81cf17d100ee03f82cb013a40aa01ac02d09ba1004102807f0c320b2c3508afd05c500b602984d880430e1c1c480730e11003e101821325c60dba002c01b2db2001401387550ea60e3c05280210312003a010c7530eaa006c1c780052db20294184809529fe03cc012802711e6499485885970dce371416480fd00de0af420d826d2c6e00b2007c02104fe1d4c3aa801b001e0e3c022854e80431d4c3aa801b071e001407996d90b061a2cb4d80950f1a02645658941047a2ff432286d70f2603344638168801f006c3aa8753001e0e3c38d400f801e19b400d8755050619a42fa8021000a5b6447986f52c7a353406f400f8042001c00d80052db2009c007402180360014b6c80270eaa19ec33e8131001f0b3400789cb11e5006e00880052db200943a9846708fa134435b801b004206341de80a48043001407996d9296a153401086f50612)))) (q (q (ReplayFast.packedGroup 6 0x4e634800118fe00c40098b352de252cc61b403180262cd4000801f006230dc1d98c23006a01bc1674035800200c461b8c691e7a0f8c63f4031806200ce61180010e4a2ae46348013166a5bc404486c9003e29941148c53207e31fa017c001003e299455c8229005e31a2018cab918d2004c59a96f10112000400f8a6504520d64608802f86d63ca463f40138002007c5328ab9045231a400983cb077e30dc61182bf06b231fc5f08c11022a03c445588b1009e1f4c0de80308027000463485a91572054c0dd829305ee007c53282291336265c0138019128a4e740178c7f022a544c477833b1152229c6228c230fc21f9c1ac82d703a25ab401e8c110336067c0ce80c7018631ec0c88e3d050a3e5cb87807b002602240d2824b121e214c028922308424862017cab918d2000400f8c37005e308c03c81a318f61f7c167402f80022ae4634802f186d008e2d480c503a100060008c37190e008c59a8ab900662fec1e180b28067000461b8c8700462cd455c8c69003e31fca4794890136308c5e3835f01463cf2000cab918d2321c0118b3502a6007c532822918fe167401b8201007200d404482b90ba600cc45488a70fc21f9c0248c112072308c1f081a12d3a03a415f8be101e24f2c0bb8c730dea09f475d93eb00023cd4345857d197100d600f837f006a00b40958e9a8073321c01b820100462cd455c8bfb01660f341db8bc718460a7ca1d4037990e008c59a8c6918fe16743d08ab902a64f941af803301120df49ea8c1080670d7c6438023166a31a463f859d1572054c00f8a650452174c047871501d1008e00f8a65157208a463480f318fe00cc11b86af18f616142e888a9114a22ac3f0888511261f4c629802317f6055459e816503f607dc60895691e2e022436690470a361d848314023803e299455c822918d231fc01982370d5e31ec2c285d1115210047bb837900460222019cc7f01e651d461b4031803e299415f956d17c1008e29e8c10803f007c0298c36803f31a463f8ab928ea0db45fd83ef21123cf400f802301e6321c2d980d90061008e59a85b50b7a523c79d8c22803f008c00f80070a95007e63f80230cb622a44428c53008231a455c83ef0a8e311400f841500662cd4410948f02a62fec611851722a6137ca7f8f3d01d500ce011854709a6314c6348c7f003e196c452882f07de2ae4a96836d1e7a03cc5fd93eb030a43bc64382d306e6308c0cd83b3072d00c67848c22805f068403c402398fe008c00f800a80470fbc55c835f1e7a1bacb078c870046166c634402380460fbc005947706da3cf41d98bfb00be308a011c23b003f0d7ca3a8c7e80371b9430285ef0bee0244111832100fe18aa00bc0070515004600394fe800b0b1400382c1002230dc55c94cd1e6a034463f879d1d9222a44468c530082006c79e800b002e017464380051935006e55c800701a210b47bc8c7302ee14a480686dd0112005438e83b880230b0400d801117a63a2c61a4011800e0b04068842d058a3cd400d801f04562f7c34989310f06386c3d380110dd602441aa82d4803f08ac32d833d2b2a51d4b5088a901120d9c3b2888d179e008c7bc816f0a522f7200dcaa115521a4cb5388cf115a2ab455b80410466506200bc6fb186d004634996a711a2211446788ad0f363b24618890a801351dca648d9129c636b2003c01d003612340198011006200240928063000e007c16080170cfe19ac25f829308ae009401b826901520164017806700c23c5403440378036123401980110062119c004803700c604940038017003e0b0433f866b2c560a4c22b810b0dd6561c27d8f0b0af2021c14381cd00b62cc437586f90046021c056820b2c7200e201bc0110a9a00c60038046802f0b14004401180120b1403180070022151c38d401180c6049400480070036007cb3b82c1091a00c428e867f0cd658ac08587a511e608440438017016214b47858010806309f415085470f49007e00482c1000e011c00f8547001200cc00d848d04be00c413493e9006e03ec16287a5024e0292018c0530036018c0928007008e119c00f80871ef200cc2a3851d004a042c47980110b66013467e88d90095007e003804700c6049400485ed0066006c25f8375091a0a4c22b8055058209a42a689a1058a019c02c806100d216f411a801f0652512c27d8905006201aa00fcf151e1638cc07c84a5003e09ca034c10701d5018679e8c310116047202cc10b1536093202ac00700120b1402c804700c60494019801b097e12341498457021615344d086eb0582561c9f484fb00aa007c7928f0b20260a1c02dc1b900fa1a741d1405980c6001c02380090066006c01282c50a9a021c4d080230582082c08183a9009653bc5ef8ab7010231fa025c10315f20b5411682eb190e4f14611403985265c4c1824033803600ca017c54d134202b41d4887c8037134400380090cf619f4031801b0f3e1c5cb4d86e7004e0ba200dc009058a01d4a5a801b058201b200dc00905460024003801b058200741628075296a19ec22b8217125e12949ce808d13aa2e642668b9a8013227434280070036018c004879f00b5004697990c325ba00e496a40098d0a001c00896d9147601044028685000e5b6404a801b004a0cb418080092c0d004634280070ab200940298011149a370c09180428023) (q (ReplayFast.packedGroup 5 0x560128003024600fc00c400f821e000e007800700063bcc09c880a8007001c01381250022037419782c1000600c42a9800d1dd6152c05581ad0352241c013805311661dbc00a80050b9d00c6003801100a6000c38d802f802204940058ca9000a2baa014c05300462d2402080230b7a014c0118011024a2d240148007015e10549a090d908ba4ca400b80050d0900a66338eab28ee30ba011c0230052025423e871304e21cc452c8a328053008c04a881504e1008e3cf8021802e001c4f3401f84660f2400094e318c1003e03a84fe801b058408d812309a60034007401d98562aa461a8c2d008208b47ed401980a60442006c14b001a05740b78053003216cc0798075003a005c021401d978e0cd428a8064803305742a581850a66049402980a1004e154c2c196e105b613142b6849f05da09c41a98641081e592a00bc01909ba007400b4019800e242400f8019004a014c01185db0592015c31c83090fd9007e01280530046176c75f8019004a001c02980230bb60b2407e8127032e1a142698fed04fe0d244234019804a001c02980230bb600a432c801902462bcc4cc96e10042007c01d40218cb212cc2538cb08033001c02980290712042c0be802100320bdc32c802f06be52d401885530e9500c64dc8ca3168207cc5a6402f804a5abc34240298f6a008c01280530bb600641bd802105920a941cd8e730ed61dd4013826d053a251430e832b14fa05e200cc007004a014c164802300ae5af42ed838106920e2c7ca802f000e014c01280230bb60e041a08021073a006407682c900ae5af41c582a5004e05f4176866b05ba187404e85ff00522b5407f839a805f0264010c235004a001c02980230bb60b2407e835f0d0a39cc75f8197035206b4600812309a613cc1a4827f00420442011c00700a6357200fc0b50bc1004e003807e8003000455c8c69003e30440ba801317f60d8cab08c7e803f0004634801317f62ae40aa801f14ca08a463f81150b361e3c45488b1110a2384422966d2b52137c61b802307a22cd478b80891ade3b74af382890dba31cc0b7869f2799008e55c800100262fec634811511622114ad48c370b360dc40598f170111004e0008ab918d2004c5e3802f004602243648c7f20b61d3461b83591845008e63f802f00262f1c0008ab918d2007c532811520b6229c61b87e72de20d6459a8cbf004500be0098bc700022ae4634801f14ca00bc04480311e7a5bc463f8b35022a0f4c9f78022806300bc0448013003e0b440098bc700022ae463496f1166a01dc63f402f805e3042009c035006200046348c7f0b3600cc61b8e8100264222019c3590065) (ReplayFast.packedGroup 4 0x52d400c8c291e3a1a4c1608bd28033000c004800d00020054041801900a62ca400e801f15523b3c45288930b4652d42688c2d14761a442c9802b186603645b6401f81062aa476788a711ae2ca42d1801f0ec200d4617401fa96a36c4617401d9552168c4798c03234619949ea4019858a30ea00ac3ef0d8200240068083000600541e5833d15190056004800d0106000c75b950f1519003e0068003080a51da006c053186a320c0018b3307960004a5a8003080a024a004c0010012000c0298cd5296a314461a8c831702024a004c053001e003400194b5001201cc1e9958d0b460cec45389231ad6203c6c48d6d023e0b9c6d0400996520f240049476801f000c0298133167230ec3f18c56801b2f2c0018b212b1a22c442288af00a62eda004c59f1659000e00b8003021e0064007822d0062160c08d812300a600540798003046a04941cc8027000252ac24d96a129c600343b184d100122ef400f801c801f006408d8123002a03cc0018235024a003c1cc80332956126c003800c806b1b240ee4031802a006400180f3046a048ca1c80310067014c000809f186a320c1158087012500c611a81232872006400a80f3000608b4013c0530002027cb5094ef15661d8c6f88c2a8033000c00a80f300a62a7c55b80191abe2aa200cc0530305))) (q (ReplayFast.packedGroup 3 0x3bcc06888ff016e50ec20580ac8013001c7c34005800e005c0008011024a19042e78005081d000e00380170002154c00580531499000600b8003000e000409280df0046154a001c003000e154c00080030cb25b6401740038002008c00d80450002008c38d40018006003c029800d000200241608b39296a2c8c349888b1659003e007863f0039003e00c80531876000c00a8b6d001d005600a80030052014c00c8c3b001a002400f84990b42315a00fc35f00be27f200ec0530032000ca5a8001001a00241608cf517c9006600685a30d7200241608053001a000ca5a84930001005600680010012000c041801500a6) (q (ReplayFast.packedGroup 2 0x2400b800300a6009400380010022049425f868505821c6c4d0854b000a00340b885f10751003632080a9081e3432002c0070006005c004800b0e363bac34282c1091a014c774970106b60012005c009002e000c3cf80210e35002600384d3002e000c004879f0c56046c012861912a20af400085fb0382) (ReplayFast.packedGroup 1 0x6001c0098017000a000401640078002101a002c00105a1000e26e80018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35025 : (runProg 6 (evenMask 217) (s35025,get4 s35025 0) p35025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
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
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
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
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h102 h104 h106 h112 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z6560,(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R Z4592 u102 102),(R Z7215 u82 82),(R u79 Z742 79)⟩,⟨(R Z1655 u94 94),(R (R Z5235 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2536 113),Z5882,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z159,Z3703,(R Z6720 u94 94),Z159⟩,⟨Z1051,(R (R Z4869 u102 102) u106 106),(R Z7440 u94 94),Z1051⟩,⟨(R u104 Z1863 104),(R (R (R Z5308 u20 20) u84 84) u112 112),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R u118 Z2801 118) u120 120),Z6066,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3976 u76 76),(R (R Z6906 u82 82) u94 94),(R u79 Z340 79)⟩,⟨Z1293,(R (R Z5023 u76 76) u102 102),(R (R Z7696 u94 94) u122 122),Z1293⟩,⟨Z2141,Z5521,Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z6199 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4224 u20 20) u84 84),(R (R Z7052 u82 82) u122 122),(R u79 Z555 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5147,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2347,(R Z5713 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z6430 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R Z6598 u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4660 u106 106) u112 112),(R (R Z7244 u82 82) u94 94),(R u15 Z759 15)⟩,⟨Z1737,(R (R (R Z5254 u20 20) u84 84) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2595 49),(R Z5964 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,(R Z6752 u82 82),(R u1 Z201 1)⟩,⟨(R u118 Z1112 118),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z7584 u94 94),(R u118 Z1112 118)⟩,⟨(R Z1918 u102 102),Z5352,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6092,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4036 u112 112),Z6940,(R u88 Z393 88)⟩,⟨Z1311,(R (R Z5057 u20 20) u84 84),(R (R (R Z7726 u44 44) u94 94) u122 122),Z1311⟩,⟨Z2204,(R Z5544 u106 106),Z2204,Z2204⟩,⟨Z3124,(R (R Z6231 u82 82) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4246 u20 20) u84 84),Z7110,(R u15 Z621 15)⟩,⟨Z1493,(R Z5179 u112 112),Z1493,Z1493⟩,⟨Z2363,(R Z5744 u120 120),Z2363,Z2363⟩,⟨(R u127 Z3294 127),Z6463,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z6654 u44 44),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4735 u76 76),(R (R Z7271 u82 82) u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1799,(R (R Z5271 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2652,Z5999,Z2652,Z2652⟩⟩,⟨⟨Z251,Z3800,(R Z6824 u44 44),Z251⟩,⟨(R u88 Z1211 88),(R Z4941 u76 76),(R Z7635 u94 94),(R u88 Z1211 88)⟩,⟨(R Z2002 u40 40),(R Z5378 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z6134,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4136,(R Z6981 u122 122),(R u65 Z446 65)⟩,⟨Z1369,Z5078,Z7763,Z1369⟩,⟨Z2238,(R Z5573 u112 112),Z2238,Z2238⟩,⟨Z3183,Z6272,Z3183,Z3183⟩⟩,⟨⟨Z686,Z4400,(R Z7132 u44 44),Z686⟩,⟨Z1511,(R (R Z5202 u20 20) u84 84),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5793 u102 102) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3353,(R Z6498 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,(R Z6680 u44 44),(R u1 Z103 1)⟩,⟨Z960,(R (R Z4779 u20 20) u84 84),(R (R Z7348 u44 44) u94 94),Z960⟩,⟨(R u104 Z1845 104),(R (R Z5291 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2713 49),(R Z6036 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R Z6858 u44 44),(R Z295 u102 102)⟩,⟨Z1262,(R Z4977 u76 76),(R Z7662 u44 44),Z1262⟩,⟨Z2084,(R Z5427 u112 112),Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R Z6168 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z502,(R (R Z4191 u20 20) u84 84),Z7006,Z502⟩,⟨Z1395,(R Z5112 u120 120),Z7837,Z1395⟩,⟨Z2313,Z5653,Z2313,Z2313⟩,⟨(R u63 Z3237 63),Z6318,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R Z4456 u112 112),(R Z7169 u122 122),Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5219 u20 20) u84 84) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z5836 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R (R Z6532 u94 94) u122 122),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z6570,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R (R Z4606 u102 102) u112 112),(R Z7223 u82 82),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5239 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z5922,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3716,Z6728,(R Z166 u20 20)⟩,⟨Z1070,(R Z4894 u112 112),(R Z7448 u44 44),Z1070⟩,⟨Z1873,(R (R Z5312 u20 20) u84 84),Z1873,Z1873⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),Z6071,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3984 u20 20) u84 84),(R (R Z6912 u44 44) u82 82),(R u79 Z346 79)⟩,⟨Z1297,(R (R Z5027 u76 76) u102 102),(R Z7701 u94 94),Z1297⟩,⟨Z2145,(R Z5529 u120 120),Z2145,Z2145⟩,⟨Z3106,(R Z6204 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z567,(R (R Z4232 u20 20) u84 84),(R Z7063 u44 44),Z567⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5158 u102 102) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2351,(R (R Z5722 u102 102) u120 120),Z2351,Z2351⟩,⟨Z3264,Z6440,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z6608,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4680 u112 112),(R Z7249 u82 82),(R u15 Z763 15)⟩,⟨(R Z1762 u106 106),(R (R Z5258 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),Z5982,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R Z6759 u44 44) u82 82),(R u65 Z221 65)⟩,⟨Z1142,(R (R (R Z4926 u20 20) u76 76) u84 84),Z7602,Z1142⟩,⟨Z1923,(R Z5359 u112 112),Z1923,Z1923⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6102 u82 82),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z406,(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z6945 u122 122),Z406⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5062 u20 20) u84 84),Z7737,(R (R Z1338 u82 82) u122 122)⟩,⟨(R Z2214 u44 44),(R Z5554 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),Z6244,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4320,Z7115,(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),(R Z5188 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2367,(R Z5749 u112 112),Z2367,Z2367⟩,⟨Z3318,(R Z6473 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z6659,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4754,(R (R Z7283 u44 44) u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,(R (R Z5276 u20 20) u84 84),Z1809,Z1809⟩,⟨(R Z2670 u20 20),(R Z6012 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z263,Z3828,(R Z6830 u94 94),Z263⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z4948 u76 76) u112 112),(R Z7640 u94 94),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R u104 Z2009 104),(R (R Z5387 u102 102) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,Z6140,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),Z4152,(R (R Z6987 u44 44) u94 94),(R u65 Z452 65)⟩,⟨Z1376,(R Z5084 u112 112),Z7783,Z1376⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5581 u112 112) u120 120),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3198 u54 54),Z6280,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z691,(R Z4410 u120 120),(R Z7140 u44 44),Z691⟩,⟨Z1515,(R (R Z5206 u20 20) u84 84),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R Z6511 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,Z6691,(R u65 Z117 65)⟩,⟨(R Z965 u84 84),(R (R Z4783 u20 20) u84 84),(R Z7361 u122 122),(R Z965 u84 84)⟩,⟨(R u104 Z1850 104),(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6043,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z299 u102 102),Z3868,(R Z6875 u44 44),(R Z299 u102 102)⟩,⟨Z1268,(R (R Z4988 u76 76) u120 120),Z7674,Z1268⟩,⟨Z2104,(R Z5451 u120 120),Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z6176 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4198 u20 20) u84 84),Z7023,(R (R Z509 u76 76) u106 106)⟩,⟨Z1401,Z5130,(R (R Z7847 u44 44) u122 122),Z1401⟩,⟨Z2327,(R Z5659 u112 112),Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z6336,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4480 u102 102),(R (R Z7177 u82 82) u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5223 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z5845 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6538,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z6579,(R u1 Z15 1)⟩,⟨(R u79 Z750 79),(R Z4624 u106 106),(R (R Z7233 u44 44) u82 82),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5244 u20 20) u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z5942,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3722,Z6738,(R Z189 u76 76)⟩,⟨Z1075,(R Z4907 u76 76),(R Z7480 u44 44),Z1075⟩,⟨Z1880,Z5328,Z1880,Z1880⟩,⟨(R u63 Z2814 63),Z6080,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4000,Z6917,(R (R Z376 u24 24) u40 40)⟩,⟨Z1301,(R Z5034 u76 76),(R Z7709 u94 94),Z1301⟩,⟨Z2155,Z5534,Z2155,Z2155⟩,⟨Z3116,(R (R Z6214 u44 44) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4238 u20 20) u84 84) u112 112),(R Z7081 u122 122),(R Z587 u44 44)⟩,⟨Z1455,(R Z5164 u102 102),Z1455,Z1455⟩,⟨Z2355,Z5731,Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z6448 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z6615,Z35⟩,⟨(R u15 Z767 15),(R (R Z4710 u112 112) u120 120),(R Z7254 u82 82),(R u15 Z767 15)⟩,⟨Z1783,(R (R Z5262 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2624 113),(R Z5988 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z6783,(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z7618 u44 44),(R u88 Z1158 88)⟩,⟨Z1942,(R Z5364 u102 102),Z1942,Z1942⟩,⟨Z2912,Z6120,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4086 u76 76) u102 102),(R Z6971 u94 94),(R u1 Z421 1)⟩,⟨Z1343,(R (R Z5068 u20 20) u84 84),Z7745,Z1343⟩,⟨Z2223,(R Z5559 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3154 127),(R Z6252 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4344 u106 106),(R Z7120 u94 94),(R u79 Z657 79)⟩,⟨Z1503,(R (R Z5194 u20 20) u84 84),Z1503,Z1503⟩,⟨Z2384,(R Z5756 u102 102),Z2384,Z2384⟩,⟨Z3324,Z6482,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z6670 u122 122),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),(R Z4764 u112 112),(R (R Z7289 u82 82) u122 122),(R Z887 u20 20)⟩,⟨Z1814,(R (R (R (R Z5281 u20 20) u84 84) u102 102) u112 112),Z1814,Z1814⟩,⟨(R Z2694 u120 120),Z6019,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z269,Z3832,(R Z6835 u94 94),Z269⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R Z4966 u76 76),Z7646,(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨(R u104 Z2063 104),(R Z5404 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2986,(R Z6150 u44 44),Z2986,Z2986⟩⟩,⟨⟨Z471,Z4168,Z6992,Z471⟩,⟨Z1383,Z5094,(R Z7803 u44 44),Z1383⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5601 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3203 u54 54),(R Z6292 u122 122),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z696,Z4426,(R Z7151 u122 122),Z696⟩,⟨Z1519,(R (R Z5210 u20 20) u84 84),Z1519,Z1519⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5803 u102 102) u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3392,(R (R Z6516 u44 44) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,(R Z6700 u122 122),(R u65 Z128 65)⟩,⟨Z1023,Z4815,(R Z7423 u94 94),Z1023⟩,⟨(R u104 Z1855 104),(R (R (R Z5299 u20 20) u84 84) u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2738 113),Z6055,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R Z6884 u82 82),(R u15 Z308 15)⟩,⟨Z1285,(R Z5004 u76 76),(R (R Z7681 u44 44) u122 122),Z1285⟩,⟨Z2121,Z5510,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6187 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4206 u20 20) u84 84),(R (R Z7030 u44 44) u122 122),(R u15 Z513 15)⟩,⟨Z1410,Z5136,Z1410,Z1410⟩,⟨Z2338,(R Z5668 u112 112),Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z6402,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4498 u112 112),(R Z7190 u82 82),(R u15 Z727 15)⟩,⟨Z1619,(R (R Z5227 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u113 Z2528 113),(R Z5853 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z6548,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,Z6587,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z4640 u120 120),(R (R Z7238 u82 82) u94 94),(R u79 Z754 79)⟩,⟨Z1733,(R (R Z5248 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5958,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3738,Z6744,(R (R Z193 u76 76) u84 84)⟩,⟨Z1084,(R (R Z4914 u76 76) u106 106),(R Z7577 u122 122),Z1084⟩,⟨Z1894,(R Z5337 u120 120),Z1894,Z1894⟩,⟨(R u127 Z2846 127),Z6087,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4016 u102 102),Z6934,(R u88 Z382 88)⟩,⟨Z1305,(R (R Z5041 u76 76) u106 106),(R Z7720 u94 94),Z1305⟩,⟨(R Z2159 u44 44),(R Z5538 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3120 u122 122),(R Z6222 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4242 u20 20) u84 84) u120 120),Z7101,(R Z591 u44 44)⟩,⟨Z1471,(R (R Z5174 u106 106) u112 112),Z1471,Z1471⟩,⟨Z2359,(R Z5736 u106 106),Z2359,Z2359⟩,⟨(R u63 Z3272 63),Z6455,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z6620,(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R Z4722 u120 120),(R (R Z7264 u82 82) u122 122),(R u79 Z792 79)⟩,⟨Z1789,(R (R Z5266 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z5994,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R Z6817 u122 122),(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),(R Z7629 u122 122),(R u88 Z1165 88)⟩,⟨Z1977,(R Z5370 u120 120),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z6128 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4112 u76 76) u120 120),Z6976,(R u65 Z434 65)⟩,⟨Z1356,(R (R Z5072 u20 20) u84 84),(R Z7758 u122 122),Z1356⟩,⟨Z2230,(R Z5567 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z6260,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,(R Z4360 u120 120),(R Z7125 u94 94),Z669⟩,⟨Z1507,(R (R Z5198 u20 20) u84 84),Z1507,Z1507⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5775 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3328,(R Z6492 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R Z6675 u44 44),(R u1 Z90 1)⟩,⟨Z934,(R (R Z4772 u20 20) u84 84),(R Z7331 u122 122),Z934⟩,⟨Z1821,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1821,Z1821⟩,⟨(R (R Z2698 u84 84) u120 120),Z6030,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨Z281,Z3848,Z6844,Z281⟩,⟨Z1248,(R (R Z4972 u76 76) u106 106),(R Z7651 u122 122),Z1248⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z5420,(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,⟨Z2990,Z6156,Z2990,Z2990⟩⟩,⟨⟨Z480,(R Z4178 u120 120),Z6997,Z480⟩,⟨Z1390,Z5105,(R (R Z7811 u44 44) u122 122),Z1390⟩,⟨Z2302,Z5606,Z2302,Z2302⟩,⟨(R u63 Z3232 63),Z6311,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z706,(R Z4444 u106 106),(R Z7162 u122 122),Z706⟩,⟨Z1525,(R (R Z5214 u20 20) u84 84),Z1525,Z1525⟩,⟨(R u49 Z2509 49),(R (R Z5813 u102 102) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z6523 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z6713,Z141⟩,⟨Z1044,(R Z4823 u120 120),Z7431,Z1044⟩,⟨Z1859,(R (R (R Z5303 u20 20) u84 84) u112 112),Z1859,Z1859⟩,⟨(R u113 Z2745 113),(R Z6060 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R Z6896 u44 44),(R u79 Z328 79)⟩,⟨Z1289,(R (R Z5008 u76 76) u112 112),(R Z7689 u94 94),Z1289⟩,⟨(R Z2131 u106 106),(R Z5517 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6194 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4212 u20 20) u84 84),(R (R Z7042 u82 82) u94 94),(R u15 Z525 15)⟩,⟨Z1421,(R Z5141 u106 106),Z1421,Z1421⟩,⟨Z2342,(R (R Z5689 u106 106) u112 112),Z2342,Z2342⟩,⟨(R u127 Z3255 127),Z6412,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4518 u102 102),(R (R Z7197 u44 44) u82 82),(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5231 u20 20) u84 84) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z6555,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z6566 u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z4596 u102 102) u106 106),(R (R Z7216 u82 82) u94 94),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5236 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z5914,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3704,Z6721,(R Z162 u20 20)⟩,⟨Z1057,(R Z4870 u102 102),(R Z7441 u94 94),Z1057⟩,⟨Z1864,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1864,Z1864⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z6067,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,(R Z6907 u82 82),(R u79 Z341 79)⟩,⟨Z1294,(R (R Z5024 u76 76) u102 102),(R Z7697 u94 94),Z1294⟩,⟨Z2142,(R Z5523 u102 102),Z2142,Z2142⟩,⟨(R Z3096 u44 44),(R Z6200 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7057 u94 94),(R u79 Z556 79)⟩,⟨(R Z1442 u84 84),(R Z5148 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2348,(R (R Z5718 u102 102) u106 106),Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R Z6432 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z6599 u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z4664 u106 106) u120 120),(R (R Z7245 u82 82) u94 94),(R u15 Z760 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5255 u20 20) u84 84) u120 120),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2596 49),Z5966,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R (R Z6753 u82 82) u94 94),(R u1 Z206 1)⟩,⟨(R u118 (R u88 Z1118 88) 118),(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z7587 u94 94) u122 122),(R u118 (R u88 Z1118 88) 118)⟩,⟨(R Z1919 u102 102),Z5353,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2855 u120 120),(R Z6098 u122 122),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4038 u120 120),(R Z6941 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1317,(R (R Z5058 u20 20) u84 84),(R Z7727 u94 94),Z1317⟩,⟨(R Z2210 u44 44),(R Z5547 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),(R (R Z6232 u82 82) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4248 u20 20) u84 84),Z7112,(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),(R Z5183 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2364,Z5746,Z2364,Z2364⟩,⟨(R u127 Z3297 127),Z6464,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z6655 u44 44),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4742 u76 76) u102 102),(R (R Z7278 u44 44) u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1800,(R (R (R Z5273 u20 20) u84 84) u112 112),Z1800,Z1800⟩,⟨Z2655,Z6000,Z2655,Z2655⟩⟩,⟨⟨Z258,Z3823,Z6825,Z258⟩,⟨(R u88 Z1216 88),(R Z4942 u76 76),(R Z7637 u94 94),(R u88 Z1216 88)⟩,⟨(R u104 Z2004 104),(R Z5379 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),Z6135,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R Z6982 u94 94),(R u65 Z447 65)⟩,⟨Z1370,(R Z5079 u102 102),(R Z7765 u122 122),Z1370⟩,⟨Z2240,(R Z5574 u120 120),Z2240,Z2240⟩,⟨Z3189,(R Z6274 u44 44),Z3189,Z3189⟩⟩,⟨⟨Z688,Z4404,Z7133,Z688⟩,⟨Z1512,(R (R Z5203 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5796 u102 102) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3355,(R Z6500 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R (R Z6686 u44 44) u122 122),(R u1 Z104 1)⟩,⟨Z961,(R (R (R Z4780 u20 20) u84 84) u112 112),(R Z7349 u94 94),Z961⟩,⟨Z1846,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1846,Z1846⟩,⟨(R u49 Z2717 49),Z6038,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3861,(R Z6869 u44 44),(R Z296 u102 102)⟩,⟨Z1264,(R Z4980 u76 76),Z7663,Z1264⟩,⟨Z2086,(R Z5428 u120 120),Z2086,Z2086⟩,⟨(R u63 Z3037 63),(R Z6170 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4192 u20 20) u84 84),(R Z7011 u44 44),(R Z506 u76 76)⟩,⟨Z1397,Z5114,(R Z7839 u122 122),Z1397⟩,⟨Z2318,(R Z5654 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z6319,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4458 u120 120),(R Z7171 u122 122),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5220 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2520 49),(R Z5838 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3437,Z6534,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z6571,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z4608 u102 102) u112 112),(R (R Z7226 u82 82) u122 122),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z5930,Z2541,Z2541⟩⟩,⟨⟨(R Z167 u20 20),Z3718,(R Z6731 u82 82),(R Z167 u20 20)⟩,⟨Z1071,Z4897,Z7450,Z1071⟩,⟨Z1874,Z5317,Z1874,Z1874⟩,⟨Z2806,Z6072,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3992,(R Z6913 u82 82),Z353⟩,⟨Z1298,(R (R Z5029 u76 76) u106 106),(R Z7702 u94 94),Z1298⟩,⟨Z2146,Z5531,Z2146,Z2146⟩,⟨Z3107,(R Z6210 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z568,(R (R Z4234 u20 20) u84 84),(R Z7067 u122 122),Z568⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5160 u102 102),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2352,(R Z5723 u102 102),Z2352,Z2352⟩,⟨(R u63 Z3265 63),(R Z6445 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R Z6610 u44 44),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R Z4684 u120 120),(R Z7251 u82 82),(R u15 Z764 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5259 u20 20) u84 84) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2621 113),Z5983,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R Z6760 u82 82),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z7604 u122 122),(R Z1153 u24 24)⟩,⟨Z1929,(R Z5360 u120 120),Z1929,Z1929⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6104 u82 82),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4056 u20 20) u76 76) u84 84),Z6959,(R u1 Z414 1)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5063 u20 20) u84 84),(R Z7740 u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2217,(R (R Z5555 u102 102) u112 112),Z2217,Z2217⟩,⟨(R u127 Z3151 127),Z6246,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4324,(R Z7117 u122 122),(R u79 Z647 79)⟩,⟨Z1499,(R Z5189 u112 112),Z1499,Z1499⟩,⟨Z2368,(R Z5750 u120 120),Z2368,Z2368⟩,⟨Z3320,(R Z6474 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z6660,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4755,(R (R Z7284 u44 44) u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1810,(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),Z1810,Z1810⟩,⟨(R Z2671 u20 20),Z6015,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z266,Z3829,(R Z6831 u94 94),Z266⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z4950 u76 76),(R (R Z7642 u94 94) u122 122),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R u104 Z2010 104),(R Z5388 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,Z6146,Z2978,Z2978⟩⟩,⟨⟨Z459,(R Z4154 u102 102),(R Z6988 u94 94),Z459⟩,⟨Z1377,(R Z5085 u120 120),(R Z7788 u44 44),Z1377⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5583 u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3199 u54 54),Z6282,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z693,Z4420,Z7142,Z693⟩,⟨Z1516,(R (R Z5207 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5800 u102 102) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,(R Z6512 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,Z6692,(R u65 Z118 65)⟩,⟨(R Z966 u84 84),Z4789,(R Z7387 u122 122),(R Z966 u84 84)⟩,⟨(R u104 Z1851 104),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6050,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z300,Z3874,(R (R Z6877 u44 44) u122 122),Z300⟩,⟨Z1274,(R Z4989 u76 76),(R Z7677 u122 122),Z1274⟩,⟨Z2105,(R (R Z5478 u102 102) u120 120),Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z6182 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4200 u20 20) u84 84),(R Z7026 u122 122),(R Z510 u106 106)⟩,⟨Z1404,(R Z5131 u106 106),(R Z7850 u122 122),Z1404⟩,⟨Z2328,(R Z5660 u120 120),Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z6338,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4484,(R Z7178 u82 82),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5224 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z6539,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z6580,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4628,(R Z7234 u82 82),(R u79 Z751 79)⟩,⟨Z1712,(R (R Z5245 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z5954,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,Z6739,(R Z190 u84 84)⟩,⟨Z1076,(R Z4910 u76 76),(R (R Z7482 u44 44) u122 122),Z1076⟩,⟨Z1885,Z5329,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6082 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4002,Z6920,(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,(R (R Z5037 u76 76) u106 106),(R (R Z7711 u94 94) u122 122),Z1302⟩,⟨Z2156,(R Z5535 u106 106),Z2156,Z2156⟩,⟨Z3117,(R (R Z6216 u44 44) u82 82),Z3117,Z3117⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4239 u20 20) u84 84) u112 112),Z7095,(R Z588 u44 44)⟩,⟨Z1464,Z5166,Z1464,Z1464⟩,⟨Z2356,(R Z5732 u106 106),Z2356,Z2356⟩,⟨(R u63 Z3269 63),(R Z6451 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,Z6616,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R (R Z4712 u112 112) u120 120),(R (R Z7256 u82 82) u122 122),(R u15 Z768 15)⟩,⟨Z1786,(R (R Z5263 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z5990,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z6784,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z7622 u122 122),(R u88 Z1159 88)⟩,⟨(R (R Z1945 u40 40) u54 54),Z5365,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u49 Z2920 49),Z6122,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4088 u76 76) u102 102),Z6972,(R u1 Z423 1)⟩,⟨Z1349,(R (R (R Z5069 u20 20) u84 84) u112 112),(R Z7754 u44 44),Z1349⟩,⟨Z2224,Z5561,Z2224,Z2224⟩,⟨(R u127 Z3162 127),Z6254,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R Z7122 u94 94),(R u79 Z658 79)⟩,⟨Z1504,(R (R Z5195 u20 20) u84 84),Z1504,Z1504⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z5757 u102 102) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3325,Z6483,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3641,(R Z6671 u122 122),(R Z87 u82 82)⟩,⟨(R Z888 u20 20),(R (R Z4768 u20 20) u84 84),(R (R Z7291 u82 82) u122 122),(R Z888 u20 20)⟩,⟨Z1815,(R (R (R (R Z5282 u20 20) u84 84) u102 102) u120 120),Z1815,Z1815⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6026 u122 122),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨Z270,Z3842,(R Z6836 u94 94),Z270⟩,⟨Z1235,(R Z4968 u76 76),(R Z7647 u44 44),Z1235⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R Z5408 u112 112),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,⟨Z2987,(R Z6151 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z472,Z4172,Z6993,Z472⟩,⟨Z1387,Z5102,Z7804,Z1387⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5602,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u118 Z3211 118),Z6303,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z697,(R Z4434 u102 102),(R Z7158 u44 44),Z697⟩,⟨Z1520,(R (R Z5211 u20 20) u84 84),Z1520,Z1520⟩,⟨(R Z2477 u44 44),(R (R Z5807 u102 102) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,(R Z6518 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z6706 u122 122),(R u65 Z129 65)⟩,⟨Z1025,(R Z4817 u102 102),Z7424,Z1025⟩,⟨(R u104 Z1856 104),(R (R (R Z5300 u20 20) u84 84) u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),Z6056,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,Z6889,(R u15 Z309 15)⟩,⟨Z1286,(R (R Z5005 u76 76) u106 106),Z7682,Z1286⟩,⟨Z2122,(R Z5512 u102 102),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z6188 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4208 u20 20) u84 84),Z7031,(R u15 Z517 15)⟩,⟨Z1413,Z5137,Z1413,Z1413⟩,⟨Z2339,(R (R Z5676 u102 102) u112 112),Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R Z6406 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4500 u112 112),(R (R Z7191 u82 82) u94 94),(R u15 Z728 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2529 113),(R (R Z5863 u112 112) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,(R Z6550 u44 44),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z6588,(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R Z4652 u106 106),(R (R Z7240 u82 82) u94 94),(R u79 Z755 79)⟩,⟨Z1734,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2570 113),Z5960,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3739,Z6745,Z194⟩,⟨Z1093,(R Z4916 u76 76),(R Z7578 u94 94),Z1093⟩,⟨Z1896,Z5339,Z1896,Z1896⟩,⟨(R u127 Z2847 127),Z6088,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4024 u106 106),(R Z6935 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1306,(R Z5042 u76 76),(R (R Z7722 u94 94) u122 122),Z1306⟩,⟨(R Z2162 u44 44),(R Z5539 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3121 u122 122),(R Z6223 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z618,(R (R (R Z4243 u20 20) u84 84) u120 120),(R Z7106 u122 122),Z618⟩,⟨Z1490,(R (R Z5175 u106 106) u120 120),Z1490,Z1490⟩,⟨Z2360,(R Z5737 u106 106),Z2360,Z2360⟩,⟨(R u63 Z3273 63),Z6456,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z6626 u122 122),(R u1 Z40 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4724 u120 120),(R Z7266 u82 82),(R (R Z810 u76 76) u112 112)⟩,⟨Z1796,(R (R Z5267 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z5995,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3793,(R Z6818 u94 94),Z244⟩,⟨Z1174,(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z7631 u122 122),Z1174⟩,⟨Z1989,Z5371,Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6130,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4122 u20 20) u84 84),(R Z6977 u44 44),(R u65 Z437 65)⟩,⟨Z1357,Z5074,(R Z7759 u44 44),Z1357⟩,⟨Z2235,(R (R Z5568 u106 106) u112 112),Z2235,Z2235⟩,⟨(R u127 Z3166 127),Z6262,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4372,(R (R Z7127 u94 94) u122 122),Z671⟩,⟨Z1508,(R (R (R Z5199 u20 20) u84 84) u102 102),Z1508,Z1508⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5784 u112 112),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3335,(R Z6494 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z6676 u44 44),(R u1 Z91 1)⟩,⟨Z935,(R (R Z4773 u20 20) u84 84),Z7333,Z935⟩,⟨Z1822,(R (R Z5286 u20 20) u84 84),Z1822,Z1822⟩,⟨(R (R Z2699 u84 84) u120 120),Z6032,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨Z284,Z3849,(R Z6847 u122 122),Z284⟩,⟨Z1257,(R Z4974 u76 76),(R Z7655 u44 44),Z1257⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),(R Z5422 u102 102),(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,⟨Z2991,Z6159,Z2991,Z2991⟩⟩,⟨⟨Z483,(R Z4180 u120 120),Z6998,Z483⟩,⟨Z1392,(R Z5106 u102 102),Z7812,Z1392⟩,⟨Z2303,Z5630,Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z6312,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,Z4448,(R Z7163 u44 44),Z708⟩,⟨Z1526,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1526,Z1526⟩,⟨(R u49 Z2511 49),(R (R Z5819 u106 106) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,(R Z6524 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3688,(R Z6714 u82 82),Z146⟩,⟨Z1046,Z4825,(R Z7433 u122 122),Z1046⟩,⟨Z1860,(R (R (R Z5304 u20 20) u84 84) u120 120),Z1860,Z1860⟩,⟨(R u118 Z2788 118),Z6062,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R Z6900 u122 122),(R u79 Z331 79)⟩,⟨Z1290,(R (R Z5009 u76 76) u120 120),(R (R Z7692 u44 44) u94 94),Z1290⟩,⟨(R Z2133 u106 106),(R Z5518 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,(R Z6195 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4216 u20 20) u84 84),(R Z7043 u82 82),(R u15 Z531 15)⟩,⟨Z1424,(R Z5144 u112 112),Z1424,Z1424⟩,⟨Z2343,(R Z5692 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z6414,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4538 u112 112),(R Z7198 u82 82),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5232 u20 20) u84 84) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2533 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,Z6556,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R Z6567 u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R Z4600 u102 102),(R Z7217 u82 82),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5237 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z5915,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3710,Z6722,(R Z164 u20 20)⟩,⟨Z1058,(R (R Z4872 u102 102) u112 112),(R (R Z7443 u94 94) u122 122),Z1058⟩,⟨Z1868,(R (R (R Z5310 u20 20) u84 84) u120 120),Z1868,Z1868⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z6068,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3980,(R Z6909 u82 82),(R u79 Z343 79)⟩,⟨Z1295,(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z7699 u94 94),Z1295⟩,⟨Z2143,(R Z5525 u106 106),Z2143,Z2143⟩,⟨(R Z3097 u44 44),(R Z6202 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4229 u20 20) u84 84),Z7058,(R u79 Z557 79)⟩,⟨(R Z1443 u76 76),(R Z5150 u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2349,(R Z5720 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3261 127),Z6436,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R Z6600 u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4672 u106 106),(R (R (R Z7247 u82 82) u94 94) u122 122),(R u15 Z761 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5256 u20 20) u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2597 49),Z5968,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3758,(R Z6754 u82 82),(R u1 Z207 1)⟩,⟨Z1129,(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z7592 u44 44),Z1129⟩,⟨(R Z1920 u102 102),Z5355,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6099 u122 122),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4040 u120 120),Z6942,(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5059 u20 20) u84 84),(R (R Z7729 u94 94) u122 122),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2211 u44 44),(R (R Z5552 u102 102) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),Z6234,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4252 u20 20) u84 84),(R Z7113 u44 44),(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),Z5186,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2365,(R (R Z5747 u112 112) u120 120),Z2365,Z2365⟩,⟨(R (R Z3316 u112 112) u120 120),Z6470,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z6656 u44 44),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4747 u76 76) u112 112),(R Z7279 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1801,(R (R (R Z5274 u20 20) u84 84) u120 120),Z1801,Z1801⟩,⟨Z2658,Z6006,Z2658,Z2658⟩⟩,⟨⟨Z261,Z3826,Z6826,Z261⟩,⟨(R u88 Z1222 88),(R (R Z4943 u76 76) u102 102),(R (R Z7638 u44 44) u94 94),(R u88 Z1222 88)⟩,⟨(R u104 Z2006 104),(R (R Z5383 u102 102) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2961 u122 122),Z6136,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R Z6984 u94 94),(R u65 Z449 65)⟩,⟨Z1371,Z5080,(R Z7767 u122 122),Z1371⟩,⟨Z2241,(R Z5577 u112 112),Z2241,Z2241⟩,⟨Z3190,(R Z6276 u44 44),Z3190,Z3190⟩⟩,⟨⟨Z689,(R Z4406 u112 112),Z7134,Z689⟩,⟨Z1513,(R (R (R Z5204 u20 20) u84 84) u112 112),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5797 u102 102) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,(R Z6503 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R (R Z6687 u44 44) u122 122),(R u65 Z115 65)⟩,⟨Z963,(R (R (R Z4781 u20 20) u84 84) u120 120),Z7356,Z963⟩,⟨Z1848,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1848,Z1848⟩,⟨(R u49 Z2718 49),Z6040,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3863,Z6870,(R Z297 u102 102)⟩,⟨Z1265,(R Z4983 u76 76),Z7664,Z1265⟩,⟨Z2096,Z5432,Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R Z6172 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4194 u20 20) u84 84),Z7013,(R (R Z507 u76 76) u106 106)⟩,⟨Z1398,Z5127,(R Z7841 u122 122),Z1398⟩,⟨Z2319,Z5655,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z6330 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,(R Z4460 u120 120),(R Z7173 u82 82),Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5221 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2521 49),(R Z5842 u106 106),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3439,Z6535,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z6572,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z4612 u102 102) u120 120),(R (R Z7227 u82 82) u94 94),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5241 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R Z5934 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z174,Z3719,Z6736,Z174⟩,⟨Z1072,(R (R (R Z4904 u20 20) u76 76) u84 84),Z7458,Z1072⟩,⟨Z1875,Z5319,Z1875,Z1875⟩,⟨(R u63 Z2808 63),Z6078,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z354,Z3996,(R Z6914 u82 82),Z354⟩,⟨Z1299,(R Z5030 u76 76),(R (R Z7707 u44 44) u94 94),Z1299⟩,⟨Z2153,Z5532,Z2153,Z2153⟩,⟨Z3114,(R Z6211 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z576,(R (R Z4236 u20 20) u84 84),Z7070,Z576⟩,⟨Z1447,(R (R Z5161 u102 102) u112 112),Z1447,Z1447⟩,⟨Z2353,(R Z5724 u102 102),Z2353,Z2353⟩,⟨(R u63 Z3266 63),(R Z6446 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R Z6611 u44 44),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4696 u112 112),(R (R Z7252 u44 44) u82 82),(R u15 Z765 15)⟩,⟨Z1765,(R (R Z5260 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z5984,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z6761 u82 82),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),Z7608,(R Z1154 u24 24)⟩,⟨Z1931,Z5361,Z1931,Z1931⟩,⟨(R (R Z2884 u24 24) u40 40),Z6106,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4064 u76 76),(R Z6960 u94 94),(R u1 Z415 1)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z5064 u20 20) u84 84) u102 102),(R Z7743 u44 44),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2218,(R (R Z5556 u102 102) u120 120),Z2218,Z2218⟩,⟨(R u127 Z3152 127),Z6248,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4336 u102 102),(R Z7118 u94 94),(R u79 Z648 79)⟩,⟨Z1501,Z5192,Z1501,Z1501⟩,⟨Z2369,(R Z5751 u120 120),Z2369,Z2369⟩,⟨Z3321,(R Z6476 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z6663,(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z4758,(R (R (R Z7286 u44 44) u82 82) u122 122),(R Z885 u20 20)⟩,⟨Z1812,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1812,Z1812⟩,⟨Z2681,Z6016,Z2681,Z2681⟩⟩,⟨⟨Z267,Z3830,(R Z6833 u94 94),Z267⟩,⟨(R (R u88 Z1232 88) u120 120),(R Z4955 u76 76),Z7643,(R (R u88 Z1232 88) u120 120)⟩,⟨(R u104 Z2013 104),(R Z5393 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2981,Z6147,Z2981,Z2981⟩⟩,⟨⟨Z463,Z4160,(R Z6989 u94 94),Z463⟩,⟨Z1381,Z5086,(R Z7793 u122 122),Z1381⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5587,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3200,(R Z6290 u122 122),Z3200,Z3200⟩⟩,⟨⟨Z694,Z4422,(R Z7144 u122 122),Z694⟩,⟨Z1517,(R (R Z5208 u20 20) u84 84),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5801 u102 102) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,(R (R Z6514 u44 44) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R Z6698 u122 122),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R Z4795 u112 112),(R Z7412 u94 94),(R Z967 u84 84)⟩,⟨Z1852,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1852,Z1852⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6051,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3875,(R Z6880 u122 122),(R u15 Z302 15)⟩,⟨Z1282,(R Z4991 u76 76),(R Z7678 u44 44),Z1282⟩,⟨Z2107,(R Z5507 u120 120),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z6184 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4202 u20 20) u84 84),(R Z7027 u44 44),(R (R Z511 u76 76) u106 106)⟩,⟨Z1406,(R Z5134 u112 112),Z1406,Z1406⟩,⟨Z2329,Z5661,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z6346 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4492,(R (R Z7183 u44 44) u82 82),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5225 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z6540,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z6583 u44 44),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4632,(R Z7235 u82 82),(R u79 Z752 79)⟩,⟨Z1723,(R (R Z5246 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u49 Z2550 49),Z5955,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3735,Z6742,(R (R Z191 u76 76) u84 84)⟩,⟨Z1081,(R (R Z4912 u76 76) u102 102),(R Z7567 u94 94),Z1081⟩,⟨Z1887,(R Z5333 u106 106),Z1887,Z1887⟩,⟨(R u63 Z2820 63),(R Z6083 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4006,(R Z6921 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R Z7718 u44 44) u94 94),Z1303⟩,⟨(R Z2157 u44 44),Z5536,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3118 u122 122),(R Z6218 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4240 u20 20) u84 84) u112 112),(R Z7096 u94 94),(R Z589 u44 44)⟩,⟨Z1465,(R Z5168 u112 112),Z1465,Z1465⟩,⟨Z2357,(R Z5733 u106 106),Z2357,Z2357⟩,⟨(R u63 Z3270 63),(R Z6452 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z6618,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z4716 u112 112),(R Z7261 u82 82),(R u79 Z786 79)⟩,⟨Z1787,(R (R (R Z5264 u20 20) u84 84) u112 112),Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z5991,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,(R Z6788 u44 44),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z7623 u44 44),(R u88 Z1161 88)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5366 u106 106),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u49 Z2921 49),Z6124,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4108 u76 76) u112 112),Z6973,(R u1 Z424 1)⟩,⟨Z1350,(R (R (R Z5070 u20 20) u84 84) u120 120),Z7755,Z1350⟩,⟨Z2225,(R Z5562 u112 112),Z2225,Z2225⟩,⟨(R u127 Z3163 127),Z6256,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4352,(R (R Z7123 u44 44) u94 94),(R u79 Z659 79)⟩,⟨Z1505,(R (R Z5196 u20 20) u84 84),Z1505,Z1505⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5763,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3326,(R Z6490 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z6672 u122 122),Z88⟩,⟨Z889,(R (R Z4770 u20 20) u84 84),(R Z7296 u94 94),Z889⟩,⟨Z1817,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1817,Z1817⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6027 u122 122),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨Z272,Z3843,Z6842,Z272⟩,⟨Z1236,(R Z4969 u76 76),Z7648,Z1236⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5414 u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2988,(R Z6152 u44 44),Z2988,Z2988⟩⟩,⟨⟨Z475,(R Z4174 u112 112),Z6995,Z475⟩,⟨Z1388,Z5103,(R Z7808 u44 44),Z1388⟩,⟨Z2295,(R Z5604 u112 112),Z2295,Z2295⟩,⟨(R u118 Z3217 118),(R Z6306 u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z702,(R Z4436 u102 102),Z7159,Z702⟩,⟨Z1521,(R (R Z5212 u20 20) u84 84),Z1521,Z1521⟩,⟨(R Z2478 u40 40),(R Z5810 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3397,(R Z6520 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R Z6707 u122 122),(R u65 Z130 65)⟩,⟨Z1037,(R Z4819 u106 106),Z7428,Z1037⟩,⟨(R u104 Z1857 104),(R (R Z5301 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),(R Z6058 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3882,(R Z6890 u94 94),(R u15 Z317 15)⟩,⟨Z1287,(R Z5006 u76 76),(R Z7684 u122 122),Z1287⟩,⟨Z2128,(R Z5514 u106 106),Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R (R Z6190 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4210 u20 20) u84 84),(R Z7040 u82 82),(R u15 Z518 15)⟩,⟨(R Z1416 u20 20),Z5138,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2340,(R Z5679 u102 102),Z2340,Z2340⟩,⟨(R u127 Z3253 127),(R Z6408 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4502 u120 120),(R Z7192 u82 82),(R u15 Z730 15)⟩,⟨(R Z1628 u24 24),(R (R Z5229 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),(R Z5865 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R Z6551 u44 44),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z6590,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4656 u106 106),(R (R Z7242 u82 82) u94 94),(R u79 Z757 79)⟩,⟨Z1735,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1735,Z1735⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z5962 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3741,(R Z6747 u122 122),(R u1 Z199 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4917 u76 76) u112 112),(R Z7580 u94 94),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1897,(R Z5343 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z6090,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4028,Z6936,(R u88 Z391 88)⟩,⟨Z1307,(R (R Z5052 u76 76) u112 112),(R (R Z7723 u44 44) u94 94),Z1307⟩,⟨Z2189,Z5540,Z2189,Z2189⟩,⟨Z3122,(R Z6224 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4244 u20 20) u84 84) u120 120),(R Z7107 u94 94),(R u15 Z619 15)⟩,⟨Z1491,(R Z5176 u106 106),Z1491,Z1491⟩,⟨Z2361,Z5738,Z2361,Z2361⟩,⟨(R u63 Z3274 63),Z6458,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z6627 u122 122),(R u1 Z41 1)⟩,⟨Z811,(R Z4733 u76 76),(R (R Z7267 u44 44) u82 82),Z811⟩,⟨Z1797,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1797,Z1797⟩,⟨Z2645,Z5996,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3794,Z6819,Z247⟩,⟨Z1181,(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z7633 u94 94),Z1181⟩,⟨Z1990,Z5372,Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6131,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4124 u20 20) u84 84),Z6978,(R u65 Z440 65)⟩,⟨Z1364,Z5076,(R Z7760 u44 44),Z1364⟩,⟨Z2236,(R (R Z5569 u106 106) u120 120),Z2236,Z2236⟩,⟨Z3175,Z6264,Z3175,Z3175⟩⟩,⟨⟨Z679,Z4392,Z7128,Z679⟩,⟨Z1509,(R (R Z5200 u20 20) u84 84),Z1509,Z1509⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z5789 u102 102) u106 106),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3351,(R Z6495 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z6678 u44 44),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4775 u20 20) u84 84) u102 102),(R Z7338 u44 44),(R Z940 u20 20)⟩,⟨Z1828,(R (R (R Z5288 u20 20) u84 84) u112 112),Z1828,Z1828⟩,⟨Z2700,(R Z6034 u82 82),Z2700,Z2700⟩⟩,⟨⟨Z287,Z3854,(R Z6851 u44 44),Z287⟩,⟨Z1259,(R (R Z4975 u76 76) u112 112),Z7656,Z1259⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R Z5424 u106 106),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,⟨Z3018,Z6160,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4188,(R Z7000 u122 122),Z484⟩,⟨Z1393,(R Z5108 u106 106),(R Z7833 u44 44),Z1393⟩,⟨Z2304,(R Z5648 u112 112),Z2304,Z2304⟩,⟨(R u63 Z3234 63),Z6314,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z710,Z4452,(R Z7164 u44 44),Z710⟩,⟨Z1553,(R (R Z5216 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R Z5824 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R (R Z6530 u94 94) u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3697,Z6716,Z152⟩,⟨Z1048,(R Z4859 u102 102),(R Z7436 u94 94),Z1048⟩,⟨(R u104 Z1861 104),(R (R Z5305 u20 20) u84 84),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u118 Z2797 118),Z6063,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R Z6901 u82 82),(R u79 Z334 79)⟩,⟨Z1291,(R Z5010 u76 76),(R Z7693 u94 94),Z1291⟩,⟨(R Z2134 u106 106),Z5519,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,(R Z6196 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4218 u20 20) u84 84) u102 102),(R Z7047 u82 82),(R u79 Z550 79)⟩,⟨Z1427,(R Z5145 u120 120),Z1427,Z1427⟩,⟨Z2344,(R Z5704 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6416,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4542 u120 120),(R Z7199 u82 82),(R u15 Z739 15)⟩,⟨(R u88 Z1649 88),(R (R Z5233 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2534 113),(R Z5871 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,Z6558,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R Z6568 u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R Z4604 u102 102),(R (R Z7222 u44 44) u82 82),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),Z5919,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3713,(R Z6726 u44 44),(R Z165 u20 20)⟩,⟨Z1063,(R (R Z4873 u102 102) u120 120),Z7444,Z1063⟩,⟨Z1871,(R (R (R Z5311 u20 20) u84 84) u120 120),Z1871,Z1871⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6070,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3982 u20 20) u84 84),(R Z6911 u82 82),(R u79 Z344 79)⟩,⟨Z1296,(R (R (R Z5026 u76 76) u102 102) u120 120),(R (R Z7700 u44 44) u94 94),Z1296⟩,⟨Z2144,(R Z5528 u112 112),Z2144,Z2144⟩,⟨Z3105,(R Z6203 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4230 u20 20) u84 84),Z7062,(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5153 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2350,(R (R Z5721 u102 102) u112 112),Z2350,Z2350⟩,⟨(R u127 Z3263 127),Z6438,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,Z6607,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4676,(R Z7248 u82 82),(R u15 Z762 15)⟩,⟨(R Z1761 u102 102),(R (R Z5257 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2598 49),Z5978,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R Z6755 u82 82),(R u1 Z213 1)⟩,⟨Z1141,(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z7596 u122 122),Z1141⟩,⟨(R Z1922 u102 102),(R Z5356 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6100 u122 122),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4052 u76 76),Z6943,(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z5061 u20 20) u84 84),(R Z7736 u44 44),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),(R Z5553 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),Z6242,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4304 u120 120),Z7114,(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),(R (R Z5187 u112 112) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2366,(R Z5748 u112 112),Z2366,Z2366⟩,⟨Z3317,Z6472,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z6658,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4751 u20 20) u84 84),(R (R Z7282 u82 82) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R (R Z5275 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2664,Z6008,Z2664,Z2664⟩⟩,⟨⟨Z262,Z3827,(R Z6829 u94 94),Z262⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z4945 u76 76) u106 106),(R Z7639 u94 94),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u104 Z2007 104),(R (R Z5386 u102 102) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2968,Z6139,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z6986 u94 94),(R u65 Z450 65)⟩,⟨Z1375,(R Z5081 u106 106),(R Z7782 u44 44),Z1375⟩,⟨Z2276,(R Z5578 u120 120),Z2276,Z2276⟩,⟨Z3196,Z6278,Z3196,Z3196⟩⟩,⟨⟨Z690,(R Z4408 u112 112),(R Z7136 u122 122),Z690⟩,⟨Z1514,(R (R (R Z5205 u20 20) u84 84) u120 120),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,(R Z6504 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R (R Z6688 u44 44) u122 122),(R u65 Z116 65)⟩,⟨(R Z964 u84 84),(R (R Z4782 u20 20) u84 84),(R Z7357 u44 44),(R Z964 u84 84)⟩,⟨(R u104 Z1849 104),(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2719 49),Z6042,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3866,(R Z6873 u122 122),(R Z298 u102 102)⟩,⟨Z1267,(R (R Z4987 u76 76) u112 112),(R Z7673 u44 44),Z1267⟩,⟨Z2102,(R Z5434 u102 102),Z2102,Z2102⟩,⟨(R u127 Z3049 127),(R Z6174 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4196 u20 20) u84 84),(R Z7022 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨Z1400,Z5128,(R (R Z7845 u44 44) u122 122),Z1400⟩,⟨Z2326,(R Z5656 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3244 63),(R Z6331 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4468,(R Z7176 u82 82),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5222 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2522 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3452,Z6536,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z6578,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4620 u102 102),(R Z7228 u82 82),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5243 u20 20) u84 84) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R Z5935 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3721,(R Z6737 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1074,(R Z4905 u76 76),(R Z7479 u44 44),Z1074⟩,⟨Z1879,Z5327,Z1879,Z1879⟩,⟨(R u63 Z2811 63),Z6079,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z364,Z3998,(R (R Z6916 u82 82) u122 122),Z364⟩,⟨Z1300,(R Z5031 u76 76),(R Z7708 u94 94),Z1300⟩,⟨Z2154,(R Z5533 u102 102),Z2154,Z2154⟩,⟨Z3115,(R Z6212 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z579,(R (R (R Z4237 u20 20) u84 84) u112 112),(R Z7071 u94 94),Z579⟩,⟨Z1452,(R Z5163 u102 102),Z1452,Z1452⟩,⟨Z2354,Z5730,Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R Z6447 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z6612 u44 44),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R Z4700 u120 120),(R Z7253 u82 82),(R u15 Z766 15)⟩,⟨Z1770,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2623 113),(R Z5986 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z6782 u94 94),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z7611 u122 122),(R u88 Z1156 88)⟩,⟨Z1933,Z5363,Z1933,Z1933⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6108,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4068 u76 76),(R Z6970 u122 122),(R u1 Z420 1)⟩,⟨Z1341,(R (R (R Z5066 u20 20) u84 84) u106 106),Z7744,Z1341⟩,⟨Z2219,(R Z5558 u102 102),Z2219,Z2219⟩,⟨(R u127 Z3153 127),(R Z6250 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4340,(R Z7119 u94 94),(R u79 Z656 79)⟩,⟨Z1502,(R (R Z5193 u20 20) u84 84),Z1502,Z1502⟩,⟨Z2370,(R (R Z5754 u102 102) u106 106),Z2370,Z2370⟩,⟨Z3323,Z6479,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z6664,(R u65 Z68 65)⟩,⟨(R Z886 u20 20),(R Z4761 u106 106),(R Z7287 u82 82),(R Z886 u20 20)⟩,⟨Z1813,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1813,Z1813⟩,⟨Z2687,Z6018,Z2687,Z2687⟩⟩,⟨⟨Z268,Z3831,(R (R Z6834 u44 44) u94 94),Z268⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z4957 u76 76) u102 102),Z7644,(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2029,(R (R Z5399 u106 106) u112 112),Z2029,Z2029⟩,⟨Z2984,Z6148,Z2984,Z2984⟩⟩,⟨⟨Z469,(R Z4164 u106 106),(R (R Z6991 u94 94) u122 122),Z469⟩,⟨Z1382,Z5087,(R Z7795 u122 122),Z1382⟩,⟨(R (R Z2292 u76 76) u106 106),Z5600,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3201 u54 54),(R Z6291 u122 122),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z695,Z4424,(R Z7147 u44 44),Z695⟩,⟨Z1518,(R (R Z5209 u20 20) u84 84),Z1518,Z1518⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5802 u102 102),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3380,(R (R Z6515 u44 44) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R Z6699 u122 122),(R u65 Z127 65)⟩,⟨Z969,Z4814,(R Z7422 u122 122),Z969⟩,⟨Z1853,(R (R Z5298 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6054,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3879,(R Z6882 u122 122),(R u15 Z305 15)⟩,⟨Z1283,(R (R Z5003 u76 76) u102 102),(R Z7679 u44 44),Z1283⟩,⟨Z2108,Z5509,Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z6186 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R (R Z4204 u20 20) u84 84),(R Z7028 u44 44),Z512⟩,⟨Z1407,(R Z5135 u120 120),Z1407,Z1407⟩,⟨Z2330,Z5662,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z6347 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4496,(R (R Z7187 u82 82) u122 122),(R u15 Z726 15)⟩,⟨Z1606,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R Z5852 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,Z6546,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z6584 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4636 u112 112),(R (R Z7237 u82 82) u122 122),(R u79 Z753 79)⟩,⟨Z1729,(R (R Z5247 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2551 49),Z5956,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3737,(R Z6743 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨Z1082,(R Z4913 u76 76),(R Z7573 u44 44),Z1082⟩,⟨Z1893,(R Z5336 u112 112),Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z6084 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4014 u102 102),(R Z6927 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R (R Z5040 u76 76) u106 106),(R Z7719 u94 94),Z1304⟩,⟨(R Z2158 u44 44),Z5537,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3119 u122 122),(R Z6220 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4241 u20 20) u84 84) u120 120),Z7097,(R Z590 u44 44)⟩,⟨Z1470,(R Z5173 u106 106),Z1470,Z1470⟩,⟨Z2358,(R (R Z5734 u106 106) u112 112),Z2358,Z2358⟩,⟨(R u63 Z3271 63),Z6454,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3603,Z6619,(R u1 Z38 1)⟩,⟨(R u79 Z787 79),(R Z4720 u112 112),(R Z7262 u82 82),(R u79 Z787 79)⟩,⟨Z1788,(R (R (R Z5265 u20 20) u84 84) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z5992,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z6790,(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),(R (R Z7626 u44 44) u122 122),(R u88 Z1162 88)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z5369 u112 112),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u49 Z2930 49),(R Z6126 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4110 u76 76) u120 120),Z6974,(R u1 Z426 1)⟩,⟨Z1355,(R (R Z5071 u20 20) u84 84),Z7756,Z1355⟩,⟨Z2229,(R Z5566 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z6258,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4356 u112 112),(R Z7124 u94 94),(R u79 Z660 79)⟩,⟨Z1506,(R (R Z5197 u20 20) u84 84),Z1506,Z1506⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z5770 u106 106) u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3327,(R Z6491 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R Z6674 u44 44),(R u1 Z89 1)⟩,⟨Z917,(R (R Z4771 u20 20) u84 84),(R Z7321 u94 94),Z917⟩,⟨Z1818,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1818,Z1818⟩,⟨(R Z2697 u84 84),(R Z6028 u122 122),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z275,Z3847,(R Z6843 u44 44),Z275⟩,⟨Z1247,(R (R Z4970 u76 76) u102 102),Z7649,Z1247⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z5418,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z2989,Z6155,Z2989,Z2989⟩⟩,⟨⟨Z478,(R Z4176 u112 112),(R Z6996 u44 44),Z478⟩,⟨Z1389,Z5104,(R Z7809 u44 44),Z1389⟩,⟨Z2300,(R Z5605 u120 120),Z2300,Z2300⟩,⟨(R (R Z3226 u94 94) u122 122),Z6310,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z704,Z4440,Z7160,Z704⟩,⟨Z1522,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1522,Z1522⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5812 u102 102) u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3399,(R Z6522 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z6708 u122 122),Z139⟩,⟨Z1038,(R Z4822 u112 112),(R Z7429 u44 44),Z1038⟩,⟨Z1858,(R (R Z5302 u20 20) u84 84),Z1858,Z1858⟩,⟨(R u113 Z2744 113),(R Z6059 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z6891,(R u15 Z320 15)⟩,⟨Z1288,(R Z5007 u76 76),(R Z7688 u94 94),Z1288⟩,⟨(R Z2130 u106 106),Z5516,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R (R Z6192 u82 82) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4211 u20 20) u84 84),(R Z7041 u82 82),(R u15 Z519 15)⟩,⟨(R Z1420 u20 20),Z5140,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2341,(R Z5684 u120 120),Z2341,Z2341⟩,⟨(R u127 Z3254 127),Z6410,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4504 u120 120),(R Z7196 u82 82),(R u15 Z731 15)⟩,⟨Z1629,(R (R Z5230 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2531 113),(R Z5867 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z6552 u44 44),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z6591,(R u65 Z24 65)⟩,⟨Z758,(R (R Z4658 u106 106) u112 112),(R (R (R Z7243 u44 44) u82 82) u94 94),Z758⟩,⟨Z1736,(R (R Z5252 u20 20) u84 84),Z1736,Z1736⟩,⟨Z2594,(R Z5963 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z200 1),Z3745,(R Z6749 u82 82),(R u1 Z200 1)⟩,⟨(R u118 (R u88 Z1106 88) 118),(R (R (R Z4921 u20 20) u76 76) u84 84),(R (R Z7583 u44 44) u94 94),(R u118 (R u88 Z1106 88) 118)⟩,⟨Z1912,Z5346,Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z6091,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4032,Z6938,(R u104 Z392 104)⟩,⟨Z1308,(R (R Z5054 u76 76) u120 120),(R (R Z7724 u44 44) u94 94),Z1308⟩,⟨Z2203,Z5541,Z2203,Z2203⟩,⟨(R Z3123 u122 122),(R (R Z6230 u82 82) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4245 u20 20) u84 84),Z7108,(R u15 Z620 15)⟩,⟨Z1492,(R Z5177 u106 106),Z1492,Z1492⟩,⟨Z2362,(R Z5743 u112 112),Z2362,Z2362⟩,⟨(R u127 Z3291 127),Z6460,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z6628 u122 122),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7268 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1798,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1798,Z1798⟩,⟨Z2647,Z5998,Z2647,Z2647⟩⟩,⟨⟨Z249,Z3799,Z6820,Z249⟩,⟨(R u88 Z1210 88),(R Z4938 u76 76),(R Z7634 u94 94),(R u88 Z1210 88)⟩,⟨(R Z2001 u40 40),(R Z5373 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6132,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,Z6979,(R u65 Z441 65)⟩,⟨Z1366,Z5077,(R (R Z7762 u44 44) u122 122),Z1366⟩,⟨Z2237,(R Z5571 u106 106),Z2237,Z2237⟩,⟨Z3177,Z6270,Z3177,Z3177⟩⟩,⟨⟨Z685,(R Z4395 u106 106),Z7131,Z685⟩,⟨Z1510,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1510,Z1510⟩,⟨Z2401,(R Z5791 u102 102),Z2401,Z2401⟩,⟨Z3352,(R Z6496 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R Z6679 u44 44),(R u1 Z100 1)⟩,⟨(R Z941 u20 20),(R (R Z4778 u20 20) u84 84),(R Z7343 u94 94),(R Z941 u20 20)⟩,⟨Z1834,(R (R (R Z5289 u20 20) u84 84) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2712 49),(R Z6035 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z294,Z3858,(R Z6855 u122 122),Z294⟩,⟨Z1260,(R (R Z4976 u76 76) u120 120),Z7657,Z1260⟩,⟨Z2083,Z5426,Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z6166 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z491,(R (R Z4190 u20 20) u84 84),(R Z7004 u44 44),Z491⟩,⟨Z1394,(R Z5111 u112 112),(R (R Z7836 u44 44) u122 122),Z1394⟩,⟨Z2312,(R Z5650 u120 120),Z2312,Z2312⟩,⟨(R u63 Z3235 63),Z6316,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,(R Z4454 u112 112),(R (R Z7166 u44 44) u122 122),Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5218 u20 20) u84 84) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R Z5828 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,(R (R Z6531 u94 94) u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z154,Z3699,Z6719,Z154⟩,⟨Z1049,(R Z4864 u112 112),(R (R Z7439 u44 44) u94 94),Z1049⟩,⟨(R u104 Z1862 104),(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6064,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3939 u102 102),(R Z6905 u82 82),(R u79 Z335 79)⟩,⟨Z1292,(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z7694 u94 94),Z1292⟩,⟨Z2135,Z5520,Z2135,Z2135⟩,⟨Z3086,(R Z6198 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4220 u20 20) u84 84) u102 102),(R (R Z7048 u44 44) u82 82),(R u79 Z551 79)⟩,⟨Z1433,Z5146,Z1433,Z1433⟩,⟨Z2345,(R Z5710 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z6428,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4580 u120 120),(R (R Z7201 u82 82) u122 122),(R u15 Z741 15)⟩,⟨(R u88 Z1650 88),(R (R Z5234 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2535 113),Z5879,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,Z6559,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35025 ok35025)
