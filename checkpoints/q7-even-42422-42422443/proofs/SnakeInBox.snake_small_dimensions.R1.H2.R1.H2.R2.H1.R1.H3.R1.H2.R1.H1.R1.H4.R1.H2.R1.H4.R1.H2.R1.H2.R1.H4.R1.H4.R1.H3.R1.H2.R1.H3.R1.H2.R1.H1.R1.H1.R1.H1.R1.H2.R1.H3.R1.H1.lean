import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 999887088542466190) (lf 702640713149677584) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5302214667) (lf 981883681256456244) (lf 5302214667) (lf 5302214667)) (node (lf 62129856946281) (lf 81371108704276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 109960357789828) (lf 3277173) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538124898317) (lf 963864884028997656) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 1004400584444756004) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 11140562982) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187983) (lf 981891931620196380) (lf 1187983) (lf 1187983)) (node (lf 33538930286629) (lf 9298239962830412316700) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556701) (lf 76974940848136) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 1098997068280528946) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 878301994975412276) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 138552290541646) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 93467883945996) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 8560280153176907939914) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335431) (lf 3162451) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 1495254456089526284) (lf 9150566955237920948296) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7852679251) (lf 118757188796436) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 1080966172666970136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 11946156082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 97867943788586) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 100067235512366) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827023) (lf 765686707470549000) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 118759604715576) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 16643981408) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904835915977) (lf 9395732492) (lf 136904835915977) (lf 136904835915977)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3342685) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 963849491537641488) (lf 30239724199943) (lf 30239724199943)) (node (lf 16107815112) (lf 1135026961187078234) (lf 16107815112) (lf 16107815112)) (node (lf 68727597867093) (lf 8117369123332002562084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293049477) (lf 878304191582781456) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417361) (lf 113260167282716) (lf 1417361) (lf 1417361)) (node (lf 121510733439131) (lf 120952655151164) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812229816) (lf 127554758180906) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801155093) (lf 1335392) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 14496628744) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 1098999263142838332) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 117660831105108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 8855247897879028072492) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 990910674673303564) (lf 16846250187) (lf 16846250187)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 12214255640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 9396019212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 127554355527716) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 107214866432024) (lf 11745222795) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 9150422815860589019164) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057755) (lf 15571083368) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 990889780730888242) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 837764099630121004) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 12482936890) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 972858892767887372) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 120960372670546) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 702640708586242064) (lf 270359) (lf 270359)) (node (lf 7896134315035445444742) (lf 9298140892434703007788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 91269397528596) (lf 7584211051) (lf 7584211051)) (lf 3309875)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 6509830173) (lf 95667175669776) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 8855364999165921312826) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 115458653700116) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 810743593928343576) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415315) (lf 14966620196) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 111061815083046) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 11543085091) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 16913244378) (lf 6051198663690790535176) (lf 16913244378) (lf 16913244378)) (node (lf 1153060609606975708) (lf 101162318004280) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428900450345598984) (lf 981891933230809140) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 137451504287898) (lf 16107044948) (lf 137451504287898) (lf 137451504287898)) (node (lf 15503777959) (lf 765688909715030028) (lf 15503777959) (lf 15503777959)) (node (lf 3227925) (lf 1098999269853921372) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3342675) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 774698306382430224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339913230) (lf 963883576398102606) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 7305658340891777351716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957195) (lf 3473791) (lf 1140957195) (lf 1140957195)) (node (lf 11745419407) (lf 119853210615832) (lf 11745419407) (lf 11745419407)) (node (lf 16644776150) (lf 1099000916571226162) (lf 16644776150) (lf 16644776150)) (node (lf 141303956283625) (lf 11408998442) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 13423370312) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 11677630510) (lf 134702322458773) (lf 134702322458773)) (node (lf 12987084341976450695200) (lf 97865662087176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 14093533244) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 107214866743354) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 138555109113976) (lf 516155) (lf 516155)) (node (lf 9150666052579048063176) (lf 76973062193164) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 774704900767711256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16107765904) (lf 9298276037806919712880) (lf 16107765904) (lf 16107765904)) (node (lf 112434676557187077582389332) (lf 8117396144929766834212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774704907479523466) (lf 107212048171024) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131953073684624) (lf 131951865233436) (lf 131953073684624) (lf 131953073684624)) (node (lf 138003407855819) (lf 134155384815676) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 990910676686569514) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 16107724912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 136351522422836) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891)) (node (lf 2105597) (lf 14497136710) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230805) (lf 138551552344148) (lf 121506572230805) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 900814489111822380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 8560280119092047478796) (lf 68727060930667) (lf 68727060930667)) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 688152) (lf 129205167038635) (lf 129205167038635)) (node (lf 981902380672499858) (lf 122604942622732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135041812513980596) (lf 990910676283916324) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892968591) (lf 131954482479128) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 927827291588378652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 16376389748) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 111062620389426) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 107213927219244) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 136351925076026) (lf 16711622839) (lf 16711622839)) (node (lf 16443547813) (lf 738667308729532428) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 14765719644) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 819734300642705424) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 6789203541226405904404) (lf 7449731119) (lf 7449731119)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 109960827043856) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 1135009369001033786) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 9932996628) (lf 16175194345) (lf 16175194345))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 98961684070424) (lf 11611234445) (lf 11611234445)) (node (lf 135804250415255) (lf 14966636582) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077753) (lf 11140956198) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319057) (lf 11678277678) (lf 1319057) (lf 1319057)) (node (lf 64325524299797) (lf 11543412780) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553297944732) (lf 8117233999950018412552) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105000128732) (lf 14497022008) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1946378251) (lf 837769597188259894) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504349) (lf 14362083414) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642341) (lf 7305712370893166362636) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408153) (lf 1044956067077619804) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 9150404794865009737744) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714439) (lf 119853210615892) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 93469494558756) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946296333) (lf 878287698908119056) (lf 1946296333) (lf 1946296333)) (node (lf 131403384971407) (lf 138546787385368) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398278219) (lf 1004413779926663224) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 1044928579018129450) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 688195) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 131953073193006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 942183) (lf 101164197019656) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 884796) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 113262784577614) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105529) (lf 6715425585324827770924) (lf 2105529) (lf 2105529)) (node (lf 1117024664621465800) (lf 115458116829196) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 819750800901554310) (lf 85767544340504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63228026200147) (lf 1044909887320743944) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187076642734132) (lf 118758262145060) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140973575) (lf 107212852920344) (lf 1140973575) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 7379472334386467536924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675210) (lf 14966931530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 9003056036550084984874) (lf 8255332443) (lf 8255332443))) (node (node (lf 99516339626117) (lf 16644595832) (lf 99516339626117) (lf 99516339626117)) (node (lf 828762948696850582) (lf 12214501430) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990819) (lf 118756383490056) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 134153707094086) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 1135024766928781398) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393167559) (lf 8855337969871575646252) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930661) (lf 6272631656766815633428) (lf 68727060930661) (lf 68727060930661)) (lf 3359023))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695816810658) (lf 16107044888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045651) (lf 1004400583371014164) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 990882085223497764) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 878297595318222876) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638579221) (lf 1116978477548601372) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321749) (lf 122610311331932) (lf 6510321749) (lf 6510321749)) (node (lf 68727732019261) (lf 127555295051826) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642899) (lf 878301994572759086) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 119860189937736) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 8117306059743079727116) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 127558113624156) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 79171279847440) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 837768492375031860) (lf 13490512009) (lf 13490512009)) (node (lf 16175194287) (lf 9002812830075578630164) (lf 16175194287) (lf 16175194287)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 119856431841296) (lf 319523) (lf 319523)) (node (lf 6241738765) (lf 109957605916744) (lf 6241738765) (lf 6241738765)) (node (lf 1974505) (lf 972892978165727252) (lf 1974505) (lf 1974505))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 963870381587218456) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 1004423674591936554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259417144) (lf 1044953871946678310) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570207763) (lf 13087703092) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 778327) (lf 90169080578056) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 134152767569976) (lf 1007735) (lf 1007735))) (node (node (lf 6107127827) (lf 981891933365026870) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860061) (lf 131956025983066) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196222757368004680) (lf 101164465455116) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 927820694518611984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16174932169) (lf 1135043453861691476) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 6789203550022498926628) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 13087408144) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745468561) (lf 98966515908636) (lf 11745468561) (lf 11745468561)) (node (lf 104576584825608357357961242) (lf 1099000916973879352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956054201) (lf 111062083518506) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944596496389) (lf 14362894422) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796967) (lf 102266661453876) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 990866690986704904) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 127557845188668) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 113256140750915) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 810742496564248620) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 9396125708) (lf 7315742763) (lf 7315742763)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1134992876326060056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1004400582834143244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 108862657576996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 1597464) (lf 9731956875) (lf 9731956875)) (node (lf 133602945179827) (lf 8855247889082935050268) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 1827032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 972878686527619122) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966046916740) (lf 16913031292) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107986125593821334) (lf 131953610063926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315726437) (lf 6567707499954620760076) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 127556905664586) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084556) (lf 1135026965952036954) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 94564443127852) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 90169885884436) (lf 7584194605) (lf 7584194605)) (lf 3162419))) (node (node (node (lf 110510650499207) (lf 3506545) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 810742494416699416) (lf 1417261) (lf 1417261)) (node (lf 1531287651155091538) (lf 14966489108) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712130791) (lf 93469628776486) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 900827138327379996) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299827) (lf 9298140883638609985564) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510321693) (lf 6051162634893771505672) (lf 6510321693) (lf 6510321693)) (node (lf 68726792364093) (lf 891810590002561074) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 963870385950048390) (lf 963877534318641198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 138551887888456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 91268860657676) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 134155988795496) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 85771570872336) (lf 1826971) (lf 1826971)) (node (lf 15638012041) (lf 981883680853753908) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 8117396136133673811988) (lf 16040911023) (lf 16040911023)) (lf 3277117))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 9150287701274697891856) (lf 1318945) (lf 1318945)) (node (lf 58829174300683) (lf 1135006070466150452) (lf 58829174300683) (lf 58829174300683)) (node (lf 70926084186217) (lf 1098959680723976212) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 109960827576454) (lf 3309941) (lf 109960827576454) (lf 109960827576454)) (node (lf 59927477723179) (lf 981879282806915096) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248672278) (lf 1004403882979688484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 891803990382575654) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 107212853477404) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286613) (lf 9298275991627431346204) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389369885) (lf 972854494452875272) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 9003001997752602951730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330320810210796666888) (lf 837768497676632116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 14362001492) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 972870987395973132) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 990902975944425546) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597575) (lf 3195219) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 6641602564839673528336) (lf 1400995) (lf 1400995)) (node (lf 182526178721804) (lf 1135017065582428232) (lf 182526178721804) (lf 182526178721804)) (node (lf 7852679219) (lf 1098997066267262996) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 109957605818392) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043081) (lf 14966734898) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 801734199408476202) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 12483584058) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 102266258800686) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585337444088922204) (lf 93467615510536) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105591) (lf 1098997068683182136) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 14698127515) (lf 14698127515)) (node (lf 11658900734477227950124) (lf 16912449632) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 136905372803301) (lf 118756651532300) (lf 136905372803301) (lf 136905372803301)) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 1134986279256850448) (lf 56628540203047) (lf 56628540203047)) (node (lf 13826064528) (lf 9298276025712291807322) (lf 13826064528) (lf 13826064528)) (node (lf 68727597867061) (lf 9002812838871671652388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6346382602072256233604) (lf 107212048072720) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1974445) (lf 10469670940) (lf 1974445) (lf 1974445)) (node (lf 138003542139083) (lf 122610311200828) (lf 138003542139083) (lf 138003542139083)) (node (lf 9187586568371679461560) (lf 11409391658) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 46732801187861) (lf 786499) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 119858847760436) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 120955406614536) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 134148204101692) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663780156267462668) (lf 119859854393428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1044953870201847820) (lf 16846250155) (lf 16846250155)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 12482723864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 14966423564) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513076) (lf 11006738468) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892706443) (lf 113262784528408) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 9297996768450533867548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555816989) (lf 884831) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 97863783120946) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910023) (lf 878304193461829676) (lf 1677910023) (lf 1677910023)) (node (lf 66524279119897) (lf 117660227125306) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564517) (lf 8117234002149041668108) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 127557442535506) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 9663873040) (lf 270351) (lf 270351)) (node (lf 8486430125394151096454) (lf 1080958476085887020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 765693304540315668) (lf 7584211047) (lf 7584211047)) (lf 3326259)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 2214797329) (lf 98965710602256) (lf 2214797329) (lf 2214797329)) (node (lf 129206509461643) (lf 981886979791339578) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723048) (lf 14496727060) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 819750793317302296) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748119) (lf 122610043355172) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 115459861659686) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 11544059948) (lf 1187981) (lf 1187981)) (node (lf 64325255864341) (lf 102266124582956) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832844956) (lf 666607515668217864) (lf 14832844956) (lf 14832844956)) (node (lf 140754468946164) (lf 1098979471933276216) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10330428900450345582600) (lf 107214464090164) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 137451504222362) (lf 16643981396) (lf 137451504222362) (lf 137451504222362)) (node (lf 9076870068535266164902) (lf 9002776796880513089548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 127557845221480) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 774698307187736592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 981897974907617358) (lf 13893198023) (lf 13893198023)) (node (lf 16846332147) (lf 747687705345048612) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452263) (lf 1080983764853276696) (lf 16040452263) (lf 16040452263)) (node (lf 136354006221000) (lf 122607895019576) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956283609) (lf 891806189405831210) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013756563) (lf 13825761358) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 117659421818926) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1585337444088922144) (lf 7748434226463977652232) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 1769532) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 6641611587432091074604) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 1098955282677465100) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522847))) (node (node (node (lf 738671712145571973) (lf 3473761) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 100617059360903) (lf 783712100156669976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 1004379691844468744) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 828752498637864996) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 774704907278172292) (lf 1080971122617221136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 136349911810076) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 13288333382) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 118758665191466) (lf 8389615731) (lf 8389615731))) (node (node (lf 83418980840616371454885892) (lf 16643981347) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669463) (lf 138550545711156) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925315) (lf 9002956938666584981512) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 120959567364166) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230797) (lf 981902379597906006) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 7896107278036934131756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 990868891083964428) (lf 7584194667) (lf 7584194667)) (lf 3260715))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 14362001432) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089988771729391762) (lf 1099000914021089292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982748852) (lf 1044953871812460580) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 981870486714220572) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 1099000918181838922) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 115460666966066) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659603) (lf 1080971124496269356) (lf 5838659603) (lf 5838659603)) (node (lf 16711622837) (lf 138550948364346) (lf 16711622837) (lf 16711622837)) (node (lf 134155989721252) (lf 90169349013516) (lf 134155989721252) (lf 134155989721252)) (node (lf 3211529) (lf 15571026024) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 837748699420622864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 8855274920576303972398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 801722101559345172) (lf 16175194347) (lf 16175194347)) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 1319069) (lf 113259361976336) (lf 1319069) (lf 1319069)) (node (lf 1053962173196812426) (lf 9298239979323086733370) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974511) (lf 134150351650836) (lf 1974511) (lf 1974511))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 98962489376792) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804116164807) (lf 1004423674323501094) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 134151559610406) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 16913244316) (lf 666607518889443336) (lf 16913244316) (lf 16913244316)) (node (lf 140754468896988) (lf 120958627840056) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 131955757547606) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642313) (lf 972875385442549772) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 1098999263142969436) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 7600896307069098344464) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165199) (lf 1135026961187029076) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 972870989006585892) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020038157) (lf 9663963152) (lf 3020038157) (lf 3020038157)) (node (lf 131403384938639) (lf 1135039055815114776) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 1004418177973239864) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641107641) (lf 93465736609834) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1220629) (lf 1597524) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 136351119769646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942187) (lf 972878683709046792) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 16375513148) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025421) (lf 963883583041880142) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105505) (lf 6862999537914772619308) (lf 2105505) (lf 2105505)) (node (lf 1117024664621449416) (lf 14496661516) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652258) (lf 981870486713761816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618214931) (lf 1004384090159480844) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 990882084149493796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 286744) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 774704903452196892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 14093639762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 1098971775352274986) (lf 8255332411) (lf 8255332411))) (node (node (lf 810733704834072708) (lf 16912449571) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986675685277862) (lf 117659958689846) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1597603) (lf 1098997065461956616) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 115462277578826) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 119853210615843) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 9150485875051465343020) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194661) (lf 6567779561946705330196) (lf 7584194661) (lf 7584194661)) (lf 3440943))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 16643981336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995624981) (lf 1004403881905946644) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896951) (lf 9003001990056021557284) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035172900632860393480) (lf 878300893853155356) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 1134992876326518812) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057749) (lf 1099000919389798492) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 11946262578) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 878304193596047406) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 13422559304) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047274535) (lf 738667311950757900) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 14764834908) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 1080943082922508304) (lf 1826977) (lf 1826977)) (node (lf 128107668906183) (lf 900818887963639860) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943823) (lf 828743699323617300) (lf 16040943823) (lf 16040943823)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 9664462864) (lf 352291) (lf 352291)) (node (lf 7315480589) (lf 8043744296414825070664) (lf 7315480589) (lf 7315480589)) (node (lf 2105585) (lf 9002956945263654748180) (lf 2105585) (lf 2105585))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 1080963973643681816) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191327264458147414166) (lf 1004403883919212594) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710125199416) (lf 118758396756006) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570256915) (lf 12214255651) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025331) (lf 136350985551916) (lf 134702591025331) (lf 134702591025331)) (node (lf 778319) (lf 972867688592605192) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 972886383511781432) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 107214598307894) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 136354072559706) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282196226605860044872) (lf 972878683977482252) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473693))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 963849490866536464) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893181585) (lf 981902372954128470) (lf 13893181585) (lf 13893181585)) (node (lf 9224480056519836713138) (lf 801730897652367396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 878296495001272336) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174669997) (lf 100066027552796) (lf 16174669997) (lf 16174669997)) (node (lf 104576584825608357357895706) (lf 778300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 115460130095146) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29139004497941) (lf 14631067738) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258023) (lf 109963242962996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 74774038937608) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 14496399420) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 113262784675918) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 7896017206044386557996) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 134149814779916) (lf 7181262891) (lf 7181262891)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 11543085080) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 1004403881369075724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028021) (lf 111061680865316) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956871) (lf 107214061027352) (lf 9731956871) (lf 9731956871)) (node (lf 102816485367955) (lf 9297969746852769595420) (lf 102816485367955) (lf 102816485367955)) (node (lf 1810525) (lf 14764728412) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 9002839868166017318962) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733704834072708) (lf 878297596391964716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 136351656640566) (lf 1515577) (lf 1515577)) (node (lf 7852597349) (lf 6789068428839538032652) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 13556875338) (lf 3260675) (lf 3260675))) (node (node (lf 990878240020267148) (lf 131954482479200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118211393151111) (lf 1116987273641623596) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389500973) (lf 972867689397911572) (lf 8389500973) (lf 8389500973)) (lf 3195187))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538124898341) (lf 819749693805658136) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262509879316) (lf 1004423673115541524) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 801731997163995174) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971768328) (lf 927848736091652124) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 29140480991253) (lf 1080949679992864796) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057693) (lf 6272523563778688778248) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 7748542335944778924082) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13745439023113) (lf 981891932828155950) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 13825212494) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 747674511205515276) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 16375513196) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 6641530507245635469328) (lf 1237135) (lf 1237135)) (node (lf 1044953874296258696) (lf 98962489638964) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040714415) (lf 9002839851673342902292) (lf 16040714415) (lf 16040714415)) (lf 3309885))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 9297861653864642740240) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 9298239976024551850036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 108861583835156) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 109960827576452) (lf 3342709) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926403964941) (lf 1116987273641295896) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248573974) (lf 122606552842276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 118758396362790) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 64325524332597) (lf 95669054717996) (lf 64325524332597) (lf 64325524332597)) (node (lf 105181121531399715726983196) (lf 8117197971152999383048) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245789) (lf 118759604322360) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345598996) (lf 878304193998700596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816283967642) (lf 14630469716) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577781959) (lf 8117333081340843999244) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 990910679370924114) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3277139) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 7379472327789397770256) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 9298239987019668127816) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 9003001981259928535060) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 1117002666804314136) (lf 11745452175) (lf 11745452175)) (node (lf 136354006221000) (lf 122610043469874) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775456441) (lf 828755793951522858) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 109962840309806) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585320401457348640) (lf 972870987127537672) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105583) (lf 13288128572) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 12550627475) (lf 12550627475)) (node (lf 95509714816837451367415836) (lf 136355548954736) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136904835899593) (lf 990868890009960460) (lf 136904835899593) (lf 136904835899593)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 9298239956233342550032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16107815056) (lf 1135039055815114848) (lf 16107815056) (lf 16107815056)) (node (lf 66528305913909) (lf 828752495416639524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 702640716170477700) (lf 963877532305375248) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174653585) (lf 117658213859356) (lf 16174653585) (lf 16174653585)) (node (lf 121510733373595) (lf 7248535612) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302006923448) (lf 134151828045866) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 83417800140907063963435012) (lf 1597536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 12080382004) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 111063962566726) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736230924) (lf 13087014996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 7896026213243641315372) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 118756651925516) (lf 15772246187) (lf 15772246187)) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 102816082665643) (lf 13422362648) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 122610043158540) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863540) (lf 134151425392676) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 11745222791) (lf 119859854393368) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 900805693824106524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241869909) (lf 1826924) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 1098976173398392882) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 981891932693938220) (lf 3691192343) (lf 3691192343)) (node (lf 12416639157) (lf 12483035194) (lf 12416639157) (lf 12416639157)) (node (lf 16443580645) (lf 6272631652368769122316) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 14093746258) (lf 3482023) (lf 3482023))) (node (node (lf 221207) (lf 774698303697911824) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 1135001672419639340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 93468420816916) (lf 7584211023) (lf 7584211023)) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 6509830169) (lf 100065222246416) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 9298140900131284402234) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200706664) (lf 120956211920916) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 2885902347) (lf 3449251) (lf 2885902347) (lf 2885902347)) (node (lf 59927477723149) (lf 900815587817930776) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804250415303) (lf 1099000915631702052) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 14496874534) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805715081) (lf 11543273516) (lf 10805715081) (lf 10805715081)) (node (lf 33538661720085) (lf 109962706092076) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553297944732) (lf 81372987424776) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975708) (lf 108863999754296) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 16912449620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1908841) (lf 801717703512834060) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 1099005866923688040) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 9150359758868735950864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040714443) (lf 9298239990318203011150) (lf 16040714443) (lf 16040714443)) (node (lf 16443662547) (lf 6789167521225479897124) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957189) (lf 3539327) (lf 1140957189) (lf 1140957189)) (node (lf 16040452239) (lf 1135026961187029016) (lf 16040452239) (lf 16040452239)) (node (lf 16644776136) (lf 12348809272) (lf 16644776136) (lf 16644776136)) (node (lf 141303956283577) (lf 118758664798250) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 119858445107246) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 843877) (lf 972875385174114312) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 14764703804) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1135009371618508858) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 7379481350381815316524) (lf 516143) (lf 516143)) (node (lf 1080992019110461640) (lf 108861046964236) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 819740897712504856) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 9127583752) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582258228) (lf 9002839860469435924516) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 774704907479523460) (lf 85764256006168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 32439284441139) (lf 138548935098396) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855771) (lf 14966898758) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 990885383758381098) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371656237060) (lf 16644333688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 990910674404868104) (lf 1925283) (lf 1925283)) (node (lf 2105593) (lf 127556637229126) (lf 2105593) (lf 2105593))) (node (node (lf 88521223348365) (lf 117660831187030) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 8043681230626878980140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501035) (lf 1044912086612508684) (lf 8389501035) (lf 8389501035)) (lf 3309867))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167055019) (lf 14630469656) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 1004392886789505044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 118758262538276) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 85768350105628) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241869853) (lf 1099000918718709842) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 14496972850) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 1135001675037114412) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 113263120072776) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 1769580) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 963849490866044944) (lf 1319067) (lf 1319067)) (node (lf 14564270279) (lf 9150485876150976970798) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 97866467393556) (lf 16175194343) (lf 16175194343)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 1319057) (lf 9664364560) (lf 1319057) (lf 1319057)) (node (lf 8634058124478159274122) (lf 9298276008120105762874) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 891794097328144404) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 11611185293) (lf 1080962874132037656) (lf 11611185293) (lf 11611185293)) (node (lf 118211661586583) (lf 11409285162) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515448) (lf 972886382303821862) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 12080930868) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 119858310889516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 794719) (lf 6272631650169745866760) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 127555697705016) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 927848737836482614) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 136353804124246) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196226605860044900) (lf 801717706734059532) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 810742502000967812) (lf 9297996761853464100880) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040714383) (lf 136347495694420) (lf 16040714383) (lf 16040714383)) (node (lf 16846315731) (lf 8117333094534983532580) (lf 16846315731) (lf 16846315731))) (node (node (lf 3020136461) (lf 10939924496) (lf 3020136461) (lf 3020136461)) (node (lf 1071952929991475342) (lf 94568469331996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 50033349713947) (lf 122610043519032) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185305) (lf 1098971775351881770) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944596496403) (lf 14362001443) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296204436) (lf 138550143057966) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 106994141370981130044981282) (lf 9127297032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058960071049438) (lf 945866977925742652) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 33537050976269) (lf 981897981551394894) (lf 33537050976269) (lf 33537050976269)) (node (lf 17181376672) (lf 7379508371979579588652) (lf 17181376672) (lf 17181376672)) (node (lf 1925227) (lf 120955675049996) (lf 1925227) (lf 1925227)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 85768349646872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63227757748243) (lf 1004392886252634124) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641320629) (lf 90167201726500) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301739535) (lf 1335320) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 9297933718055750565916) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 14966997074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266907) (lf 828760191998033970) (lf 8255266907) (lf 8255266907))) (node (node (lf 85771907383428) (lf 16912769148) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986675685277846) (lf 119858981978166) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8929278100447367282850) (lf 990866692060708872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 14497169482) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 119859854442586) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113812943986823) (lf 9298059827641410191404) (lf 113812943986823) (lf 113812943986823)) (node (lf 8389533805) (lf 6789140490831622602772) (lf 8389533805) (lf 8389533805)) (lf 3457327))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 16912449560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158293) (lf 122605479100436) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 1098968476817391652) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224988445433233416) (lf 878301993364799516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538661834789) (lf 963856088607408156) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555767837) (lf 134155384815724) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 134152364916786) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 14429642887) (lf 14429642887)) (node (lf 33539064422427) (lf 131954818023496) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986798631) (lf 9002749775282748817420) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 134155183489116) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 1116971880478343184) (lf 1269911) (lf 1269911)) (node (lf 15638143177) (lf 927840484922605620) (lf 15638143177) (lf 15638143177)) (node (lf 16040943791) (lf 101165002326036) (lf 16040943791) (lf 16040943791)) (lf 3178813)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 131951059927056) (lf 417827) (lf 417827)) (node (lf 7315628045) (lf 963880277863219272) (lf 7315628045) (lf 7315628045)) (node (lf 1990771) (lf 990910675210174484) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 1135007169977434136) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 122607492366386) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 990883184735125542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570453523) (lf 12215148598) (lf 5570453523) (lf 5570453523)) (node (lf 99517816152213) (lf 138550008840236) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827035) (lf 738665112927502344) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 8117477220718175928376) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810925) (lf 138553095848026) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196226605860028488) (lf 8117396131735627300876) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 79171280338960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16174932113) (lf 1080981565830070358) (lf 16174932113) (lf 16174932113)) (node (lf 2007157) (lf 97867541135396) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433745) (lf 102265050841116) (lf 1433745) (lf 1433745)) (node (lf 121510733439179) (lf 1826876) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 14496907306) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46731190542357) (lf 14631329882) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 113261777895476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 111059801817096) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 134154915053628) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 1080977173353726030) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 8043591158634331406380) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 891789699281633292) (lf 16040943819) (lf 16040943819)) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 11677319192) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 122604942229516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205941) (lf 115459727441956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745239183) (lf 100059182293016) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 819740899725983772) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817045) (lf 14967079004) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 11945869362) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966516703364) (lf 810742501865848876) (lf 98966516703364) (lf 98966516703364)) (node (lf 31339772813337) (lf 138550679928886) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258149) (lf 666609714691473420) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 134153975529546) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489035404) (lf 136352529055840) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023044231) (lf 1135001672419541036) (lf 127008023044231) (lf 127008023044231)) (node (lf 110016824881924623630630956) (lf 738671709997269012) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3227955))) (node (node (node (lf 900799099506311300) (lf 3178869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 900814488306286616) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287651155091476) (lf 122605479493652) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16712130743) (lf 97867675353126) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 107212853379100) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 1116978477548699676) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369941) (lf 6789032397843495747592) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 990910677223440434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759301653) (lf 107214061436974) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 6789167508031340363788) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 1044953874094161990) (lf 3408145) (lf 3408145))) (node (node (lf 1826967) (lf 7379400270195359711248) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 1080962874132299828) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 9932603412) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3326269))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 94567664025616) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 9298276005921082507318) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 111060607123476) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 1135001672419213336) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748167) (lf 11006631972) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 91266713354278) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766813) (lf 630578721870413832) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 990893079265771576) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428896601853558792) (lf 963877534721294388) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451504287914) (lf 786516) (lf 137451504287914) (lf 137451504287914)) (node (lf 16577781927) (lf 8560054939110678544396) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 120960775454812) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3293523) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 7600833256674315042832) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12322920488879339945998) (lf 113256140800078) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 1044916484659019796) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 3441023) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452267) (lf 138546787287064) (lf 16040452267) (lf 16040452267)) (node (lf 14564376776) (lf 1004423675128807474) (lf 14564376776) (lf 14564376776)) (node (lf 136905775325369) (lf 828755797172748330) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 13423108168) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 113261375242286) (lf 134702591025301) (lf 134702591025301)) (node (lf 12987084341976450695200) (lf 765686710691774472) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 13556596796) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734476825231388) (lf 138554572243056) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 136905372803273) (lf 1044912086343712780) (lf 136905372803273) (lf 136905372803273)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 10469212184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131955221397648) (lf 1135043453861691488) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727329169461) (lf 972878685588095012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774698310208405636) (lf 981891930814890000) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1974417) (lf 10469769244) (lf 1974417) (lf 1974417)) (node (lf 138003542139035) (lf 14966161468) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854496202495295672) (lf 9002902914162754109482) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 83418980840616371656237074) (lf 16107462768) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 9127690248) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 115462009143366) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 131954482479188) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 7379535393577343860780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1126030764498567338) (lf 1098997065730392076) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 96218878664843) (lf 13825064984) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970954113218) (lf 1004423672578670604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 891802893421166628) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892706439) (lf 13087014936) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 9150485866255372320796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605909) (lf 16375513183) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 108863597101106) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 94568939520044) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297269) (lf 131953878499386) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 134154512400466) (lf 3383707) (lf 3383707))) (node (node (lf 221199) (lf 810727101253746704) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 9150666019036560490540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 765693307761541140) (lf 7584210991) (lf 7584210991)) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 6509830161) (lf 102264245534736) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 1080966172667281466) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 127553281785876) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 3473785) (lf 5033517067) (lf 5033517067)) (node (lf 11611234469) (lf 95663954444312) (lf 11611234469) (lf 11611234469)) (node (lf 119311441649815) (lf 11140849702) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295481) (lf 127554489745446) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1187977) (lf 13087637548) (lf 1187977) (lf 1187977)) (node (lf 64325524299813) (lf 113261241024556) (lf 64325524299813) (lf 64325524299813)) (node (lf 138553297944732) (lf 972858892499451912) (lf 138553297944732) (lf 138553297944732)) (node (lf 140754468946140) (lf 111063023042616) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1946378259) (lf 1135014320561684532) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504365) (lf 119861129461846) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 97865930522636) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375385) (lf 134154915053676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 6715425569931664982032) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893197967) (lf 117654187327572) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 765702100633337892) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740957921293) (lf 107212047581200) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 131948912312344) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 14966784056) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 990885382684377130) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14161436819) (lf 688163) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476296319124) (lf 11677728814) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942181) (lf 9002812823478508863496) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 15570108476) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 7600842279266732589100) (lf 1515681) (lf 1515681)) (node (lf 1117020816129425608) (lf 111060070252556) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 927827290380009496) (lf 127005875298439) (lf 127005875298439)) (node (lf 47834460741651) (lf 14966390792) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676543674628493180980) (lf 11006345252) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 85766403489816) (lf 1171471) (lf 1171471)) (node (lf 63225610018867) (lf 6641602571436743295004) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407790235) (lf 13556768842) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 1044928579286925354) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626131) (lf 16643981379) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 109963377180726) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 1044953869933412360) (lf 1990851) (lf 1990851)) (node (lf 2105585) (lf 13288439878) (lf 2105585) (lf 2105585))) (node (node (lf 121506840682645) (lf 1080981571400237142) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 900814489917128748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 1098955282677858316) (lf 7315742765) (lf 7315742765)) (lf 3326251))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 13745036271621) (lf 13745036271621)) (node (lf 6862972516324592599178) (lf 786456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 1004396185324437524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1098997067341004836) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 13087506460) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579237) (lf 1080949679992766492) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605853) (lf 134155385634932) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 120958225186866) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 1135014320024813612) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 13422461000) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 972867688861040652) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 16376332404) (lf 3260681) (lf 3260681))) (node (node (lf 1319063) (lf 981863889643962384) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 9298239972726016966702) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 972875385979420692) (lf 16175194319) (lf 16175194319)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 117657408552976) (lf 303139) (lf 303139)) (node (lf 7315628107) (lf 7896134315027861192776) (lf 7315628107) (lf 7315628107)) (node (lf 17248952553) (lf 972888580119150612) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 95119165653132) (lf 837769590141796376) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804116066455) (lf 14966669354) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 990910676418134054) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 11543511084) (lf 101716973740197) (lf 101716973740197)) (node (lf 778331) (lf 738665109706276872) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 12348915768) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 107214598209590) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 14630518874) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282160193960349040712) (lf 828739301277106188) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631049378) (lf 9150485859658302554128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8781650092016033906830) (lf 138546787385428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 765702103854563364) (lf 16846315699) (lf 16846315699))) (node (node (lf 80999653353768227677749252) (lf 9664225296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433773) (lf 95667980976156) (lf 1433773) (lf 1433773)) (node (lf 104576584825608357357961290) (lf 1004423675531460664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 108863060230186) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46730922074131) (lf 14362001475) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 118756383096840) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 120960775323708) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 113256140750883) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 7600869300864496861228) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 127552744914956) (lf 7315742795) (lf 7315742795)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1080949679992307736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 1004396184787566604) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664576181) (lf 1098968476816998436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 548888) (lf 5301985295) (lf 5301985295)) (node (lf 100617462112403) (lf 810733701276532764) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 1769567) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 101167015591986) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966516703378) (lf 16912449603) (lf 98966516703378) (lf 98966516703378)) (node (lf 1107986675685179542) (lf 12214599734) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 120959835799626) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 1080983770423492698) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023060679) (lf 981879282807242796) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 738671706776043540) (lf 68727060930605) (lf 68727060930605)) (lf 3506479))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633913991695749628042) (lf 783720896249823256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 9932890132) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 765703200144965670) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784716) (lf 878304192388087836) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661834773) (lf 981870487116922908) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389402717) (lf 5460866824533992112136) (lf 8389402717) (lf 8389402717)) (node (lf 68727329235005) (lf 7453376416366379712562) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 107214061338670) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 136352864600136) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 6272640659568023879692) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 15570141288) (lf 3195149) (lf 3195149))) (node (node (lf 1269903) (lf 1134986279256260624) (lf 1269903) (lf 1269903)) (node (lf 14564270217) (lf 963869282075836468) (lf 14564270217) (lf 14564270217)) (node (lf 16040911055) (lf 972878684514353172) (lf 16040911055) (lf 16040911055)) (lf 3244349)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 136349106503696) (lf 1351843) (lf 1351843)) (node (lf 182525104832524) (lf 981894676372734024) (lf 182525104832524) (lf 182525104832524)) (node (lf 7986913395) (lf 1044953870738718740) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 102261024309272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061472918) (lf 11945893938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 801734196187250730) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 98967723868206) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827031) (lf 91268592222216) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 1044953873154637880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 16107044960) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803303) (lf 828739304498331660) (lf 136905372803303) (lf 136905372803303)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3293533) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1116971880478834704) (lf 1368103) (lf 1368103)) (node (lf 16174882961) (lf 1135024762163822678) (lf 16174882961) (lf 16174882961)) (node (lf 64329148440629) (lf 972875387053162532) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 95118293082253) (lf 878301992559493136) (lf 95118293082253) (lf 95118293082253)) (node (lf 1974447) (lf 109961632350236) (lf 1974447) (lf 1974447)) (node (lf 138003542139091) (lf 14967046204) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 120957688315946) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46730922074117) (lf 786467) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 12080283700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 115457848393736) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 120953527566396) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 1135020368882270286) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 810742497369554988) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 972888579582279692) (lf 16040943787) (lf 16040943787)) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 12080021528) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020455122562727954) (lf 9395757068) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461493) (lf 120957285662756) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892722831) (lf 100060054863896) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 7600896313666168111132) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510321755) (lf 15570108511) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 118759201669170) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 109963645616186) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852630117) (lf 81373255860236) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 14497235026) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 8486466157489772093634) (lf 981879283209945132) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 9002749779680795328532) (lf 1957999) (lf 1957999)) (lf 3277107))) (node (node (node (lf 900799099506311300) (lf 3228021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403964965) (lf 94563637493784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 972878685722312742) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 963877533110681628) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412501) (lf 1134992876326617116) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820701) (lf 630578718649188360) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 118759202062386) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143619751945) (lf 1080971124630487086) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109995) (lf 136353267253326) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 765688906493804556) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 118760544239686) (lf 3440913) (lf 3440913))) (node (node (lf 1826959) (lf 702640712344371216) (lf 1826959) (lf 1826959)) (node (lf 6107553867) (lf 1135006070466052148) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 118757188403220) (lf 1974385) (lf 1974385)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p33067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7e400879ea19f066c36b844d0971433636f8386a19709b41c350c99cba37642398e5e8a57145429550c78a3e1292862c57f0b5d430e2f685eb0aa9430628a87410a4e1a4c688c849111722344454d0b8a2a082427a852699ef342c68881b9037633da688cd11036a341269cc57f0b55342e6858cff036e34e2235c63908d542fe0cf80bb03a942f63a3870a88d704bc23550bb8e8e40b48518554a1730efc2e28554a16f15140118256a16b010c02d807aa16716e4044853504c221743e7c7ff0f9d42c6092846ca15f006c011807aa15b01040aa90ab803e01ea854c51f095109ae174802f04d606a41c550a780b6095a852c51d0a3e119a851c5870b061cd2168c21d05a142861e0812508d5427e36f8388a05b1d1c816509d8e920ed284dc3c108d542662b880530b3201dc432877190861dc2040c0410101425e110857f04a5189606982a08aeb15d4312833b0a6a09243b1885ca12b1b7c1c5509383420762848c5c5014209d2847c7390c861bfa3c0c78114dd42362fc85f50aa9422e10d808904c542261fd843107cd421e7b583eb1e9142166cd81811ac1420e6da8db9082e36ba840c42d082941fe0248152a0fb1ca439086c4a0f71cec37f507988323dca83bc62b0c5e0e1a46bc21b011e098a3c6c8430f19234e30b86110e6908d60238234847b011c11e47d18a82150c37547678b121d9a3c0c2b714ba0b044f182c314e209e446b88d30a2a1d0c10781690a521e040d081ab148e138c53647818a2a0b044f1820f058629c43a188d311ae09e415b8a5d02d214a43c084db07160a443e48a7509f6291c10981d88f931d2438747818dbe1ba453a84e114d905a610787430a2a179c1d680d306de211442588a310ee1e843e888a10f0221d483a82a101ee03e4304860b04b615cc0288089006616e42ac82630f9a1f2442188870ebe215c3de80110a6a09240b4867303d61c7c0c686c9071541d62f383ad01a60a7a839c60910e3226444d8870a0e3179c2eb8608a0df14543a185288e2702fc05d871300be00ba830c21f0652418280fc55f006e407a836c7d90f0d41ae06687450e6941a635286b70e69419e15a809b01d210423ecc8930fb141962ec85d517c9418e10f832320c3012411d505f825e11ba19ec3ab0679095611080670556095282ec56720b70a4c8195059812e103a82bc1a3033e103a82ac51f1f6200bc0ce8200a0a7228c3e850518a2a14a40de904f908e413644d8798819b1b6c36c85548193032400a80cca097088412a5049812e10423b3c2210ecd411e2e08411081a009c3708554a08b159435885aaa087079c07b50418dba141c387503f8bce182a81ec097082540ee2838710a0731d1439a86d90b821552426c84f109940de2b39035852a40ce0238238a0631b5c0cd8378a05f1b9c816c5eb0e6940ae28e86e90e6940a631c812f05c9077631485550cf2199a0edc1db03da0772813c55d045540962bb80550799408e114902180ea22563d7876b912a1daa80fc217061e0a24116501d807e0414062501b8216031a363c6df0e691b0e36387230d85406637984770c9d405e10b803b051608b2806c03f2019405610b830f04f608b2809c10f00f54046082807aa01f030c0e381cd0401403608280c690d7221c435500b8dea193a804cdf7061a3c12803ce471e420a247824ffd807e3ff2802c68702ee0d52801c10f00fd400600e801500fd203e40788930f593ffe00e80151ffb041403e4ffb88ea04640a54ff98ac60c4c1164ff78d0e05dc24e4ff5841207ac29387a1114621127f9c7b30f1721b43c54ff18d3a1aa439a4fef8f2a213c448415d8ace08da0abc15d002e055a042c0950185020e042801301053fb635186b50e693fa61df8fe89fd715fc1a3806304ad3fa62e280a108213f9e14a8db89fcb025415182729fb3048408f82008f733f643dc4fe38a4217ec21b4f95850638d2389c1c7039a02ec100811f1f291c4638887210e253e5611080c5005e071c0e68f949f4f08941908fa68f87397c20b8e5a8ec71d8c3e14fe18f82202e421880a9fbf1c7c30588a1114621ba401c893101d1d4e3a988029fbb048c0ac4fdb90063f66449885e902b21dc40a47c591261f12430c2831c9d20962dc85b71d711d763ae88248eaf1d5c4304fd7824a05527eac02502a91f7e3ae87de900b1d5c4024fd3843e0c8c11a4fd18ace08e27e7c3ef0b591eee44a87ba9f9b18642d64fcb852a36827e4c0331ad53f1e10f82349f8b1cfc34a4239843e08e27e1c8930f713f063ee8fbf910e1f227dec21f04793eee2b985989f73191423e4fb781f63ed64258fb390ee1e027d8c17102ea00ba7d7c17302de00ba7d6c6dd034613527d5c0d301f11d9e03382568ecb179c3a1851701a6083c294884510961d9c3b288370f0221d425d80f7083618227d4c099054a09da335c31902460b92332c66b0a7619927d3c1230c5e0b927d2c1ef03ea07627d1c19f0346104a7d0cf0f08363c5a7cdc55b0d2219227ccc1f103ee0762114c21704513e5e7cc8f971f36395c1778ee49f333e6418282ed0602390a7cfc7211f3b06841c44f9b85e60c2471d4f979f2e3e667cc82f9061e38e27ccce4d05ea3b6a7cbce451daa0bf47854f9580c608026abc04502b534267ca8d09006600dc6ab4d099f2a342401d8cf69f2b00d401c803d19f1) (ReplayFast.packedGroup 6 0x4566367837aa2af01c407c5155a21a18228a9c20f00e2454629590f30311453e03880fb229b3ed4295514ba0a61dea8a4c6d707fe12ea8a3cfaf06ad451606b8428a28713ec88f51418dd2136288fc209015e42dc88f884b03ce44fe7d980f6a27b144c26b43c5878a44ee33a816d090944e60c984fb0412211c82680b10381446e2f2911aa26f14ec172489f808a03123d1d04d0f451e7e3cf889ea26b360c1458ecaa26707043cd80f6a263066c25d512f80b6412a896c57f209544ae0b38188a253068c26b51278b120f9288fc209223d442e39d9127216d226e367889b0bce097443790530fde442c14f460d827a06fa303c60d0e2e181a893c8471096220443a91258e021c6c3045123909a14aa890c0430475447e85b904f0381447642687d6a237035421351199f6603e288bc5650b5d44560c981c0a227025c06551118382413c87c510f808642ca886d1070a55442e0f3837aa2130654366844d0971441e4268878a20b205c3bd5103821e020a880c5e905411e6e7d9879aa1ff43e487ec70121f7220442350f1a16e434e7da80f8a19f1f3c3d450bb809242ce2b3823aa133215c42250818ec2211283cc05700b20802838c75f0f4d410e82181c09f6f3edc85b487b83d6216a3c2c0f70c121e1443d5067807e030c828c01d00f5411e0218fc6a0731cf4816c4fb21f11fce3f98850a04f04bc31c82e682b7004c00f815aa0471bfc2af8700a033088485d426b844a09aa389c0450e2540561df9038a01f01148074ff9843642ca7fac3bf21013f9628a8ff48ecb137c3b248ad844243c2455c66f21a515d610c857491530fac84c48a784124142452c3bf20cd228e01b90228a4f1d04293489b8e7641c244cc55f2031224e28b90ce911b106c83c48878db640b2312c3ad0c4921de01e8ff8909f158c80a4843842e409a40ec3bf208d20061118fe4844f085c113429f875a0a7a131c21b04c5098610d8260880b0ee420243c7876e0f1a1e6c3b707990cfe1d5833e8493086412442478432091a122c21904890a861d682a08457085c115422d842e08b2169c21d05a511761dd845c87930edc1e443cb876e0f2a1e7c3b7079d11661dd845888c30eec230445b8776116a25dc5170975109e28d8426896f145c25b47a190021e823f9c8010fe51fb640087ec8f0b20043c241eb909e07aa3cec84f0f391ffe427881c8f07213c3c14795909e1e52008c7ff00211ff63ff87fc8f6f1ffc3db47738ffe1dca3f1c7ff0fc51d7e421875e907f210c41f48279086209a43ac87710e9206e43b881a8fab21dc3ea482d911a20b23f2c88d0fc920ce44688329103226c44c4839913620e2415c89b1055204e44d881290af228c42b476191461d8241bc8a3106d20be451882e902f228c40b47ef91461fba3f3c8a30fcd21b643688808ff321b43fc4811910e20423fbc8870fed1de644387788f57224c3d5475191261d42410c89310411c7e454871e914322b438f485d914a1c7a42dc8ab0e3d2166453871e90af228438f453590b214d242ac8570a69214e42a85348f57214c29a47a990ba14d23d3c85b0a6907ae3d481ea8f4b1e9c0f547a18f5607aa3ccc7a503d51d863d081ea80231d84008475f8ebe00423adc75b00211d663ac80108eab1d5400847518ea20042294c2090a2a14a4423889b0f32064c0df88990d9e1bfc42288a30fde0bfc1bcc3a906f10dee1d4837a8973145c25c44838a32120a242c519090910a628d842888bf0eec22f50f98a2a149a291c5150a45149628a8524a1d3088c87450a78442429a85cc223217142c61e090b0847b087c11e4235843e08d285bc20f20dd235e2dd88d6a0af0efc82b5059877e416282fc63920bd40f61df903ca02f158480b5031875240c20aec21f02b941261df9048a04b0edc8124fad8a0e3eb27e9c0491fa508ee10f823a846f087c11b44378a4210da137c22304dd09ce111827284e3088c13844d18a3a134220ac3bf0829103e1df840e881b0efc206466b844a19aa233c3c108cd095e110825684a7088412942598442096213ac22304e93ea61118fa885c3089417042e5844a0b92237c3c108dd11a61e0846884a3088412843e5877a0f92250c51f0941127e28f849e893b147c24e42e9844a0ba2171c22505c50b9e11282e684ef088c13b43e7877a0f9a1f1c3bd07c50f7e1de83de87c30ef41f04411877e1042209c3bf082511b61e0846c8933147c24c449b8a3e126a26cc51d09b1135628e84d489a7147426944d78a3a135a7d1c3bf1f4503961de80e4a14b0f048525091844642422a9c553216d41862b490609fef147c7fb5029844a40a27f5c2211fd543de08b82d120da052a87ac18521e721243c9c88d0f2543c63b382570afe0fea12ac58904a91e8e3d181eaa1df15942d585430cc520d642788348fd322343f450ed84ca0e12875c1a103a9344e68981b51a0d3a4e1288253002614dc11d4e8b9d163a4a874c2a5013209ca873c1d503461422872c78d1105438e2c3857f0d7d0ace39a82b304010396033858907cd038607280e1005d43862a280232095437e7af84751c15437636e85070e1911ae1e0846a9d173a2c23a8de0a1b7087c02190a70a6e08e286cc193037d435e23a8f60a1ab11d47b150d38e821464867844d106e20e4451889b108a20c429381e1090543461048851037e)) (q (ReplayFast.packedGroup 6 0x15412353238d7616ba990c2d31f824bfa98fc57d07c54a469488458a63b0c440da8ffaa6371b7426853198a86095a98bc2730a82412a98ac5c508254c4e1448daaa613142c28986dd26121c2a988c5090346144a987c5090a264c360d184d8a61712b433d84a6a6131d14256530791420cfa982c57300a2091a981c57107d6014c1e553018622402c0da88830f1a3fea97fc5b9050a422a97ec34104ad4bee36f870aa3e715cc8f952f98ae20fac2cc52f78222080297ac7bb0ea94bce1a082e4a5e31ca439192ef8cbe1c2a90fc687243d4bb629c853708560f8c975c01d08214ba601d80371a014b7e08e82f505a64b7c11652e7807a0dc408b82630f961f143ef87ad05a614bc11652e5804a032a971c4bd21614b8601280c6a5bf1f643d652dd8216032296dc00b05a530463598666981b1acc3324ae3981a30442718ae2a5b30dc459c52d785a61f8c3d452d58fb21fd2969c5390a921982968c7510f0d4b3e1f785a8a59b3f0c12352cb803a031a964c5430a7616ba944c03f25114b1e00b8025018901ce028818100e5402e23a862120154b162dc85dca587017403e52c1802e009495fc10b01894af61458228a4eb0dc493a52bb8ae2165a95cc05b254d4ade316909aa56b152413b52b390161e9a958c5bb219e235a957c56906523ef2956c01304714aae3f48798a55315b412952a780820fdc03e52a582ce485c7f7cfef03094a8e2ff8596a543014c03b5245807a0604922529f8a92198a94ec013003e056294dc053030201da94cc01f04b14a5e2e280a104ed472e8e58598a52b16e43d552938a821042891d1230fd54a463ae8808a2d315748b48842a51f2254114528d900a1d52413c8270f694a2e2d386bca51301f4943c01d01894a162b28fcca507186422052818cb612b293fc42b1fd10f1e2b883c6a4fb12f481e527b8f2a061293cc12f0c720ba293bc86b0bb949d6000800304c63f0416952738ad208e2938c27104de49be29c8015047149b60da8ab4a4d70a5411e52698c5e0b8a933c28f1f7949961b885b92115498e0e98d56a4c30254137525f87d615c402983cca4bb00f40a48ff30455496e2be83e4a4b3189c08e845ca4af005c11d52558c5a42c2929cfb5246d4946021924f8ad208ea926c5e70c11492e1d486cf10ad18ce31b86328e031b3c38052498cde1a4a8bac0d722e9491e0388d40a3d3083c06a91e90a55491603b88950455490e0b387412483083491fc1850f26212429551e183561ba426a40db8e7a478206cc0d901b600ba91ec19324771b3c1bc52398d0a0d628d2c20f234948de107852aa46b19d40b6833ea467059c3378482a4630b2c31e8332a45f29d42eb8a70a45b43ec381522b825200ba3f6c7ed10a1489e7d7802f05ae0d525f1d22720ca2f8a8c3c209230d48561b09214a4530d840b28671067d489e83285db188948960dc81bb1ac120d633792171122213441a852b03c2120a0d3d0910446136404e81a704ea152c01752238b262ea2910c5d70e05487e0bb84a0a43b138452c521b8d9a43fa90cc20d0311485e3378694978b05940b38bc4a42b05949035213833a0752908d083111a3d5a094c12d02520802907c5d90baa2fa2906c1d92126067c13a520b87f216c2904c4f709f213c457952078e8245461069150a40b1b34273907aa4070684100520183420e2a8c9c071232545ae18e916aa3ff1b5c89851fd8342427a8e8c1f721d20e2a8c3c1930dae138c1bd91d1038116ce42b91868b6316c429b85b2a087081c3c1879d208547e605891f8a3f703548fcc207207340e48fbcfb501ed47d60b6867503d61fac19e518ba31603da8a6c20f229a03e2840c51502ce420429551f380a209228f8c209207147be3668700a3db010403e51eb82de0d428f4c42723cf206c4255031859a40c28f2c4f3041a47828eec16d23b9478e0bb849ea3c343e48efd0fb0dfd477628c83a90cea0b348edc33d11431fb445050ff8e7a43fa8ecc3c1077e134a8ebc1a103ad389632381431c4947563d0881ea3a705b433a887a8f3703e43cd81bea3a31e743f851cf8f261e62885c5d722154736028857320e11e7e3cf86fe8a5313ec29451cb8eae214a8e4c78d0f99471e1318051238b1d7c3e651c38dce09a41c551c1808241e401751bfa0f201ea8ded0fb21f146ee2c283e4a37314e42a48666a36f15a411b51b59f8e08dc00a853904e546ce4198848a3631b6c13a51af8aca199a8d6c8750c0d46ae09e81bca3533ed48ae51a79072211a8d2c0d501ed468e2ea8784a343012411d519f905e4676422852aa0ab159c2d740bd817a41528cdc16302c20b443ef875aa2b3064c8ac5199833a067c01751978bce46562ec8608a2b30e648ac519382ca06228c8c1a303b1463e86e81d70c5a42828c6c201069a0ad28c5cfb30f49462611f8356903320e440c518790de18228c2c1a12129460e29590f3031545b62f380d3108a212c8298fb310ea41d48b680f68ecb066c36b8764a3031c8c394870ea2ff09dc14b517d8dbe1c3a8bdc12502b145e633f8734a2ef0ffc8bac5e9084d45ce37183890c6718cc39a51718bd20a7a8b7c213212545b61428608a2d701247de51698b32459e3ab87aea2cb3e8c21b51638b8609da8b0c6e70715457e1d08da88f0b034c2f38784a2730e6489c515d81a603da8adc73d21f1) (ReplayFast.packedGroup 6 0x10a687c91e708510426012801702120744062537780ca0f829b7c58107c54da60308200a6c74d8c6f782f51bb54d8e18682f71c7d4d862b98246a6a70c640eb53498c660b9a999c52101be0802998c221077a162406653219e5a105c793531989ea3872957cd1b1a5a0bd469b529b8b8a02842838412a52b17cc2aa519f81a647dc85b516b8bae1cec304513781aa179421450a5813e1314209505f812a09d27dbc7450d7933d626f90b699e7084c1da4cf19126469c2924ced841206fa66ac209038132463a092168edf00f41898ffa8cc7188c16845538e8208348cf9232888f14840858446879b0c0465f426786360b92072ccd901ca33920a4c62f0cc503960728149191215741338553007a0f3411487b50f1a00f49988cd50232147465e830d029606bc0dc850b19b9099e2ae8217266233542c6934718c64d4c9ae8cd1189e00dc1339371079b0a2465e426780a60fac2db83b7199a1eb43da87530f564c0c1e6845508021d7a0a4c58d1002154c09993311922039466a811904ce313c1f5803519da32bc0c0929b0ede1e2c0a48303197933b64008cb1008e318c09981f303f232f40ea81b515852bae5758aec99d715a41928236998f0a3c1c54cb18ad232c2661c5692069325e1868307195531be04a82a304dd154e63785530b2b0c3465e4553992e039428f859519b24cac2a9459598de00f42ae8cd904564da43d787570aba333429085990b2a0fa42ff9362992f31bc01e855d042e03941db8ccd0a3e14742908c9119d20c4c23a8cd50782417c23490a51946044c012801f0a8618742a4841519a2330c62790a7066e412c16887df0a6a0a8c2dd8c969987157410b83b700a608ac3d687530ea21eac201930298df330c6448cc70a3e14746488cd508d2429466c8017003e150c29d8c6f0475331e0fe851f0e6214746488cd50782417c23490a506aa007c98c4cc3826603940f981f908ea04646448c9119d233642b482670aa60c94454823b0c5e32f40238ca305ee318c0ea8c11836a2ae22a9c5530ab23392454c569064a30422a9cc4f006a32bc85481810d1622a2133c569043e112c0fe81f90e62010c02d8c9918ce494411c8cbd06aa328c09882eb0aa60944313802f04ce40d464b8c632642339265bc80b0f6932ce385850c99630c9411d40e58a3e14840724ca7821e42d264cc32524a1324e02d803f202131f614a823c98f70d04172801f25f931be12b8367095131a60e9815698cf15a418f912098b70c647ee4c59808a056262bc09504e5314e35990a89887310c17783011939310e65582f51935301e3b9880c900331e4258c4b110022e760e9936e900312c49a38c5326924e24393873120c21afc4004ae3841e3eda400d0a918c91c2610d8559252912c639687270e1e1c249a384b11002319c63486f918b9200614a8049255e200467a938719e5200640086f30dee331a400ccf10dea330a258c70900924d1c67087270e622b8c9578fd30d7e12c46338cf119e632dc3488be9173a40d429c880119320a0c6614b9d996e07f439883571926301c19c8ca702460c7489b916a89631c9c398804915c64abc7e986bf19c2310c5ce933318ae12c46768c4709ba30e2258c4b119c231649a98cea98b31a442388c3898af32cc9a984b119612e7628e8b9c988707cc0fc851d18d6316c0ec8691188e310c2718b0295c7012439681f303f2147414a828f18ce0e2c62b81d918ba2b8c1b88c5915ab048c18e82e70a7608ea384cc7b18fa4ddc63f86f30e5a1c9c384934718a6011c9b08c7b18fa4d1c62981f303f2075c63a8ad5050631bc9c0c10b01092b5628e938115a94dde9a38c53008e15a411c9361a68e0a54629534798f23384672937727164ccc2ac93470a3a148464b8ccd19b2335410d8089050a16e41dd93830eea21a49ae85090a16313c37681af006617749b080b68c931bcc324538b883a33729c4c56920c54e1e37c8cc8a70b029414b53838b721f143d592ff0c4e18841b78ca326ae33a29c0cbe509c62f829bfc11d05a51e6e103879aa6fb06bc285537b821e4de602090ab02b14dde672841b19a14c861b89320a4cf499c1c553758e4e07cc1da537386ae0b92676cced0d2232ca9b2c30f26c94dc62ae8228a65f07cc0fc851d265d4dbe28e850aa6db147c253536b87ee440a8ead1d5084d4da628f868b07ee12aa666c51f0a4215cc2b880e599220394666536782460b9a9b2c2fd19394d8e0878446a6c303b42ff8444a6bf1d0c9ad8524a6bb147c1fb84a6a6b7441c304535981e21e829abc62f02460c8417353558ad2010c7de53538a3a148482c535190a214929a7c0550aee0f2a7fdc62115523fea9a6cd110d314d2e0b3820d0e7a43d487c53498e5a1c9c28e870b0a114d1e28e85210142171420a53458c5e0b9a872c51d0a1108f62b4823c955b0524554d0e50c9d294e5299345155213ec556534589c613bc55853438c5e19a28b8c0d722e14d0602492aea67f082499ed33721f14cee14a8fd2a6731d0c85b9337a20e182a99ac05b0082404a999c51f0a3a4cb283fc12320fd4cc631690a4a65f0754285532d824a11a2995c6b309512bce39e870295d72bcc2708aeaa6531ba40d5838aa24f019c893521d8a2a13cc320852714ab344434a4a5394a6487452a53278e961b12363c7470d8d41b683682d2a64b))) (q (q (ReplayFast.packedGroup 6 0x4226844858107f548ae399872f00d212841e0922aa8cf1514a3354898e561ccc3929488a92716f4208549181260244100548f80260054075548d8b7e09caa45c09d040152268518258a18319c48605487838e032aa42c1f506a9520e009801d019552060228fd501954796367839723c9423e27a94188c87190c3a0908ea8ff138c0ca8fe4a8fb0f048f089d8a8f74eac34b54798b7e09c2a24c1670cde0d8ca2454778c7a1c2a56ec13b02822b72a3ac13d167d02160238084a8e713e445353c78b024f1aa38c5790b5951be091926288c7118c31d54658a8615242fe54578a36452436b94569fdf05943388feea5ab4b541d250198e561ccc39790c32032088c1129464a8db0d541a9817320954e4e1c39393071106a60d4827294631cf409d84fb14615196a328358a8d70fb425050f582ca43d2a34c66f2495519e2a585fca8cb07d41c65463841a4872a30c4e101b5517e0d082d507115176110822506a528c610290f91092211c3c9904d14620612847d08f21f1516e39587250e1551661e183faa8af20e442e54558af216aaa29c5790b51514601b902126e14a562fb9294a89f1ce43208694a89b13d409e8525030743cc0c1544b803600a40655449828219147f75447864a1c2aa22c04502a925a61e083bd0931259e4b389690aa9510e0e580ca85b30b641aa523f862239ba87ac20d027a43d46854ad382ce154c90b8475247d29fe36b819b097129262c98b188e2b2b4c53c8a7f0286292234dcfb1093d1a5e34d87150d2d51060d1846ca87b1cf4a1e543f81d6080252ac7410c8a13c452a543d89ee148aa1dc6450c862e32847c849108e222c44086950e32423a66accd50a4950e620e8db2a80f127ca038498a86f02641394819a29220648bb543589b207d4250543382822b0aa18c4f1028250be1068165283150b60c9904d19d950ae3238b48a853190c3208b3ea84f0ff48ba51bda37a1c029f8c0b527e11e4627e81410c8e1e440c2515182ca1cf48a85425841a10a252aca550a45508e27b820d15e5508690a8b08a83f15a47bd479188fa20ac3c841c3827a070a894c50722513fbe7f786948e071d041ce85db0c8613dc381541d8e8214aa568c0b115a1506e012801f01d5506687a8524a80704ec1b18741280648faa0bc17706b1505609d839f23e213ec42488470f2641340c181e519d92bce8de8af2a45b05b42414aef89f647c41cf922c95b350545778ad8a82b04ec09e8bfc95df05045774ad3a82a2b4c5675415827604f45dc54138e4a1cbc1b586bea1a3434487c541186d21afaa07c20d0416286aa06c741174933568278cd4980f014c92f8c0700e918162c98604a817409487d48a1875619d44509234a8131cf427990f8a80f05c4236540585aa427aa01c1e5114d50060fa8358a7ff05949c1511584120e5488a51238e82448a9fec66f0909448e1069122a7f71d0c29553f982ca06129fbc7430a454fd61068cf0a45304f4706433f8fd20cfa891d1232451421e8438d40a7e70fac72c53f18276070a9f7cfd902f14fb6399872f06b20df410053eb8ce20d8434c53e989ee2f728e7d1cf03093e867d08d988ddf1bbc42b53d18aee0f3a992c1ab034a11b2977c17706ad4b364458692a4ef4b343d65221a4ee1ec2079c20f0a563ed407950fb8aee4c920efc6bb27a1071635d85b08387070c0ef81c483171cac39292ee830f062c0f08186946307940df4a2f89f647c487d92208a531cf429449f593ea28bc4f3835f13d128be1b08363145d27d65188b4906ba27d29f3c06304ad4f968138358a7c7016425053e1889a154a3e1c7c31cc54f7e033904aa793018c9e453dd8ae64c143dcc7b90b2d4f6e338921ca7b3019424783e4a7af083433881650e8214ac42487930fd2222c9c1818505fe1a5218ac1410c8a0c529eac7390c861a529e9c67102ca21ea9e8c6b30ad54f3e3a093cd841a14aa9e5c363160d40963e0880b20494f261a38256a78f10c403383e28c0b1cfc30253c5806a34629e1c36116114f062ea8bc2a77f05040c253bd82460b929ddcb0916360d8452d53b987d63d3a9dbc6911f1d4ed65dc8bdd0c862f6a9d9c02501854d369a6852a95a7050456953b18d6612b29d7c6710d314eb61fc80829a23344429546058ce2181434c93ab911621ca9d4ce5b083635aa9d3c095018d4b46968814aa74b191c3228be8a74708440ea53a19632176c5d3539f885a41229cec29926094e6e02e83e2a733188c08b82d2a72f0dc45854663822e198a9cac01d04e54e4e04e82728e2708843894ffb88ea3fea96fc62725bd4b9e17b92e6a5630ee495851f58a3247d28c1c20d230542061069080a29f082c8a74ff9850a3fe27fac5bd1fe933c626e8cf08c93157c324500b8622402a90ec73924394c062af9300a437138490d5245860e4912910c73b2441479639e91e4a327082c8c9489b872e226a712c5011c4914a61c98528a33f083c8cf52bd80764af298ec039263949961419264a2ef035c8bb5149833645228a1c3a12285442627491089d27087c74945278a2a149a9c7c285271d4dc601b9370a47b0e6491e50cb8dce432a43bc21710ed4e460218fd0896304cc2584fad8a3a3eb23b7c4750edd4e3e04485b904c14e3625e8412a71701040ac51e38d0e478a9c4c5790af61cd29c3c62f0636199a9c1c6710679) (ReplayFast.packedGroup 6 0x537e2d280cca5870fc496154d38e7e48dc424884b111621d4349871d0c1553460138412a96b19ec24f547b8b0a1cd2a1dd43b28f552867bc90d51c1d51ee5a48b8b0c8e2ea2a33c593168d514e11082b4a8a3424415a53ab8b2651eca2852498b26179c9d59248a8a31cfca6841478bd245d40a382a09fe700f41158ff30289511e7b884731ec550963168466a843150c2d453aba756182a9ffc1f703ad4f962e0840c8d2f1a5c448884d279d4f8e39f94d2a7bf05dc8f18ff725ae4f929cfc65b0e2105362d1859f0199051e3ff87d681cb03946704003829a000c0a3533f8e864cfa3b7c119022e3baa2b1c5630edd01ce01a8072a017157c805530180724c02455c4dd11554dbe18e907e85b31a0416c535b86c24ffa8a2c5e92289210e01b8842a57b158495e51298dba44a2977c68725dd4b5e2c493dea45716f49cf51d58a3647528cdc21d25ad43060b2919aa113514c84445798e561c942bc90c10e15456602e93e2a183197ca7d4e55a9be4fea714c5b504e91256218936e830708340c1446f892a11ba6d4cd651b5135a64e789d7089a271a6b2cd69051a0a0c1448d649ad338a46b4827f1afd38a61458e548bfb15e42fe4e2787a2478a70ac09f099606b20d4c10f0351362623a8db08353184c0d44d139c4e344a6bbc74326b64fda3b6c58304a506a616081a8844f487c25441a983521db4a8341a9aa0e1cac3928cfb1aee5384113810b0e561c9415e836503521c2c31e84db1b122c3458c8b1b162e296c5848593041a43026c4c4ad1c4d35de113810b057a08541b581a922b2177ca7c950d1a263e2c58c8593163533ee32d870a99f30a1c6c44227aa0e33ec3b6822708760fa439587251c5233e415e81a899f31cbca7b876d021635dc67c8b1716360d94a108a5a9aef042ca7084db0eda1cbca7b94f305d603b439587250bbe35dc70a80530e1653bc18d8e3f219a38cc9cb94509aef0bac6bb8e551ad20a0c6b24e1596322c3c58b8b1b0e7e0af470a8a5b01ae50926bbc28b1aed33ee395872519f638a62bc90450e1533ee3b694f3044e0fa417580ed29e11db63958725288d089e1f683f508760fa411382bd28ce52843b681a98e561c940d4476d86b6042c37682eb01da1cac39294f3022204041b583650e160c6c19384a91a12012c91580870eda33e45848b1714b6485458d476d99f638a46b580750eda1de472a8b09162e296c58880b7226b0594847c209027a423a72ac285051a38ba70acb050bb22cc267dd50319f5089e1f683f508760fa43958725057a519c11381a98b7e51e4a5a81a8844f528408582eb01da1cac39285df29e60444080836b0e160c9c254804b08fe48ac113819f274533e670a8cf89c4f44d471982851add3856142828b1a29344e7658dc504fa39b2113cd092a12089c70a8d13180e37340da8e269c2b36f40da8e14844f36a47438e551a760144113550f8b0210c42fe550d96e62dd48aa8a64aa1708241068a46aa13291c56391551591541e10a909caa0b015483854f38b060854a794e2980a2014c7144e79866a0d041994cfb806e53d47408e791cfa0dc467d55038aba15847bb55018b06412aa7fc5830556412a695c6210c4634aaa7ecd0d1a9211d469f52e5802e4b92732c6210c9d397672e8dd908ea3992a7dc65b0b5d33561048cd48317062c32b90c2a67b1d0c99e54f98e561c9484e93b10e1553de32d8fb6a4573ec491554f38556094c1b2909c99f708ac3d987f904f60e8a67cccfb04fe33e26bbd4f304fe35daa7ac051204144d613f9134a9e70144a7754f19f163a6c7368d5100a2157481054ef8ac24082a76cddb0302391a810c037204208aaa75ce631d8609ec79854e984f63ceaa5ac31b0e1518e631c94b4a9cf00f468654e59e9e4d3c74854e38b7e17f2a70c72b0e4a1c3aa33c43b28cd537e3a19336a94b0824a5251e7a3ce45d27f7c3611fdd53663a194d8a2ab1d0c10691549b5336a4759827d1ca953760948468a9b7006401380caa9b317648aa54d784ba45c2a6ac5d91b89534e9fd8593266d53462c9860a99db06542718ceca86b50d42545107a7ee441c3035435a86a142aa67c74322a94c6609e9318a99b08148d554cb8cb61afaa64c65b0d8106a686681a9213d514e1de83faa2b31cac39294530e151fce8f887f322b14c369868508a98f1d046888c90a98b16f4216840ca9471ccc2df8277294602641005211a70607941bc50838c8213cc06d488da1064844446841d1eb5509e3ff9426a987409c90f424980aa0922306c5010c1940b639c902ca9830d8c51854bf87a21282a5ec03f0189515e27294569dab37cc76a82fb1c8952ee25483faa973220437d54b78282191c23d49698e5625a40c590c2a69b1d04337934ca96b04bc236548585aa52141c453d180aa4f42a59c03f00f952c639e8428a95f0f6c03440f38e8201c48a981e901e54a3e9478076a95b006401380c487ab0f54034528780264a1aa55c0890b7241c2a54c1ef06ad4dfe311937ea94f053c0ea54358e561cbca1a54a5832633528dec4fb2379528e04e9498a943151c2a685fca93f17547c9549d8b020f9aa4dc62f05c9089e01b9021044d3a5602980511d2952662df8276a8a71594a294edb85ee3b6aa4bcf0b1be60bfc76a54519e723944a288d3692d3195c85e469b92d21a6aa4ac5731d29)) (q (ReplayFast.packedGroup 6 0xcc029930324be10940a38fe9081e3a8425e821b01123fe477584550ebd115e11f841b1dd210747778775202a412c129912f009a007c694808108ae3a842e290a50b45115e20d8ee90ed63b9c0399303101a1edc402803307d615c41db82210ab21074777821b050a02242dc93710eaa214c71e861d182e45e42368eeb243e115422b8c1aa2f318741df84bd080e3bac2aa86210ad23bd260bc40f097a3bac90f8455182d020620d8ee9084a051c7f48080a02b0a641518081a71e3a82039c41d1dde106c7748ef1010237b40398e7d0afe18642d685390ace570471e828b10ee1eb43e28821202a104c9c684af0ede55f4775501588363ba400e80a120963a8414c938e8eeb170426184128ed710aca8f40739de21074777841b1dd2405421680731d424c54261861919461dd42d845a387124a5a039cef10c3210747778ef1010237b401c85a31dce022420d8ee900e60a143b5407380aa0edc10c87510ed2440c6948eed038a112476b80ed00e51dae3b784bd22061dac2244777aa2e11b23b5cd29007203b49be80b70eee1dac0398ed7038a3bb280ad2831de1168e778841b1dd210ac94140819de2168c0404631813610bc20740819cfa328c20e8eef08363ba404084c30c62570c3bacfed1dd918c6307842d0881020604084ad1dd9020620e8eef0a121d1404087290d3a1c2a040c41b1dd210747778ca3298a14243a286311dd60eec98a8ea10b720224142850b035e08641df87350b821c149f284131dea10ac00e80270abe188477391790aee11243d580ed01021dd46948033016d18c6a8b92e28b473bc4651841d1dde106c77482210afe168c77584bd25c6531429d95170c6218542d490150a11168e77895650b45572e26193e4ab9313140e4850a8b4715fcae18fcd0d16328c20e8eef08363ba42ab85672b82168c71e8eed03be1ad435184411dae10b41848735257a130c3d9850910da1bb432555c38c3216c2ab2cef10afe088420d8ee9077e328c30e86212b863bd42aa85bd0b825592ae3c013002a4a4c1f155c5897a11b2ae1cef12b83159477a55b985fa0c3c1898dea9be337c417d830d1dc937c670182f51be150ee175943aa5570594955935a8c0b0d84302556383260e640e054c3a98640128bcc7450c1e558a8a4c5390a9219a241dc54908d9206e28f9178884f18cc17441e387fe1b5c0cd91492b7220ec0f1881b084d56fe154904aaa7f125c1f340fb808254fa07ac0f503c603eaadec3ab02ca1e82addc1f5071120ae87c847d1056211aadcd0f9234e12eaadbcfb310961492adac3ed086d56ce36f87c8ab631d34ad7c215076956b61378271004a5662abac74d2ae956ae29b85430cd14e5612982510a824e52ad4c39d2215569e3a68cf29d6b3d0c1428eb4a4230e4c908556f8e9a55baa45c26f0132522aad2c36525dd1cce39587330e4a4e2482255a386d6196c36155a186d219f4362559f8bce1d0c99b94f0ab3b1d0c8b694f0ab3712fc23355998a821524173946ca85350a45a555978c72487a168c11d05a156566e686911b9d4fbe9f78200aad3088c10f8296a41f55a41964d67851a359a5f3d20f17ce176c62455938a8214e42d555918a8e14fc2d554538446514aac7d1e325ae4bbaac6c67d06a9562e8cc81d4ab1335947618e6304fa36e297ad2f5048d445e3579116ab0f025c806550584325412ac2c6af0959560e08782c895e71cf4579558193d227ac16689e6aaff0464abec4752af7188422f51678aba4dc48b392f8a4ef49dc114521186be0b3433886cf242222249ea55798426075a908c7e70fde4842abbc4fb0412036a8c5c0d3231520c641c8830aaeb0dac1da45f98bf21cd2888c2092221550601f9540aae70c7c1c4557186ca055aab7c36919e555ae0d5914108d655aaab6c1ab2ad71ba41c455698a7e1544330479f8a021e7c30655678aca1982ab2cff10b5d5346a688554aac7053439a556180823f5aaafc1fb094155760fb84d8aab71b7426c514183564502370c6e10dca1552aacc019005605527eac0151fa9555e2ea8ce2aaab121c25e938d0a92119aaa9c2a325ad55460248238aa9f011c061554d8532502aaa5c31d1fb9552628d8517011e16ec20255478e9619ec35e5545803e0552aa1d01f1975116628b85190c421162aa0c097005d0f1e28d8519078d116e28b85190232116aa9fc125005d54f63a9925eaa77014c1e455398f8a023413181970ea10b4631382d0aa6f00cc03a55338f5a54caa9ac80d0ea61edca99c85f26e2176495d533f8bca13d499f51b3a7f646cc24255318dea157c2ee414781ae051aa97c04300b601faa96c6530cb24a52a95c67d0e694c560509314aa3f019ca8f55298b46167c2aa55278cf61afa970c01725c1549600c8027018d548e75b8ec107d6348a568c0b315a14fce68c93f31cc15486505807114bd547e2c483e2aa3b1a0c24f551b8a8214e42d755198c660b8aa15c6412855545e31a86310e6954562bf8256aa2718ac3148734aa23081c1d080af038154360a7815101c1477e39e84f30c8e1b3c8ef8522a203035c8804cb5996a0802a84c6790cee1552a7dc74d06d633ca9fec5a7264d44360b393fca07f443481f54df8b42537aa7cc6dd0db21ca42518fb70cb2501c1eb80cca9ef1d241b594caa9e701247e354f18e8648daa77c409086d) (q (ReplayFast.packedGroup 6 0x26ec4d488e7138a146c06a83a90326266c3d191aa93370ef41e0816502ce23164cd921f13991c062eb8700917f22fc90f88c4a63707b41da49dfa66e148a4eed31b13ba1d0c4ef531b8e7e1d044ed52f783420ba2971c21321394b6e47a921f11fd4aae1df83c1263534fe2f294ce91f323f469f88f8a547212c7d991a4a5430a348d2529f87321c02948c5fb077a0efc07484369f2b07d40f781d69e7f0ef41df85ef086d3b367668f3f1d5e09fc7294ecd9d9a3e547384ecd84f60a24766514b84ba452a69fc8d107d2008c00d88b100fa01c469f8d4308e6343269fc3c11a7d47660d191d893b313f427289d89e973dc46a183eb1e95452e8d2914b22e127064e08a68a4f70ef41df80d301aa49ea4e0c3bd078205940b389c09fc703a47f1528387160e14390935319e527064cb921f138149ee4d88fe312ed38fe1878e3ea4330da433e835506a607f40b994ff0e6947560ce814f03ad45e631a8466a05b17549af47ed841a40b43f6935a9cc74ea47314e439c860c3c6f84e439c86377c17c8dd29c870bdc1888e4289931cd42648776a223143c44650638866523a81fc19309f20e5405a9110a02b13ec10490fe9ff31d1425386c49f3713dc2788b8c9dcf05941b092189daf035c2f484289cfb5244a1f4e6b873e530264fc647193d38f618483011e79327e2798af298371d143624c178e1229c2603c65d0ad5207e29c929e825f04bc7fb445f82e2117a3f5c62d08d91f3639787250d891e9ea818e630ab239823b7c6530cb215523b4ce6b0d2239ba3acd3b71f151d563a695a08e132e941b18b468b9f19ec343836c8b9b1d2497d459784e609bc299c5c3071112062c2867b07cd11be29982d288bf19ec24e4455808601ea229c62305a5113e1498c56853b0dc496d82628537469c29141158bb213e49af41118e8640fa040c20f283901fe5868a0700e2296a039c687282d008625e8638801f01cc3f58111004201cc651841d1dde106c774806b001e3bac25e8631025201fc1fd842b081e103404f854908de080203fc129097a5374ae2848b0a92305a007c03302223bc403983e9083a3bbc20d8ee908960eec0078ef505363b9c02981151cfa01fc71e90611bda1dbc14e8ea1043602243ac80111f7e2034040429d8b8a028415190a50eea168a08ac1111de20a6c773841d1dde106c77481151d4217140508fe9214a1dd421285a30532115a08ac1111de208640078ef500d601cc14d83fb1dce00cc2ac83e9193e328404481150c3a0a743b49533254238f483088a91bda060476b429d80a60eec3a9875108aa497a14dc29d00e5045602885730b72022410d83bb006615643848ff910a61e9c3b4885f05361eec3af807500ee16648f9811b01e24aaa007c0730b2e18840888ef1083a3bbc20d8ee9022a003c23a8ded2b9205ac75080a11fd21dd421285a305320a8c22b8e7c82d7014c2b883bb0066156410d80890b72214c3d388050ebe113c92f411580a615c41dd80330ab2106c77484af262a3a8410d80890b72214c3d388050ebe114c92f400f82223bc402985710c420eec019855900e60fa464f8ca108363ba408a8481001e4c0c2128fe91d42086c04485b90e123fe43d38769028e0a6c8ba875f103e046c9ac8074801f18841dd844b0ab22034404880b0f6e21b43ae845f001e1dbc3d38ded0b9e17342dc93711f363a8471e8ed7051e3f4a08ad29124bd044660d807281df159c8314021883a3bbc0f6807307d2328c20d8ee9022203bc00e80210eea045473e805b00ce34a4773816b076e111477683f51de215642b8875500fe1f3471e90150b463a8410983b3043616e485187a722f2142a08ac0730b2e08fc07781f103de01cc1e1811500d11fae08a8d2881df03bc6948073022b0fdc77640ef88363ba40888c07088a10ac7738053076e1094019820300e60fa464f8ca123aa08642bb934f101a1d4c3b1877310be306c778855923e601dca9b859902ca02a4077836126b64aac00887eb022a49ea8eac41b1dd20444603844508563b9c029842500e60fa473e91d504a2095c80a856d0f9a202c1e551d58222301c2228e7d23aa07bc8258587075e0d528eac41b1dd210ac773842500e640543e6880b26063bc460dc3f51dd9301e039816b0b2f3b9c14ec3ed1dd905ae20d8ee900e610e47f48ea10b720224142821b0c323bc42ac85ff0066080c1f48c9f076e15c40298c0727ba165c14d829d10be1d4c3a8953924be4c0c0b591d4980f1864778855900e615c42ff83e9180e217c2cb4c078f8a1d4c040c081260501ce0398eec95a32b44512407f8ab254d4a9993030f8a0202039c41b1dd201cc60d807f003a005460390031a51306e2b985711cfa1dac7734c07894e01cc2ac803308fe301c20d8ee900fe026c04f8ca30856123c97b844280ff01cc2ac8ca3083a3bbc20d8ee900fe39f42b991031a5200cc77684a708fe306c603cee707d6497c603875301da217c951844898371dd4215848d2926110430d873488af4c0c7f0930480ff106c774876b1dce1074777877500e6328c03f85412146104430d8425089203b40878d2907d6014c981880d0ee654da03fc07308363ba43b58ee7047e115c3e687c50f5a1d54694805b021e54bc03f8e3d0082405c6f6830d1db9305e85282008eab202c2b883b70ab21074777841b1dd2) (ReplayFast.packedGroup 6 0x461245dc3bf0b6644a409f84db117622fc6bb85e5125922fe1df89bb13aa0ffc7ad48bb92a21cfc0f19291117635dc30489a912fa21bc8c292f920a6096c83a88c891774a442f38912915716cc09f81e3014a136c014801b2a5e042c14880c5230a26a422288c1233e4a444b945b3926625442a7853d0cc216cc32085d51ef516ce09f81e3077e0f044d791410a1104fe49989510a9e14f41df813f0cc222340c388d11ee617644b78291077a0f04499818712ee078c4d7947d089a274490f854f005a0efc2d981a124020e14394872127ba0b9425089bf03de0ffcadc93531e3916ce1df95cf1119061e45d84fd117e241a09fd5b3255624cc0f189a709ca25dc388863d077e223449981e32556269c27289510e7e0ef41e0844d134a25d41d586710b6617642e989631156460414a84a10f86057c47083610d2a224444487950fce0cf496f813f006e061a2d9c3bf0b663e0a4bbc3c11ec116ce28b84b307fe268c94885b312e525d61de83c1134a487c4c949718e521c3246dc4f109ca2752468c641293d230e4e680290a96461416182728b67179c2d941e39266230c2a7853d03c619844a8864109fa3dd44a888c311a20dbc016854f05d2190429e81e30cc2144c46d853d077e23ec81a81d30665236e0f188c312a219042a7853d0cc2236a47dcf7b1eba106c6dd48db9e660e4c48c48d1877a0f0490f88c312a219042a7853d03c619842548f6e918f0d84a3148c5a43e12a44ef48c383c6256245fc4db23b2276245ec7410a4522ee28184ff139122ae1df885da6423cc23d1c3951b51078e0f187a312a225143a082c1207e243a0f1c1e307823eb447747a383c64aac26d93b7031a0f047d683a912a21e8c48188b10e82083c87c885111f6234428a83bd07824204ade92da8f47078c95584db276e07dc1b7895110ba1d044ee8f3f0f4521761e081e31f5a217495584db276e07dc0f686dd0a3a0dbc4a883bd077e1d241da835b215e22bca1a84370e6a1e8c3368d0b1092222ca3b86948f47232405887a290bb078c95584db276e07dc0c683a912a22714461927b0e8227047f241e383c60b1c4a2895103c62734161890f122622e441cc20f010202cc8d4471f887212b44ef46d3889a48b20f1c1e312a20ef41e0896512ea4a4436989c713b6275c4bf88cb115614540cd80d3041e273c040921f10a22674ade88e88da725944ba929113ba0ea44a886d30a2e1b5c45e88c5138a25f4ae088c90e3e217427280d31f6621d441c86092262106c45d80f6917b066c36b8517252227741d48951077a0efc26f852310a2213445f885b0bbe179c21b8977117a033c455820f12e256f446d48bf8cde19c44b88765117d1b4e1d48951077a0efc1e089c313aa25ec4d888c709e2145429180d32b3e179c107919f108a212c9af905310ae3ecc20d829f0da603e47a2816b1ea52596212844483c73f344ba89cd03c617942f4897e83c727740f189c313aa275c27893f7109621d4160919512c926c61de83c10cde19c44e541e39362137c0f149b1875225444629457138925d64ee83a912a226c44dd89bd136a145445584dd0dae25e42918671109a216c2f389cd12e93f3621d8fcca5f34a44ae681a928393f362568fcc89a30efc1e084d9262213427edcfdb25f14a0e10981a12505575e059915ca7bb0ef41df83c10e521cac9ee55cd877a0efcae650f3a1e6149a47dc0d501a623ec94888f0a4931cfc92453f187364fc2aeac205041622c2acec20f2b39574e2f393e2a1b31d3c67948c5877a0f043378671118923961df83c111c926ce1cc90d8932b20a492c4979877a0f044ca921f136522fe1de83c1117d114e338935b08a61a524b8c3bd078225c490f8978aba30e141c381ed0e420ed24e5c9cb243e2662a5cd4b9108d573e014801b257d573606f8436ab8b41d412d8296ab8317942f389bb252225f2addc0b1233d56e61ad83b4ab4319f4360557d83f21cd2ab2c28b1ca1054e1938152aabf0f047058f6908e63d7aaadc67d06a53f061b882d31f82235aa9cc1a107093fce08c8ff288c3146428b8460aa6f0c3c1868e22aa6b3db47aa841b1b6553267b48f55083236ca76cced905fa3c8aa3fc73d28fd277e4ef8fcd821e22ba4efd0af115f22bc29e8545077a277c7e69086a9530b541a983510e5256ea4efc8af125125ae39487210d81259e3a294c892b7144c44648e7a9520ed2457c3bd07f618644a488af128922ee10588e6915f0ef41fd858d0c3254d445d874312b653c4295820d058222ba4adc743077a0fec2c686192a6a22ec4258fb310ea182c30385df0bce17944ad843b057225d24adc3bd077e11149488437117a033c10780f708363d5245dc9cd0a7a152c4b5854f0a8a0efc4ad85e71176042c4b3888d0e86136c4ef48bb92b614f42a5896b0a9e151445d959f12cd09262bb8248aa6b09e4a9783bd07f6006c7e88d130052152ca99c9cd04e554be014801b2035540e86f8f6ea9ff1ca438554c187560eb44b8543f8bce5362a0ec211005a00a42a5801b230a09cc05f815921d5505e26f8818a7bb557c21b53b7877e0f04aad53a981a64d6610780f6a3ef083c8fb90f8a66f179c6bb510989f6082439e9109234e43e24e6c2bd139937c6adc8df0a5ef4bdc0ea51ab8692095a4e6d29113370afc22248e591ca450447047a3840e))))) (q (q (q (ReplayFast.packedGroup 6 0x36a245cc73d0a5515d635d8f2a84bf097c2ba48b1844a088c48583a1072e248ca9c88ea915f52b414b483192220af441848aba9f6089410f836b2ab20caa44fc89f12ba260c1cb898c913f227c1c9839d12c1227e4b6838f135920c648888311335223e8d6888e912707ec15a483181d217eca2948159062224a3fdcf411ca60bf4770435386a60d4439180228dfb1cec2eb86fc8fb718642d547018e761c021c6c1ab071917d62fa82b48e3f0d9467946d38e521c8c98d83888d571d049d745b38ce205943c987e9111606149ad8695026648c22a7c487224d152e1c483850a8b170c62b453d8d3e1aac39a44e9812e227a268c5730aba166225ac6790b15120e0f893fe88a7006c37186e72a5111466958d2f0c4e352a21fc5772a0910f6274850109ea31021c6c22504461ba41c643c189b2134c36e8512877f12b48f143bd9a6a0fac79742d18e864532162c20f0f0904fe3a1924080530fac786401b827e00a400d88d9124224cc4a28165041a13c4a0c8141027a2464a7d88ee83831d2c9454029827e0da4014407d8cea1b4a00dc8d900360d6cad8813e803742bc00d88ae805b1d14a65401b86b6006c014c13f0e9a27340e0402383de0ed200dc35b027e2734ad3802d003604fc25195d5124a22e449c8933128a248448988ef0a32034c0c984f52b7a4d4200dc2c5005200b42a589cd04ee008c00d807d124a22e44948913121e01c412e8d22858b273416188b91252244c4a4820b00e2034c07c8fb3109653c44a241e38baa35da016c35b027e27343a683b5042a078c01688b901a6244a0f1c13f0e9a07061da81ef21c2069a016c35b139a078c09f874d19e600b447e94c1132e05944a283c1077e45044ac947f1279069e33e8356805b0d6c0f183c1077e4504016801b02aa0b140e0850d245200b400d815503c60f041df91410a1a557c09f874d076a085410189cd120e23c44808903034e22c4a0484a31092211447f883320a611340b384830e3a19d431288f5047e52a2162c02d003605541ad81e307820efc8a0854f0a7a0ef433482c5243e0b440a0843d120e240447f8647089a386a21ec02d003605542a7853d0cd225642878e2485a3263c4798989130e44244c542c58a9e0d6c0f1853d0cd200b400d8155139a008c2a283c105ca096474582c506ba0ce4479813d1bd90b162a7835b03c614f433489a111ea2604323839f1e65078e09f874d139a153c01686df076a07b40f7838913be4384385869f0cb64dca0e0c1c109ba13d448041c1920613a44ea41a7805a006c0aa88f8830f19c4463413f9266061c0d3893303c625442a7853d077e0f0409f866105a214248a089af0c823d7209fc1a7027e24cc0f189510a9e14f41df81c10cce3d7432284b3130907060e081e3027e069c1628951096626a421e88bd1346211440b82bb22ea25ca0e0c1e3126604fc0d382c505a207043a392fb12c507061df83c104f23d4c7ae84751c0e07046d78f27077e0a347ad42d1877e3d5a162c1a7077e3d5c31e82eb0dda069c49981e312a20efc1e08f531eb63c9c162843f1b5e114c45e8849105a11f408c81b500720e943fa87fb0ff21f643c687b3028a405c2288e5b05a20c7c007445383c614f41df83c113524504464850a887f069c09f81e312a20efc1e080a5083e205442588bd13524504461850a858b0efc13c828d2a5e36ba0e0c1d32895069e49981a7030f136c46d92ab030d069e0f183bf0782114c8a089a9087e10f44d183c1077e45040f18fad11ee08249db818d0dba25443a0852310963ecc4238813209a04fc0d382c5038202c446041c1858a12d20d3c3c1077e450447b80230036258c0d3944b016a36042118283038110fe4a881e307820efc229914113521d04291884b1f66211c440813f1266153c29e866109a226bc36486411ede1bec256841b087210fc4d184b5a34a230221ec13f087a4a440f18951118225cc41c82c312c512ce3a392fa88a704fc0f1871f08a6238c1ff88e488a7254409f871f08a624cc22884b307fe4f844bc44b3877a0f04462899888a727541ff89ba88a325441b08671027e17fc49981e3077a0f043a08523242a4f5ca17884900d604dc3f4888b115e114c9f58695095a1f6c2ad847507d21d5c95d8f46827f24cc0f18951077a0efc1e0813f135645044eb851709ca27744ed85b31ad2487c4ce83ab0ce2148c422885108a212cc25a83ff10ae26f42ef95cd086e232c06788e9041e56f2228c951126604fc4ee89db07820efc0f189ab228216cc6b489d709ca148c42487e9077a487c4ce845111563d5a2d9c13f077a0f042d989cf243e26744ed89dd08a224cc1df81e3135645044eb84e512a2148c42487e91ec222ae28491fd05964d6c47445b3827e276c4a8855311d1114609f89db027e0f041df81e3135645044eb8905126613944a8802900361d04685850b108a205c4e6897f22ee26f422880c5119602c46da4451926604fc1e083bf03c626ac8a089d709ca10ec2568f68827f0efc1e0813f08a2142c8a081e3124911461df88ab2a6a16cc09f84db1266078c014854b077a0f0489488bb117e4a4446882771352269c7e68973089223048cf959f07ee106c7a98eb91a7a3d14228816a91a316cc29e88c9a3fa1b7c3a492e3270e1c2a45fc8bb0bb216cc0f180290a96111416089632a66) (ReplayFast.packedGroup 6 0xd5c4e389c9939232341828c8493930c241808cc8938f0d6c7d38c4319020bb464249c598f200d462749c39386325c639830118e9270e6418c6d060632124e0c10f275926fe9b28cc905ea32a24dec57f0b5926ee07784b0871b0dc41c649b58b262b2a4d8d061190526be0099544935b1d0c30449ab8d5e26a61fa90c6934f1aec25444e197ba13845eb49a589e613745f049a382ce49024d0c013259514862908ce5082e33424cfc291274d148628e852120b2339420e8c62933b11b431686d90e19266639e9152932f19d491646d386ca1b4ca4283550e42008a4c9c74d004656324c8c36b2a0d263e00a9050931b00fc8df498b8cba19542aa4989a5ae478a4c3c6230abe1bd42dc864f10fa1f143ec829c930b3f6c92f4499893205c424d41498aca1ac40a44983815e40e24c0c5e7125925fe39d85d5249925f63a1860a92f7104c21b497981a625024bbc4f92b7525d6337836327a925ce0b281670b3925be826951092db1594334496980ca4da24b1c5a50b4215524b0c0b12085257e0d586e923c211ac1c4495d8142171413949558e8a41024a8c4130b821c3a49ac6bf07ea129a355c9350d562e3a49bce5705fe38ea355c6ab172124d6109874903463eb4283918e8d571aac1068a6a8d57137c355877f109241bc5c982c712a2285a355c6ab25c60d6c3c989350e822e541b48a6b16a62e0c0b293be926b137c87c88471096204c7d9887512aa285c4a88b93126a2cac15b8b13016617642114935926a24dc3b2916d02d22d8a4aac2c705820af45c98b13232e2caa355d2e306b6084c3a486ed035e2d0438f957514d62d4c5ca81650ce22e44106874112ba2e4c9fd920724821e8c4248845006a0c5c192888b106e47f486e89550d561a545b18b8f0b22066c36b8ffb09712576109957517222e5416382c3057e285c589883916552566073802e92ab136c26f870d0dba2e3a4a8c2c3057e2c4caeb8b2a929b083c84149498e8a33ea4a3c4e116e1251606080bb11e5250610790f0893312648f1867f05c924f695983ca8a8f151c2bf857d00d200ba49dc6dd0e1524e60499486822b082408a49338e5e1c9435f492d89ee40b22ced0250491166e92b93448a5b1674296859a8b031604a3d48159fc243ea3b7c81500f9006e00d876e81f7006c07d492b80365502370c01b0dc124a600d958a817b006c05e492580364662491c01b29bd248600d94f8829b006c0a6491d8036542248cc01b2a19244e00d91469223006ca96490f803654a20c5c01b0315241e00d8968920b006c94a49038036406206cc01b01b1240600d922691ff006c84648fd8036470247cc01b218509ae00d826a8e27006c38948f7803641aa0eec01b03b9033600d80cc91eb006c7d748f380363ec2017c01b005d155600d855491e3106c74448ef87e616b2112c22504420d9caad48eb89f64ce2474c1170c46466a45dc2091175239639d91a28e030e5c38048e38e9a48622c2c5852a7d238631a959a91b7010c11c40e180360a6441880e091b30eac9e948d1841a2b4a462c20921a122ee39e91bc916b0814a2648b184125052457c73d284522ae106940291430874860460d840a183244fc39f146120d639e8aee8a9b1464450431586c60c5229fc3a1145d0f5613d92e686f7086c9584379875647d219dc741106909060ce94a68057039c1ea40278446009c29f8279043e0de2013c90b058622bc07688bb0a7e20c4112821f0442088c4a380270056097473b8e9f1c5e09041668915115656444a68eb10aba164c810810f1a4100ae45782c11215009e45782c1117620c4013825d1215009e013833b0e92247438f853f0056006448a815906f514fe458810b003622d411282230676433444f8961118a0dc42a6853f004e22c410885510a8e230428394d11b023b0c465c41b1d71231611288c511933bcc463c00f1b1d231608588b0913f2314458821f0bb2042c44f827b050235ca462c947058e22c2460c1d91f46223245ac027116202fcab448b1916a0cec01392e306b622bc3a39041058622ec41883ad01a6242c49d825d071e145c0cd89150e3e235448e820b02ca07ac3b087d70f1e45c48c9892b0872249a457c8bb128e22d4013833b0e924104418893b0eca2502162c74305891e8e9e784ef86c216cc424437b844a087c1118e9f116238ba013c8eb004e22d41bd8223043e13ba1bdc22504460cec866821f29b6248c3d1890a804f009c00c80ed117622bc061890b106209741bd48af8446087c07688ae917f082483748bb844a088c19d90cd124522c617d8de2913f087c1118cf91c6d0dee1118395016a35fa1bccda90216549212fc37904be0dea277c10b052d0e36313927525bd0cee45d82c11216231c45d82c1067625542eb88b1117d0cee44f88c711760b044aa822504460e1c3649539071a20c42f3873b0bae22c441883ad044a08846628e871dc60cec49d88eb10ae13bc44b91ee913f227c462891c913f231c45d82c1113e267c4af88c10bae22fa44fc8bb0582242c4aa88bb0582231c112821f0bae22fc44f88ab06ca483a45fc831044622fc75948c791760b1c4a348c5844a08841118387070a1ca4a0048c38426464245dc8bb05862504418821f044622d44a3895509ee4e148cf48c1933e0e5c4c848bf84ba248a45dc90b2a4a255410f82231162)) (q (ReplayFast.packedGroup 6 0x1946364cfb9e0a3ce43488f3c99f310ac82b4aa99552052a677cf772772351a674c91d0d7d27f605a80b313f90ef61de8f248e1b1c34394858b0199339624883fa805b2524394802c8a9702542a5826e8187024c0614ce1830234ea66ec53704ad33662c391aa995332a46d34cd183023882666c093288533261e0850a94a706045294cc78e8a1c2a662c257124a23d40fe4cbf96760e745bc4cbd8e521c8435f4cb983a2072c0fe4cb58d8e40ac2844cb39e160c4c6f942df85be1552657c9bf0aa932ae1858e5699531a446d54ca5938a031a651c097018d327608380fd03f916a69a282e302de16a220ac6e10829326e2f491e8992f23cc2504c8d813e07f2645c12702f116a60d383570af616a2644c8f3093532162da885299070c4c79e4c818c660b9220ac5c108291336266957c89af1b8426b4c7f870609da63cc6dd0359114e229820098eb0a24639c2871b8931c671a8d71050a39c2636c497237531ae8f391f098cb4ca431c49379be224dc6eb4c63880e1b94aae84368da70b543694c5d8402039424a4c5581c20ad2629c2a312b9313e1f6854e80c7018c02f81fc80ef014c1f580769897156c7dd4077830200d403b407980b201e4621c057110d30961be81fc98231acc29b866697c34bbc2354bdd808649ca331c2ff0cc52f5e0128158973b071c0fe4b8f9c1a38242388e1296e302740fe4b638cfa5042577c6cf073255da569c21321d528c65188bd10baa2f52518c5d90bb63092517c411081e170426a49df8cf6128c36249dd87e20fdc24f4969a9da346a314c66112d218a4315c62b11a525a6a10866081cb03944b449db81ca46fa4c6c0e51319160607285808a7b039429e49d981ca54624ebc0e51cf9132607284c88eef03943bb49d581ca4fba4e8c0e51fd9273e072948a884f039421345f981ca17e24e4c0e529b9271e0729348938b0394a4849c381ca545a4dfc0e52a2526ee072952a936303949c448d381ca234a363c0e50d8d18ce072863293570394901412981ca04a247ec0e511f924d6072918c91ef03948b9489581ca41e2159c0e50565221e072900e90030394443473581ca428a389c0e50e251cc607290688e5b039447b472781ca3fc2290c0e5205d147e0728fd88403039439a41fd81ca08020fcc0e512d20f8a072ccd926ba03920f9c5430a7616b2072cc4f03f23364072835b0e4e147c39889352151039666c80e5026614844d5934718c50396072851f07d2129c66c40e583e607e466c8c791356060407241f383e632220fcc1f3191207e401b8cd9195e07f43968ce1199a42a4400936c83f307e44d88133112926c60fc8c4b19b232bc396934683f307cc66c81f919c233340fe851f0a42271464484a7095220061f4868b22d114862908b9d19b907e61fa81f88e5b1aec85445958f5e1d5c95d451d85460a5a223c53b0b550f3601b916883f3186422340e583fa338407283cd108507ce9ba89bb0e5a14743968595100226ec0fe81f303f20c940ea8c63182232f24d3c29504692256290932f19b91cb60238cb10e5a1c9c385852121ca33722cdc3f50b6114760f981f903aa14722cac59503e626ec0fc8567206a0754192851d8a42337439687270a3a32ca2cac5671376148466e872d0e4e07cc0fc851d02ba08ec02381d50b2a1ac4659459583e607e40ea852119ba1cb4393851d19660b0c2d584b18a86199a1e6c895137d07f64d3859b03fa12c4175852119ba0f342ca934718f2314c652946f18c90f362cd83cd03fa147c9958c8a934f166c2b281fd0d6212c49c38c531949166e1e6859b191a33241868cef096232a463f812303fa0bac2908cdd24c642a463586bb268d166e0fe851f0b3626c44d38cbe937f00dc0288076936312c464e83cd190a0c4c63a812305d6148466e934724c631722cdc3cd09620bac2908cdd061e0c446408c6d0246166c9a3926318a9166e1e6830f03fa147c4d38c8a879b0f342588ca2879b1cb40fc89b107160f3467482eb0ad2166a4d8c3cd05d633a42b4828f046d26a61498234879b0f341888cbc879b07f44dd8c7883fb0f3417581fd197232ac1878311190631cc85d880083ff009413a41fd879a12c464d81fd0e6207fc072823f06ae3e9c4e183cd0962326c31782eb0e6207f40ff80e5047e0d5c172801705c615a44d48fbc83ff0f340ff81fd03e607e44d58cb493531cb40fc8cc689630f3417589bf05f20bdc17a84b1135226c463944b198fe32344e384b09353272435889a91392159435882cb03fa1cc4645815d06da0d641618d389393148466e880118f24d1c6348c54937f0f344df82ff195633246298cbe937f0b2c4df49c7997203bc64649bf879a32ac63a89c7137e32140778800938f0bac4e38c750a4233749a38c6918b9271e1e68cab05d61f6e3588565235e150c3ed43cd879a272483089c705e20bb463a49c785d60f344e385670476005c4e4872d03f208dc147838b268a418464e830318e127261e682eb138e27241858305217631d24e6c013209527261e689c705d642ec63f83031991271e1e6880106160c0c4e380e51991271e1e6880106060c2c66483cd10020bc418182eb047e0d6c64e85690e6207f41ab872d03f218bc17282e3002e499a1e6c9c9138e03944d583cd1915271e1ad89c71385272e2b29342938f0d6c39881fd047e) (q (ReplayFast.packedGroup 6 0x31cc9c38c74a1ff0e5c87f53898082073c0e489daa70f0a34ab24e438d7a270c4b149379c8624da9c2c7430e7630da9bbd3771b6a06e46af5377837606d470652ad83ea4ab29bac03f131e031a9b9c6e109a93d5e3978f56a6db2d2459b836114bd4da6acb84a8a1af0f5c0664f678a3e05625c7d0d7171e11dc7b3536394de4d8c523536596760d8c532536394be298c2948a74a6bb357c708841b1c0d10366d3840ca6a71334901412b8256049c0fe53519692519c59d53499b4e104a5adc35d16b54d1e58d93cb14b516f62de85c10e62564a99cc7450d7d42ae8558e0ea65f010c85991210ad21b0a8dec7492379369e2de8da6a6571b7c3a48200a64312f423445f9842243aa159c5f927920aca98cc15726314c6e38292baa5f326ec75852f7804e1cb297ac5c30b7e1ab2478c8f11af14a4e215929327354bb6ab693149b8337040da8e1ca5cf426ca8152e58a0e076a260c4c108d94ad61be92b505d14b7e25490050042487a96dc5410a7216b2965c1a1241d4aee39487210d794ace98a956d252d18ee397872b0c762412223c543088d45562f39154936b26d456448bb95922e9c5cf88bb16cd42ae7bc84771ee1397e3e887348d031a044894e5b9fee18e44c44d6b802e42aa20cce5b1cbe10646b552b185aa0e1a956c1ef03a9114e3a5845280f3007403c498785f2261a955c20d277d24a60138928a53317649e0523189f248c2490c92312412b560248ad4810b0a4c0424fb18e7e3ec271ac2931c69113e149844e98c717cc63142678c5e099a4c9c3691325052618d81489b4b18dc6d2458580ca161294ac0270aa94a462c38200a3a714648e9528b84324bd23cfc2050f3d23463a088d0a3bf0e4c8ef527b8d0e4f7a480d45d1201241e0138906a41348249188aeca4eb0c341878dfa85bf03ac0fe41a5834a0b7a705cf691ede11dc7054e41861e0be4720526f86aa517447a4f6788e63d9a933c54124c700748254913a8ba244a16fc02705be0e2a92bc02701b148c627f8503186d0bee9b18dff1ca20bec76f522d8e2248a649d850aa44f2d145d1839f158d4876a4c801d29110b7e13482df07114866479849ca1fb13dc87e5215829a42f2907c09d04ed435e7ba90d7171d480e0948776a1fb1cf487e943ca3eb1cf4a5c90f88037200400d410d94b62c6c58b9123161103fe08680ff03f9206e40d820091770e6445d51ef8e8e1c3a841c25321060942207c09f081d479e29082e8a3c3018c82551d9a31e2f6205ec175017947064d58274a37f26fc8d751bd8dba08028ddc4f7150d46b60a78151005d46ae23a8f28a353191458851a382822c428cdc62f11f146662f585ed131624ca8cbc73504a5465603992d7243d464e3a586110d4a114a8c8c4c30a1126264c48072a31f13c49f4518d89ce2f7a6c2c28704f636128b9c1f5014623d2757c92513a93a9627b8ea49b4b0e0409582e884fb3abc6d2827d1ca5454e6b881fca28f11b490f5131a5ee0cca87dc51f02a9438687090f189f213c456150e1972e13b45634ea58a062b1a6b7c6830b150f5e34183d69a43009c00d870a9a3b348468e4af989ba2be23dcc5730f7247ca690d0e11a4d345e7528e4504fe3c221dfc3bf095534566908d150506345a690c27f0512348263acd6f18ea368a4e6c2371f8e14dc4e64d7d9afa0a0c6cb50e58a6e150c33050e184f634ea86ec49121a30d2c0bc50c7a9d23b2a753cea704f63c22861c5c304e13a0e02980511d0533fe690828519fd10fe1db843ea183170c1004c739e7631cc73650bb850e367a857c2890516365a854d08d1b41428e97695c70471423620d8f26a10b0a341418d809b0f0a341418d86a10714dc9565079a0f20a341408ea6a0f33c241428ea4a0e33a2ca91828519dd41ae285893b0a2541a611b8fc720a314e400a8410a08b1034937840ea0873a2c677828d077940fea8f83df26ee48e281cc0732a3e478a817cb4b14ea0d8c5d44c2582ee3094802502da7e633bc1458e8aa04b01a44925021937e18cc19950198cf605e280bc20b1401403e1b08a0c9fe3287c0388b769fdb1a041ac4fe1813a09d27edc6e70dc6258a7ecc9b120893f365b286cf17453eee2b390328d331cfc34c4fb18e821ce46224faf937e199a7c1d50314d13d8604b84369273011449c4f5d8e5e1c94360412f825e401273ec57d2a39148610085211cf93d5e3948f56817b02e405e4f578b8e1a027a9ca0d06ba278a6b8c01d1ae13d1e4e1909a8c8708343214dc39b861a446e34b638e9a2d8a7a0c9bf0cce14dc3444f3f80c6094278ed29905c93c3634082009e170d9c4c586be9e0b1d144dd4cdd9f8e08dc0098cdc9dc34b946ab4eb18e6a095a745cdad1b6e0fac6804e898692080224cd02909313a1e029857120e104c6098802e9cfb1b8c2aa481b90361a0c2aa4e778a9209d271bd527094d0f5e1eb858a993f083464f494d841e253438c921c9c6b011c9d34e25803624ca4c2c691130933466688d509c37421468144638dc2118a61cc9c3186b04a484d4af1986a30e427d8af095fb2c0c2798afc8d0b16041f146818d0a1a042aa4df184ea15241744da78b8208020c1c183279935fe29c905e8d5b1a8435682009ae711dc7b94d71804a05e26b4c6330cd5352e24881789a5f1a9c35c8200889f113c29c90329a57009c066894898db) (ReplayFast.packedGroup 6 0x5748034771812a1da6153948c81b729bc5388a750bae20d406d46c1803616842d385a50b1a242c5838b1714b62c6410687691d4a1d3433e86c110be1d3433e86c10c7a2c1c58e87711396238a3b8c90b0b4216943648fdb0dc22c2c58a839328c11da658b8a5b0036169c58c8b07121616842d2815d0b1a391c3b4869d0ee2217e971872d12222c4455a933f161d1dc658e889f2b4e2ad23b4cb0712d63d747918ed9062637dc091874d13763202315ce33050639421e2c5a10b4a01f2123c72b11c618bc47f95b1059107ce031912c82db44b400f9598829b268c5fd407d8d521a74438401b8036251c00d8b071e223a943aa815d2b622a6200dc14d09b6006c03e8b49168a2cec52f8741041a43e44258fb303e60b1c0b641f394be2d141068b3b169216c45a393511a9e4f8c03885e727de282a03ec01b00fa053426d8f1127a607cc1638ff114e629bc4f18741246e211c42588811f661c0c81792e3148e0e6c0578cd503ce4d620f9c01b1e224d9403e85b103e629cc53885931f1a0c24185876929e6387a0f9c01b0b6201f478893d326ca0d8c7f88b5b03e63f1c11b82bd210e004c29b958f07c907ce7888e3d00fb006c0a684db00fa2d245a28b3b14be08347888527078a212c1638fb302db282c15f80711f562c7a03ec01b048e217c788401b829a006c4b586c30b1a01f45a2816d0c322d1a0b6c4db220e175c6638b4a81b733cc523407d80361b0c0ae8e3d1e21006e06d814d09b646dc00d8b4514be083403e82c7141601c429282bf10962c7c7d98faa80fb297cad88a0b00e218ac68d401b9e22036c00d91b7029a136c0f98a6f0e9a1d543628a610cf629ac03e8a71058e278c107816d0a4901f646a807d2b62278a0f9c1f3058e33c497185a9819231ca0f9c35d27be1d545ac95b1141a1d0c8a780a518e5006e06d814d09b6163400d8b4514be265c50582c7168e1764883401b8d3a036c00d8f1081b73c443a681f30eaa19f406d86c083e74f0459d40db9e22053431e8565124e2cec5328b7306ba08345a781f30b3e16a438280da829b05343b88947a68e4f746994771829a2b3c3b88947078a0b1c15f896d172b2c7c5a48b451072282a4b6cacf029a251c3b8885f878a0afc42f8a7314de0b1c4f1883914b9217e16391b71fe24ffa1e2c63d078a2d245a28a5f26a22d1c3a0820d279a4f8c424871d25990f1631e885f12da29cc5378a7106be164ca698a61078a278a4b6c63d06c61c245ad8ba10d0e4bbc8f1812f200a08349e3934527f6211c425888110ea1bf4995902e90bf217c5398a6f14e229ac2c994d32492278c15e8a5c90bf0d8c3848ba1172a08343a1816727f6211c425888110ea1bf4817874925c62b2c09d81832b5e3fc23b8c14d048f4d947884075806e1344028857310be21947e18771048e567403a4947928e2b3a0a6c14d1e21251e8db900690e31cb44df896c878b0af4ac7414d959e18f4ad88027078a28445868b3b14ca2dcc107835d169e1d542b281f30b3e16a40a680db96f232fc06d45a98aca1c9c8cd88e281b71b24370894701b507ce2b2858d167618f4a3881f30b5a2dd4393857f0d92556c43885a90dbe2de21e2d5b1159e46dc1e28b07168a297c50580711a36265c83e862b0e961c3c9e5462b80e218aa4cbc071160e46dc68d86190c572d1c3a18d510516453a1e2d5b1004e2b3c8db862b0f9a41f49dc903114de278c03e8a710e964c9c4dd867b14c229ac1e28a7525c6291c05780c91b650f164f1820f0e7a14ac0b6c849106644ec1e1908680fb083c83e87cd0c7a53c44248847109620cc44088750dfa29d460d86591e0a19b433d891d14d2298453583c5132e05b48d9807d14ce112c1e18c6314d91bf61ce86fd22d540c683e87cd06ba4f7c98c8cf18e9a1d543628f530cf601c49df83071a3518aead88acf236e18ac54cc07f27fd18ae567869d003756c4013862b14de278c00d8a69041e1a742b2947103e616b453887270cd215fc2be94f10dbe1b742d4884514c629b4a03955b0fde0e3c6789031153150062eb8606a7ff346c1808d368c571a7401391b727fe006e2cf801b0aca18ac33453ff8aca51c40f985ad0e4e19a42bf86df0b524abcaad80711ea54fbe15e8b1e8a7f0b1c538853f2b4e291a98cc35d1e0a2d44971931915754fa642394cf11021bf638d86fc90e30e742eb86fd10e2181a9f0c10b18e54f7e3aa8b56a7bb01fc58d8b0d058e29242d88f1ea7af179ca674ff186c63fc29e9cd5306120c2c68d94f31a1d4d969b28b76a7972d145058b4b1676297c39e8071229e346c1458d50a78329941ae8b4ea77f0d740388b5d16ae2d4c39e816703054ee63a689bb276f2c1c752ca5b06ba2c22722ce4506ba48ba722cb590bae2d7206ec0dd286d38f671e8e51060a39ba659ccb31c892b3e5678ea5019233cc3a78448a75b04ac1735387ab62569c0644ea582162b3e7528acf2b624e1a9d3cd971c8a0a2c78453a18bb24e829c3cea5159e0b1c6399386a73713dc6bb53878b62532458684410856421a752cfc702ba012436181db0e223c448178ea51ed12b3e9c3939b05921d3c6798c7300fe340c6a68d531a6e06ec1828acea7370afc224538798e601fc69950e7a1ce076a57cc10326e910f621e84f315f13d267ed83869d1b54d47f4829698eb3d249a78e8c98e7)))) (q (q (ReplayFast.packedGroup 6 0x11c8594997a44208a24becb190baa2c724b3c0b5016627fa375c5c30dd522d639a91e08d8b04ac17244859bc635741428e00803731b421b40078036265c0038693162e12145888a5b0eaa53ec5848ab502ca22d4ad8807e890b296c3618b11041a196c58e9409109220cc3aa874d16121b144ef81650cda2c4ca2c84848d27154c003899700362c5c52d8b19163614543a18693161a164c9e68f1f1a9e21149e1807f0da6541c15e8b0b163a2c14ac785e728d22c4a349c997162e296c106855316321d0c28a801b1e224f0c3698b0b0d26541c15e8b1d160a563c2f38b130cde492c8ce48a58bf63f8c07494508d27265c58b85531632281ca7888491066296c00383fb0786443422283d11625154e163801b000e154c361865b132e0afca7d8b17140e2c745828ab501a647e2303cb17140e2ad458e8b0b227247c22abc0d321a5154e3a78cf3057e0b1c4cb8b1714b6281ca078b1b160a2ad4069810d858e281c9e7884b016244fa003c0070c3216c44cb801b163204347b640078b1a265c00d80070b4e2c5c52d8b190e860834295884b10ea181c086c5d50a7e2c72003c10d07d216344cb801b114a242c30c8d390aae2c6c4848b17121a296c5898b19279e1d042a9820d02ce19bc424884b2366222c43a869312fa18842f285e30bc2179c42a893d1f7e001c02982611a49229608689970b1a006c58d8b1714b62c4c10686192b262c641f793fb269a212c9e188750da625f42ef85e50bce2c3c5828fe321222292086c10d003619ec4b389970b4e163458b8a5b16322c7410693fb109621d42ea8606821b265c5bf823f07de478c0864c17a6a607f25bfc58d132e4bbc58d8b1714b62c243a0820d278634449d74b5b9362155259ec0b5016627e2579d2e325b9265e4cb8f6c939754d44ae8968932f272c4cb8db295bb29cc53789e3148e299c04080af2545272e0858f6d1396032497193a0959f1044a9a49478bf6251a54cd4fb0191272e48a8db31eda265e1468f2a92db0b1c064496992d225b476582811e7525b614682851d5925a66c18dc50506368a315c62b218e0a2413f8eac8c5718ac736494781d20ad2493d1610aa92456163861b19e60322485c2a312161b4c138926704dd242e151939491c708042c0868891ab15a481948af85060a24716488792c61c9e2df85c30e4d217e5f092788f5f41e46be8d9e8ca33a9c725412f825e4e9c85d8e4a8c9b04ac174453f92ce1d1432d94fe89a34ca4900850a825f4e9c8578d6680eb1944297864c803701d429f84d1025e01d400d8a7314de1d0416389e3041e10e429587af14cd20d615f92d689a304bc163807500363c44a07843909a20d8c5a28a0b167a4f3c3d7c0b3254513465d08a1f16fe02cc8d28fb310961494a1e84f909a240ba360c0d5296104be03a812f0a7f4d1c7884247a6ce3e5a097c07500363c4460b824716922d1452f936d041a14fc3a486c10c7a04bc5a0866f02ce0ed410a8a0b2366534c1e1858d07f51b069718ab90d820e542e68b388d834b8c55c8a5f167e055c09e8dfe8a7f305c81786650bae3cec7c78b490d221bdc883424780ea3c44123883525c6291c1cd853f236e1ebc1838e50825f1d24ac7868725de401409793450dbe0aac100453fa5c6291c539853f028629a229fc6c10a7e388ca798e6e8a7f1a4429f8fc702ba012470f46c186121b0241ac871205d091e03a8f1106c6091c9718acb073604ec3d7c1571bfd1b060ab8e228a7f0c240ab8dda848f091c1b1902f073a175c64f8b8a89a34b8c565424797420d8c537407d80fa29cc1af8a6080fb0d8c5ad407580360fa4345807d0d861f3483e91b700ea4ee478f8d331c8e4dc48b387af1e361d5c268853f1cfd01d603e86c300ea0b1c1238b4514be282c05986c116964b8c0ab80c91c351b062ed885f0742436455c4247803601f43e6807527fa19f416386c3236e18f483e8f111ea61b04123883525c629a40ab80c9148e02cc0a18d60848f0b1c7a9820f048e0e6c1ce90d91599091e1238a750bb613dc579424786ba2d742ed88ae80eb01f436191b70036091c5a28b4700ea297c361888716964b8c59f8ab902ae04f44b48dff05123342443c5d710be0e84ad38ab890bf083431e8af309e62cfa03ac6c3236e1a2c1f48f1f1a66391c1e680750ae239fc78d853f8eaa1d9a123c07d0d8646dc83e87cd048e14fc9718157106a29a4523839b028637fa41acf0525c6055c1ae896915ba0c046ff453f848e01f4361863d0eaa3914360883514e229d41ce853f1ea653c410793e8906b46dc47146c194de0d749ef424780fa1b0c8db8e47048e4b8c0ab9008848f4e84790407d803616342d285a70b421b0441a807d168a245452f8b47041a217c34e82470e5a0f162ef8e54848f169c42f8a5f0b4e2d1c5a585d719a224542d08887048e0f12443c15d166e3e9c77f83391d36545484b93e705460aa400e82bd110e344a42fc96b0e9a1c2c5a38a5f1696175c66880dbab4e055a03ec835003616842d385a502ba163442f869d00fa4b8c0ab80db11aa29bc5388a4714d21cb499f891114cd036e4b48301060e37fa03ec01b0d8220d442f863d0e9a169c06d869d0b4a169c2d0815d11c6517403e82478d3a51742d285a7048d238e7228e6d19a20bbc7d38efe90e30e742eb8f3a90bf057471e48358d82) (ReplayFast.packedGroup 6 0x42ba76fc91921ad388e38d935e988f3b7c79e8e2305ee3c0257ec21312512bc65788afd09ea140462347a3841a1e8a8a5c0b1156d3b7e8a5831105fe3b7a8a5cdef05f237fa757c1511d5d44fe3b7881aa2731cfc30446958e821a5289ac1d92126483a898d0af135d44b605d80c1005d4446850932d0a86135a16fc063068e0b7a87ed5b50889435e0fb81f103a9431e21983fa8d33164c34c438186860d141c0957d03f9430696b82510eda017c21b4fb18bce216a120c241226131267d8873d0e8631224acc0e312b125c6391897087b30f646b750bb8bce17945934915a14a2452857c1cf039207f284ac36909592f5e00a8bd6a10b028c4794f0d8ece095478642fd9c9e3b7417e8f32a0f318dc900438183fa0e049d650318dba45e23b7c72b21ad1396272876e9cbf397c825500985c22764171812b086a5192803c9c321413fc69118ba69f5f13fc27e8acc911f223c7b44fab89be2fe2752c157126d223e7528f6e8d33223c34c4ee58e463b9231ad3290c720e1c1c2863526493e5e0d184d289cf2bfc2738af69f1b3a9c2224f61935e09427afc6df13b13d4e96b82531e7e1db42c381f503ee4d4c2504c0189e213946004e419c8218e2791c1db21264d9a790c92308913c7e1fa81c49c834ca481347fb9c821fea6d2c2531e7e369439a4e15825a385278dc2f5061e3bd278bc81308453c4e1d6918a9e1f02c407a4ed987ee3b62781d465204139ce3d987f9074d39067208e7305ea3c0a737cf0f1c7f39bc17c8e3e9cdf3c0417a8e6e9e1f3cf476f82fd1ca13b96394872f10353b6616080829d4f251c3b38fe29d4b11c47af4c6598ca49e273fc1770d0e305c90f46e78dce4ac2736c1d10396018c7234e4b839a3292723c1d10396275a63cc2530e6a1b7c12982511e7e1cd400e801f18f139166a3841d1a0138de6a48f5107d63de20ffc5c306fe07fc2134deb8dc213626c4cb0d0bb62de24c1d43b28522d22493cd5f1b1236ea185c20f13050bce493830b05e637aa493ce0305e23b92134c8f704d2249a712c4070a1537a6066870a83f303940fe81f901c600ba5b8c09916e1249e47b89269a3b005c9d943e18246271a1efc3df07c22b462a092ea93fb27f4568489f89121322290ca6916a20d845c5448596ae2d141ae8a6e81ab0c2c52f402381aa008c1618de9113e148430c80d50e9646dc11a94f3197a24cc68e82bf076a33cc9dc91b503da0e2c9b1848515ba0e6c7234de98a42227c30c82c3276e001c15f80d51bd256243098e251a3a1a7c29e86c7218538964ae874b19e6256a6f4c2c3270d227e06a889f00471d2c01145eb8bd61b1a48ac42f03f9227e290861901aa227c48a85eb0e96347432c926b1e2232fc34f870504012456161889f0a420b1c06a82bf270e08dc7e391b51f4214e400a87af082210e4722489f81aa186444f874b057e0b0c0038cf31229227e29080d50e960b0c6799387025e2c5c58e8a5b113e2c1a2f5c0270bd617b4712499982ca266248ac9151a3b32f485e4915804e1a7c329865911f214f436390c30ca22c2452d8b17156a44d458840238046069a457c3d307b2129a40ecb7916e6344c5af46eb86fe1baa32ed56d0a11181e65a90c28a43186406a82c30e9614843038e37000d181e30c80d5058e53ec16182bf005a10e49c385130c0e2ad450380b11229181e446895d115d148630c80d5058e009c8cc94fb0586001c15f802d0cba14f440e85212186181c68e9035167a37a2723cce11599347616380c92b111486161800701aa129c34f865d0c320b1c01391990e9614846b783d90885345668a8d1c903b0354003865d0c32009c8cc94fb005a0fb421c93870a2612d440e888c9c8b2c2403f8a5b162e454458e44538e96009c22989c69c7b369c81e4e0182ea3802719d2ef094d38b60488f609c03039ca574815902a4d3a6fbd0c120bd37a66d08d9fa10a36e2014cf15005234c22a9c09b0825035616180d5095a154a06ac2c301a936662b48fae99ff07ec8b94b8195960d8455d4add960e2e045a547ed96362c5c52d8ab5163a1fb45844915962e281c5878ab523f62c7241ccac707422e8a349d0bd12764f92086d20126524f9206ac6930c3610e448a82c7057e0ed4679820303da07bc086883908720b1c06a4839ab1222bc84a8d991b3e2cf456e8de9208a24ec8db831f06a220e467f4de9a6ba06046804d99a68236643884d9f890a2b72457d5891b3e4ca46f48b3d115d37a62898de39b423cc420e8f2c9b3f4114888410d88720b1c3d780d596362c5c52d8a07161e2ad406a810c9b334d049144d838b1614826bec48926191a4e21c89150c36184c7f482bf0d260ed467981ed111a144c6c182710b8635f44004d838d8e1b7c6bec4a90a16122426c4d678092552a6abc53b1f79353e17c83111bd133466688f169a671ca42c548af99c222ba41cc361201e2d5c41c8b2093e3081c4f84d17841e08244f04cff95960e545b44ce187420e5c55e4c15872a3052242c48519fe3382570c3a1072e2b8267fc485030233fa689c5db0d9e43f25c0c3a1157122be59a8b6b14422e048a58ba2913f227c55a46518ca222bc68b469385861a4a688c01d0ee933c615d92d699ab4b1c6ab4cd19e26105c7874cbf9e2e3c4c20e8d9898db270c233426984d2155203ec07d26d9318e0a7871296ff)) (q (ReplayFast.packedGroup 6 0x29247b5483996122c7458d8b19160a2c2c58b83ab0ce24cb4a1e47ed96122c6c52d87a3162d1a6634c87110e9241aa34cc2c106b61fb418b8365057a042c34c843b136a0b1c9d08f311072256c822956d19c222ec59a9267159926d616392b08d331a641638309208634846d289b51fe20e847c04da5895a3daa34cc2c70d320c223f6c2c105d60b1c0768333059608541b282bd22be0fa421d810b02020ec40958f031b4a0ba489e843d0a1e1fb4ac4895d1b923b249d08d54a27b4ca437481ab12ba44f28afc36505820d6c163810b22be1a642568c72a2bf28c45bc8b0d157e02d48af4699858e2c6c5848b1d163219c42ea869890332d945bd8b2f10322e5a842c55b1ef63d6c7088ef31d860ee42dd837111d13e7684285969bff09cc13785c31f3937062e182729b473e9484989ce836f06dc9128dc0836f37fc6d181b71e6d3d7e20b8f549d3b1d14a2d8f5f198d357605a813b1ab91b8e72886c503421b8c8ce838a9ce3152c0d0926082f301940bc4d559aaa39c4a7a8e9ca6a70834a1f5351a55a273c95689aa9cef0d0c73b534d80e605dc73bce7703f948be163922ea67f36b47a2841b1e9d4cb636785e70a2a4262995d3ad06b130d62458c348dd718cc3758200a64b06d46dc5319a3e63a4274cc5710aee3a627dec0171f79495ea2d8d32a41f111c8d7465da3fa19728a3d257215d33e60d1819d1f4633e42a49146a3b30ae4907518f91f63e0460dc31126b92c0e47d8b0326b914cea1b8533139d18de72893bd0c6e1524139838a8cd31b0c60d86688b03463c8ec43e58b020f92986c5a129c61cc2951c0270ad637a2949c42d013f027c951957c98ff1ae435384371a5e027c94944c7898e142a04ec09d2afa170c63f49b5936a2afa907d20f052d0cc62358330a5fb565c80244b18962412a975d42b274a2f0a6abc0171aad467662b854b0a921b127d5c7070e0a55f2033c22100ce00ba6c2cd85233a3eac55a44d989b21cac88852cd8ab2157c7bc52b5813e1042884d10916294ac658e8b0f162e2ad458c85e5041224b2951c4cf082512c629b84b0a527133c9a452918b6e23a26f8c09d02560df46f84e8985563a2273bc09d06fa39dc9d652759dca128271bc12b1c6d156e2ad8f790abe3dda2adc5590ab63dea8f0ce1106223dea8e9c27b05123b0a854d1d3160d38de362946519010c265928abf16ea2dcc9338b0c805300a49f983091c6d3e468f08adc881f13142074f859f0223ec1878e629f0342a47984efd9b6e3ddc20e8f709d9315742ad85591ce90e367648f371dfa3e1c7348f850b720e326e4cdc91f22106c7c04a499636292458652678bce0452851c1fd0256428a377c6010ddd49265cf85d5174548fe58e84fb162d27c610289f0a04b409455a5239a0560d14ab652299e663b7460ac2ff1bf92c0e17f88c895c32b8460a8b02a44709fc75448938a82093491c827511253c4e1058f12a443367c140828d1d8534ce3858d331bd1482676180891b7132966a38d3d0836340224cd1e309312ef606481d119492ede737866b19052ece5db8bab177a20645d9518fa31e13f45f24e4b8192011472544d3945e134a8fdd0e104f9289e06980d7144d47e604880ea972b2e5458351e1a04a0e745664d1d9a3a511287fc6cf21fd474e5858b1d1612484458d519d87360e3c55e519b960a2c2c5878819162930a61db8f44940b145428c851b1851280650084f7140924062f895008cab19544b144ed8e721bea127c24f120104c64928130887b13b421e476d84a61db43e89290a26709dc907809922a53ebe7d79208a22308042c586e097ff2ffc5fd84fd18052ffe27884f717fd268e3a189a2986724442224aeb89be13dc6194247848e32aa112c22515d5190e1b18642871b09ec1c6492ba50e24aa76fc0271dbd13b627c84ec821b3fa408650a3813a4ad24c3c3f1252517de141898687b317dc1ec50a18c323c7a2fcc0bf0bf10ac62df82b08e33136c446425f8e32097a662c221198916ce1b085b29e831c8c7a04f0b840e44ca49ec3b71279348621590a295d719f478546298aca18a24a8c09712a123a617f88e88bc70eac8e9438d85ea0e32273c7451a4110f6575843d09cd17862f085e30f5542163b481fe98e3444429d90a0975f4f5c69f8bae84fb09f46384b819702291a83cc1f503f642126adcdf3037606e46ad4f5387620adc7a95025873e0e6c58e4fab87222c2a654cca91b2d37ce6f98f07036e365a726c1231c993c6e80284a89c9b4ef483c82e09c072e846efcb5706c229ba24bc49703f9259e4b38b1083ff07fc1004d8595722c1c1ca8b389a2f0fb47f14c01841a345a4fdc0b313f50ac61589436977730047d58bfa89cb0114970815884fb361413e441997662eec5dc8bbd09ca2ec217ec2fd1e3610626ebca79177e50bc5d84dd59f323e9481281d8996725642224cab9966380c6ea8cab1bad375618283031bbd32ce65992751c9a0c446ea519987de10da8c5c5fb0889380e18383010612380a179c2f3292d069617281a505c5394609582e09907320ca9b923f1bb513b628184ec990737fc6418e50a1831d9c7f190c0a2234cb40d19110a2f313cc4155173a5e6150c97e4c178916122460b516ba652104a495c027258e24aa8b0c37f07c113b62768c40a2a301840754f3d9fb60e22780c15111e6) (q (ReplayFast.packedGroup 6 0xa5c97182b729f61ac45eb8cc70b9a1b6c13b45478c321122034c61900d2151c0878d2a8a8f2bf402580690e8a4ab486b8027052e3c8410893a30bf242fc90991d90a8e1c9c6f44f2180d21864695d2e3004e1ac47908cc680d34ab486b92e515fa186401385ab1a7251542be829724164c54025843700d224949d1844495fb186457e810f221e482c4a4808295fb18646958fcf15f934ae83c86192166005400b90f31a563f3e2be8fcea1e7186490786b125c534ae695874529fe435c9728745004e516c6639349124610dc2204d2ba55a4b9430c95930b56111c209857b08da1284254953495fb41e4117861915fa34e42bf8d2a95fb4ab486b806915f9426e38387050cb626c42d5507981de4b8a4a4c027124625225adc7070e0a26fc5ad502da41e0c9c0ed87070e0a3f6280cc1f7033a151a16fc2df1e7d3b5e35992e29d5f375442e49978ac2265a71bce111c1a105c7034dd5a3a61f0a6aacc55059133e661a81fc98f7009c6ea4be98d661c4249cc93918b213945a7c11f19392aa613a85410b7e1cb205ec027017a3e92487c90f2575006e0fd801a94cb426c44742418e3e09024d1c01903b51b160a8804a87030e0436249718a7614dc63d48f783b606dc55a48bb87e2112241cc9ab26551c365ee80068a6726ec80c43ff897e480a1c1c2c701050bf61ff911a84fb212c0f49118827f188c08b8aa881bf05941ae92aa81b31d0490381e92299028e3a0873d17d1006617e82c101b252041b582c1027e0364191831906ca028c00c84a91fae009c15e82151faa0554479851f0242037c29984d323f61a1209fc0a301b20c8c193831906d60d9400c835b1fae055408f812104fa127409f427d858e18dc394897105820e241c18faf0d0a338479b413f842a006406c81550a3e03f4160813e81b30c8c051810b057a0dac1b2821522de3e9416089cf2b121a12051c01902660d6c26d82fd06d60c8c13e814f03a6451c0af82c1014631cc58d8b170ba6296a051c27d00320bf40a7914706d60c8c0e9802701b212a424588f3095a072415e83270632028c3a491fd0e1610ec86195cb20f1028e1b582bd06ca028a342c2c70c6e1fb2051c2c70cba1a1405190c3261d1a1631b80a12b1220e231bc6370e86503231bcb9f0e7e2e822e9c20d21e60612277c2c714e22e945cf8b59041a13bc293459794c60e5452d4383974629d45c68acd21ea2d7213ec019042a09f40aa42fd8032085417e413f82660d6c1638fd318e604fa17ec15904fb040428f41c5803208547b3409d939e0e0c04e85bf272504fe52d89a31625013e1638a5b05fa2c6200cc04f008a0124639801905820af4099835b058e296c58c8b05161a179c58b820d027e4f8c0b28b1b06d22c22027c04f00320b0415e813306b60b1c0e28a5b16322c1458385e704fa0da417ecb0902ca04fc58b427d961a2c6c1638b1923524eaa0e2c2c70032071402782c1076201040228049002e0054009813306b612b41b486a70d66165c13e902d0ba509f610a80df02ae0af4764842b08624ccc8578c81013a068c13e82fd1775165e15e86370b2e40b231bc2c70ba729945ba8b4f16e6059409f404f80320b040228049058e0dac2d884ad009d165e3428dc12b11013e63988ba80330b041d88045057a012400a8215009e040400c958903ea09bca46859711ee0c641a186c48033085408081fd0c6e0fd40278eaf07d20b041d88041008a0af40248019002a004c16380ed2b121e9c1378273291a4c5c4d581ab0a72055c870850b05d60c9c6aa870d0d31013e1608045057a2c141638b1914b60fa40248133042a0d6c0768101162e268c3a1820d16264f5c92091830ba6057c027816511464a3c0fe8b0919f2398a31bc43b1d5e01041fd86371c6d3abe16082bd058e0f0c7578a5b16322c1458b8743041a10ec5878ed709e22c424d1cb1913462c5a757c3ed1d5d4ac66e082009d5f01240228c729baf0fbc2d84637808a010400a82c708760fec75782c1008a010416383fb057a10ec0fd81f50092005410a835b06d60da495886b10c6e562409981571f4a136c7378dd6976f56245db8b069c6f011400a82c7214238dc1b48eafab262b3a71bc2c7042a04040fe90a1008a38dca5a8e7d093e0db42d592f12622426271bc101214201140248c730762011400c8013042a38dc757832720d6426271bc21503fa0b041d882bd00920b1c0ab836d1c6e26ac0d186b11cde1062958c2730b864c32947ca5b156a04cc1ad8b1709f250bcab88b08a4cf248c66352258b72098a8cecdbb0dea368264bc67b192d457e10695d2a13342647b4513d84f2001a860c58f0c954266a1c8f6ca08b020c003504384020d144ec4a37806e4a3a221ca37015e2b9a220c441058e110a7f8c10b089118a635783f50c513df630c859a97c32f8463242ff85fe4e62781c2a3121646d2764c48f02f13a662438d6e9b933a64a4a8f7c9b4b0d241294b7796e629945bb8b4f0f471d043d149b58ece430444f84a092fb081c05881bc92b7018c66c4699a74225f20d4c3650d32042c0ed84db2746068c95690d7042243ac16082bd07624d444ad81a90e16480c39486c9136a25a4690c4ad28d612a24dac2c716162c5458b8b1b16322c1458483a90a2e1d0429185e70ce2426240ec81d16be0e5c5bc495ba7464c440ed48bb858e) (ReplayFast.packedGroup 6 0xfc6a2862f268a526c1b788d71d82091478a8181052229e2122cf5902aa00c473085611eae005c0228e0f133e08b43d687c506de235c76083371f8600fc6a292f306863a3c0288249048a3d3414c9063197239b614880c882ab3d5c730815505d631a4707899f861a3cba0aace61133e3d5c0aa8e6d0396074444a90109cdb04149439010933f09fc7a08ec082ab055473085611eb2351401b822d0f6221ac3d688031eae042c062808712c9055673085611eb2351401b822d0f6a1e343d687c502aa3de47ab82170b6e06bc0e98e0f004e3cbc001810b133e3b04047826107aa489414c8ef106de18bc7b58137028a044c08c93451ec60c6c2358f3d17c2122c4ac8e6c826f1d4c1dc8181026e3c5435993b109520fa41f6847f1e9a014c3a884010791000e0d7814b0006046408b81811ec63bc47b58f150636494c60641559eae39840aa8e0f06264a246a292cd035e3cbc144901f0dea39ca966d2dd02163d640aa8e0f1cc209e47ab88770f5a031404387b110d6200c2b089658b6e144c28586ed095e177420285ff12c94a2608291831ed505560aa8f5682430484a224e658bb639927abcf59082e3dc2730cf59082e39847b84aad822e188c5564e619eb2106c7308db71eae383c90ec10b06393d5e7ac841b1b6e330c7ac841b1b6e3cbc90e8f571e2a0c0c71a8ec10506011c7bc92cd0dea3f04778829501924b849448d4519263552944c0c9035e3c5401a81811ff63d8c54392538a0e18e27abc04719623cbc71a8ec105063de47e08f571de13f0618881170c463f0290ec41b021636da903c45f1fee0b928c4c6130891460e1fb9288a2334c2428987070e0a4c2c1004b4f808a05560e98155024304845a792c69e83042c4cf4f3d83a230d465c4f0d818e2ef40488c349bf31cbc7a04aeb8b7e460a0f9c22303e515462788aea88c715442314cf589e637e2614c72f22311c36675870c80bf017cadf401b8e5e006a157c2af2439038e07194ee93e308244f845cb877230a225bccf5108a414c83a84df233e212c43a8743249a1d9497f8fbf0b96179c30585590c4a08642b987c70f76034c4a091f3075a1454426885b0ce6106c41b84b7077621525cec1cd173935f63948d7c82db05b484b422184423c3244fc89f1e8d09a601382688d271d1c3494d13804e3cf2231c54308c50e5e1cb8d129e93009c7a4515b908a414c42883ad0f420a840af91889bf308348ad427d84fa481a6f9cb3d156a02c45034d5b9ab637cc6ce81b51bf1461e12e8395230d30462a18c108c630a448744129a4a64d62084d27d097a1524318846d021204a2961c3ed085611028b3c04702160a546514f03851e3c0a451c3eb114528de01f92c29147014c01b8a370452228c8b3859504161eb439f92a52a794c5e4e88731000d4c3601f8ca2a577011c80d52ab87b21102946c053251a497a944d4b32512015c02c8cb888c719fc2314d1d8c7610da18ec2951a3a269c1918295038e073418e898d000d0c764d38323052a0c7486c82c882e705cc1a8528f80460b2248cc53720950c7614a8045018e025401389a7039a071c48c81fd063a0c8c94782b5206a14dc9f3900529f612a2947c095134e053c1918295008a0aac6aa52679a42482e8638448a31b074c3884b5d94ea2d741b08ba89aab33cc86c87251aa926964d2918d17c947ee82f8fe103a913ae26f84eb1745476604c82b11b821cc28e9c1a11c9a0e128d4cf651ef611d470850e3ab56438a8c1c2a70bf9125e24b8200a2df4c9470843818c660e02646d34519550d36110812b069a3234017514d84ae150c3265147a28e50cc55c5147827651d289ac6f50f9544761638a0b01660b0c58345338e5e1ca43918013002e14ca6d2c7290e461cd46d2511b94162d145a3919f163d44663918345190143f63a683692b4143d632d82b9005925264a495a2a1e71d1491647cda0fa1f3497c507985460a444ae4e479342391c0644f57852a0c5c11a4cff99fe3d5c1ab502d926e2c1a2cac55d26e20fac2ca4ff186ce56327e7d08300453c8625e93149787159c2be83f326452ec6031951493332ec45da8bc3177e288c4cc8a788f9749941b887cb0ff20e9276dd349004a1dda6fdc2c30891353e6a78edb1bf53a3697792d7298537a61f684ac9baf2f5c85f4d2b88560fea63ad0fd08912bf688e90749247009c4a292ac8e4f092c17445f9821e4e220f9c8ff293101a603485f90c3202fc0f98727241e0c9c97145f98c3201a405f81f30bf21c9e013869d0e8a11242228923122208022fcc61900d203040f985650176009cac985b128aa16ac5ad8f9507f24064abc42118e4653fa0f9d03b00d2186410882b92b2640f430c821105720fa403487110396074405f829503a609e437681af088a166c1f784251fc607cc6418f2b074e151e3fa875318e90ae60139266842301a430c8ff080d301a42b382110c3216c415c859b08763a3215cc0690ace18642b2945b0422375c15c421180d2159c29c853709ce1b7c108854723b24e8a2a3c0690b4a151a108c0690ace0a5c29c853709ce1b7c7d485650e2242bc81d85a5262a516c220843727b254d2034c61915fa084403485ab0afa515415cd2e30c320a5cac9902d20764c5422284370b9a3ea2108cafd052e1864034959304220ae489a929b0b3654d2034c06915fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0400c843b02160af410a82c71f424274ad884ef0e110556a798fc7046e41447d082171949035e02782c1021e035c00380190876040408582bd042a4274ad895af0e46055458b94f32b1204bc03e95ad184a12a20aac2c717c63cc491390eb03b607549a88665081e07cc0aa83cb0f5e085e0c0935c83e7463c5df40d78032040408582c1038a2d145378b1701ae2b1c1cd8d5c81af013c085810100320ec40e2843b057a085412c81db03aa136c0d1881880330b1c00c8b9f003207cc15e80d70da60d94a838b2f1746226c5b240d7842e0064345804f0876042c15e82c1058e29bc06b950717c642ec5bd8b2f1c0644e47d0942710f1035e1ad8019042e07cc027843b057a42ec5bd8b2f16ae035c2ec8165227221cc43c886f0fd21ffc829938322ee0a7c1658b9704ba55b45b24019842e006410682bd009e10ec0f983972a0e0d942118593a176536200cc2bd009e10ec0f98217072e541c1b2842302161a149fd8a670b2621e43ff8a5d0032542c8bb92e514d91a16425887514ce164e2f285d92271108e1638a710b2608349e7884510a2414c2114593858e2df2211c2c714e22cc406b917104b609745ac85150f4656f418b8b67031a0e121cbc21703e6013c21d82bd05820b1c211820d0b2613bc342869717d60e5c5f74697a79e2114829917104ba2d9a342cc2d072e3022277c69909dd164e9e78845102e414c106869909de2df4598917122ee096c9948b9889df42eca67442383e6013c21d82bd058e48bc5388a7521764e6a184c25b2651085e184821714e50f2e1638a9f15622a3c44d8aae8613085c0f982bd058e2e945d09353166507ce16082c716320b0415e804f087607cca83836514b6085c0878b170d0a006485d820d19d639542c681a883e70b0452d83090582013c21d82bd03e6083458b430985820b1c34c41f383e62ebc58b41f3858e2c620a2c2c70d3207ca088c281156903f6a6b8a62809f110408884ad0e9a0b0415e804f058e03f4518842302160c2412c881c82230b0415e8111028909160ae8ceb0d79051616082c7009e03f451882bd0845044608589ca81fb013c08582bd058208543a480fd028a044412283cb12d104461638bcf14fa2f445d68a49041a04420a2c0fd042a4274013810b028a244435687052131051610a909d06d20dac07e874902160af416085cd04221c2c1e586bd0db205745db40fd842a0b0415e8749213a12b4359945b0e220da41b5804f0202042c835801903aa31fc0a280fd1675108e1638bcf14fa2f448aa8bac848b085484e82c10b9a33ac9d893e082ab341c9a88d3b0502349a027c245009e042c15e82c7084613bc0aa84db09ee164c59a8ba726a629d22c9c9a325c513be21184ef009e042c15e82c1042a0b1c34c874907961a5c6b24155884613bc122804f02160af41608215058e1b8c5918b31072e441c59a85930e922ccc1e581552b111b8e1229337084613bc122804f02160af41608215058e2d9c1cb8ba70e920f2cac4869792d2055425644ef8216043c160825907621d3425680068847091402782bd05820b1c34b950b287e2b2453880b509f21494423904d10264fc488a8b4716ce13bc34c842289df1b4c16082c71322541c2e6863719d613ba34bc2c714ba2adc598820d016a13e42ec85250c0b3c5c423457786ba50ba122c21505820af40858101009e0b1c5cf82450e9a176459786050aee53ec12c8b4516ca09741c78eb28aef042c02782c7173e17642bb4605842a0b0415e810b0202013c1638b9f048a1d342ec83cb04b215de56380b51b710f2e4ae89cf218651e400d820084b333cc00c8ad2848b2cbc2f385d914de570c5d085930c0a37347c58b57016a12ac0bb8ac713562d944e7825d1d9d085e1b595b0809f0b0458b804f057a0b041638a5b160a2c648af8b1a809f0af416082c703e61a644c88b072b620b0452d835b06d2468c02741f3858e296c58b8b0522aa2c620aac2c10216043c15e95b11fa60dac0a291b502ba41c20a2c42b058233ac15e8145236a48847c04145a31e2c1a09bc4a905f503f617582c7126e03f4875900881fb03f4371400b819a1c3a004c561105220843db887d1cca08b2001cf59083636dc0858155006239842b08f59008a383c4cf8245045a1ec443587b310da1eb43ec875300063de401f8d45002616dc797900b2a623d8c2ff8f6b089211141f483ed084a3d347f18053269e0f241e58e8f08fe15b423582591de20cdc33140039cc209147b58f5900123d8c7308f5702aa0114707803f1a8a00c44cf8561045a16dc0a287b110d61eb4401810b002a000c28989650a161bb432f8657011e0f048a089971d8207dc0f985ff18e9000e3da878d0f5a085c0d78003026e3fca004cf591cc205540228e0f007e351400b8031133e158411685b70026051400487ad0ea6085c1dc92b708fe3dac2438f4d00a61d4420083c9079e0fa42b6857708823a3c7f1904a80131eb4401800b0012046408b8f631de21fac18d84af1e2a1014922842507ab0fa42204145821639840a2824585123cba0a2cf591cc2055401880451c1e267c01f8d450ac2085c2db822d0f5a1ed43c682451de2045c34b8145035e39b4760808f07aa3cba34bc63d03023dac78a86b3026e2d2434b8bfa848b05540188e610ac23d6400b80451c1e267c11687ad0f8a) (ReplayFast.packedGroup 6 0x449c3d88f2908fe2652463c55f0c4608741de88c71e5e3c940298571127a109422048c78b7221866d0889b1d51040608090371b4104062af81010b7201d43118085000a00d408b821d05d63684797804722ce3c9c1dc808f08a23a043d888850f5222642b68f2d27920a5419f44518772023c8e6421588564122080c085000a00d403a811705d603740a587870fb20bfc1b78da1053a3aa206ec08508ee11d47968f2b1b423aa4794905b1c6a226c14985390a76037479e400580f6351c03d8d3500ea01ec04282eb08a221842af86f5000a34040da828d10321f2c23b8d231a863c846524005810a218403a807b000a06bc44d8d2302023f0410b8d3c800b218437a845100ea01ec04282eb000a0854691810107ff0dc43da4215808e0c5c82d82931c6a0a7444d8539199a0e240e88f9f01ba1cac1ff40058dea157c03a807b010a0c5c1758d4308ee17dc691905d042a001244dc04705264e02228c07b064a11446a4486180f60c946a4445186460c9403d94fd00ea0214175855f0dea206437a855f064a01ec18b845100ea021417585f70c9e21f43ec82ff06de340403d829d1a45206601c81b5027d01d640c8075062e40dc463481d8ace15f41f785ae90330c5c7794075862e3bcc18b807b1a520c5c192807b010a0c8c01a80750d1606a47768317064a3bd440e86f50abe021417588191dd64c047fd8d8f107706bc412c29525b901d618b8085064a3bd4776807508ea3bac412881990320c5c192883b076241aa41dc8c7008e0a5481a81d10a763c32412c10b118d01d618b83251dea207437a82eb00ea22143fe88c702160c5c1928ef5103a1bd41758e35052a3a8496e8283035e0e9a40ec3171db9206618b8ef31dde105c46391671dd11ffe14192c48fc74c8401295548f6b4b5417f47b1822e08743f180110cc6014c19b87671e49001610e813f0c46001401a864f1a8e34f46a2886d0bee16dc69185350ae63c0c68f47a38c4643da371d1ab1e651a5e47095028c13084c0ea44ef8e8647da265c55f1e610f2e7a78eb7226a36b203dc3cb046240d403d446f833a132c41d8fa280f71824277936b00860c94191846f021e540c03d898f1ad60ebc44a84cb1076104a277c28f079511be34b846f1f960f2a237c69726d63cec18b936b08de1a5c3718ead0c46021408b855f021e02242dc8085007213ba371c00f1dc51a5e237936b010a0c5c17586970dc617dc0078d928dc7360437a855f007206d409f800e8d2f4dac765846f07964dac042831705d63f9c77f8685836a00e408b862306e241b40a5446f87960c5c9b58279010a0c941758ef5022e3ccc3428ed31b9e0dc401c81b502961e1c3e287d908de422a342cec51b8e045c01c81b524ca47240a54609a6d60f2c11890352a69164e2fb8fc11eb513be02e90b51e4a10fc740444f9dda3dbc7aa8fc11d790f2e9b58af9089e01747958043047214e419293910ab60d9486d8085062e13bc207810f131e09d42e5836f1b920f2c7b644ef92d2113e02182390a7614e41b290db064a0c8c881810f00f62684227810f131e13bc21c8ace89df043c03d80591ad60b2462a872f13ba4b9c588444f862e103ca9a405d8086017480944239eda0a0c75e43cb851a36fc6c992911b8d0e5e25e94c51db50dee81a853b25ba042c0e88f0c867f333464e8bbc810b0c8c0428e10853b416c1498d7e82ab12f49be40858646021414e8d5e810b0c8c1cb8e0f062e37b4042837b067e0c9470981550abe4b0c70283b70ae20f2c2078de4879708742dc90cf24c90e5e8508085872e0cfc0aa8085064a0c8c709831705d60f2c207d3152ada0a3c84843cb8dea379420e87cb0bee38340d790df097a142a1cbc323062e37b21bdc3250646384c18b829d0c46003c6ac433f853a0c8c9ae429da06e459c02383250646384c0aa86f5010a0c5c0018ded053a0a4c04a905b019614e482f91fd16390a7631186f50abe0bac7038de5104a0dc412c837b10d221f4860953084b31f143ec86230539085e02382952225085614985c525da417a0aac3231bf902161918dfd02aa09e419283231c260c5c175828d1e0637846af8ded089e3eec81986230532383c29c853b20be0dbcab680851a1a4c143df87df05a64dfc089846d1c1107ce087898e810b0c8c0818085034255e40e8898c82ab0c8c0aa82831bf905561918de4828b32e406441019a6a0a0c69140fda1ae4d4206bc0d70512488a06bc8611c6103560f28847209a5332027c33f0fa5006606b8019009e10ec080810b057a0b0410a82c701aa0ec40e280fd041a05545828145161e2c649fd884520a6205c8b8917522ee096c1fe8b151f024ca48208d8482ab035c163821505820af4085804f087603540808019038a03f4106859316fa2cc40aa86370a562114829881722e245dc12d825d17324ca45b34155858e0b0415e801901ae0854085804f0876035408081c501fa08340aa835b06d22d64a188b8882ab2c1c5a3943f163d03f65388a5b14ba299c3a190bb0bb204543048a4710de43ac82980fc81ab07cc00c804f0876042c08782c11f8e005411b8539082253cc8db815526ba3e8406a88fa83e7013c16080d70876042c15e82c703e629c452d90bb0bb256246bb895d0e3107ce16082bd03e62574160810b057a085484e9589028907ce06b820d009e)) (q (ReplayFast.packedGroup 6 0x106c75d8eb9097a142c191846f0c11022e81b807b80ea05fc06e8085000a00d4175807b0116157c37a808f020e032c41d813e820f1bd42af862305060dc42dc82ff04b21f74434887d1f7e177432592250b1e003447440cb80f60a5410b808502fe11d406e8ebb0c6a032c09e85968197085c042817f08ea06e4175800500ea0374045803502aa01ec023821d1d763afc1498295199a03240658091206614ec64e810718690a4e03d8295042e02140bf84751d7601ec023829303f60cfa149c07b0372011c79e853b0471087637a828307fd085e045807b062e226c71a829d05260b1c8fe869883730bac042800502fe01d406e808b0dea00d40aa807b062e0c947b481b9035e085c32e829c842f3af421183fe8373226c10b8423089d023e175808500ea001401a80dd02fe022c0aa808f1ed5055637a855f08ee06e409f408f81ba05fc045807b008e01d40428f71011e0bfc3ec887d20163d8c14a837a811f01ec06e807506de0dc414e8ec081170c942ad807b00ea05fc311821d010a0c8c7bb8f6d055e0bfc3f087df011635cc8d4808f02aa025c207938d1e9e16d42b883b70a6905560428005006a01d408b821d1eb60ee43af805100a63a446278f4e811f0c8c19291a902fe02146b98075055e0bfc3f0880b000a3db400680870796072c0478f4f0ae24c0c47485b5080649f47ad408f862e103c2438f5b11c2023c1c481548797011c05283ca811702140bf807500f60abc17f87d9064a156c06e800505d6022a1e5cfe701950abe06e807506de0dc40aac29d1d85022e02380a50c4600d408b878710fa052c32781af0742226c76185931fce444a03dc07502fe188c06e8085000a00d408b821d064a0bac2ad81551b7206d47bb807b0d0a052c76187870ea60f2c7a783b700a615c498192d10f5610942018fe91eb501ee03d8155010a01d400280dd02fe0c947b68db9022e087418b83232352022c7a78487055d022e6dc8d732352022c7bb8f6d006a045c10e83b7251a11fc157408ba412022c7908f5a855f46a46b9803511c212a47bb84511e9e15c402983b70d160d9c35c86a71a5e41ac1cb865d1eb64214157808b1d221d7c4328c4a88a3121c1f684a680f70554042807b02fe0c947b68db906460fa467783cb1ae646a422084870862238469784a48797021406e81b502fe001401a8075022e087417586850f46052c76183370f1649fc3b38f5b1d220ee404580510eb50556192855b00ea05fc06e808506460bac0aa83739b661bd40da828d10321f2c20d8e0b2a063d547908ebc82ab03740bf86f5064a156c03a808506460bac0aa8db7036a0a3440c87cb083643548558ec11e423d620aac0dd02fe1bd4192855b00ea0014042832305d60dcc1e58d811b3e11442fb83711b5e11dc49387b502aa36d2228cd811b3e3f021e5c6f5006a045c0da828d260220643e584771d763afc4658623043a12f420783cb08a211fc9908467004a152420944518ae20edc946925f010e20146428412881f121c3f14373864a156c2078372887f21a4a98440f85d602140bf80dd051a1bd403a81b50f6a0dbc3118005006a045c10e8317051e103c7819271053223c4028857326c224343dd928b10a6021c714437381ba05fc37a83250ab601d43118085000a087419182eb06b60dcc23b89271b6a3c846d783b90b6e10fc42a87a911d21fdc3b1836f08a20e9c00282791e0649c49ce8d7888a306bc175817f064a156c06e8075010a0d6c191800506e611dc6da906b0e92144a21fc5710ae636b46278d7886e71bd43118035022e087409f8aad0c9e4ddc0bd887d10fe318462f87d910d6198c17f8373072a10fc6d88f211b5e0ee42db95310f56180c2f0856f0ae64c1a21fc8210c4608741dd957b24b212bc98a8daf0b6e54c43d586030bc215cc2a641a9a5da42420bfc3251ef606a48b383170352103c0bf80dd010a001403a83251b764b0c1c28035022e08747628f5106e216e4044908b076e014c8e2438585060a346c541a983520c941918385087e011c14a80c70192024cabc438582fe42840d480dd010a001401a8075022e087418b832508a2011c71a8295199a031c9708bbd070a021c1b28ec90b96153c6b8847f0995153e141939689973b449468ec688a30c9447d443f9eea10746dd41a9864a10fc03d832306d606a221fc2c71e3e05fe1928f6e820305fc0bd887a81bb03741928f3281bb040479784511e56021403a800501ba132c7988f250a9e040479785670c4600d408b83170d76103c75485b9011210fc74083f52189153e06e908d1e6111465e18f2a8203021403a800501ba3cc43118117043a0c5c795908d099600d408092c31e4904061db80530ae2103ca558ea881bb3cc406e8101035e01d43118085000a0c94175854f0aea20743ec8663066e00d408b821d1b421144163859b1e55153e43e88991e563cb483586bb0c2a166a228c047018a4a1c04380972a2a172c741875081bb04040d7855f00ea188c042832508a211dc7958f2d01ba36842a7906b0a26042c3a3844888a304040d7855f00ea188c2288da110c23cac2a7c5b91e5e0214002803500ea045c10e916707da3c9c2e58f25011e3a1a228c07b00ea001408081af118e36844308f2b0b723cbc2af80750c4602140028035022e08748b38f270772023c2288e810a9e) (ReplayFast.packedGroup 6 0x29428b8515192a103c6208be508120a5c0248c96881f145c28a87450a0e4614213840f1815008628b8515076e12f40108f210a12142c00791fd192a302c1b88cba8a9b146c28c93d089d7044c66d44bf8226339c67186f519821bb400884410a1212fc21684c3095a4c2c3a68200897f338c1dbc41b199d044e20e8ce28023338c0478cdf002231341fb8cd68023044c008848d190d044e1f487ad0ea60f1c2658cca802300cc673855f097e0fa428d85190996332c1db83c70ae22614029880d195a1f3c147800519763254932821b0b72022497f8ca1127a00441b7861d02260b9a265c3ed19ad12fe1f48ce719ae0fd41f683f719c6332c2ad8cdf189a14644c28cad078e20343db848d190e3f4c63b800519760a341888b06895f4e24856448d85164dc2237cc952a92333a22ec9c3200e42c424484bf04010fae66f83eb1899099e1f6848704cd0fe664a8ccf1976213c407954884530fe480140558ae2146c28c8055045232dc1e74455aa364b2401395670aca46bc2bc8b5a88a33a4c15b8cdc889f0aec4eb443f9ebe3db2027c04f0c490b3e16786cb23b510c694c8bc10bb63012211c9ab2759103e1b8800e880746f497e418980e2082c424884b0f263ecc0c481e906490ffe1cd8dfc87bf1df4826897c8797039498f43b99fa20cd21d2c5c30a790e162eb935e801746042c5800a86fb04bc6ad8ab484434cc4110437b838e46b40e680e48447088c4434379859618f4099821c86eb53cc00283b486e751944e1433f96e209da199cbe907690c961059156849f161c12743238aa213ac5cb42ffa53a03ac7b342b1840a3bd41888dec840b0bdc17c8e12838b08149fc4107820e0ac417f8107054e071217fc3af020e0ac4091831918520c5c57585bf0d6e0bfc35d950f086a126419190a306324a7464542b18d6e0c6439883e10dbe0ac2191c34306824fb4a5142b18632048c6148d6907c248e437541078632048c61483af05620d0c08383b105fe0c8c223959326ce0dfc1be820103fa10d42fe43238c22458446942b187620ac2083c3431cee2dc487482a5020e185cac943178c22114a0e2c319044647641b483af038a39448c982c885ff099415383e0856319ac6b48611088d0abe0ab829d873604ec6fe42938cae197c2aa427b8c7a1732133c42b07bd098e31688a884b30dc417a85610df216e41d287f50ff21f143d98263000208b210ec333000a0cba10bc005224106e61fa844882ff0064164415d82ba05fc72b828b1e8505fe143828d1ce905766ba93131b9d05561c28ed30502373a0a4c30105da0c0c6e9413f959202bc58c4111875a3ec2086c0050469041e15892b081ff17c48c540f194d203b6523814314bd03763488e1281af19c434a40cb87da129c1f68441086610c49618487091e123405b8cc9042607f205bcfab2621022e24392b6810b0214144827b1bcd02166ee82831ba101d61b4825080a3035ca754031800a0572006c051010a0034018829515a500c6042800d00a2001411a8ad2801b00c47618f31000a01d411a8db90502003203ac2791fce00360188ec31e620d6c002800d00a2021407f808b1de6409c06e810706ea3dec7b286211c2204648d481af04363ddc0448039263a032c3c38789009a3f0c410877908ba02dc07680d108aa351c078807506f22cda083d1a917e1022e07f80311d863cc400292d8810b021407f808a81bb001406e40ff80a23844798800505ee478477980dd9962005c9a2408b800a3cc40188ec300a2022c06e4085800a3cc40188ec300a203740428f6c81bb08d46dc916f0221021600280511c223cc404283111e62022e55c829522dd02160188f7b20ee22a203ac33706824c62028c00502ae014400280311d863cc403a8ef32a724b6203ac005234214ec7e98279009200c4761800d1eee2b544b8866b03423a4419b834300e9014600291a1283e14ec7e98279009200c47618f31001a3ddc17c8ef315aa25c43358e91066e0d0c02881a100eb01d46a380ff00f70ebc4ed407586de47cc3e087bd10163efc46b8f5b021a109421593031e9d0146002907e806300144d48f31051e3f4c11b8fc7236e45bc29c801523c209d45698ab8801b00145bf807501de00340ed80311ee63cc47bd871123c21bdc56d4031800a2dfc077800d03b63cc4045807500f63bcc17b8ab8801b0214002815d051e00140778f3123c23dec5bf8db9011601d48598031002e004c8878ec3241201447798685001a50ac35d8f6c80a33b0c10d8f3123c2351c8b98e9100a23904065cf6523520eec08c92d080f7001485980170ace01ec9a295b30291021630c8084811703bc04540858ace001410f86b1010901d60778075011742847104075a14201d2042d0ef0e66564c5ad407b985218bc0a48267268a1c1c382820112063f6203ac00516fe37140da8f3a800b001403d90a11ed9003676183710f6a09e41408fbb1b3d001603d80050bfe3c7c0bf808505d601d406e807b0ace00142ff800d064a0c8c75e905d0115023e1fa8cd6801b1bd42af862305060dc42dc82ff04b21f7443e8fbf0c964894345800d0b5615b4474400582fe037403a82eb000a0a0c2dc8259087d0016002807b05d60c8c192808500ea03740bf905d2142022e2af8372800b0bac0428075000a00d406e817f02aa3afc0458d812602))) (q (q (ReplayFast.packedGroup 6 0x459c6438077192a09fc9b88cdf011f1abc7be40778072146483c85c50522323caa68c56800300e428d85170b6e105caa4840519b632540008b4f1c6a32ec63b8c87061a099c1144055920a0152029c053007200fc08283f72002031401385170a32145460c8c23183a110460f84fd0916119466d89591971014e01c803f020a0fdc80080c50a2e145460f84490a0e1b748f740298052014c63b40298052335c22d8823100a01dc66b83e9011e0fdc10f40778a9a323c01a80090aca01da01ac54d191e00e428d8cdf2606324c626402999ae00e4004851500a631dc08c847319b632ec0da8ca10c5e07740148113189a203440480350f6e1d74230852f0452321c454831f195a06045494229845208b2133c56119c508a665d828919c50776004830d0606321c4548cac836b335c0298c7708e6336c07d8823100a044e01c80090a3200a4626802124be0fa4ac28cde80a7335c01c81b501f6208c402854d191e014c0898c4c80a7002428d851900a6008492f83cf07d2337c2b69116836b04cc6508123023b00e40048c77008a05641908ca08227041495c40778d5e431202ac489040100ee013881a8073044c671803907aa00e463083b707d200242168cd7095a14f4382919080733184004803b18ee047402a81b500720f440138ccb19c6335c1fb84a307ea313410f8cdf101a1dcc3db8077091a32b46438569000a098c95691b903ba52fa01ccc610076047463b82290a2a146c51c8517185626dc4dc80390a3202a4671841d076e336c25e8cd30232335c04783f707da337c626928d199508a6630803b023a01540da85170a2a146c61581a3274506d663b851b0a2a08a40da8ae88453009c21c80090a2e14540da8af715f6338c20e83b70baa336c216840709862bfc3838201103632ec2b492f1190e0c3456b4055823a318428c851500aa2bd4502843b0162290202ac11d00aa145c28c8515187628142838439187e555c61e40558076015466d411d823a145401d8c7718c22b940dac1b51975047601d8c770a2a306466b84ad0a2a2a8c0a094fb17e5044e66d811318c1015626d81da8077318401d805519c60edc28d842b16d9015663084cb0077332c01d811d101a1edc02a8ce2823b146c28c8021079231340268041045101560049061257a321a01dc00919be0f1c40687b719c600ec1338c4c8077337c2ac811d190e00ec1458055266a323a133c48d20c2321a10fc3c70042314208ed061001104262be83ef250a002207dc627023a1182043c0cb0011008628d85192a7500260048ce70042042404380fb18c2338c66d847708e2335c63b8cd3063a321c10f87ad2a85087e3a9821f082e333a10fc125008a328c27482670e26332c2a68c8e81f70424010800919ce145c28a8c6119c6336c3798417199e025c07d87ad107a14140d784e9018a032463b804704f2087a07dc00918c2339c671802119b6105c66780970de6042428b8515050614140d784e9018a032463b80fb008e09e44428c870f6e21da141cce719c6002463080870212210441f87b7110603ec18e828281f7339c3a98ce30042336c20b8ccf010e146c28a8c7701f6332c2158c2681f7146c28c805326060f241e78cdf07d215b429888990c920c4c3459055190d021e08480270042002467385170a2a31846718cdb189a1bcc1fc8417199e025c9868987125609e466581af010e141463b883d10821d4c3db854d10ee323c85a8c86810f145c28a81af038e07342828895107a200c410808708b203ec66943f9989a008466d800918c20424673847708e2335c63b8cd3254e5584187c05900ae2e72084c00902110a0eaa18c868213042c63040218042335a043c097012a11ba010cce30042339c0438cbb0dea042c084830f05120a0c6438e35192904266738ce30042021c65d86f5035e2d3c63b8291052a321c01e856307f20424669430f8a2e14545ef850717c9021e0108b4f18ee339c28b8087008e321c18787ad10062084abf8cd30212333caa48c9507770a4496e430f8042339c43b827925b9087e43b8c86810f144c376802119ce338c2af851b0a2e087c66785b7061e021c0488405100621a408580c904f217742ff945b18e90c3e95f8020843f00845a78c7719ce146c28a809724560424062911919a610ec23a8c26805304148c1402180123182008c10312550026207802119ce338c2af80110a2e146428a8ccf061e334c1dd862108b220a4411875d0f9e2014220842b199615346478009262a274c61d8c95243e16e49c7853505324aa2004c40f199e00446738ce3061e334c220842b199610b4217802108b2107466d8823100a002428c8515098a10240148fad185e487c10f81ef2232126a10fc54d191e087c28c806303fa54544798cdf0086497c62640298a2a00a2187cce3061e107466d430f881e333c01085170a2a12f46184009881e333c0108ce319ce321c20e8cdb0012334c25e830f0c723282187cce7190e338c010840f199e0024669841d19b63c8464a85f71975002601d845900120c3c65d440f8836338a014cc370dea32ea010ccd719ce338c25f84eb0042334c23a8c7719c6004422080210a2a0edc961842f085a572425384ad2616446425081cf02e2009c20780a12536325c78088fd0eea308c0248c031a5e2744014440f99760a34013921f076e) (ReplayFast.packedGroup 6 0x2f5c06382bb05fd00a60e9802706f6025c03b4021858e00bc022802107da10e40149287258e12040e0815327f900a6010843907da00bc02281cd038e0fe407281c127fa0c9c01481fb1ecd014e766919a80530b1c2278e4a80430b1c01780210052014c0e681c70116008c893951f091e0412045c2c7058613949708e4b06ce3b22029c121005d00a630c874b058e00bc014849b063a009c35e9327064e31a466a81cd038e317407284410866147c89680c48053009c33c83e500524a1a017c2c7005e0b0c970402f8c32130c24a8439097e12f402984810382009c896823d005e022a261c027097e125489684bd00a600bc3a583e50d7a269c045c7552936022a24ac2c708a70b0c064402f858e39b40138095005e03042298439090207040329149057e09ca229c027012a00bc060874b092a0f94229820080a712fc3a583ed092a0f9410080530522114e15f854480a712f43a583ed134e130c359805320d611040e581d10866129c24781fc80a712f425f83ed092a1d2c1f2805308a6130c359849b16c60b0c6408eaf2059130e02984c288a71d2c1f2859f263e1aec229925b27b2008c80289b4897b186402984bd098720d401144bd8e9612fc265849509860f941b380050d661d9c6039021043a12f495584a6898718643a584bf09960f9426144cb897e0fbc1f684390902130e1b59326897f0b1c16189a0897b009c47c91e6894b184c100449b9b4e08521f2c7290cf60f92089d0010226310c8f6448d84021b849a44487806e539a23bc89f1e8e1ddc26b8489099911d650084f90a06290a239c92513ad11c65118bbf1756083c2ab808088df1b7c1c382a70401118645282c883c72d142308b4308d225545a584f703c511a65a28115822a2d1a230cb4708c22d1408acb1f157225dc50585e7022a0b045834461968a2d1c26f8b1f0bce078c5a58745044235dc2ec92fb160e2ce43b282c11415078e5a38b1f0bce078a22dcc7311ed11661a18006883b560c003440f8aca26c42d642e78e6a412a0cec2a504dd05be20785650cbe107431782e305ce05bc0ce801f004a005c81393570442084c3a483b50c12075c9d6834500f61c1410092e1055a0b0c93380ea8877104ca9a441da5c610747d39185081e197c2b28539044218bc1d78343135643a431882a51e46494c7d383450686048c9c58159291e0b0c933441d8dbe4614207865f0a720884971836d0f922b4c1a186311971105e7da94f0881f0884317866706364b8a202c02711f10fe6072848087d70a6441888fe84433b5c11091850dbe0fac1488095201a1da4356800687d71d14820822123fa18e432d8653240e461436f80270cb20fac7d38fdd253a3c14481804112222bac844844087d72b4c110c22125c50f569a4888c84431ac43508745004e194c32c83d5044201941f588ff040237dc382874520822544ab782bd1f190fae358822100ca0f540bf42218cb619641ea82370d661d1482080270ca631cc11083eb11f205fa1f5c2130d421d1410087050db62302110c6b30d621a8401386530cb2196c3a288ff04021cb438286db03b63e947cc9357253a2f5c92a849d1552224c15a8221266a22b48438a7d17962f245e38bcf27ea2f321eac2b707aa196c1f5906117ae0a5c97a827687d70f5401386530cb2076c38286ad122223e4160844487ab1acc35886a10e8a410401386530cb2196c05280bf018202ec935806507d60f5490c926924aa0adc17d8bbb22350fae3588065017e009c1f58c330d590fae3a29041284a1ac432d865924d61e9c05d829100ca030405f86b30e0a0adc109956f24d20e345dd82fb26f23d9c90582fe87ab501c0bb927b1fee23fc31c820126620d62167d17d1bed000600082ce8223000408843cf8002456a080c00102010f1e0008f12876f000437743398002473a189c0011fbd0c3e00095bc85df000446c42838002492a13fc00110b1099e0008798845300043d241eb800207aa10fc0010ec107e600087a083bb000442d41b58002215a08ec6570cbe241208cc4691aae119a089c05923d904260318256820b10cc0fe40fb997a4be2062c44108661d2c16389a1092a032451b8065057e4e1c1d7956f0a8a0d6c1c0885d1d5e1f0c03f899905ea34a2045c2fb0c562c1a032c6590e96009c32980650d661a8447c86ad26361b74043ce3d00ef10fc7b4406585864b8c4b64055808a031a01cc381126d00262b28cae8003000408480088003000466540098002332c03280090a32335c0438cad19b600e466984870116313c2358c8f23d6328419c8b528073337c01c8055190e15740328cad00ee31dc062812319420bbc07d8827108503160328cad00aa321c06283011975031666f803900aa321c42187ad104203ec08e4077860e060408c847324b901960048cd707da4ec201cc001007231340298cca80ab0024661803880a7041451b40358aca15f4967402980ca007c02281c7039a07e2010cfff297a0c3c8f6400199ae014c667802107d200046718009005218a43578565006a105c66d4035801218b422087050e0e129401380548003338c01c802107d604140298ccf006a203440387b710220002029c02107d2014c1f595850011014e01c80971db24032014c02919a500860148cd3007200240298c4d0042203440387b71022338c0858001199e)) (q (ReplayFast.packedGroup 6 0xdb40a78cb28c4f04946594621888a389c224461d840a18544d38daa8c2b081460a454f8a9e2112308c7492081183e3ac8f1086ab3c6c841408b800a008c15f858d0e9e242c00383b503de0d5404584ad0c26184421c82390026005482585410c1d184600280230e9e0afc1da81ef06aa16340458007121612b430985391232007421c860f882217f430788fa86ab420c0029273063e004c1aa872905cd183e348858d0ab6008c2ff825d0e9632f44dd87671d1614b4431886b1b7236046d0919d0ffd180e146926c8bfb25b44d3800521b10ace4ad82b28a6314c48dc446f8e9211ba2d7c1f50b5d17de1828d4e817b07bc05e409f9b4e027a2f8c10320cd067604c819c819300c406445e18ace34e22eec005134d165e0fb859688c714ec2314517858e145a2e5c32702ae303435984a90b9e0db40bb87492082495469043f38422516c388845d095212841f9870b0ad64cc2174c3f505d1090610982408b87009c69943b78c060eda2dcc3af1ea50ace15988b48b6f15945ad45af833e406205ec1fb0179167e6d392928b37305c61c459783da37c22c9d4471c1d163e326821c899b163c26640b589ae28b405a8a028b1f135c05a8a228ae3278c0588a4684bb09745d0456392fe239443780a520a65712185c30b23e2079c4b7884684bb163c50f8563163615c45d2825d15960adc4bb8b328b1f158c1608b1a8ac7097456585630ae22e9412e8acb0412006450f80af216e211c425904d1f6603dc53981e7299a2e2a2bac35b000d15c616182c7143e09745658209163602bc27c852510963ecc15f915d1665097600c8575163609745d285d9143e083c05985710c0a41ba2c2c0b30af3181485b45758aea2ea41618ba505820adc50f8b33041e26022bac279129e252c12e82c10e920adc5d28a1f20822ccc2618b9b0eca2da22b8c4f1171509761638a1f041e0b0c3a782bf16362ccc05980d322ba1dec7d99053109622e45d490411736137c87c8717053e096c12e918516d106f642488470f2641340c281e50379035627a908f01aa14922b1c4f517150c9619280f501a604fc15b8b308abb29c450e807116e9155ea908b3a870b0e8410484fb0bae0e1438d90148aab1d242e691b10e1512ce8fe82c702de12ca2a9ce2d088915460b490b687bf03dc0c983de8a9f179c141454d8b7e170c398454b8e16144a2a2c6110011150e9748fc91a3114d60878d6a8a63055c11091488a5f17c42f685ef24c6524a28dc015003a2f5c49443e7a14a4d242a9915287c70f8c25183e68a330b0400345178be217bca0d41838e7a060c00c8189140d060e0c182bd857a281c163817e857b0af450341838e7a01c491b914f1162211442580a5156a1fbc7d9832503ce07a40c1813305e20c0c569923b161506260c492368a2b150c29d904b1fd90efe97593b4813b0efc0fb92d7021a324c1d883af068e0d241a0809d06d205fc30986190a2a39fca5d4515a12a18aa1dfd2d707620ebc1a383490682027408689c506d2327416f82c908720efc315409d854602742a545059fd2171448a44fd800a411a277c10f117501d61fb804100ea400a275cdfd1daa0c1c1788e3a88e311c45a4422984521f5414f44e9856e45fa270cd2f0951135e05880b3156913364fd8ab489971c540ab8df4898705a4a7844bf8e461ca43979201138d0c1618283031c2512f601483fa807b00f49e2449b95b2055c6fe44938d6a1a8c24643138e760c4a1a1c10313190ba64e885ae825b04b4a20403985d600e4655412b866a0874095834305d112067cd8ba309fa2e1a10cc21923991166624852a889f26942708bd887f33e1c7c4855f07190f9679f81a30ed90aee06980f9220a45d211ec21323ad08d61758ea4842b15f447741df86b64b8a0e0c1c104224ce20e0c027242904a63828707040104861e880e90bf639fa078c2bf12b903269c88006818b1d0c27781e7114d01d602b80592261019653c85d915290086161802080a7451c07840218c3201d402982c725c2268401080c51ffa110471680c7008a421c06480651b123db2064c74b0d7a551c33b92e716dd0316029802107f60b1c9ba407580a60084163860f23122be41fd40538242031401080c90872184c16384e5046a077c35386bb0d6634bc15f874b046a0b1c97089a1004e151403a8b631b06444492b8c810a1224dc5ff80528193048411a80c5058e00840ef86a70d761acc06489a10e96009c22091891c5a031c02281291fc610dc03a84832222495c28441298d4e1aec3a58027091a12d415f8074818b0b1c9ba89a10046240416393750046186409089a1018a019415f95ab2095048616382c31531031616389a10e9603ec9ba802281171afc65e867d232d00be3a0812880530b1c22982c3005e186c045810d0051022e16389a10872085404b9057093615042c283e7092628bc15f8e4680530afc017861b0c2600a421c83ed07e2008409082c725c2031404581c0818b0b1c4d080eb25c203140e0ce4700ed054e1b2927a818b0ebc0fa85851f2a05dc7ce849706da18ac0624121805e186c30982c725c200a421c83ed07e2008404a8093075e075c31589c50b0a0804045817706da031665a8427043a2c5c3f687050145022e0bc845906ca0bec5ca402f87e2008c1f68cf1000d00a621c83ed0242073402282c70052) (q (ReplayFast.packedGroup 6 0x84c163802103b2076c6d1818d026653ccac48b05162e281c5848a5b075a034c107816506710c9610983e283872c5c584942f14b5059e27f89d882bf474ca468d691bfd04fe09f8a711712057c5ac816502ce2d1c1ae8019143a082c3c841bdab4e09720afc13f1712059c5a38a710282006450e820b173e33d4279873d109220b444594b7089606f41cf8ac92ade097438493d52892174c3368b9302be34847fb41bd94e204fc0b38b47171213cc321849b2ade09720b3c13f14e22e240de8b190386059c12e8641173e47943698b6682cf2e7c0e181bd163204fc5388b890032287467a8847209a53ec3698ac919c2059a0e1c1bd163204fc5388b89003228740e1825d29f62e7c5648cf50742413c0b341c383862d620dec1bd159204fc00c8a1d14e2082c5c494fb04ba0c945b383a907220f3c5ac816506c219c4a278891056e145c0f543cf872204fc1d48a71171206f456494fb04ba190439c8019143a082c38f83650e460adc5cf8b3119ea13cc0698849108a0f3c445821f0e3a513c0be882a872304fc5388b89037a2b24a7d825d0c821ce400c8a1d0416079c0c682cf173e47dc0529179026618220e1c13f00322874538820b03862e22192ca71171206f456494fb04ba04fc00c8a1d04161b4c5ac81c386c24f6c5cf41bd827e006450e8a7104162e240de839916ce0adc3698b9f16622d6467a80d3109621441878fb3036617da0dec13f171214045388019143a2e7c67a8847209a02c40e141678a0202bc0e1413f94e22e245d385ed159204f400c8a1d04162e7c27a862703da0e44192825d0c6e149c0de8849108e1e4c82683f916b250145b383a90326533409f82b71662034c7f2816717261a1cac795a5200a0f3c96b85df237a4da2192c5ed15922e245cf84f500322874538820b06d643d45ba855d0a4a3ed41924391974e189c0f781ed0bda2b245c48b9f09ea29c409e8b4709360e6c1c88b1916ce1b7c8e1862909ce15dc5ac44e786d23c140d3858309cd18a65d385ed02ae29c45c48ac9027a097438481bd1be9189e5d385ed15922e245cf84f50e9229c409e83b506b606f412e8369285e2d620dec35b174e17b45648b89173e13d4538813d003228741058527016206f22f6c019143a29c41058b89173e1d248208b9909ba14944248793105a17b45a3814101be2d64ab78fb904b917b600c8a1d14e2082c5c48b9f04261d248208b9909ba1494424909d2aea0d94002825d0c6e17b22fbc019143a0adc9d48b30861713ec18545ed8b662d6228bc0d3166113fe17085171ca100be069802e85bb152416e827689cb31cc82f862a89a742b40034331a56e0cc225ac979164511ce9b58f6e88b3183c227c6c304b903b68a380ec887f140c4b043f986c207121f1d0930056475a179c5f705e50c7682389cd0045021e0439098859f136c18e848125c61d24109918106f60b3c01581d9033e4d2438c42cf87f20f8c26d831d09024b8c1bd874903b625448c0871129c2217467582cf1ba90fe61f184db063a1204971837b162a137c58b43e389b60c7424092e306f6084c3a482c105861f24a7086db118200ac4a8843f090631d21e5c36304b90dee10981a3118600ac0eb431da1e20c7427f8b86863b43c456342599fb64c5a0b8cab5162e082426d8019140e37cc588817104b203dc0f380d328e62c143a182bf1631096610495b6839b18948e3829e830b200436f86c70bda139a0b8c13d14b5041606980e5857e2c1205ec6651de902e6013847280ab39146a1402b821600ac16180b900a900ae01580b9039a071c1a180bd004e0114222844907f6431c1bd8f66805702e405e8027038e0734022802b0d4a039434d88f307de04141e540e5805600840728448829b3f8c0bf40e5817a1ac418e804518b639bc01081d306b60ae41b5813322f6223c5fe938517ee0534548402b817a0c7405c8027038e073402286192b2600ac1b288f503fa18c462c81250246483c0e9918d07f239bc5ff402bab86186422380bd03a602e40e681c70686009c099835b06da2ec4193814f235a4634222802b1c02057c5328a6901ca28ec51f92431479039610581850f26212422c8b86817307344e280e51fd602e404a80bb0c32096422240e581ca07340e38343017a12f40b843679cde2c1a12cc94702fd05c605c8445012a025c05d8bd706ca3a9c0bf40e5817602e418e8095039a071c1a180bd03a606bc0228c5b017d031e0838e4c817f18ac03f8d511a3635346968d2504b234da05ec0bd017e008425440bf817a12a408581c7039a1acc18e80bf017646340228c5b017a009c0e9817106f603948bd8f67018e527426983e305fe138487687d082e302f435986bb063a02fc2b580bb0d4e1ae40228c5b004e074c2228171029e318c4ac8367200e10b463843678c76347425a848c82e30734222831d0d6646340228c5b03a63d9c063c0e909021fec0f140bf817a011427280c71c960d9c6b840bd804e011431388f3012e123c05f8fe303a602f44cd40bf808a02fc0e98627017a316c01388f3012a54e424580971f2e05c462c8327267618a48c682c9087218b4227919a8c5b12047664629a9f612b2313c0bf038e327472540bf8c4e02fc6fd4627808a02fc0e681c7004e25140fe82c30c4e011462d84a3017e07340e38027128a07f416182b7232a) (ReplayFast.packedGroup 6 0x85416183b9062d085601880ef0625059e01880ef220656c40b39097251d059e07780312b6237ea077c3f5006256c42d3874d0012031cad3896b0a9609d2018c019001203bc2d386a50d76031c3a6802704d200c40b382152a6900c6018826901de031c35d82b70012169c013827712c616f4a9a42b1856248a2134c009018e1aec1b4836b01de169c5bf8269014a00c415b827509b6446a13bc74d06e6059a13ace0b07fd00c600480c70d760da41b580ef0b4e00c413482b908623db2134c9372052059ea8183fe81df0dac1b486bb018e00243a68027003203bc0188269126e40a41d7950307fe464c0b3426981de00c400c910306d61aec2ab8f2b07222ed4511924714f103be00c836b06d21aec063800901de40a4a8182c307fd03be13c801922060dac35d80c700121a2c0778f6d1e56311c2ab8d2d1aa6157c37a86230c9622143fe83a306e2349212cc487045903be00c836b018e002414789370aae440c14886bb05860ffc70595030d4a1d341cb8ca4818f002407782690d760da41b589c102ae031c00c82591a823cac71f855684b309a41b5815701de00ac1b480c717ae270435d800904ee096413a832dab120d9a13ac54d04e909de134836b02ae0da4063802b17ae03bc15b82970a9a09dc9658d1284d303bc004874d2b4e0ed40ab81ed13820cb4091837d07ea16842d2800721fa3d74134842686fb1864189d5b10891096601382590ed23d22164cf850aad08566d3842d1c8503be2b380ef234218643a683b503de569cad880490012009c7eb83ff042a14fc289888e842b0fd410a84a725b649d20ffc2a703fd0b0615b83af13ad043e2e285f48217055c2a240358bce2052004c009021600242b286190b56023c01b909d0af651548de810f03e2009cac982c10b6e00d42228e2d21310b0600486192b261594a2a803512f61112087c037011e043c28c422383b60df20b6c1ad0685002630c800914de00242238455059205b411186a9006e0ed40f695a70582009c31e813f090a2b1c32d865517460ffc8e1873b16ca3f340c983990f3d088e00484470d5200dc1da81ef08aa05b404785650b1a16b42078e7d0d9204fc2428b57165e2e4432d83ab0bce19d41898ba28013115416482c1089216843548037076a07c41018455004e1a742c6813f04460f1400442238b1a369c11190bb1ca90cc652e959f13c5088e2f9919882db115434e803728ba119c2d0946d0c5e258c111869d006e1aa40b688e6859300dc047841c82db1a743548037011e44bc0b68007076a07b48e142238d521a7401b945d08ce11542d0946d0c5e258c6d38223011e563c2b2831f0cb61b9c16b8321066256c4ad383b5059207b40f782971bd6069c9438e5e88cf00dc34e86a90aca26f44734455938200dc04782b7000d111e01b808f1e2100de3588037000a00c4161920e87df18ac62b8c72806f186401b438d8c56498463940378d6215942d5803721c902fe13c85a8806f0ec47ec87db06ca1ac42b285ab0afa15ec2b6959328aa111c69c831b017e0ebc047909b237a1b7ca038467138243846a68f371cd23e1c74b8e95006e0a242b0838d24ee0a6489943919a320a246a3410b804e140205fc7db0d62042c22a8391058e042c88186b12a360c9c18d8005035e023c10982c3047a47ec05f43918d6216c4085c3270216001435885651382186402585ab0b5e1822085c61902161ac4ac9856528aa16ac1f78327088a0e44abc909b21c914062b290e525a614042d545ed8e0e1992042c0851bf900f601e8dd88bbf4604400458f8bce1cfc30544b786ca163a1ffcb8707fe0dac2f6813f0e9a29a425b8a150bbe2ca415b85f700d601c425180068bef04fc50a94f110963ecc3a68a69096e0ffc1b585ed0bbe2ca415b896701e9177e27f80d329e2567c425858d1f66277c2ef45ed942a12dc09f85f716522b0c2f680d3075a1d0c5348931125e2e0ca789081032605a45b045f7856e2c4425b8ac30bdb0ffc1b58a15027e450c05785ed15c601c487a8b8c8bdb0ffc25b84db273e3eba1ffcb87096e2b0c50a813f07fe25dc59443ff896e0adc0ab8b1100a60ffc59f44b7942a29a409f8b87096e04fc534820b29f61d34ad3956f16222cfc2f68b8d0bae0e74885921b09b60dec5c245ed967e2d4411092fb1d3a2d841c782cd0bb23b8a25bc20b0e9a0adc5948981171a08848208cc7170a1b2425b45df80e203e22e9c4f923ed033e06791f68b0719c41b086948aef0a5c164455d80563b822a2c98300a6384a292cbad179e29f45128bd501a6083486988b881fb0dac07e451b8056055a28bc91128b5140630b854489ff27c4600901689cf112424dc5ff29f603f2038cb6f142a01c453440998132028421b439183ee45920aac39102aa36aa140cea3050236521e7cb45141600bc58f439182aa3ad21aec569063e4d0a19cc3af070109be0fb81f113b5070e0e180fd00a5070e09f80fd058637f456e8f912049060e58b8b0716222c748ef8b0a82bf2c5c52d8b07163a060c58640fd827e008409f8613027e0b0cab790d906b60ce4109874b057e146c0af90eb0c12068c0b390d7240603f411b91b70a724294581813f167e447449340fd838603f4ac441c394b62c1c58881410385057e0af94f302660d6c13795890387136c0e14339a1b20d6c15f956f0586))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac0ab880104e2562438a8d851bf9054e16180830236001c15f80f3005e1d1c013815303164a0425483ed0046242cac481c1232e09a49dd870504450706343840282a70b0c041811b000e0afc97180f3005e1d1c8dc84a9048e04bcac4807d04e609c4977801d0dbe0b9a08dd36b01060b1c16192e3005e134c639817108b5020e16180f319d600bc15f80832b12257473182871f01020e08d82c700fe020c0a981c101e633ac15f820b095a05bc95784708417055c38a84ad1a1d070608d815301e600bc16382210d42194c32c9103156a055c202807f025233da08dc15301e600bc08d82210d661a8432986590e1a055c202839708b5046e52d815306da0cdc21c82bf06b60b1c12e8b05161e289c2f482c7140e082c486890907d20a2458b806f00da1d049e782cf23d210a408d884482a703cc32d8365000a04aa079c619058617343a382c701e6054c483821d042207041208335000e010c6b5898f194e244c213424182a6173415f82c3217a430c3a3890701e608743198711005e0014120958902e107060a9821129ee17343a3890701e60874319893b0c7207041d784b703f634820e0c1530e8e24ec079821d0c720844a7b909d03de34820a9c2c3057e173401790bd2186054c97181c1063a5624123d3470995054e123824902a603cc01784a708721a4c8c74249a17a054c3a3893b0e2203cc2e68247057e238425380fd08722ca45fd8bf117f2505c5fa4247848e1c440a9945b0946126c88c424782a60844a2d874712760afc163836d095205dc2568d2108721ddca0d845e82a703cc16182bf0b9a00bc3a380270e22136ca2d90bd0db21b6c861890f048e0db40a9869704923f1c00b89c7188e25a45dc4249a17a430c017958919062ee2123d0bd21861b643a3893b005e0b1c18e8247208a562421c8bb281e70b0c15f874701e60924483871104221174a7b8d21095207bc0ba817706e60dd41288308849303cc16182bf0e8e0b1ca79815717ae4b8c109850104ee1c44a2d84390612072416f40f385860afc2e6802f0e8e184c124815729e60f845eb8dff01e5092616182bf0b9a00bcad190bd05ee430c7e983652b1204ae12e8b170e821fb2079c2c3065900be161896d0492072c0e883430586008430992e3057e0d6c12482c70bfa12cc0528619005e04a409584ad071a036412e8b17140e03cc52d412b858e4b844d0843900520fec86e8e46805f0924163874709660afc4d085fd03a6074485e86d9005e10e47238467007204ac5ca402f849242f436d82c725c21d1c82087770bfa074c05285012a060fbc5948a2917b600bc5ec43098ad6170a124d1ef0bbe1b7481e8249092a077c6684249858e114c161802b1f2a1c44163816f0c3200848f786dd0bbe1b7c8c0874725c2417c57c83090492267469084bc86130afc16389a106da12c41ac4249a5020b1c04180050c560b0c03f8d40823710041d69053105e44042ce824912e648cc3e0821f02361d7a144c20b01f21dfc3bd879320a6205c8958316813b02741ad90d905860a2400c8a11157e2dcc1858b0c85130b0c04e835b00322de414493650cfa18642f582bf1d1a3fe2144c9fd161a2afc1ad90450da64a045af909d0e2218641ca828903de07c40a28ca885131d3c1ad928112760afc0e08c2117da2dcc5738443230d027616183690612006486c80d9013a12b47fb874f057e184c0a98989247218e204ed0d901061d3c38f84ab0512155c04e839d071e2de42598b5e813b1d3c38f83370bfe3cec15f86191e7215641bf809d139a31ca1bfcf390f723a12144c2891a6d036606c8bce8513354414682891a0617f468d436986120da486c430985860c241b480210e9e006428c807f0f5e0afc30989bb21860dfc4c9451986120da400c8083004227f467e430996e62afc161830884fb09f49e743098612036405782090a322a94040884b1f66457415f8a8c8a3309749e7884b1f66457415f8b2481b300645128a7d17a601fc06c43098032284214fc309053d140627384ac895f358c6ce81811a0911268fe816f0e210ef600c8448850f0a241438db88227464429e410387d21dac1de4079803212ba020c0410206044c03c901285470a8c6d2821489d732340a4449d87ee3c42247c5ed1b3108a61d6822885ff2f5c17f42f785ee001a233d1f921ad0bde16390d92159070e2548f10829313ac0a48df5061a0bdc71c418582c2058c3af40fd88ce0afc16182c72a0603f412e8b950c8a123a07ec5ff0d4e03f40e181851b09123e2338e13061a050472e8a5b134e46d40aa4485a6d653f20a2c0190289119e3718dfc88bf0ec41d7859a88ab19049024447a0e61bea218ce2323e91076690849c881f540c35d94a0878b167c95a43b989e22942140c28d05010e5e28591bd0a250e46348825c86fb04f4415437387da123c253422f845e1b121b8c6eb04390d9e733940b1c550c5e8a2859d2201000e0018f76862712440fe427787da09dc219844084ef0fb413b802b094e123c85784410856223213bc3ed2b4e12b213ac16f06421992134d0d9057e3d8210ac09505221dc46e083b1040106e64999527200d059e04491c5271d03be93c845f05c1031e02089af202500c601880c7056e03bcad89045057e06e2063c74d00620ed40f780c70012059c0d3958d0cfa15fc8258013003e) (ReplayFast.packedGroup 6 0x43ca01fc00900ca00fc04380650cb600fcad9875524d20fac0fc83dd04421a84a7091bd05f603b45a18b451572138c70e4087a0fa1f2201fc083077a07e41f580870d3e1d1432c80bf0d664bdc11d88af00ca0ccc0f891bd086e38f4684856d0a7a0f74110868b07d2128c81890e1007e04c211dc083044507e632c865b04761d140328015008e07e434f870f0dba0f520fcc0652131021e9b5806529c200240fc86ad0d421b740328745010d07e632d80650ca619648c0866880cb196c032822102ae07e20d2c5bf2265019603280bf8ca61964202845b0445019638286ad0a7a3c44176865b0442055c3a287050d5a020c32c8201093619e429e89bb07ba194c0d28065017e2ad415b8468817f1ab429e8065017e04f47108223080e171c70b83bb0836358205fc3e114f22a5454982b712ee2a22032c279017e4e1c26693551b8a386c03240c5815e0312176c65b0442055c3a28705040219ec33c853d1376194c32c8417034b0c0c18082ed1bde376c17281a51f79105ea12865b0442055c1ee8053168238642268b4287d7196c110815687bb020c1ff431d863a05fa1e2d14b071d08be6d383c48183030411743db8c7a1852148c2910ee10f66ace84c2800319cc00040d584120352199c74506650916002824487a7152428a43a58c3612921b4c3a50995081e104820706d10cc620b9358861b129c00341b983721352183c33114dd0b066e18d9a855b229c0f391f683f3014c6fe414da79e212444587e90e820d840b2935b01ae0de49204131a19245a42c940dd81ba37d208ec3ad01a607e2066c12508ba11da05dc6b3064e17b433281570a622f5c82084128173142481e85170a1500fe706803f1c920c0c729403f861a0c1c7834037806e196c03084a88017538400540378cae197c01b80b9007e00bc11184ef08b638b480e8c9300f60ec40e5800a8173018432b865f006e00bc1de82231a560fec22d83d3019a196c32b80770e0e0d94471406187b2009c0a686570cbe00dc017806102fe1d2410983eb0bbe17a407481cb0e0a04a465c83bd092e3392030c14d004e0c6c32b865f064e248c06080bb052202e47d68131003e047403083db07ba32e482c80cd252a53842e3411d9f5a169425086db0e5e46042e38cb90b36416205cc14d004e195c193812d2af205340608027064e248c32b81d10a0e32e4236801f0582122409482ad023a02e2160c0270cae0534283846d003e04b41938923197200bc01b83d90582431c1de43d9829a009c18d8657064e2be401f81f312460f64096807a87b300fc098915900ae32e48c043879d123ac201ec4870079053601392dd0776119c32f8037005e0d9415b8251029a0e1c3e4857d07790e1e0178129023a088a0a6c02f0e521cbc8c0857b0a16171c2038222804f009c36f87c9004e05340b792c10c5e0b9496e8291265205dc61487eb1fee032c250414d8dbe0e1c8fe83ba804f1d242f9814d0bd64b049a28467005e0ebc2e785f5131231e41b683d9004e088a1ecc659006e4bdc1ec82228beb173c359836d00e64654a8085f4879f0f3c12e45f5a37a1faa2f9c2b7029917ae15b822106da05bc0398989232a184460887eb003e412a0a6c02f25ba17ac2838517207a088c1de83d1029917ae2ef85e9a9c24b740158483005e17a421b83d1077917a696e83b106f625422efc02f0445145e11091b88a0302741b64027804e145a00cc0190a01112600c844885ff006417f4275803209d2098c027026102fe00c80be8b8b009c9b942c180320b02164c01905910cc600c83308ae300642b845c3803245422abc0190aad09be00c826e8a4b006429243ff80320ffa27fc01909fd0f3e00c83ce8aef00642bb44e78032139a2a9c0190aa50a4e01382928b7b006431040b9803202e205ac0190169145601385148927009c24944cd80321332230c01908c111de01384768b6f00648fc448d804e12320b7c01902dd16c6013912c8017009c005411d804e0472038c01900e116be00c8df281ff006407f45ad804e46b203dc01900f516ae00c8d548b53009c67f45a7803231d22d2c02724e9168600c904489b3009c26c459f803227c223ac01908e916760138f008b37009c4ac457d804e1dba2bdc0271dc91596013913e8ac3006459e455f803226822a6c0271911152e01386808a8b009c90c4415804e105229fc0192a9d146600c900e89a7009c67440c38032030a265c027131501fe00c807e89670064ac044b180324b82255c0271241126e013891c88e30064a47446780324a1a22fc0270d35116e013890488a70064a074445803227d2066c0270199110e01388f48853009c47940eb803203aa201c01913e5100600c88b687df006445943e18032279a1cbc019142d0e3e00c8a08871b0064505437f803228321b9c01913f10da600c8a2a86b300644f24355803228d2196c019141d0c5e00c89ea8617006451943098032284a17bc01913ed0b7e00c89fe858f006450a42898032286a143c01913c509ce00c89ec84e300644f4426980322882124c01913c1090600c8a4484470064222420b8032290a0e0c0191431062e00c89ee82a73e7c679411b98e605c2079c08b1b9a361c797408381e6020c16182bf02360c745ee870d0046196c18f835482370afc07980090586020c971802f0236001c0a9865b0d3e)) (q (ReplayFast.packedGroup 6 0x14600d83bc8097006c111402f88860d42011c56920ee1984006856900460c7c8664023a0ee199a00dc0510046006c025888d0c2601fc0178005091e23ec04182c3077d00be03f801b004654d403883ed26d6329430c80030bfe398c2ca802e80ff01fc02882791fa6006c011888d01060304289407f84f2006c0119535111a184c30d804b01060afc28984a92b1235f430383a480e3006c0119535095a012e025807107d20144359868b0046006c446936b011601fc0069310811718642ad801b0046000c2ff8e630a8614b443387b71f0a08aa03fc023009601c400d888d00a21a9c1d284a311c201fc3a583af05860dd4304407f898e3322038c04b00a2440c359802300360dac65282c300a2008c00d855705923e0447d8fd31835014600d802301e62232025c023003654d2011c6190116026c21c910300460144081809b011610e48818023013a006c74580710586012c86c8ab503763d2a028c08b087201c404182bf058601fc292404b8136022c21c874f057e012c028409d8856022a04dc09b06d6022c21c80710586020c0af409b85860d6c038809b01062c5c05182bd0312296a04dc08b087201c41ad80d88117006c7f4808b052e027404d807107fa020c1b582bf057a2c5c5878b050146326a04ec09d01ca01c486c8ab5040e01ac1fe82bf01d5026e04d806b020a01c41fe809d156a0afc10380eb857a2c3c15d8b048137022c7f4801b052e026c011852f023a01c43a78083057e03ac9a3411d80363fa404580710136041414b801b02e232fa082c09b21b10396011807101163fa41fe801b047e0a5c587814701c903ae08289bb0b82438c9318410813701c416183af057e2c1c30980830e9e022c0b387290b9e061408e809b03ee415c0ab80388137020c0b387290b9e061408e874f01163fa4038801b0716410c04d819f08e203ac0f4815b2059067e2e7874f003607f41a5836d0a66078c0cf81e985fe18220cfc15b033d078e4ea819f80722c1a0c2c411256a026e00e8025013643440fe416781061d3c03883fd0036103410095cb11862ad45828b0f162e31ac58e409d81163fa404e408b811600141619068820b094c568825081170b0c04540fd82e6404a045c08b27223f442b380c900460054297857f082a0ba2045c16720d203cc86c801b1dfa32fc2d7808a81e74364041851281e315fc7e88567002a124a038c0f104f2006c3a786130c3203cc1d7958906ea13f40028ceb046e3f1c29c8015002e104421c842b20e214044b4874f00361a9c69784c90eea03f4038805481e703c400d9589057e09e4082843901e6059e46d853903e61042079c279057e1d3c18e8cf301e2006c3d7861904f2006c2b080f2820b440c0258fce81e309e4078409d80360a5a028d1971a220942017d33f0037006c0f982c3201900a681084b68037186400d4021870e0ad200dc029097a059c01082bf005e0db40028051075e0b0c0c292dd09b6041431580f1042a39c400d90a30866421c5bb4051805212f4220402f857e1d3c0b38021005212f40528365013a146c84385dd0c260b0c1d7855f00a200bc2db838080a310cc1c082fb079d00be81c903e8053059c0f1802908720084017874f057e0b0c2fe92dd0abe084c2db861303d2068c0fe84a91cfe12441b6821500a2067a0f4c02f064600bc16182bf25ba059c2848325042600ac7ca89cf0bfa0084766810483c700842564185857e059c1b292dd00420614017837b07c649841918ecd033f097458e87390fd9061616185fc820b00bc0528b17057a041405191f682db19141028ef482d755ac2844167a1b21252098c01521f50476356881e81db0c847f88f1a81c734c4068c49d2205012e1de82c300950306988860880970ef43a780ed088217bc15f808301a216848818e3325ae030433e86bf1376008425392fd200a40ac07186e506ba3a34112804b049d03b630c83bc81a3034407690052b4e055c190803116c503b606082c3077903461de82c307060c32033c365200a0b5cad281770d0e084c0a8805f03fa067c0d1806726d2117a060c4ad0b4102fe109812d0182166c67c406380c616b2043c30f043e47cc0c287c080cb19bc8d981e9066100b627d90b7108e220482688450fde214439e83a9253e48f40c995630d9e1fcc05386ff0c46228408e821f01a2059a006c00d00ca00c4016406586d60036032803f198e0ae465e83af16c612ac10886db0e221d1449d83e7010601941ff803f198e0ae465e83af095640c41088fb70dbe516c38887451276003404380ed017e17e465240ed807e019410882b91f6e331c255903101060ffc00681570909021e043815729fa14d40f9816c810f46340e5834329f90036006808300ca0ffc01f8cc7095640c415c8cbd07d21d1404389a7254615b4076918d02ad03b6345840f079a3972043c03f21e6003401f80650572020c66384ab04223edc36d86df197a516c38887451276021c05fd0d70b4d021e1d78b63253a07244ea8fa9010e09e4a799588810f2d8c20c82b703c5003601f8065198e1b6c36f821105723edc5b18711095640c474e808307fe0ac40ab81c9253a32f41d789d51f522f5c3ba918d0bf20fb411180e90aee329447d8087001a106c6d082f91b1d021e31f8087001a3d147ac8eb902d636ba043cf3505f23bea032c03f09ce) (q (ReplayFast.packedGroup 6 0x50c27a8645041220aa08ac2b71515043e1af80d680f3199436f95b309a2004403c402d805a04d4462410b875a53c4acf8849108a0edc4458fc4806700cc59f40dd81ba448a016d0b7108e4134107802d027226ca06ec671075642dc42388811092222c3f48793108a1d0c1b0935b1dce50bc2c193eb0c46045c0378591260a1f043df878d10da1f7c0a5864f05a60edc94f403381ba2c1c15b8b1f168a13c40858ab9027e2d149fb884b10ea211482988510bce0eb406e8213071a083c069919f12f2567c83a8625014a0224019821b122e297c0438169031a2ce44bf876503b22d2c2838b4280ef046c03b410b968a06bc08582b70229042e06e8b0681370cdc345815700fa0db404d40fd8162174a06ec13f0bb20b3c5a285850719031e0cf912881832d8c213407b82063db203cc3bb26b9002e005910280bb4b746f14023851e008a02bc11b2a69010e2f388ea805f02940d9829704b608a2005c00b005e3264068400b805e326403d800b0086329c07e400b805e015c0638079193201ac1fb8569052a0024653805d056e01ec14795d100164b8c19480c103b5002e31e80dd00160044a9a40dd9bbe1a2c5ae813f17022bbc27d84b50659031e928802e80f7319c0174079805e010c1fb924f00f2252412e4079805e32640de851307ee015c14a909880b3101c025405797ba00be017805909fa0fdc03c93910c1e031c2f880570582180c67d407987ee00bc27e9391089d016627e8043047214e465381f30a6a404c03f80e10b56016410991c080af037470f402f805e006c02181f300ba0fdc02b8ca7051e01e403d832f17c21534118826f005e0a54035810b14d2070c12e8b51029a380a085c13f0b52152c4898541021e1c8c1088b2919e60ed428981ed036e171457682df087a25e203dc53503e6329c03c804300ae00bc14791210a7601ec1728913042212fc085407b85e62cfa02bc02f051e01e414a8043042e001429d81f320260ec41d7805900ae01ec1fb8c47167d01ee9d6842307024ca42e685111fea2232017c07900860fdc7059503005e085c29d8535098201ea017c28f00f20fdca818635008605cc65381f310be00ba0b9cf2b00d6038c182950318ca0874887932f1ed6073c5a440799ace0a5402183f7194e017403c80c726f6404c7d28f99000a05ccad38cf31186084c391849f03862724447852083c71d24008870a839f1a4423941bb8e924b8c916419f833e00440e7419f801a4b8c3088749042606ec108945b033e027c9a481d51fa62f5cac4871f0255073e8c094e10c221d241098951013e07620ddd29b089242420cfc7490c22084471e4189800a33720c2c00d174500d62f2803482ff09e403f401b80360ffa0b3c01b0aed04fe00d813e82bf006c5f3415b8036154a0a3c01b0b79051600d8b188253006c23041158036045208ec01b0bc1046e00d85a6820b006c31b410380361a62079c01b249103ae00d840281cb006c55040d980362a6a05cc01b14ad02a600d82408147006c607409d80362aaa041c01b160101c600d8ab280c7006c622404d8036304a008c01b00120134038803f044610ac008806325c6020c25492df1ade0a4c0ab807d0137014c6fa4063803600440318223085e01c4094803f0145004600d809d0136088c21583bd01b202a4008850725360a5c01b80b88153006c06c8063044610ac0388129007e02a484f40d98036027404d8063044610ac1de80d9213e4b8c00840d98036027404d822308560ef40b780d90023002415b9297052e00441fd40d98036027413c8223085610941de83e9009a00fc1b78f1104ba1e041b186ed1e56151c1d140a986360d1424c8df8813b006c0318223085e10ac0268071025202741d781fd069602a400d831b08c206a486640a9807e0db204ec09d01361c1c6798af30235027600d809b00c6088c217842b00e204a4383803f013a028c5798cf325be05c403e812e81470ebc18984a8813b018c004804d00e204a4383803f0cbe006c111842f077a01c425485650922020c0a290af0c11026e2b4870700e226fc382803f013622a49718083007612a204dc01b044601341de800900e21c1c01f8d99000a0c7c6958cf3213a0d4c03582031e22006c12e86371702380c295884b1f663c3c28c828680c7006c03181ed03ea1414038870704464294026842f021e01fc14b803f1b320274041407f803605fa031c01b214a07d4111842f1972020a026c01b0e0e1c1439a807f052616d403889bf02524bc485c82eb007e1bb469c809b035e05bc1de83e904461094215840b013a018c195834919b2429c01b82530d12013468482972b120a6423f82bd0f4e028c05480d9045a1eb43d987c50ea61fe413083c9074e3aaa06cce59079220343e787fd04c20e9c71740a39b420e9c3fa87f90ea61ecc1e482591ad9018eae481cf00c502760028cf2813701fc38387050e6a0a4c041c01b1c4a088a03fc01b0e0e01fc820822308560ef401f8071237e1c1439a8129010641e4960846700220fec26889c719b2022e78d825681071c1c01f80711b3246e485287050e6a26fc0948083052e14742d1834f1e39020e383807f208200fc0388d990e0a1cd48dc90a50252314cac4824706920ebc084407f807e46e485280b90826142c00a802502b21822038c01b085a088a005c7490015) (ReplayFast.packedGroup 6 0x1d243a683b30102314c12b8109003a4294209932904f2017477e869115c1005613c80450102019c03f82a90556314c0098015002e012406083b107661d3404a845104ae08742a0916b2299025613c87af00fe015c067821d0da624d470a81ad098a02545c78b8a819f0f2c01940c1808a012400b8015002609e4040807f05520aac62980570182093406782370a7203641a38e8908260ebc26781fc81b300cc13c807f05561ebc07d83ca819f012400a821d04660d3c24640c188a2095c10e85410b0e109c81584128103025c95d4067808a09e40058081000e084cad380c129e6554429b853909523e8c033810881830114040821325c6439a04ac1550d223cbc6c38f76810309e4109807f055604341d8818906923f4c04f81d4808b011404040918eea0dea040c27918a65622022c08104f2025c80d80450abe4b740638f9509060ec41d78cd9045e07f2040c279012e406c02292dd03961dd40e880c707620aca03dc74d28260302020c939290200acad38cf3029e1c9403f81c70056084c02280e1008207f400384a904ee056c214403d80f600f4a408045042600acad3815303a612a403f81231fba4a0c0708095085226aa01ec03d2066011c4d385370da60204a41889b0a7e030c12b838b01221cac047c2b500fd020601e89a711aa087416d810d0da640cc29d8539008e01ec11e94fb19e61c8403f91d104d632e40ba84a8807b00f496e823d00fe02e403d84b10abe0204284403da5ba08f40d0821300f601441fb803d07d202e4ad380c719e6054c067807f011e199439082990f4e4394175945f05b647440848cb909523b2423f804b020610941b3822b0f5a1d4ca724081875e0ec404040d7854a01fa03dc0b900f5033e96980c799560cd401940bd810a3b343288a531a2902e636f87490e164b740b791fc81034ca437481ab05220a9410092391a9607f202bc057027d01de39d8503074210fc43c889d2249015e537828700ae02cc52d405780fe012c143808100ae027426d84f709e201dc0cf8aa680ef03a42fd8076813b17642bc4081850e083c0408a872376175430288b88103015c143820f00960144063819f1506137c8cf8a771fc600341e183d101022a1202bc28709ae015c2ea85d9150e2ad44bb84f9117e29dc42388130139015e14392dd09ae012c16280b9156a29dc27c88bf01fe03a4423881308420ff402b40b9850e02e427c858481730ee42bc8286813b0034542809d07fa107a04ec5d9050e135c028804b041e3f8c1e183d1010301945404071a3e2211c440904d108a1fbc27d86cf073214a491e89b320f60de40194025804a29ac322802501ae01c4225868b026a11ac19d82eb05e2077c05e407181ae1d040408287041e01c4a7890f91f5a137404e408181ae1a2c01281350c8a212444580b904e632441ad80808173083c06b8025026a1914345808106b6531c5354081895204cc17592e30cca3e0a012c1170c8a1a2c06c8025049202e4a788849108a222c40b810f149a1a1c0bb921f1fee0f0c2569137297e293a012c0d90d1604e434582eb026a04cc06780d901ca009404080e70cda1074956802725c5039e0ef8a54810319141758ef509660204424888b021e2982012c13905c60b8433f8017004a049c690854481cb033c8fe816f0b99036606780d701b2112492991fc81b3033c06b844b0c22039c10780d9013a039426e8a7f234e149a073c741062e062c0cd84dd0dae0a6c25c40d98c8a53c4424882d0296137423c40d7826a0bac02940cf822e191417580d701ce01c4423884b110221d408a9027019e296405c88cd119e1bf455a82b707b2292a067c04b0d16191409a82eb01ae039c03888491116043c06c80eb022a409c0bb81330e820f440b984f10346084c56981fd014a033a08ac64501ce1a2c1758665026a04cc77a816d05e204520b9c64501ce01c4424888b021e036406b868b05d6199409a81330c724bf40b6835b022b253453a40eb895a051a073c0d70d160bac33281350266045c32282f70492045442488471116220408780d902ee084c07581a308ca07f40258117049204d409980e70e06477c1ac83170b6243aa075c0eb0c72062c0b68454822b0bdc27988bc81af1a2c3a08645027203641af80d71122213403882f709e6148a038c20f29e2502403840d984e2036446e88df153a13cc8ef95a9022904d617586450d1604d433281bd01d60bdc0b984a9036d05ce09a81bd05ee05cc17586450d16199470981570e82073c1388445242219c406b93db062e22240f087e7067a0b2c1b68152839f03ac175815704262f5c0bb852323be2124423884b062e20b44408875135611ec37e844b06b23fdc90f82b7095a0f442e141bd8c8a05cc10787411055045654b8a7b07b204520dbc5d51f1d05ce09a84f314e904d627881348297184453641358e821914175868b0a462124416888b08f6043c22581351c26055c0ef921714c204e4355414387ae4a8a09ac68b0c8a045c3a08523109220b423d844b1116043c09a41399fee37a490f413585d6012c09a8157149a04e471b935d1992142c41292c1035613ac9a281368273004421582271c3904d617591b903be05bc7d681351bea04dc008903d03b504de175935d18fa009c09b4135a3722f5c20981352a6a172c7d0413583a6146c66841178e82)))) (q (q (ReplayFast.packedGroup 6 0x2043d381570aba0d6c028802907ee00cc099808b007632947c08f851cc6000c31e82750196228c17a8ef71df2106c6c8403b811612a40ab8bd7010a3f4c04087750176067c2b583b10a120164025842d0075022e0ab80850aba0144014888d033e0efc33285811ee902160ab805100524b8c06d8665077e4d1c78c4083819a3a64803408180623df203ec3ed00a101ee58e82b7166901de09f82bd162e2c74588864129a5019e1f4805080c70eac33a81dc80bb345ca9a402d83261cec27d85290059016e57e94f0809b0ec419c4029805212a400680130a26016c026801b04f200a4009895f00ba0dac0ab8033171e11ac08c823480bb0134014895f00b600c43a68279002624cc636807f0e9a0ed40f68031197a0e241c5801b04da134c5c781571ace301a02dc031009a00343a68279007a00a4009800907ee1acc34f83b503da07bc0d3805b0a1a10f402e95d107121cac031815706d20fb42c5406384f2015c2b084ae80bb143413c835d1f4e02f40ff807e80b709e4994956d2ad607fc4ae404d809a0034031404d80ba00a400982790952542c00d807f00b60134a0484f3108e220409f85d70e0234fc185914315bd01360268acd00ce0e545b5404d810602a402684f5015e0e54a5240678e8613d4685911f008a211c1aa813d2859017609f806700ba097402f818480cf1a2c031c0290951017e2eb8077051101760098ac68053004c0148ac7027e004c014837307d2004c2518029008a01741e88425001209e4a78959d10963ecc96e83f5016617646de8d7b1b9a115c07a405d89fe05fc09f8ac127f6212c7d98845102e21243f2829908fe002469f825d06e62b0c8d2913725420a2ca058315224600ccad28aba805301142cf84a3002600a402e825d00be2d440a6809a80bf04f427a852710921e4c1fc813f018a0dfa02ec0092b4a0abc019402989462e1c09e805d005100fe2e6909d0dbe00fa02ec25d04f201fc004839b006656941d083951bbe2d5c0b281c50f1e1e543f3889127060b2c02e80a300c611bc86585cd0d060a4a02ec6711f8a2e8c13d8b64807f07b4ab94029894604f401f8013174201746fa8fd504f2010478487af1b2e04bc05793410aaa00a202ec01304f20ec41d78dfd06ea01047ea85cb1b5205742aa8641174500fe251800906b64bbc701401380be019c0028cf30e420174a7d8213007e01ec03e801303b207540fe84a90b3a122c050930e8027017c033800519e61c8ca7d803f001209e40fa81a11fc20d5c29c85972aa24b4c009407d80f6017c033800519e61c940048279011d01ee02f805d04f23b7c03f406780ba09e4ac480d700ba5624028805f29f6084c01f827900ce4b4c03d801f23f501ee02e821304f2562402f94fb00a2019c01f92d3241a0024190851f064e42bc1a981531d9204a4025406780ba562413c807f054e019c02f94fb0952084c1fb805d04f2017c13b800902a231ecac4807f054e167404c804a80cf007c00e405f80ba017cac4817f054a084c01982a700ce0ec41c0803f181a09e40d48f8480cf017402f958902fe0a94109800904f204bcad3807d269a12a202fc05d002f00cc1098279236e08dca7985390a76007c86b91fb275a005c0aa405d82fe09e401e805b009500fe13c8019033e00fc03f405b80a2002413c89472122345a023c5d7073a327a022c27900ad00fe68b804a8053176c105401385e6004a00fc03d15a5005e1ed801705023b8c1428e9e802f0f6c6c683111ab1002600b8029003e162402f82550012046c4b44029aaa6007e004827900963f8c03f4017802e007c151862b04f201fc15482ab0012046a00fc279007a31bc00f402186560524019401f802e324c13c8041010a194400f8d14803b031c1d883af0029005e13c801704264b7200bc27900fe0aa401e90350a7614dc66189a7008e487400e80170126030c8ea821d0e4e331200bc279243a269c03f82a9055640d429b8cc31e06005c084401d84f201fc15482ab206a14dc66189a7008e4874781855f199a095c00bc9350439005601c80290065004e10e80328013005413c8c5300fe0aac154800919d60ec4ac4809725ba157c66c802101224d22004c01d001209e403f82ab002a314c01f9341236e2354939831f0026005c022805500b61d2484e84a9230246f44ce81ef0839016e872808a80ab0044289404599e6076c3048723016d00fe13c95890ca2561c0208d15010a007e0c08056803b09e400a870d00fe0aa41558c532b12025cac392dd0abe0104003821319b20ec4010809f0eea075a004c27900fe0aa415580150012314c3a6801d003e00fc35683af06d61a84ac4855d013e025c96e81fd0eea3e5201fc00700b61f3200fc01d04f2005462986b304f24e1cac4401d84f2005401f807f0556314c005870d268246dc46a8ceb022653ec3d7805500ae3ebc0c08e11095e0a346fe401584f2011403f82ab002a0324078811c802b011413c80151f8e001411c85390102019c03f82ab18a61ebc02e83b503da02540068cbd01f60e2c00e801f00f6104c10e8513037102560aa8095018248b413c80b515c2057c57893290a1e372a060c2790d22361c2d79594812b0e44797405d84f2011400a8fc7000a020462987af02aa08e429c853700ce01fc154872307660174125834d24de3f5410e405d84f2) (ReplayFast.packedGroup 6 0x1eec3ab91f30b320d84338810a802b01242b1807e801b096c13290750091000e00a8033004a04fc001801725ba16bc028800d02762ad401494d4801b003400180170b5e014400a8033004a097400c8029162e2ad416788aa80330054001801725ba16bc0ab8d60802f005c0128015001a033c12e810500061d24229815700a648b4039863d06da4a9400c85cf02ee051c00e8263083900768dc80cf00e60a5c15b83af00f20cfa00cc01500a6055c2548ac5072e02c46b04017804a005400680cf04ba0414001874908a60294029922d00e618f403092a517222b1406a8b828007005401992e30c22084c00b80030032375c00e82950056320c0b782fa803b10eca9a90990db6078a00cc00d0951000e15b806925c600341b682130c221d2401985cf003a000c85f93490032008414a802728b64a8c49b834107ad008600e80030426184490990d70042516c08d402182de1fac8ca401d8c22396a00bd2e3002a00341b6825d0c221d240128051033e01fc1098453027e005c58b82bd162a4f3c422881705fa2c3c0908fe300ba2c4c1e180a500c9005e03f8213002600740868016803b00cc3158c73054a39dc01582fa802b00943a4800d020a007497181df04261c7c002802100fe1fb4009862b18e60a9c152802b017200dc00a4021a5c600143a4871f0c22003412e810508a604fc13c8069056e1e9c02483ad0bce00841448943172e2d5c06986710b6605943bf87d310e609fc133804f01ee03e483a858f0daa1b440468199015a0862010c049027e4f3c0a68b55123e246c1bf876502d22d3200ec00d04ba04140128453027e007413c8021279e053442288471096214441b904d1f660adc02493d7059e00fc1b9837f0da60cb40c98045299a0b1a022c2cf001a04143a48453083647fc0e0893b058e18f41be403f859e04fc2f383ad20a6016c06993a92b3e189410d808901fa0b4405691f311da01b43e08551010e1d7c0cb8abc8043009400e800d04ba04143a4845305122b1c16780b1007e0a549609445245a2e1c31e8037027a3fbc15b802116ae012416a80d307be2d9201fc28901620b3c0128453027e0adc02480d301ee1dec3be9053209a41d412d8297000a00fc5b2819312fa0f1c0be817b01c500760228ac7003a2c5a022c5af25ba012c028813f008a0dcc55a82cf00e90116026802918e601fc0058044809b003408282bd00fa2c42020c2b70091009601282b700ad00e6025803900a200a405782790082015403f804584f203a42fd80070e1a3f4c0028033009a18741cd8d8c807300e409f404184f206bc96e40398072007402f8ba2807301ac057801d035e04fc7d78ae2803b021413c81af0b9a00e4005945b003a0104ac481f30aa900760058279003a035c2f8958880730214028802904f206bc022800700724b74ac44039875e1d24a2d82110b9a09e42aa819d026200e2022c04500a200a413c913d000a3f4c041408580a200a413c870d00ab06bc13c92dd00a9020e14e803280ab01440148c72804b01fc024828701a604fc53780550e92003412e8a69004a0cc402d8033014a096c14b800519e615c202ac13f14de015402485e7125a29d2040c64708f901f627a813d055901d62ec858480e73c440018df4805b0e640164067830e037202cc295051e474c5694055841e08341434049965e2ca452e838f027e1d0c0248ab709ea04f41e282ac80930e3c107813f0e8601fc1098a5d16524f340248849108a2cd44458817001a42743a4806903be410412e806704fa23445968b2500d62cac17e8b2707a20fec02a814d06ca2c8202ad041001a00cc6eb808506da173c0a086452692384c9b48136809329741c7820f027e33d427988490f26012412e86410baa10c2024ca5d29f655bc01980df164100e600e80390b9a40ac1b880328077139401e8c7280232d3c0288029000600441ad803b001a077c0dd84a9213a1d242858fd506520c8402a807303da55b41e093bb09d211742df8296807700441ad84db0a26569c67984a90e6e01cc5ae813f1c06148c42388810baa35dc883825d0e361a4437d40118092000c02c81c300963e84217803b002206ea01dc51300761422039c003200a05dc07681230376144c0a890af0b36012a02cc00d2b4e144a024c00306d6000c18c8327000a0144040802909520d941d8812b20d616e415b829725660124a2d814280930724001814f095201d42848d7d08c615ac1f6804b017e136201dc4090b39000e03e815700060adc01d802b04262f5c024805902ce021403984a32ade4a740418325034227540fd850502d5020e8b181a509c101ce01d836d00562f5c1d8804902ce4a742548177243e1a1c041807307a60b9c85886e922c5020e092929d007600ac1098bd7076201240b385cb22e6041c16e856b010620e421a804a8077021401d815719e61cdc00195a7027e097404580cf205e0a1c3c08a5d14de0c1c531820f27f61a3c2a7408bab4e1994019943b1e31021604292e302ad021602c80490b96055c81d800d06da12a41d8936902ee0fcc03940598032055a024c00b234214e429b921d00924a740ab8159023e00ec825821318f60bfc48a8d6720c248740198f8111f60be4464403b856e000e02b808506b6014401480810266000c25186b3162e05143a1924116c62f12001c0851fa6)) (q (ReplayFast.packedGroup 5 0x50bc099801b162644ec031803524690076ad380072776034200dcb09001a2ad4012801b04ba05341b6401ba9f61d34077867b0066091417d4019842604fc85b8845102e068401e801f03b204cc00885f9000e0d6c9a58b13002e50bc5844017827e478c71383c3226e2c3a002c13f216e212c43a884711021cec01495a90bae1c048b69401006610c42c6863d08b20dac1b2800504ba019c639803d1699003e0018ba3059e003c58e8269027e027458e80b304d1003e01280031746003456682cf001e09a409f90b7108a414c428895312ae114c00c8b6b07520adc02485e701a6467c4bc90750c4a4cf4044806f010d003e09f826912a6255c00b801916d601040c690b7109621d442290530e86467c83a924d014a096c1bb8609052e2b54007401984f215440204017831a07940f3813f04d21d0c58e91f71282004c052806b0c12001c099835b24810036001800d04d200e409f8ba312ee01ea006c1af004a114c02883e9000604fc006828908ea005c038832d056e01241d685e7267a4d7c00c813f0ba217248f8884508020fbc39d839f0de200cc0da86d30ade0dfc0a686732395006609f8025001a005c163813d000606bc23a845305121cec6858847209a26cc19682b70092179c42290530c1a33b40f3829f0381005e144813f070a0af2006c1af00a20fa40018025027e00e40068b1702e248fc484890d005a005c09f90b7109220b4585801904ba0074019813b0102006a00ec74d06d600c44ef8b111626257c8844019827e39ac03380330da62c22006c13f0e7606bc012845300a2000c00c8943056e01242f380d3246200740068b970d9a00845b28027244e1b4c5ab816505de178c1e3802f04ba2e44002874d0062277a013c13f08a6250c366802101a6179c1d6893f00721cec1f48f0b014e02ac01580270f2e21bc44b81bf0c16493483d9023020215bc2e4868d0c3e472a013c0d30bce0eb48298837043e41d425d81610b760732010c0d30bce0eb439d8399004203e43bd877d20a61fbc141821f11020a840b18026801b034c4a18453027e00345b28fcd07320084015c79b027a2e1a010c39901a6179c1d6873b00da00843eb87f1113a04441508027a046097a010c79d03d605ec4d9400d81a604fc2f381af08a64ca412d800d04521f5c0b2879d16ae2e1c36992270c190076069893f128606bc0128453027e06540c7819103262e5c5b2956d265200343eb90530f0621bc07b80f9249a02ac0d881b300da1d446fe87ad26de4af4727401987d204fc0388041002f47c442588751f66211482984fb0e76179c02189792752034c83a924d054215642b992ff0f8e) (q (ReplayFast.packedGroup 4 0x41940148007001209743208f8f0e1a4b4c01d4009800a2c5c09f800320ca0034563800f29f600cc1ce8f30800f2e1c002c00f001a00142798ac3027e003c00284f300a20fa4012800729f609749e788491096222c43a8b11001200a42eb89ad1e763a6c38e80350dee3dfc34a83f10ae9001e007800509e62c44019800f00a204fc0148870800b003c006802508a601441f4813f000a0dcc15e8213002600242eb807f0532001c0198d3f21fe3a6c1848815065a03a47bf801f0da626ac28f83d102f1001e09f8047058d0016006802500a2114c0078005156a000c00c8007001653ec0c1400b961209740a690a8800f00940288453001e00140068ab500322c2cab7825d000e0d9401983930c85001e006802500a2114c0078005156a55bc12e801916161b3c109813f216e211c440800319e601fc3918725000e05dc97790051622060c03b82d912160aa449a8641025a13b4a5f921f0c022c3c1e186c0800f12a4007802500a2114c002800d156a006458586cf075204fc85b8845102e21244458833109a1cec001801b2ade005c12e8b13221a19bc4ba83c3036a044401985e500920d945878007114a002c99a8e79020618f4218401b801e00940288453000a003455a801916161b3c09f90b710921fa4419884d0e760fa4584801d06b6) (ReplayFast.packedGroup 3 0x8005001e0094229813f056e26040244001800a04fc007873b001a0094229805100060a245638213000e53ec3a682b72b4e00c4ab7803300920d6c5ab83ad0bce0594000800900b20052004c13f0092179c5ab80330d1624fc4a1873b07d22d947e683e507260b348ee8f2f1722128c0778ee31cf617242e882432395001e002800d158e003c0018025170e09740038fcd056e190409f80490bce1cec24080f3088d001e12e86410512114c09f82b7009203cc2b18023056e0124144813f0e76001c24087851f2602940088ad2800f0a2409f8f8f00460052002c00f00a2000c09f8005162e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33067 : (runProg 6 (evenMask 217) (s33067,get4 s33067 0) p33067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h44 h76 h84 h88 h94 h96 h98 h102 h104 h106 h112 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4764 u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1875 38),(R Z5577 u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2860,(R (R Z7126 u94 94) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3847,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1084,(R Z4946 u76 76),Z1084,Z1084⟩,⟨Z2204,Z6184,Z2204,Z2204⟩,⟨(R u127 Z3057 127),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4172,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1299,Z5191,Z1299,Z1299⟩,⟨Z2367,(R (R Z6721 u34 34) u98 98),Z2367,Z2367⟩,⟨Z3201,(R Z7626 u44 44),Z3201,Z3201⟩⟩,⟨⟨Z579,Z4372,Z579,Z579⟩,⟨Z1492,(R (R Z5291 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z7812,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4783 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5781,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z7165 u44 44) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z4999 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R Z6411 u34 34) u98 98),Z2241,Z2241⟩,⟨Z3101,(R (R Z7413 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4204 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R (R Z5209 u20 20) u84 84),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6782 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7680 u44 44) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,(R (R (R Z5308 u20 20) u84 84) u112 112),Z1520,Z1520⟩,⟨Z2681,(R (R (R Z6982 u34 34) u94 94) u98 98),Z2681,Z2681⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R Z4890 u112 112),Z934,Z934⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5865 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2977,Z7223,Z2977,Z2977⟩⟩,⟨⟨Z290,Z4004,Z290,Z290⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z5065 u20 20) u84 84),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2328,(R Z6519 u94 94),Z2328,Z2328⟩,⟨Z3120,(R (R Z7450 u34 34) u98 98),Z3120,Z3120⟩⟩,⟨⟨Z475,(R (R (R Z4238 u20 20) u84 84) u112 112),Z475,Z475⟩,⟨Z1369,(R (R Z5229 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R (R (R Z6843 u34 34) u44 44) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z7729 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z4652 u106 106),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5337,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7027 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1046,Z1046⟩,⟨Z2109,(R (R Z6063 u34 34) u98 98),Z2109,Z2109⟩,⟨(R Z3012 u106 106),(R (R Z7254 u34 34) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4076 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1282,Z5136,Z1282,Z1282⟩,⟨Z2351,(R (R Z6560 u34 34) u98 98),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z7584 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4266,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2548 49),(R Z6896 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R Z7755 u34 34) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),(R Z4733 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1813,Z5411,Z1813,Z1813⟩,⟨(R u63 Z2808 63),(R (R Z7058 u34 34) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R (R Z4769 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,Z5684,Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7131 u34 34) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1094,(R Z4952 u76 76),Z1094,Z1094⟩,⟨Z2218,(R (R Z6196 u34 34) u98 98),Z2218,Z2218⟩,⟨Z3068,(R (R Z7354 u34 34) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4189 u20 20) u84 84),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1303,(R (R Z5195 u20 20) u84 84),Z1303,Z1303⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6731,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R Z3224 u118 118),(R (R Z7641 u94 94) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z590 u44 44),Z4404,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R (R Z5295 u20 20) u84 84) u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2636 113),(R Z6944 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3415,(R Z7845 u44 44),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z4792 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2002 u40 40),(R Z5824 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),Z7179,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3884,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 Z1161 88),(R (R Z5047 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6448,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3108,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4216 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1334,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1334,Z1334⟩,⟨(R Z2478 u40 40),(R (R Z6808 u34 34) u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),(R (R (R Z7691 u34 34) u94 94) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4500 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5312 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2694,(R (R Z6990 u94 94) u118 118),Z2694,Z2694⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),(R Z4905 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5872,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z2986,Z7234,Z2986,Z2986⟩⟩,⟨⟨(R Z297 u102 102),(R Z4036 u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5070 u20 20) u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2338,(R Z6532 u94 94),Z2338,Z2338⟩,⟨Z3124,(R Z7479 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z483,(R (R Z4244 u20 20) u84 84),Z483,Z483⟩,⟨Z1376,(R (R Z5233 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u113 Z2534 113),(R (R Z6847 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R (R Z7736 u34 34) u44 44) u98 98),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z704,(R Z4672 u106 106),Z704,Z704⟩,⟨Z1787,(R Z5375 u106 106),Z1787,Z1787⟩,⟨Z2755,Z7031,Z2755,Z2755⟩,Z3521⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨Z1058,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z1058,Z1058⟩,⟨(R Z2131 u106 106),(R Z6096 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3016 u106 106),(R Z7283 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4112 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R Z5168 u112 112),Z1287,Z1287⟩,⟨Z2355,(R (R Z6568 u34 34) u98 98),Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R (R Z7589 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4300 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1427 96),(R (R Z5256 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2576 113),(R Z6906 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3351,(R (R (R Z7759 u34 34) u44 44) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),(R Z4738 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨(R u63 Z2826 63),Z7095,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z4774 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R Z5704 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2892 88),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1105 88),(R (R Z4972 u76 76) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2225,(R (R Z6256 u34 34) u98 98),Z2225,Z2225⟩,⟨Z3086,(R (R (R Z7360 u34 34) u98 98) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4194 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1307,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1307,Z1307⟩,⟨(R (R Z2399 u102 102) u106 106),Z6744,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7647 u34 34) u44 44) u98 98),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z620 15),Z4422,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1506,(R (R (R Z5299 u20 20) u84 84) u112 112),Z1506,Z1506⟩,⟨Z2658,Z6962,Z2658,Z2658⟩,⟨Z3433,(R Z7849 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z908,Z4836,Z908,Z908⟩,⟨(R u104 Z2009 104),(R (R Z5843 u106 106) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3980,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1171,(R (R Z5053 u76 76) u112 112),Z1171,Z1171⟩,⟨Z2300,Z6464,Z2300,Z2300⟩,⟨Z3112,(R Z7441 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z455,(R (R (R Z4227 u20 20) u84 84) u106 106),Z455,Z455⟩,⟨Z1338,(R (R Z5219 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u49 Z2515 49),(R (R Z6819 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7695 u34 34) u94 94) u98 98) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,(R Z4624 u106 106),Z676,Z676⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5327,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2698 u84 84),(R (R Z6995 u34 34) u98 98),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z964 u84 84),(R (R Z4914 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2089,Z6019,Z2089,Z2089⟩,⟨Z2991,(R (R Z7243 u44 44) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z305 15),(R Z4052 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1259,Z5078,Z1259,Z1259⟩,⟨Z2342,(R (R Z6540 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u63 Z3136 63),Z7487,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z502,(R (R Z4248 u20 20) u84 84),Z502,Z502⟩,⟨(R Z1388 u95 95),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2538 113),(R (R Z6876 u44 44) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R Z7740 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z712,Z4692,Z712,Z712⟩,⟨Z1796,Z5379,Z1796,Z1796⟩,⟨Z2764,Z7038,Z2764,Z2764⟩,Z3536⟩⟩,⟨⟨⟨Z159,Z3827,Z159,Z159⟩,⟨Z1071,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1071,Z1071⟩,⟨Z2142,Z6120,Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7288 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,Z4132,Z364,Z364⟩,⟨Z1291,(R Z5176 u106 106),Z1291,Z1291⟩,⟨(R u38 Z2359 38),(R Z6696 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3186,(R (R Z7594 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z551 79),Z4320,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5272 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z6913,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R (R Z7763 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4747 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),(R Z5525 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2841 127),Z7106,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4779 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z5770 u106 106) u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7158 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R Z4985 u76 76),Z1129,Z1129⟩,⟨Z2236,Z6336,Z2236,Z2236⟩,⟨(R Z3096 u44 44),(R Z7389 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4200 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1317,(R (R Z5205 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6754 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7651 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4452,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1510,(R (R Z5304 u20 20) u84 84),Z1510,Z1510⟩,⟨(R Z2671 u20 20),(R (R Z6972 u34 34) u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z4879 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2062 104),(R Z5852 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),Z7215,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,(R (R Z3984 u20 20) u84 84),Z275,Z275⟩,⟨(R u88 Z1211 88),(R (R Z5059 u20 20) u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2318,Z6492,Z2318,Z2318⟩,⟨Z3116,(R (R Z7445 u34 34) u98 98),Z3116,Z3116⟩⟩,⟨⟨Z470,(R (R Z4232 u20 20) u84 84),Z470,Z470⟩,⟨Z1343,(R (R Z5223 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u113 Z2526 113),(R Z6835 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z7724 u44 44) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R Z4635 u112 112),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5333 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R Z4920 u76 76),Z969,Z969⟩,⟨Z2104,Z6052,Z2104,Z2104⟩,⟨Z3002,(R (R Z7248 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1265,Z5112,Z1265,Z1265⟩,⟨Z2347,(R (R (R Z6552 u34 34) u44 44) u98 98),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z7573 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4252 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1393 u95 95),(R (R Z5244 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2542 49),Z6888,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R (R Z7745 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z721 u94 94),Z4708,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1808,(R (R Z5399 u106 106) u112 112),Z1808,Z1808⟩,⟨(R u38 Z2769 38),(R (R Z7043 u34 34) u98 98),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3553⟩⟩,⟨⟨⟨Z174,Z3831,Z174,Z174⟩,⟨Z1076,(R Z4938 u76 76),Z1076,Z1076⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z6132 u34 34) u98 98),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z7297 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4152,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1295,Z5186,Z1295,Z1295⟩,⟨(R u38 Z2363 38),Z6714,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3197,(R Z7603 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z562 u76 76),Z4348,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,(R (R Z5276 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u113 Z2621 113),(R (R Z6922 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R (R Z7767 u34 34) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4751 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1863 104),(R Z5567 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2850 127),Z7114,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z4766,Z758,Z758⟩,⟨Z1887,(R Z5583 u112 112),Z1887,Z1887⟩,⟨Z2870,(R Z7127 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3848,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1085,(R Z4947 u76 76),Z1085,Z1085⟩,⟨(R Z2212 u44 44),Z6188,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),(R Z7344 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4176 u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1300,Z5192,Z1300,Z1300⟩,⟨(R u38 Z2368 38),(R Z6726 u44 44),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3203,Z7629,Z3203,Z3203⟩⟩,⟨⟨(R Z587 u44 44),Z4374,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1493,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R Z6941 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R Z7813 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3699,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4785,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R Z5785 u112 112),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨(R u49 Z2921 49),(R Z7166 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u88 Z1156 88),(R (R Z5017 u76 76) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2276,(R (R Z6412 u34 34) u98 98),Z2276,Z2276⟩,⟨Z3105,(R Z7421 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4206 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R (R Z5210 u20 20) u84 84),Z1328,Z1328⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6783 u34 34) u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R Z7681 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4484,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1522 u32 32),(R (R (R Z5309 u20 20) u84 84) u112 112),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2684,(R (R Z6987 u44 44) u94 94),Z2684,Z2684⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z4900 u112 112),Z935,Z935⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5868,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2978,Z7226,Z2978,Z2978⟩⟩,⟨⟨Z294,(R Z4024 u106 106),Z294,Z294⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2329,(R Z6520 u94 94),Z2329,Z2329⟩,⟨Z3121,(R (R (R Z7451 u34 34) u98 98) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z478,(R (R (R Z4239 u20 20) u84 84) u112 112),Z478,Z478⟩,⟨Z1370,(R (R Z5230 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u113 Z2531 113),(R (R Z6844 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R Z7732 u94 94) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z696,(R Z4656 u106 106),Z696,Z696⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z7028 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1048,Z1048⟩,⟨Z2121,(R (R Z6064 u34 34) u98 98),Z2121,Z2121⟩,⟨Z3013,(R (R (R Z7255 u34 34) u98 98) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z341 79),(R Z4092 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1283,Z5137,Z1283,Z1283⟩,⟨Z2352,(R (R (R Z6563 u34 34) u98 98) u118 118),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4268,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1410,(R (R Z5252 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u49 Z2550 49),Z6897,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R (R Z7756 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1814,(R Z5412 u112 112),Z1814,Z1814⟩,⟨(R u63 Z2811 63),(R Z7071 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R (R Z4770 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1913,(R Z5698 u112 112),Z1913,Z1913⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7132 u34 34) u44 44) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,(R Z4953 u76 76),Z1095,Z1095⟩,⟨Z2219,(R Z6216 u44 44),Z2219,Z2219⟩,⟨Z3071,(R (R Z7356 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4190 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1304,(R (R Z5196 u20 20) u84 84),Z1304,Z1304⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6737 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7642 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4408 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R (R Z5296 u20 20) u84 84) u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2645,Z6945,Z2645,Z2645⟩,⟨Z3417,(R (R Z7846 u44 44) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),(R Z4795 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2004 104),(R Z5828 u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2943 113),(R Z7186 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨(R u88 Z1162 88),(R Z5048 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6452 u94 94),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3109,(R Z7435 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4222 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1335 u94 94),(R (R Z5216 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6812,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7692 u34 34) u44 44) u94 94) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5313,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2695 u84 84),(R Z6991 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3467⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3761,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z960,(R Z4906 u76 76),Z960,Z960⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨Z2987,(R Z7236 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R Z298 u102 102),Z4040,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1235,(R (R Z5071 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2339,(R (R Z6535 u34 34) u98 98),Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R (R Z7481 u44 44) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z484,(R (R Z4245 u20 20) u84 84),Z484,Z484⟩,⟨Z1377,(R (R Z5234 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u113 Z2535 113),Z6873,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R (R Z7737 u34 34) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z706,Z4676,Z706,Z706⟩,⟨Z1788,Z5376,Z1788,Z1788⟩,⟨(R u38 Z2756 38),(R Z7032 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3522⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1063,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1063,Z1063⟩,⟨(R Z2133 u106 106),Z6100,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3017 u106 106),(R Z7284 u44 44),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z349,(R (R Z4122 u20 20) u84 84),Z349,Z349⟩,⟨Z1288,(R Z5173 u106 106),Z1288,Z1288⟩,⟨(R u38 Z2356 38),Z6628,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3175,(R (R Z7591 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z525 15),Z4304,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u96 Z1433 96),(R (R Z5257 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6907 u34 34) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3352,(R (R (R Z7760 u34 34) u44 44) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R Z4739 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,Z5451,Z1828,Z1828⟩,⟨(R u127 Z2834 127),(R Z7096 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4776 u20 20) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1922 u102 102),Z5706,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7136 u34 34) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R (R Z4975 u76 76) u112 112),Z1108,Z1108⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨(R Z3092 u44 44),(R (R Z7361 u34 34) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z406,(R (R Z4196 u20 20) u84 84),Z406,Z406⟩,⟨Z1308,(R (R Z5202 u20 20) u84 84),Z1308,Z1308⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6746 u118 118),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7648 u34 34) u98 98),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4424,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,(R (R Z5300 u20 20) u84 84),Z1507,Z1507⟩,⟨Z2664,(R Z6966 u44 44),Z2664,Z2664⟩,⟨Z3434,(R Z7851 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z4841,Z910,Z910⟩,⟨(R u104 Z2010 104),(R Z5846 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),(R Z7197 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z3981 u20 20) u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1174,(R Z5055 u76 76),Z1174,Z1174⟩,⟨Z2312,Z6472,Z2312,Z2312⟩,⟨Z3113,(R (R Z7442 u94 94) u118 118),Z3113,Z3113⟩⟩,⟨⟨Z459,(R (R (R Z4228 u20 20) u84 84) u106 106),Z459,Z459⟩,⟨(R Z1339 u94 94),(R (R Z5220 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6824 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z679,Z4628,Z679,Z679⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5328,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R Z2699 u84 84),(R (R (R Z6996 u34 34) u44 44) u98 98),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z965 u84 84),(R Z4916 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2096,Z6032,Z2096,Z2096⟩,⟨Z2992,(R Z7244 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,(R Z5081 u106 106),Z1260,Z1260⟩,⟨Z2343,(R (R Z6547 u34 34) u98 98),Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R Z7488 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4249 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1389 u95 95),(R (R Z5241 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2539 113),(R Z6877 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,(R (R Z7742 u34 34) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z715,(R Z4693 u112 112),Z715,Z715⟩,⟨Z1797,Z5380,Z1797,Z1797⟩,⟨(R u38 Z2765 38),Z7040,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3539⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1072,Z1072⟩,⟨Z2143,Z6124,Z2143,Z2143⟩,⟨(R u63 Z3031 63),Z7289,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4136,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1292,(R Z5177 u106 106),Z1292,Z1292⟩,⟨Z2360,Z6700,Z2360,Z2360⟩,⟨Z3194,(R (R (R Z7595 u34 34) u98 98) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4324,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1454,(R (R (R Z5273 u20 20) u84 84) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2598 49),(R Z6915 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R (R (R Z7764 u34 34) u98 98) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z4748 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1852,(R Z5547 u112 112),Z1852,Z1852⟩,⟨(R u127 Z2846 127),(R Z7107 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1934 38),Z5774,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7162,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R Z4988 u76 76),Z1141,Z1141⟩,⟨Z2237,Z6404,Z2237,Z2237⟩,⟨(R Z3097 u44 44),(R (R Z7390 u44 44) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4201 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1318,(R (R Z5206 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6759 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7655 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4456 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1517,(R (R Z5305 u20 20) u84 84),Z1517,Z1517⟩,⟨(R Z2672 u20 20),(R Z6977 u44 44),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u84 84),(R Z4883 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2063 104),(R Z5853 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2961,(R Z7216 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z281,Z3988,Z281,Z281⟩,⟨(R u88 Z1212 88),(R (R Z5060 u20 20) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2319,(R (R (R Z6495 u34 34) u94 94) u98 98),Z2319,Z2319⟩,⟨Z3117,(R (R Z7447 u34 34) u98 98),Z3117,Z3117⟩⟩,⟨⟨Z471,(R (R Z4234 u20 20) u84 84),Z471,Z471⟩,⟨Z1356,(R (R Z5225 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u113 Z2527 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,(R Z4636 u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5334,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7000 u34 34) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1023,Z1023⟩,⟨Z2105,Z6056,Z2105,Z2105⟩,⟨Z3004,(R (R Z7249 u34 34) u98 98),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z331 79),(R Z4064 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1267,Z5114,Z1267,Z1267⟩,⟨Z2348,(R (R Z6555 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7577,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4256,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,(R (R Z5245 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u49 Z2543 49),Z6889,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R (R (R Z7746 u34 34) u98 98) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R Z722 u94 94),(R Z4712 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1809,(R Z5401 u106 106),Z1809,Z1809⟩,⟨(R u38 Z2773 38),(R Z7048 u44 44),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3832,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1081,(R Z4939 u76 76),Z1081,Z1081⟩,⟨(R Z2159 u44 44),Z6156,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),(R Z7321 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4160,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1296,(R Z5187 u112 112),Z1296,Z1296⟩,⟨Z2364,Z6716,Z2364,Z2364⟩,⟨Z3198,Z7606,Z3198,Z3198⟩⟩,⟨⟨Z567,Z4352,Z567,Z567⟩,⟨Z1471,(R (R (R Z5288 u20 20) u84 84) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R Z6930 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,(R (R (R Z7768 u34 34) u98 98) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4754,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1868 u98 98),(R (R Z5568 u106 106) u112 112),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u127 Z2852 127),Z7117,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4767,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,Z5585,Z1897,Z1897⟩,⟨(R Z2880 u40 40),(R (R Z7128 u34 34) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3849,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1086,(R Z4950 u76 76),Z1086,Z1086⟩,⟨(R Z2214 u44 44),(R Z6192 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),(R (R Z7348 u44 44) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4180,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1301,(R (R Z5193 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2371,Z6727,Z2371,Z2371⟩,⟨Z3209,(R (R Z7638 u44 44) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z588 u44 44),Z4376,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z5293 u20 20) u84 84) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2634 113),Z6942,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R Z7833 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4789,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z7169,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u88 Z1158 88),(R Z5019 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6432 u44 44),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3106,(R Z7423 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4208 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R (R Z5212 u20 20) u84 84),Z1329,Z1329⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6788 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R (R (R Z7688 u34 34) u94 94) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1525,(R (R Z5310 u20 20) u84 84),Z1525,Z1525⟩,⟨Z2687,(R Z6988 u94 94),Z2687,Z2687⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4902,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5870 u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2981,(R Z7227 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R Z295 u102 102),Z4028,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1224 88),(R (R Z5067 u20 20) u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2330,(R (R Z6527 u94 94) u118 118),Z2330,Z2330⟩,⟨Z3122,(R (R Z7452 u34 34) u98 98),Z3122,Z3122⟩⟩,⟨⟨Z480,(R (R (R Z4240 u20 20) u84 84) u112 112),Z480,Z480⟩,⟨Z1371,(R (R (R Z5231 u20 20) u84 84) u112 112),Z1371,Z1371⟩,⟨(R u113 Z2532 113),(R (R Z6845 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R (R Z7733 u34 34) u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z697,(R (R Z4660 u106 106) u112 112),Z697,Z697⟩,⟨Z1770,Z5346,Z1770,Z1770⟩,⟨(R u113 Z2745 113),(R (R Z7029 u44 44) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1051,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1051,Z1051⟩,⟨Z2122,(R Z6084 u44 44),Z2122,Z2122⟩,⟨(R Z3014 u106 106),(R (R Z7256 u34 34) u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4104 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1285,(R Z5153 u112 112),Z1285,Z1285⟩,⟨(R u38 Z2353 38),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),(R Z7587 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4296,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1421 96),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2569 113),Z6902,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3335,(R (R (R Z7757 u34 34) u98 98) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z731 15),(R Z4735 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,(R Z5414 u112 112),Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R (R Z7072 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u15 Z765 15),(R (R Z4771 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),Z5701,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7133 u34 34) u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1096,(R Z4956 u76 76),Z1096,Z1096⟩,⟨Z2223,Z6232,Z2223,Z2223⟩,⟨Z3073,(R (R (R Z7357 u34 34) u44 44) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4191 u20 20) u84 84),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1305,(R (R Z5198 u20 20) u84 84),Z1305,Z1305⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6738 u34 34) u98 98),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3226 u94 94),(R (R Z7643 u34 34) u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z618,Z4418,Z618,Z618⟩,⟨(R Z1499 u95 95),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2647,(R Z6960 u94 94),Z2647,Z2647⟩,⟨Z3418,(R Z7847 u44 44),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z4797,Z889,Z889⟩,⟨(R u104 Z2006 104),Z5836,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2946 113),Z7190,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3886,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u88 Z1165 88),(R Z5050 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6455 u34 34) u98 98),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3110,(R (R Z7439 u44 44) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4224 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1336 u94 94),(R (R Z5217 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u49 Z2509 49),(R Z6813 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7693 u34 34) u94 94) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,Z4510,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5317,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2696 u84 84),(R (R Z6992 u34 34) u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z961,(R Z4908 u76 76),Z961,Z961⟩,⟨Z2084,(R (R Z5991 u34 34) u98 98),Z2084,Z2084⟩,⟨Z2988,Z7237,Z2988,Z2988⟩⟩,⟨⟨(R Z299 u102 102),(R Z4049 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1236,(R (R Z5072 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2340,(R (R Z6536 u34 34) u98 98),Z2340,Z2340⟩,⟨(R u63 Z3127 63),(R Z7484 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z485,(R (R Z4246 u20 20) u84 84),Z485,Z485⟩,⟨Z1381,(R (R Z5235 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u113 Z2536 113),(R Z6874 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7738 u34 34) u98 98),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z708,(R Z4680 u112 112),Z708,Z708⟩,⟨Z1789,Z5377,Z1789,Z1789⟩,⟨(R u38 Z2761 38),(R Z7034 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3524⟩⟩,⟨⟨⟨Z146,Z3823,Z146,Z146⟩,⟨Z1064,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1064,Z1064⟩,⟨(R Z2134 u106 106),Z6104,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R (R Z7285 u44 44) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z353,(R (R Z4123 u20 20) u84 84),Z353,Z353⟩,⟨Z1289,(R (R Z5174 u106 106) u112 112),Z1289,Z1289⟩,⟨(R u38 Z2357 38),Z6672,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3177,(R (R (R Z7592 u34 34) u44 44) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4310,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5269 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2594,Z6908,Z2594,Z2594⟩,⟨Z3353,(R (R (R (R Z7761 u34 34) u44 44) u98 98) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R Z4745 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1849 104),Z5471,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2837 127),(R (R Z7097 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1923,Z5707,Z1923,Z1923⟩,⟨(R u104 Z2902 104),(R Z7143 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1114 88),(R Z4976 u76 76),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2230,(R (R Z6311 u34 34) u98 98),Z2230,Z2230⟩,⟨(R Z3094 u44 44),(R Z7365 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4198 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1314,(R (R Z5203 u20 20) u84 84),Z1314,Z1314⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6749,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7649 u34 34) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4440,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R (R Z5301 u20 20) u84 84),Z1508,Z1508⟩,⟨(R Z2669 u20 20),(R Z6969 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z911 u84 84),Z4848,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z2013 104),(R (R Z5848 u106 106) u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2955 113),Z7198,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z3982 u20 20) u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1181 u95 95),(R (R Z5057 u20 20) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2313,(R Z6476 u44 44),Z2313,Z2313⟩,⟨Z3114,(R Z7443 u94 94),Z3114,Z3114⟩⟩,⟨⟨Z460,(R (R Z4229 u20 20) u84 84),Z460,Z460⟩,⟨(R Z1340 u94 94),(R (R Z5221 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u49 Z2524 49),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7706 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z688,Z4632,Z688,Z688⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5330,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2700,(R (R Z6997 u34 34) u98 98),Z2700,Z2700⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),(R (R Z4917 u76 76) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2099,Z6036,Z2099,Z2099⟩,⟨Z2995,(R (R Z7246 u94 94) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,Z5087,Z1262,Z1262⟩,⟨Z2344,(R (R Z6548 u34 34) u98 98),Z2344,Z2344⟩,⟨(R u63 Z3138 63),(R Z7567 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4250 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1390 u95 95),(R (R Z5242 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2540 113),(R Z6879 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,(R (R (R Z7743 u34 34) u44 44) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R Z718 u94 94),(R Z4696 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1798,Z5381,Z1798,Z1798⟩,⟨(R u38 Z2767 38),Z7041,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3540⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1074,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1074,Z1074⟩,⟨Z2146,(R Z6128 u94 94),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z7292 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4140,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1293,(R Z5179 u112 112),Z1293,Z1293⟩,⟨Z2361,(R Z6712 u118 118),Z2361,Z2361⟩,⟨Z3195,(R (R Z7596 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),Z4340,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1455,(R (R Z5274 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u49 Z2609 49),Z6916,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R (R Z7765 u34 34) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z4749 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1861 104),(R Z5559 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2847 127),(R (R Z7108 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4781 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1944 38),(R Z5775 u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2912,(R Z7163 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,(R Z4990 u76 76),Z1142,Z1142⟩,⟨Z2238,(R Z6408 u94 94),Z2238,Z2238⟩,⟨Z3099,(R Z7393 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4202 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1322,(R (R Z5207 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6762 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7663,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4460,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1518,(R (R Z5306 u20 20) u84 84),Z1518,Z1518⟩,⟨(R Z2673 u20 20),Z6978,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R (R Z4885 u106 106) u112 112),Z915,Z915⟩,⟨(R u104 Z2066 104),(R Z5857 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2965,(R (R Z7217 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5061 u20 20) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2326,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2326,Z2326⟩,⟨Z3118,(R (R (R Z7448 u34 34) u44 44) u98 98),Z3118,Z3118⟩⟩,⟨⟨Z472,(R (R Z4236 u20 20) u84 84),Z472,Z472⟩,⟨Z1364,(R (R Z5227 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u113 Z2528 113),(R (R Z6840 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R Z7726 u44 44) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,Z4640,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5335,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7007 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1025,Z1025⟩,⟨Z2107,(R Z6060 u94 94),Z2107,Z2107⟩,⟨Z3006,(R (R Z7251 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z334 79),(R Z4069 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,(R Z5120 u106 106),Z1274,Z1274⟩,⟨Z2349,(R (R Z6556 u34 34) u98 98),Z2349,Z2349⟩,⟨(R u127 Z3153 127),(R (R (R Z7578 u34 34) u94 94) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4258,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1397,(R (R Z5246 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u49 Z2545 49),(R Z6890 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R (R Z7747 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u94 94),(R Z4716 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1811,(R Z5402 u106 106),Z1811,Z1811⟩,⟨Z2775,(R Z7051 u118 118),Z2775,Z2775⟩,Z3557⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3842,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1082,(R Z4942 u76 76),Z1082,Z1082⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6164 u118 118),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z7322 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4164 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1297,(R Z5188 u112 112),Z1297,Z1297⟩,⟨(R u38 Z2365 38),Z6719,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3199,(R Z7623 u44 44),Z3199,Z3199⟩⟩,⟨⟨Z568,(R Z4356 u112 112),Z568,Z568⟩,⟨Z1490,(R (R Z5289 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z6934,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,(R Z7788 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z753 79),Z4758,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,(R Z5569 u106 106),Z1871,Z1871⟩,⟨Z2855,(R (R (R Z7118 u34 34) u94 94) u98 98),Z2855,Z2855⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R (R Z4768 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,Z5652,Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7129 u34 34) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1093,(R Z4951 u76 76),Z1093,Z1093⟩,⟨Z2217,(R (R Z6195 u34 34) u98 98),Z2217,Z2217⟩,⟨(R u127 Z3063 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4188,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1302,(R (R Z5194 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2384,(R Z6729 u118 118),Z2384,Z2384⟩,⟨Z3215,(R Z7639 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z589 u44 44),Z4400,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2635 113),Z6943,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R (R Z7844 u44 44) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),Z4791,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2001 u40 40),(R (R Z5819 u106 106) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R Z7170 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z3883,Z249,Z249⟩,⟨(R u88 Z1159 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6436,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3107,(R Z7432 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4214 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R (R Z5214 u20 20) u84 84),Z1330,Z1330⟩,⟨(R Z2477 u44 44),(R Z6791 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R (R (R Z7689 u34 34) u94 94) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1526 u32 32),(R (R Z5311 u20 20) u84 84),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2690,(R Z6989 u94 94),Z2690,Z2690⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5871 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2984,(R Z7233 u44 44),Z2984,Z2984⟩⟩,⟨⟨(R Z296 u102 102),Z4032,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2331,(R (R Z6528 u94 94) u118 118),Z2331,Z2331⟩,⟨Z3123,Z7460,Z3123,Z3123⟩⟩,⟨⟨Z482,(R (R Z4242 u20 20) u84 84),Z482,Z482⟩,⟨Z1375,(R (R Z5232 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R (R (R Z6846 u34 34) u98 98) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R (R Z7735 u34 34) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,(R Z4664 u106 106),Z702,Z702⟩,⟨Z1786,Z5353,Z1786,Z1786⟩,⟨(R Z2750 u118 118),(R Z7030 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1052,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1052,Z1052⟩,⟨(R Z2130 u106 106),Z6088,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3015 u106 106),(R Z7263 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4108 u76 76) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1286,Z5155,Z1286,Z1286⟩,⟨Z2354,(R (R Z6567 u34 34) u98 98),Z2354,Z2354⟩,⟨(R u127 Z3165 127),(R (R Z7588 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4298 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1424,(R (R Z5255 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u113 Z2571 113),Z6905,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3341,(R (R Z7758 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z732 15),(R Z4737 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z5415,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z7080 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z767 15),(R (R Z4772 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R Z5702 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2891 104),(R (R Z7134 u34 34) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3862,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1103 88),(R (R Z4962 u76 76) u112 112),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2224,(R (R Z6255 u34 34) u98 98),Z2224,Z2224⟩,⟨Z3080,(R (R Z7359 u34 34) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4192 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1306,(R (R Z5200 u20 20) u84 84),Z1306,Z1306⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6743 u44 44),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7644 u34 34) u98 98),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z619 15),Z4420,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1505,(R (R Z5298 u20 20) u84 84),Z1505,Z1505⟩,⟨Z2652,(R (R Z6961 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3432,(R (R Z7848 u44 44) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z4813,Z907,Z907⟩,⟨(R u104 Z2007 104),(R (R Z5839 u106 106) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2947 113),(R Z7191 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z261,(R Z3976 u76 76),Z261,Z261⟩,⟨Z1168,(R (R Z5051 u76 76) u112 112),Z1168,Z1168⟩,⟨Z2295,(R (R Z6456 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3111,(R Z7440 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1337 u94 94),(R (R (R Z5218 u20 20) u84 84) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2511 49),Z6817,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5319,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R Z2697 u84 84),(R (R Z6993 u34 34) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z963,(R Z4913 u76 76),Z963,Z963⟩,⟨Z2087,(R (R Z5992 u34 34) u98 98),Z2087,Z2087⟩,⟨Z2990,(R (R (R Z7238 u34 34) u94 94) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z300,(R Z4051 u76 76),Z300,Z300⟩,⟨Z1239,Z5074,Z1239,Z1239⟩,⟨Z2341,(R (R Z6539 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R Z7486 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z491,(R (R Z4247 u20 20) u84 84),Z491,Z491⟩,⟨Z1382,(R (R Z5237 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R Z6875 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z710,Z4684,Z710,Z710⟩,⟨Z1791,(R Z5378 u112 112),Z1791,Z1791⟩,⟨(R u38 Z2763 38),(R Z7036 u118 118),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3525⟩⟩,⟨⟨⟨Z152,Z3826,Z152,Z152⟩,⟨Z1070,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),Z1070,Z1070⟩,⟨Z2135,Z6112,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z7286 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,(R (R Z4124 u20 20) u84 84),Z354,Z354⟩,⟨Z1290,(R Z5175 u106 106),Z1290,Z1290⟩,⟨Z2358,(R Z6688 u44 44),Z2358,Z2358⟩,⟨Z3182,(R (R Z7593 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z4312,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2596 49),(R Z6912 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R (R (R Z7762 u34 34) u44 44) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z743 79),(R Z4746 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1850 104),Z5507,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2840 127),(R Z7102 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4778 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1932 38),Z5762,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u88 Z2903 88),(R Z7147 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4979 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2235,(R (R Z6312 u34 34) u98 98),Z2235,Z2235⟩,⟨(R Z3095 u44 44),(R Z7388 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4199 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,(R (R (R Z5204 u20 20) u84 84) u112 112),Z1316,Z1316⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6753 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R (R (R Z7650 u34 34) u98 98) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4444 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1509,(R (R (R Z5303 u20 20) u84 84) u112 112),Z1509,Z1509⟩,⟨(R Z2670 u20 20),(R Z6971 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z912 u84 84),Z4866,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2029,(R (R Z5849 u106 106) u112 112),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7200 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z268,(R (R Z3983 u20 20) u84 84),Z268,Z268⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z5058 u20 20) u84 84),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2316,Z6480,Z2316,Z2316⟩,⟨Z3115,(R (R Z7444 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z463,(R (R Z4231 u20 20) u84 84),Z463,Z463⟩,⟨Z1341,(R (R Z5222 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R (R Z7723 u44 44) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z689,(R Z4633 u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5332,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6998 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R Z4918 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2102,Z6044,Z2102,Z2102⟩,⟨Z2998,(R Z7247 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4055 u20 20) u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1264,(R Z5111 u112 112),Z1264,Z1264⟩,⟨Z2345,(R (R (R Z6551 u34 34) u44 44) u98 98),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R (R Z7568 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4251 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1392 u95 95),(R (R (R Z5243 u20 20) u84 84) u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2541,Z6884,Z2541,Z2541⟩,⟨Z3320,(R (R Z7744 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u94 94),Z4700,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1799,(R Z5398 u106 106),Z1799,Z1799⟩,⟨Z2768,(R Z7042 u94 94),Z2768,Z2768⟩,Z3542⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1075,(R Z4937 u76 76),Z1075,Z1075⟩,⟨Z2155,(R (R Z6131 u34 34) u98 98),Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R Z7296 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4144,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1294,(R Z5183 u112 112),Z1294,Z1294⟩,⟨(R u38 Z2362 38),Z6713,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3196,Z7597,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R Z4344 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,(R (R Z5275 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2610 49),Z6917,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,(R (R (R Z7766 u34 34) u98 98) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z748 79),(R Z4750 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1862 104),(R Z5566 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2849 127),(R Z7113 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4782 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R Z5779 u112 112),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨(R u49 Z2914 49),(R Z7164 u44 44),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R (R Z4998 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2240,(R (R Z6409 u34 34) u98 98),Z2240,Z2240⟩,⟨Z3100,(R Z7412 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4203 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5208 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6769 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7679 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R (R (R Z5307 u20 20) u84 84) u112 112),Z1519,Z1519⟩,⟨Z2678,(R Z6980 u118 118),Z2678,Z2678⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z4887 u106 106),Z917,Z917⟩,⟨(R u104 Z2075 104),(R Z5859 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2975,(R Z7222 u44 44),Z2975,Z2975⟩⟩,⟨⟨Z287,Z4000,Z287,Z287⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5063 u20 20) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2327,(R (R Z6516 u44 44) u94 94),Z2327,Z2327⟩,⟨Z3119,(R (R Z7449 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨Z474,(R (R (R Z4237 u20 20) u84 84) u112 112),Z474,Z474⟩,⟨Z1366,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1366,Z1366⟩,⟨(R u113 Z2529 113),(R (R Z6842 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R (R Z7728 u94 94) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,Z4648,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5336 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7011 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1038,Z1038⟩,⟨Z2108,(R (R Z6061 u34 34) u98 98),Z2108,Z2108⟩,⟨Z3009,(R (R Z7253 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z335 79),(R Z4071 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,Z5130,Z1280,Z1280⟩,⟨(R u38 Z2350 38),(R (R Z6559 u34 34) u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),(R (R Z7583 u44 44) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,Z4262,Z512,Z512⟩,⟨Z1398,(R (R Z5248 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u49 Z2546 49),(R (R Z6891 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R (R Z7754 u34 34) u44 44) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1812,(R Z5408 u112 112),Z1812,Z1812⟩,⟨Z2806,Z7052,Z2806,Z2806⟩,Z3559⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3845,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1083,(R (R Z4945 u76 76) u106 106),Z1083,Z1083⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z7338 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4168,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1298,(R Z5189 u112 112),Z1298,Z1298⟩,⟨(R u38 Z2366 38),(R Z6720 u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3200,(R (R Z7625 u44 44) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z576,Z4360,Z576,Z576⟩,⟨Z1491,(R (R Z5290 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2624 113),(R Z6935 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3394,(R (R Z7789 u44 44) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z755 79),(R Z4761 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1873 38),(R Z5571 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,(R (R Z7123 u44 44) u94 94),Z2859,Z2859⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33067 ok33067)
