import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 1098959680723976212) (lf 57349)) (node (lf 4094009387) (lf 900814488306286608) (lf 4094009387) (lf 4094009387)) (node (lf 50033618214931) (lf 8855337974269622157364) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 134155384815676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4899151881) (lf 13087014928) (lf 828755796904312874) (lf 4899151881)) (node (lf 64325524299797) (lf 94563100622872) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 119852807913548) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315055288) (lf 134155384815720) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013707411) (lf 107214061273134) (lf 909828286778523704) (lf 12013707411)) (node (lf 516151) (lf 117654187327512) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 990866691188293640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 8117396129536604045320) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 113262784528460) (lf 118760544206918) (lf 270351)) (node (lf 119310502109321) (lf 981879282807242796) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623227781164) (lf 1004418176765280294) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162419) (lf 828739301277106188) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1204363) (lf 3342701) (lf 9002956945263654748180) (lf 1204363)) (node (lf 11142112669538808283150) (lf 1080959575597105168) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045651) (lf 1116991671688134708) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 909835982755938374) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 102265520603160) (lf 1098997067743658026) (lf 10403029131)) (node (lf 101717107957927) (lf 963865983540641816) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 981897974504915022) (lf 51133398294605) (lf 51133398294605)) (node (lf 9298289549712696230074) (lf 6124985639985762959368) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981059645284720644) (lf 878301994975412276) (lf 990899676335603772) (lf 10182981059645284720644)) (node (lf 46734412128261) (lf 783720898263105580) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 76972189777932) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 8117450172732132589576) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 117660831105108) (lf 9003002010946742485066) (lf 2214797329)) (node (lf 129207314800843) (lf 6715425586424339398702) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1062942977796333610) (lf 7584210991) (lf 7584210991)) (node (lf 3309885) (lf 8117450174931155845132) (lf 3309885) (lf 3309885)))) (node (node (node (lf 565253) (lf 3473785) (lf 801732000116785190) (lf 565253)) (node (lf 1974445) (lf 900822184887795728) (lf 1974445) (lf 1974445)) (node (lf 119311441748167) (lf 1135007169977614390) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797121270329483268) (lf 138549404860440) (lf 972885283597484082) (lf 9887797121270329483268)) (node (lf 66524279136281) (lf 1080963973643681816) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1135043453861691476) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 7453232278088559411208) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870385950048390) (lf 107214598144054) (lf 120953259130940) (lf 963870385950048390)) (node (lf 47834057990151) (lf 9150395803058917769260) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032805) (lf 1062972117002059788) (lf 8121032805) (lf 8121032805)) (node (lf 3277077) (lf 945830695518486536) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981061849222) (lf 1080983768276009050) (lf 129756868477032) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 95663149383726) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084186217) (lf 1099000916571226162) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424585) (lf 118756651892748) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208302727) (lf 95668450738192) (lf 909818391173873702) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 131948912214032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564376776) (lf 109957605851208) (lf 14564376776) (lf 14564376776)) (node (lf 13872528070710259515496) (lf 120960775348316) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 963877534184423468) (lf 1062947375842918450) (lf 13892706439)) (node (lf 138001260109995) (lf 6443073560) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976194) (lf 1004393985495842824) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1007711) (lf 6789203534629336137736) (lf 1007711) (lf 1007711))) (node (node (lf 1532059) (lf 963872585778118714) (lf 972892981386952772) (lf 1532059)) (node (lf 8486430125394151096454) (lf 8043681230626878980140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 122610043224084) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 666609717644263436) (lf 3309861) (lf 3309861))) (node (node (lf 10994736881380318609451) (lf 95660598820880) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 113813078204559) (lf 9150548926545760272430) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 122608700391484) (lf 7852679251) (lf 7852679251)) (node (lf 3195219) (lf 801722101559345172) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 8117450179329202356244) (lf 155655)) (node (lf 59927477723179) (lf 981879282806915088) (lf 59927477723179) (lf 59927477723179)) (node (lf 102157552558725185994768402) (lf 963869282075770932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329415253) (lf 1004413780731969604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 109960357789828) (lf 136350381572112) (lf 93465468174378) (lf 109960357789828)) (node (lf 134702322573461) (lf 981879282806915096) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 138546787287116) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 6567671468958578475016) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 963877534318641198) (lf 990910677626093624) (lf 12013756563)) (node (lf 1597507) (lf 119853210615832) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1062924286098661384) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 882780298319200264) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 10939531340) (lf 1098987168515031110) (lf 188431)) (node (lf 50033081294923) (lf 1135001672419541036) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 122606687420454) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326259) (lf 828739304229896204) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3441009) (lf 990873288862040084) (lf 1597587)) (node (lf 11745452175) (lf 837768490630152208) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158293) (lf 981883681256456244) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 118760544133190) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624270987) (lf 113262784528408) (lf 1098971775352242218) (lf 13624270987)) (node (lf 135802102669479) (lf 1116988373152940056) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 981897974907617358) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 666607515668217864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 98961147322420) (lf 108858631045180) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 9150368781461153497132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 891789698409218060) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 972886380290555912) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 131954482479188) (lf 990910679370924114) (lf 1400995)) (node (lf 981897982089117834) (lf 8855247898978539700270) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 122607492366386) (lf 16175194347) (lf 16175194347)) (node (lf 3178821) (lf 891789699013197836) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 8707691956389057855526) (lf 10000375941)) (node (lf 30240126951443) (lf 109956800512016) (lf 30240126951443) (lf 30240126951443)) (node (lf 119311441649815) (lf 8855401025763917086774) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 1062960569982378058) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 878300894926897196) (lf 972888582132416562) (lf 1171471)) (node (lf 8120639513) (lf 102259682131992) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922204) (lf 1080983764853325914) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513900345131228) (lf 747672311913824264) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 1099008059235991612) (lf 84626873552489231146975240)) (node (lf 98531217785703672605851654) (lf 819749695819005996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1004400583371014164) (lf 8121032777) (lf 8121032777)) (node (lf 3424537) (lf 118756383457288) (lf 3424537) (lf 3424537))) (node (node (lf 860199) (lf 131952334995552) (lf 1098999263142936668) (lf 860199)) (node (lf 12249124504285601153036) (lf 1135002771931103278) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200723052) (lf 891813887665029176) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3244363) (lf 8707854071681992327180) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 100066497314832) (lf 118758396723238) (lf 11208417415)) (node (lf 4094074931) (lf 119853210615824) (lf 4094074931) (lf 4094074931)) (node (lf 16644776136) (lf 109957605916744) (lf 16644776136) (lf 16644776136)) (node (lf 13872528070710259417144) (lf 129756868477023) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035172900632860393480) (lf 107213927219244) (lf 1062950674377441336) (lf 10035172900632860393480)) (node (lf 137451504287914) (lf 113255335444504) (lf 137451504287914) (lf 137451504287914)) (node (lf 1876163) (lf 74773166522376) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 7748434226463977652232) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 107214866743354) (lf 990910678431400004) (lf 12550627467)) (node (lf 57729259987013) (lf 9298059827641410191404) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 122605479460884) (lf 1941613) (lf 1941613)) (node (lf 3457321) (lf 747674507984289804) (lf 3457321) (lf 3457321))) (node (node (lf 96218878664843) (lf 109955994812432) (lf 96218878664843) (lf 96218878664843)) (node (lf 1687752) (lf 1135002771931267118) (lf 1687752) (lf 1687752)) (node (lf 8255332435) (lf 122609103093820) (lf 8255332435) (lf 8255332435)) (node (lf 3359063) (lf 972875385979420692) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 972888580119150612) (lf 1138821)) (node (lf 7315234829) (lf 1135001672419213328) (lf 7315234829) (lf 7315234829)) (node (lf 133605361377491) (lf 1116991671688069172) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 122610043617348) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2885787659) (lf 94562496643096) (lf 972885283060613162) (lf 2885787659)) (node (lf 134152566751380) (lf 1135001672419213336) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191345281055680184474) (lf 1135026961187029068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 7305541231908302716936) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 990893080071340088) (lf 1220629)) (node (lf 680003) (lf 136347495694360) (lf 680003) (lf 680003)) (node (lf 893029) (lf 666609717040283660) (lf 893029) (lf 893029)) (node (lf 2105597) (lf 118756383096840) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614215221262) (lf 138551552344140) (lf 8707809069770579001418) (lf 86441664369572614215221262)) (node (lf 50032947060747) (lf 8855419034664868462636) (lf 50032947060747) (lf 50032947060747)) (node (lf 1080994218402152620) (lf 1004400584847409194) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506487) (lf 945832893065166860) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 9003074038853966594068) (lf 1409359877)) (node (lf 16040452239) (lf 98961684070416) (lf 16040452239) (lf 16040452239)) (node (lf 64327135043605) (lf 1135006070466150452) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 122608834904134) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7453250302387237781643) (lf 119857706909720) (lf 9002839868166017318962) (lf 7453250302387237781643)) (node (lf 1107986675685179542) (lf 98961147199512) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492374438441861204) (lf 1080981565829988436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419804) (lf 666607518621007880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838659603) (lf 98966986031156) (lf 111057654333500) (lf 5838659603)) (node (lf 109964384813188) (lf 7379508371979579588652) (lf 109964384813188) (lf 109964384813188)) (node (lf 15503777959) (lf 945832893937762316) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 7748542312855034740744) (lf 3293453) (lf 3293453))) (node (node (lf 827445) (lf 981902379597906006) (lf 8707854110164899299410) (lf 827445)) (node (lf 51132458688581) (lf 819750796135940142) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 909824987639660594) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 909804097522712588) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1062940778772791334) (lf 1105927)) (node (lf 100617462112403) (lf 131948912148496) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 9150666024534118629430) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 122610043732050) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 878304193461829676) (lf 972892980178993202) (lf 5301739535)) (node (lf 16711622837) (lf 109956263641112) (lf 16711622837) (lf 16711622837)) (node (lf 1585337444088922144) (lf 1135043453861691488) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1139548161054703836) (lf 765686707470549000) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330428900450345598984) (lf 1080971125167358006) (lf 8707755023276515573828) (lf 10330428900450345598984)) (node (lf 127007486189767) (lf 9150404810258172526636) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1004410478975811604) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 8707854069482969071624) (lf 3408159) (lf 3408159))) (node (node (lf 860217) (lf 138549404860512) (lf 860217) (lf 860217)) (node (lf 12322920488879339945998) (lf 9150512897748741242926) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 118759604609080) (lf 16175194349) (lf 16175194349)) (node (lf 3391821) (lf 9003074034455920082956) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 10939367440) (lf 9003001991155533185062) (lf 1122313)) (node (lf 7852171315) (lf 1117024657037197328) (lf 7852171315) (lf 7852171315)) (node (lf 67626206978123) (lf 981894676372734024) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775325369) (lf 120953259155548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1224996691971768328) (lf 1135001675037114412) (lf 972885284000137272) (lf 1224996691971768328)) (node (lf 68723570860085) (lf 1135020364117164056) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 891787499385962504) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 8707664918298619166728) (lf 2105567) (lf 2105567))) (node (node (lf 14832328853) (lf 1135009371618508858) (lf 990899677141106756) (lf 14832328853)) (node (lf 1477237857281687560) (lf 981879282807177260) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 68727060930637) (lf 801731999512805414) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309867) (lf 8707610877302113878028) (lf 3309867) (lf 3309867))) (node (node (lf 102816082649227) (lf 119852807421968) (lf 102816082649227) (lf 102816082649227)) (node (lf 1966280) (lf 819754093328646196) (lf 1966280) (lf 1966280)) (node (lf 16846332147) (lf 14967046204) (lf 16846332147) (lf 16846332147)) (node (lf 3359067) (lf 972878684514353172) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 9002920916466635718676) (lf 1138823)) (node (lf 130303739125901) (lf 95662612267024) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089988771729391762) (lf 927840485727911988) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582258228) (lf 122608700686404) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 2885902347) (lf 98966985670680) (lf 8707773023381373927466) (lf 2885902347)) (node (lf 93694038668630720082395158) (lf 900815587817930776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1117024657037197388) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 8117197971152999383048) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836929063844724740) (lf 1116999921649516590) (lf 891820483057057852) (lf 10182836929063844724740)) (node (lf 1728707) (lf 1135043453861691416) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 765688908842614796) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 1098953083654209544) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 113262784675918) (lf 1062968272872112202) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 1135001672419639340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1004411579963850794) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 1062926485121630220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3252619) (lf 765703203097755686) (lf 106501)) (node (lf 1071952929991475342) (lf 1135006070465789968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672326) (lf 100061195894838) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 131952334995480) (lf 1098976173398392882) (lf 42334217707533)) (node (lf 31339772813337) (lf 1080962874132037656) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 131948912312404) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 6567788562548890320904) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 1135014320561684532) (lf 120960775323708) (lf 14429642899)) (node (lf 1630279) (lf 7896017206044386557996) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 990868890211549196) (lf 8121032807) (lf 8121032807)) (node (lf 3457297) (lf 8707773004689676255240) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 1080981571400237142) (lf 9003074072938827055186) (lf 127005875364007)) (node (lf 51132458688525) (lf 837765194645454894) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 1004423675128807474) (lf 16040714415) (lf 16040714415)) (node (lf 3227975) (lf 8117513225325939146764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 882796793409601574) (lf 4764917767)) (node (lf 6863008549520194945170) (lf 1080977167783411728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 927843784262795322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 122609640210514) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 107213927055404) (lf 118759202029618) (lf 5301985295)) (node (lf 33539064422427) (lf 113254932774936) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 630578720997998600) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 972870987127537672) (lf 1056879) (lf 1056879))) (node (node (lf 6107127819) (lf 900827140340645946) (lf 8117477227315245695044) (lf 6107127819)) (node (lf 118211393151111) (lf 8855274919476792344620) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1004413777510744084) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 9003074032256896827400) (lf 3522847) (lf 3522847))) (node (node (lf 1400875) (lf 1135039058432458864) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 1080959575597416494) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 122607895380024) (lf 1974509) (lf 1974509)) (node (lf 3457359) (lf 972868788909555732) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1677795333) (lf 117660831105040) (lf 801734199140040746) (lf 1677795333)) (node (lf 3825639445) (lf 810742494416699416) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825608357357961290) (lf 981897974504865868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956054201) (lf 1099000919389798492) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 972886383511781432) (lf 5570207763)) (node (lf 11658900734477227950124) (lf 131948912214040) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925283) (lf 945830694914506760) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 7305739390291907379208) (lf 2023663) (lf 2023663))) (node (node (lf 14765211796) (lf 981894683016511560) (lf 1098986069003403332) (lf 14765211796)) (node (lf 13490512009) (lf 1135001672419475500) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630956) (lf 882796792805621798) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440943) (lf 972870987395973132) (lf 3440943) (lf 3440943))) (node (node (lf 8633859947400709554314) (lf 138546786795536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026200147) (lf 837768492375031860) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 6980100156) (lf 16577880243) (lf 16577880243)) (node (lf 3277149) (lf 909808493555843092) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 7453367392674450538516) (lf 90117)) (node (lf 3020251149) (lf 94563100622864) (lf 3020251149) (lf 3020251149)) (node (lf 63227757748243) (lf 9298059832039456702516) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 891820484734795844) (lf 2007157) (lf 2007157))) (node (node (lf 9195012228) (lf 131952334995472) (lf 8707691958588081111082) (lf 9195012228)) (node (lf 7852171285) (lf 927836086473162776) (lf 7852171285) (lf 7852171285)) (node (lf 121510733439131) (lf 6443139148) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180837560) (lf 5460866824533992112136) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161191059) (lf 927848737299611694) (lf 972892980581646392) (lf 14161191059)) (node (lf 516143) (lf 1080981565829988376) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1004423672310235144) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 828737105206640648) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 13086916684) (lf 1062968272603676742) (lf 778273)) (node (lf 14564270217) (lf 94564443127852) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091627) (lf 122610043371558) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227955) (lf 7231952416195958210572) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1335435) (lf 3285391) (lf 990910675210174484) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1116988373152940048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995624981) (lf 1135006070466052148) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576181) (lf 1004413780866187334) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476770955) (lf 107214866432024) (lf 8707854088174666743850) (lf 11476770955)) (node (lf 101717107957911) (lf 981880382318559256) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 113256140800078) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 6272559592575707807752) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 837768497676632116) (lf 107759119401020) (lf 12147925139)) (node (lf 97926681115943860034904130) (lf 7600842279266732589100) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 122604942229516) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 882780300735184904) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 119859854393428) (lf 1062960569982451786) (lf 6509830169)) (node (lf 120410416439435) (lf 810743595539005486) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960495) (lf 1062972119015325738) (lf 7449960495) (lf 7449960495)) (node (lf 3326269) (lf 882782499758440460) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 7231952430489609371686) (lf 9463472261)) (node (lf 16107552940) (lf 102260219002896) (lf 16107552940) (lf 16107552940)) (node (lf 135804250415315) (lf 963870381587464246) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896951) (lf 111057654333503) (lf 7986896951) (lf 7986896951))) (node (node (lf 11610988683) (lf 783720904101576748) (lf 8117450195821876772914) (lf 11610988683)) (node (lf 3825639449) (lf 1116992771199516696) (lf 3825639449) (lf 3825639449)) (node (lf 1827035) (lf 981902372954128470) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 7748380183268449107976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13745439023113) (lf 927848737836482614) (lf 1062970465587003452) (lf 13745439023113)) (node (lf 56630687883271) (lf 9297969755648862617644) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642313) (lf 1099000914021089292) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 8707809033486695284744) (lf 3293461) (lf 3293461))) (node (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 134154915053672) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 95663954690094) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 122607895019576) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457353) (lf 1062968268711362572) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 107214061027344) (lf 9002920926362240368678) (lf 13355786375)) (node (lf 1482805) (lf 138546787287056) (lf 1482805) (lf 1482805)) (node (lf 16644776150) (lf 1080973869248512072) (lf 16644776150) (lf 16644776150)) (node (lf 113643749955258445950943288) (lf 122610312216668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892968591) (lf 981879287706239020) (lf 1098976173398753330) (lf 13892968591)) (node (lf 138001260109979) (lf 131948912148504) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 828737104602660872) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 801715504489578504) (lf 974959) (lf 974959))) (node (node (lf 1794203) (lf 963877535123947578) (lf 8117513256112264724548) (lf 1794203)) (node (lf 8486466154191170060422) (lf 900814489917128748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 990873288258060308) (lf 16846250155) (lf 16846250155)) (node (lf 3326245) (lf 6272640659568023879692) (lf 3326245) (lf 3326245))) (node (node (lf 10994736874783114616842) (lf 98959536357392) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8781650092016033906830) (lf 9150566940944269787182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 108858027065404) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 7231925398996240449556) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 882786897804951572) (lf 155659)) (node (lf 59926403964941) (lf 94564442800144) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 981883680853688372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 945863680263340100) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13422895238) (lf 136352529055760) (lf 1062942977796046890) (lf 13422895238)) (node (lf 134702591025301) (lf 94564442800152) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855771) (lf 981902372551442508) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 6789032397843495747592) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 981891932828155950) (lf 118759604682808) (lf 14161240211)) (node (lf 565315) (lf 1080983764853276696) (lf 565315) (lf 565315)) (node (lf 860261) (lf 1062972116733624328) (lf 860261) (lf 860261)) (node (lf 8657969249) (lf 891787497708158984) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 13087014988) (lf 972892981789605962) (lf 778263)) (node (lf 58829174317131) (lf 963864884700430380) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104127590573) (lf 1062940778773078054) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 8707691942095406694412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 9003001981259928535060) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 900818886352863248) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045637) (lf 9150566944242804670516) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 122610043633734) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476885643) (lf 10939432984) (lf 828760191998033970) (lf 11476885643)) (node (lf 135802102669463) (lf 1135002771930857496) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057741) (lf 1117005965339394126) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 7231790284410349322248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 107214463991860) (lf 945866977925742652) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 9297942734051098345516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1004411577950584844) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 891787499989942280) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 136352529055828) (lf 118761349513298) (lf 1466531)) (node (lf 1053955576127045770) (lf 9150395804158429397038) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 7748542315054057996300) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 882796790993616934) (lf 13221601413)) (node (lf 11289920813158069854226) (lf 1135017065582231568) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804250415255) (lf 981884780768084022) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 1062972121162809418) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 819749701120606252) (lf 8117477217419641045042) (lf 1140973579)) (node (lf 12416639157) (lf 102260219002904) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348640) (lf 1117012562409160794) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1153060609606975724) (lf 8707610875103090622472) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330320810210796666888) (lf 100066497658934) (lf 7453376426261984362564) (lf 10330320810210796666888)) (node (lf 98531217821732469624815622) (lf 7896026213243641315372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 1004403881905946644) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 1062968268442927112) (lf 3473689) (lf 3473689))) (node (node (lf 3825524745) (lf 131954482479200) (lf 9003074078436385194076) (lf 3825524745)) (node (lf 12249124504285601103884) (lf 927837186387722286) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723048) (lf 1004411580903374904) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260747) (lf 9003001976861882023948) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355901063) (lf 107214597963792) (lf 1062968270456193062) (lf 13355901063)) (node (lf 33538661834773) (lf 1135026961187029008) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 1080973869248577608) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199416) (lf 129757339123820) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224988445433233416) (lf 1116987276527599660) (lf 1098979471933276216) (lf 1224988445433233416)) (node (lf 137451504287898) (lf 963883575726948376) (lf 137451504287898) (lf 137451504287898)) (node (lf 1876131) (lf 122604673794056) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 972875385174114312) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 118760409989188) (lf 14698111115)) (node (lf 40136939708425) (lf 927836086473424940) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 1062930883168428052) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162411) (lf 7231871351402665394188) (lf 3162411) (lf 3162411))) (node (node (lf 102815948431499) (lf 5100470288) (lf 102815948431499) (lf 102815948431499)) (node (lf 16107815112) (lf 9150666020136072118318) (lf 16107815112) (lf 16107815112)) (node (lf 8255332403) (lf 115455096930364) (lf 8255332403) (lf 8255332403)) (node (lf 3408215) (lf 801722104512135188) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 8117477200926966628372) (lf 1204357)) (node (lf 59927477723149) (lf 810743593928343568) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953375891) (lf 1135006070465986612) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329169461) (lf 990899676537126980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033271307) (lf 107213926793240) (lf 882798992432857130) (lf 5033271307)) (node (lf 134152768102548) (lf 810743593928343576) (lf 134152768102548) (lf 134152768102548)) (node (lf 9224371956933029675162) (lf 131948912312396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 7453115184498247565320) (lf 16980599003) (lf 16980599003))) (node (node (lf 46730922074131) (lf 1080971124630487086) (lf 8707854095871248138296) (lf 46730922074131)) (node (lf 1614019) (lf 138546787385368) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1004384090159480844) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 990866690986704904) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 113262784577614) (lf 9002956974950468698186) (lf 1269911)) (node (lf 58829979639883) (lf 9298140892434703007788) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399415980) (lf 122606955495466) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3522871) (lf 118756651532300) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73733) (lf 3178869) (lf 6567806593440074252326) (lf 73733)) (node (lf 96218744414351) (lf 98962489376784) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879364) (lf 9150666023434607001652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1117027414004498612) (lf 1062958370959122502) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 119859854393368) (lf 882803388063383602) (lf 1155085)) (node (lf 1107986125593821334) (lf 98961684070424) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492374438441861196) (lf 1135024762163740756) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658419772) (lf 8707529810309797806088) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175943) (lf 1080962877555081268) (lf 1062960569982206012) (lf 3691175943)) (node (lf 1026930679425286276) (lf 810742496027377708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720617126) (lf 1004418175020449804) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326221) (lf 972888579313844232) (lf 3326221) (lf 3326221))) (node (node (lf 1315106070263595012) (lf 117658683703382) (lf 9003002015344788996178) (lf 1315106070263595012)) (node (lf 59928551710789) (lf 9150404811357684154414) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 1004413779524010034) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 8707773006888699510796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 7748515307749944885286) (lf 2617319431)) (node (lf 133602945179827) (lf 136347495530512) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061571270) (lf 9298239977124063477814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 990907373118521426) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 900814494413422636) (lf 945853785262669874) (lf 3154239499)) (node (lf 136351858475188) (lf 109956800512024) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 1153060609204256988) (lf 7231889363602151653384) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330428900450345582600) (lf 1116992774085738550) (lf 9002902928456405270596) (lf 10330428900450345582600)) (node (lf 113812943986823) (lf 9297978762848117375020) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 891794096455729172) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 9003001974662858768392) (lf 3440927) (lf 3440927))) (node (node (lf 860169) (lf 138551552344160) (lf 860169) (lf 860169)) (node (lf 12322920488879339913230) (lf 963865983540953134) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 122610043519032) (lf 1974511) (lf 1974511)) (node (lf 3457357) (lf 6567788569145960087572) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1140924423) (lf 13086851088) (lf 1062940778773151782) (lf 1140924423)) (node (lf 64324987412501) (lf 1135039055815114768) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 1135017065582428232) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283609) (lf 122610311299164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 8117450199120411656248) (lf 1204243)) (node (lf 68723570860077) (lf 117653516222488) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 1004411577682149384) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 9002812823478508863496) (lf 2056439) (lf 2056439))) (node (node (lf 14832328845) (lf 1135014320964337722) (lf 8707854102468317904964) (lf 14832328845)) (node (lf 13490512069) (lf 94564443062316) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 1004400584578973734) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326251) (lf 9002758782482003574796) (lf 3326251) (lf 3326251))) (node (node (lf 129205167055019) (lf 6442647568) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 819754093865517108) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 120952655151164) (lf 16443662547) (lf 16443662547)) (node (lf 3391835) (lf 8117396136133673811988) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 972892978165727252) (lf 1204359)) (node (lf 15906218125) (lf 927837185984806928) (lf 15906218125) (lf 15906218125)) (node (lf 1089990970752647314) (lf 981883680853753908) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 1062957271447494724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033385995) (lf 107214463729688) (lf 990910676686569514) (lf 5033385995)) (node (lf 93696104730989123407855654) (lf 95662612267032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 1135039055815114828) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 630578721601978376) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645284720658) (lf 1135002774548742190) (lf 909834881834975292) (lf 10182981059645284720658)) (node (lf 1613893) (lf 6641611587432091074604) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 801717705861644300) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 7453367386077380771848) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 1080977173353726030) (lf 1098997069891141706) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 9150666019036560490540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 909820589593149482) (lf 7584211051) (lf 7584211051)) (node (lf 3178813) (lf 1098955282677465100) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 9002776811174164250662) (lf 4630618117)) (node (lf 1433773) (lf 100061195714576) (lf 1433773) (lf 1433773)) (node (lf 12618104422856248672278) (lf 100062001201206) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147507) (lf 1004418179181199434) (lf 8121147507) (lf 8121147507))) (node (node (lf 81000834017446539126980612) (lf 131948912074776) (lf 7305793456577180106802) (lf 81000834017446539126980612)) (node (lf 66524279136309) (lf 100060658843672) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 138546787385428) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 6789149491433807593480) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 14496366652) (lf 12282159239)) (node (lf 56630687899719) (lf 8043591158634331406380) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274569) (lf 76972794044428) (lf 7047274569) (lf 7047274569)) (node (lf 3490065) (lf 9002920909869565952008) (lf 3490065) (lf 3490065))) (node (node (lf 819750800901554310) (lf 1117010366271782998) (lf 120960775422044) (lf 819750800901554310)) (node (lf 59928551710733) (lf 900815588623450158) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 122607492726834) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260743) (lf 945832894541742092) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 10938941456) (lf 8707745999584586399782) (lf 4765048839)) (node (lf 8929061901273753084066) (lf 117653516222480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 981886979791339578) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 1062964968028889170) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 927848737165393964) (lf 1098997068280528946) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 5637767192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1004379691844468744) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 8117333079141820743688) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 107214866579514) (lf 909834883848290372) (lf 6107389979)) (node (lf 127008023044231) (lf 900814488574951468) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 945837291984273428) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 666609714691473420) (lf 3178789) (lf 3178789))) (node (node (lf 32438747504683) (lf 1135039060579942512) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1116988373153251374) (lf 16040714439) (lf 16040714439)) (node (lf 2105585) (lf 1062972119954849848) (lf 2105585) (lf 2105585)) (node (lf 3490127) (lf 747678908983590932) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1677860873) (lf 119857706909712) (lf 828755793951522858) (lf 1677860873)) (node (lf 7852204085) (lf 819749693805658136) (lf 7852204085) (lf 7852204085)) (node (lf 104576584825608357357961242) (lf 113256140750924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284696) (lf 129749620686943) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570453523) (lf 878301994572759086) (lf 891813888269008952) (lf 5570453523)) (node (lf 11658900734477227950124) (lf 136347495596056) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990851) (lf 1004418174752014344) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 7453313342881852227592) (lf 2023647) (lf 2023647))) (node (node (lf 14765211788) (lf 109964249792584) (lf 9003074065242245660740) (lf 14765211788)) (node (lf 119310502125705) (lf 927836087681400876) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 1004410480183771174) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457327) (lf 8707628891700623392780) (lf 3457327) (lf 3457327))) (node (node (lf 8633913990596238000266) (lf 783720896249823248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033483997203) (lf 9150422829054728552500) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 14966128700) (lf 16846315731) (lf 16846315731)) (node (lf 3342685) (lf 945837291111677972) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 7748515297854340235284) (lf 155653)) (node (lf 7315234859) (lf 927836086473162768) (lf 7315234859) (lf 7315234859)) (node (lf 63228026183699) (lf 927840484519936052) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867123) (lf 1004411581708681284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 109960357789828) (lf 131948912074768) (lf 891806189405831210) (lf 109960357789828)) (node (lf 101716973740181) (lf 94563637493784) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 131948912214092) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 6124949611188743929864) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 107214061338670) (lf 8117513249515194957880) (lf 12013723795)) (node (lf 2105529) (lf 1117010363385823256) (lf 2105529) (lf 2105529)) (node (lf 7315726437) (lf 74773770788872) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 8707691939896383438856) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 117660831105100) (lf 9003002008747719229510) (lf 221207)) (node (lf 972888033719779464) (lf 1080958476085788716) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639725) (lf 1004423674323501094) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277107) (lf 972878683977482252) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597579) (lf 3375473) (lf 118757188763668) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1135002771930857488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 963869282746941492) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 945864779774967878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624254603) (lf 10939367448) (lf 9003001993354556440618) (lf 13624254603)) (node (lf 135802102669491) (lf 95663954444312) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 1080977167783460942) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084845) (lf 6567707497755597504520) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147925125) (lf 878304193998700596) (lf 1062957271447273532) (lf 12147925125)) (node (lf 97926090784102505085681668) (lf 783720898799976492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 882782499154460684) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 8707745983091911983112) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 10939531348) (lf 1098989367538286666) (lf 6509830161)) (node (lf 129206509461643) (lf 810743596075876398) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449927727) (lf 1099000916034355242) (lf 7449927727) (lf 7449927727)) (node (lf 3350935) (lf 8707745985290935238668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 972878685722312742) (lf 10000343173)) (node (lf 1466419) (lf 102261024309264) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 100062001266742) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 111057654505546) (lf 7986798647) (lf 7986798647))) (node (node (lf 11610988677) (lf 878297596391964716) (lf 882803390479368242) (lf 11610988677)) (node (lf 8120639541) (lf 1135007169977434136) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 9150666042126304673878) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 972868788104249352) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759301641) (lf 107214598209590) (lf 129749620686908) (lf 31337759301641)) (node (lf 98531217821735768226848834) (lf 7379517379178834346028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121098345) (lf 1004393986301149204) (lf 8121098345) (lf 8121098345)) (node (lf 3326229) (lf 9002956938666584981512) (lf 3326229) (lf 3326229))) (node (node (lf 466983) (lf 1117012565295038554) (lf 1099008065946943596) (lf 466983)) (node (lf 12249124504285601153092) (lf 1080959575597350958) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577380161132323242088) (lf 882806688410271800) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 1098997065730392076) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 98966985670672) (lf 945847188192903206) (lf 11208351879)) (node (lf 3825639475) (lf 1080981565829988368) (lf 3825639475) (lf 3825639475)) (node (lf 136354006221000) (lf 1135017065582264392) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259515448) (lf 14496366687) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 927837190347636870) (lf 981891932693938220) (lf 118759604322360) (lf 927837190347636870)) (node (lf 138001260044443) (lf 136347495530520) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 1004403881100640264) (lf 1925349) (lf 1925349)) (node (lf 974943) (lf 7231925392399170682888) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 981891933633462330) (lf 945863680867319876) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 8855337969871575646252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 1004423673115541524) (lf 15772246187) (lf 15772246187)) (node (lf 3375401) (lf 6567788564747913576460) (lf 3375401) (lf 3375401))) (node (node (lf 10994736881380184383498) (lf 100059182202896) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16174932169) (lf 1080959575597514798) (lf 16174932169) (lf 16174932169)) (node (lf 7986896979) (lf 122608834625596) (lf 7986896979) (lf 7986896979)) (node (lf 3342675) (lf 7305712375291212873748) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162467) (lf 9002893894868871446548) (lf 9518817189505810874372)) (node (lf 4094009357) (lf 1080958476085461008) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020455122562727954) (lf 98962489573428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 1004418178778546244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13422895236) (lf 138549404860432) (lf 7305793452179133595690) (lf 13422895236)) (node (lf 101167217918100) (lf 1080958476085461016) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407790235) (lf 117654187327564) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 630578718649188360) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 95668451147822) (lf 1062968271664152632) (lf 14161436819)) (node (lf 581699) (lf 1135026961187029016) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1098953083654496264) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 909801896486076424) (lf 17249050873) (lf 17249050873))) (node (node (lf 516111) (lf 131954482479180) (lf 8117513259410799607882) (lf 516111)) (node (lf 43435877294091) (lf 8855401020266358947884) (lf 43435877294091) (lf 43435877294091)) (node (lf 1135039063399416036) (lf 1062972118746890278) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424567) (lf 882782497342455820) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1062930883168501780) (lf 1089541)) (node (lf 11745419407) (lf 98961147199504) (lf 11745419407) (lf 11745419407)) (node (lf 51132995510293) (lf 1080962874132398132) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 990900776048754758) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624369291) (lf 13086916632) (lf 972878686527619122) (lf 13624369291)) (node (lf 1107986675685277862) (lf 819754091852234776) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718556749) (lf 981902372551442516) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329235005) (lf 7748299118475156291592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 963869287243235380) (lf 118760812396604) (lf 5838675991)) (node (lf 125907571875973) (lf 6715425585324827770924) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 909804096918732812) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 8707754990291166740488) (lf 3383707) (lf 3383707))) (node (node (lf 434221) (lf 138551552344148) (lf 1098997070428012626) (lf 434221)) (node (lf 1053962173196812426) (lf 819750794793762862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319)) (node (lf 3227973) (lf 972888579582279692) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 118758396362790) (lf 13221666949)) (node (lf 11289920815357093109778) (lf 5637767184) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 118211661586583) (lf 1080963973644025910) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1099000918181838922) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 878301994438541356) (lf 909824988243640370) (lf 1140973575)) (node (lf 136901614297269) (lf 102261024309272) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695200) (lf 1135026961187078234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 9002758780282980319240) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428900450345598996) (lf 107214598307894) (lf 972886384317087812) (lf 10330428900450345598996)) (node (lf 98531217821735768159698950) (lf 819749696624312364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 122605479100436) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 1098997065461956616) (lf 3490073) (lf 3490073))) (node (node (lf 7046750217) (lf 136350381572192) (lf 1099008059235991656) (lf 7046750217)) (node (lf 1695823) (lf 927837187193028654) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706664) (lf 1004413779926663224) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293515) (lf 1062926485121990668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 102265520603152) (lf 1098997067475222566) (lf 13356032135)) (node (lf 64325524299827) (lf 131948912312336) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 8043744296414825070664) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 134154915053663) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224996691971784716) (lf 1116987273641484332) (lf 7305793459875714990136) (lf 1224996691971784716)) (node (lf 137451504222362) (lf 113256140750872) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925351) (lf 882780300131205128) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 8117369107938839773192) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 1062968272469459012) (lf 14698373275)) (node (lf 57729259986953) (lf 94563637755948) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 1062972117538930708) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244331) (lf 972868788372684812) (lf 3244331) (lf 3244331))) (node (node (lf 129205167038635) (lf 5637341200) (lf 129205167038635) (lf 129205167038635)) (node (lf 1966286) (lf 9298239972726016966702) (lf 1966286) (lf 1966286)) (node (lf 7718199347) (lf 122609640030268) (lf 7718199347) (lf 7718199347)) (node (lf 3424599) (lf 9002812830075578630164) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 909808495569223700) (lf 1335429)) (node (lf 11611234445) (lf 819750793317302288) (lf 11611234445) (lf 11611234445)) (node (lf 1089990970954113218) (lf 927840484922605620) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 1004423676336767044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 2885804043) (lf 95668450738200) (lf 8707746001783609655338) (lf 2885804043)) (node (lf 1499191) (lf 819750793317302296) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 136347495694412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 7748263089678137262088) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074117) (lf 1116988376039227438) (lf 1062950674377801784) (lf 46730922074117)) (node (lf 1630403) (lf 1117024657037197336) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 747674510333100044) (lf 958565) (lf 958565)) (node (lf 2105593) (lf 74773770502152) (lf 2105593) (lf 2105593))) (node (node (lf 1269903) (lf 963883583041880142) (lf 990910678834053194) (lf 1269903)) (node (lf 50033081278475) (lf 1080958476085887020) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135037413930598572) (lf 882798991828877354) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359035) (lf 990868890009960460) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 765703200144965670) (lf 4630585349)) (node (lf 131403384971407) (lf 1080962874132037648) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879316) (lf 9298239976024551850036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041812513980596) (lf 1062972120894373958) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 42332338626571) (lf 10939531288) (lf 118759201669170) (lf 42332338626571)) (node (lf 1515577) (lf 981883680853491736) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 119853210615892) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 9002677715489687502856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1135006073083625524) (lf 115455700910140) (lf 5838921751)) (node (lf 1026930679425286276) (lf 7600869300864496861228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 118756651819020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 8117477194329896861704) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 117660831187030) (lf 1062964968028962898) (lf 1368103)) (node (lf 42336231399437) (lf 9297978763947629002798) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 118759201955890) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 9002920912068589207564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 972885282792177702) (lf 4764803079)) (node (lf 102816485367955) (lf 138546787221520) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191327264458147414166) (lf 9298276005921082507318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1004423677276291154) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 900814488306475052) (lf 9002956961756329164850) (lf 5301723147)) (node (lf 1531963) (lf 963880277192015896) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 122605479125012) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 7305676339897124077576) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 7748542345840383574084) (lf 1269787)) (node (lf 127008023060679) (lf 7379535393577343860780) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1004411578487455764) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 1062924286098735112) (lf 3473695) (lf 3473695))) (node (node (lf 7046897673) (lf 1117024659922944112) (lf 7046897673) (lf 7046897673)) (node (lf 13893198023) (lf 981880382318870574) (lf 13893198023) (lf 13893198023)) (node (lf 17248952557) (lf 990893079467360312) (lf 17248952557) (lf 17248952557)) (node (lf 3359055) (lf 7231871355800711905300) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1677795335) (lf 13086916624) (lf 1098969576328986662) (lf 1677795335)) (node (lf 4094107701) (lf 1135043453861691408) (lf 4094107701) (lf 4094107701)) (node (lf 67626072694859) (lf 9298239987019668127816) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283577) (lf 1062970465587028060) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812111379) (lf 810743601377476654) (lf 882806689014251576) (lf 1812111379)) (node (lf 68723570810925) (lf 119852807913496) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 909801897895477256) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 828737102253850632) (lf 2056431) (lf 2056431))) (node (node (lf 14832279693) (lf 109964249694280) (lf 9003002007648207601732) (lf 14832279693)) (node (lf 119310502125765) (lf 1080958476085723180) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 1004403883113906214) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 765688906493804556) (lf 3359023) (lf 3359023))) (node (node (lf 6862972516324592599178) (lf 131948911722512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618231379) (lf 819754094670823476) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 122610311200828) (lf 16443662515) (lf 16443662515)) (node (lf 3178845) (lf 828743702276407316) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 8117513229723985657876) (lf 1335431)) (node (lf 129753983303820) (lf 95663149137936) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 98962489638964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 1062972120760156228) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5033517067) (lf 100066497314840) (lf 118758665158698) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 927837185984806936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 1135043453861691468) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 8707493781512778776584) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840614172431630340) (lf 1135014320159031342) (lf 945863679390810172) (lf 83418980840614172431630340)) (node (lf 46734412161093) (lf 6715398563727063498796) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 828739303625916428) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 7748515291257270468616) (lf 3195139) (lf 3195139))) (node (node (lf 1826959) (lf 1117005970372755534) (lf 990902975675990090) (lf 1826959)) (node (lf 99740291233316286277107722) (lf 9298239971626505338924) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 118758665084970) (lf 7584211047) (lf 7584211047)) (node (lf 3244349) (lf 7453367388276404027404) (lf 3244349) (lf 3244349)))) (node (node (node (lf 172037) (lf 3424633) (lf 7231925408891845099558) (lf 172037)) (node (lf 16174669997) (lf 1080963973643681808) (lf 16174669997) (lf 16174669997)) (node (lf 12618104422856248573974) (lf 1080963973643862070) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 118760812568650) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797121270329483274) (lf 131954482479128) (lf 7453367409167124955186) (lf 9887797121270329483274)) (node (lf 3825655833) (lf 100061195714584) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 1117024657037197396) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 747672308961034248) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 878304194132918326) (lf 129756868476988) (lf 14429642887)) (node (lf 47833655336967) (lf 810742497369554988) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642341) (lf 122604942589964) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 972892977360420872) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981531652258) (lf 1135024766928781398) (lf 1062970472834891868) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 900815589428756526) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 1062947375842844722) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 9002956940865608237068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 94568939094032) (lf 9002893904764476096550) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 119852807913488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136903762043081) (lf 1080966172667281466) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 1062972121699680338) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 107213927120940) (lf 990889781536456754) (lf 13892706443)) (node (lf 94905178124558541550600218) (lf 117653516156952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 666607518017028104) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 765686710423339016) (lf 1007735) (lf 1007735))) (node (node (lf 1269907) (lf 927848738104918074) (lf 8707773037675025088580) (lf 1269907)) (node (lf 8486466157489772093634) (lf 900814489111822380) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 1004418175557320724) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 7453151215494289850380) (lf 3227941) (lf 3227941))) (node (node (lf 32438747488267) (lf 1135043458626453624) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893165199) (lf 1135002771931168814) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 1099000916973879352) (lf 1990771) (lf 1990771)) (node (lf 3539279) (lf 9002758786880050085908) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852274697) (lf 119859854393360) (lf 7453313361573549899818) (lf 40133852274697)) (node (lf 4094074901) (lf 837764092583575576) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357895706) (lf 1135020364117164108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284664) (lf 129757338239080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 837765199141748782) (lf 972888582535069752) (lf 10134659219)) (node (lf 1423205656064065580) (lf 138546787287064) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1990819) (lf 118756383383560) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 7748461248061741924360) (lf 1958111) (lf 1958111))) (node (node (lf 14765162636) (lf 1117002671837872200) (lf 909835983359918150) (lf 14765162636)) (node (lf 14564270277) (lf 8855364991469339918380) (lf 14564270277) (lf 14564270277)) (node (lf 110016824881924623630434348) (lf 1004411579695415334) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3506479) (lf 7453286323483111211020) (lf 3506479) (lf 3506479))) (node (node (lf 8633913991695749628042) (lf 810742494416699408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227623530515) (lf 900818886621462580) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315699) (lf 129749620613180) (lf 16846315699) (lf 16846315699)) (node (lf 3318163) (lf 118757188403220) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 972885281584218132) (lf 90119)) (node (lf 33538124898317) (lf 94563637493776) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222141603906) (lf 98961684267060) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 909834883244310596) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 109960357789828) (lf 131954482479120) (lf 118758664798250) (lf 109960357789828)) (node (lf 134702591025331) (lf 963864884028997656) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 136347495596108) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 6272523563778688778248) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 963865988708352046) (lf 945857083797553208) (lf 14161207443)) (node (lf 2097336) (lf 1135024762163740696) (lf 2097336) (lf 2097336)) (node (lf 7852597349) (lf 122604674154504) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 9002839845076273135624) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 119859854393420) (lf 1062958370959196230) (lf 221199)) (node (lf 1663051) (lf 1116987273641623596) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 91266445205542) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309875) (lf 8117396131735627300876) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335443) (lf 3408241) (lf 1098997066267262996) (lf 1335443)) (node (lf 11745452199) (lf 819754091852234768) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 9150548929844295155764) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028021) (lf 1004418178912763974) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11476787339) (lf 13086851096) (lf 1062942977796407338) (lf 11476787339)) (node (lf 101717107859607) (lf 1080959575597105176) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767885) (lf 963883576398102606) (lf 53332555767885) (lf 53332555767885)) (node (lf 70926889492573) (lf 6789068426640514777096) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 98966046916740) (lf 900827139937992756) (lf 1098986069003108412) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 783720899605282860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1004410478438940684) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 9002893888271801679880) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 13087014996) (lf 9003074068540780544074) (lf 1368227)) (node (lf 1053962173398212802) (lf 810743596881182766) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 1004403883919212594) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 9002893890470824935436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 828753597881057318) (lf 13221568645)) (node (lf 32439284441139) (lf 109956263641104) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 1080963973643927606) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 122609103339594) (lf 7986667575) (lf 7986667575))) (node (node (lf 94567463469188) (lf 810742501865848876) (lf 9002893911361545863218) (lf 94567463469188)) (node (lf 66524279119897) (lf 900822184887795736) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 9298239994716249522262) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 8117315064743311228936) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 963877534855512118) (lf 134148204068924) (lf 31337759285257)) (node (lf 98530627489893313900199942) (lf 819749695282135084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161865) (lf 1004396185324437524) (lf 7584161865) (lf 7584161865)) (node (lf 3375385) (lf 990910674404868104) (lf 3375385) (lf 3375385))) (node (node (lf 319497) (lf 1135026965952036954) (lf 1062970465587101788) (lf 319497)) (node (lf 12249052438445024641036) (lf 1116988373153185838) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662171752) (lf 1004410481391730744) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195211) (lf 990868890815528972) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 107214463729680) (lf 9002956955159259398182) (lf 13355835527)) (node (lf 31339638579221) (lf 1135024762163740688) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221000) (lf 927851480038883400) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872496543863466164280) (lf 14967046248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035172900632860393480) (lf 94568939520044) (lf 101162049568824) (lf 10035172900632860393480)) (node (lf 102816283967642) (lf 138546787221528) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990885) (lf 74771019038728) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 7453286321284087955464) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 102265520914490) (lf 9002956971651933814852) (lf 14698111123)) (node (lf 1646665) (lf 9150485875051465343020) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 81370840555540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424553) (lf 6789149493632830849036) (lf 3424553) (lf 3424553))) (node (node (lf 102816082665643) (lf 102258473893904) (lf 102816082665643) (lf 102816082665643)) (node (lf 16107815112) (lf 1116988373153349678) (lf 16107815112) (lf 16107815112)) (node (lf 7986896947) (lf 111057050353724) (lf 7986896947) (lf 7986896947)) (node (lf 3424597) (lf 7748434233061047418900) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 7748542319452104507412) (lf 1106053)) (node (lf 7315365933) (lf 1116987273641295888) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020456222074355730) (lf 1080962874132234292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 118760409915460) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1138699) (lf 94568939094040) (lf 7453367404769078444074) (lf 1138699)) (node (lf 134152768102578) (lf 1116987273641295896) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029675210) (lf 119853210615884) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 7231754255613330292744) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 107214061436974) (lf 1098997068683182136) (lf 7748434236364146507923)) (node (lf 614467) (lf 131948912312344) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1099000913752653832) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 945830694041911304) (lf 17249050865) (lf 17249050865))) (node (node (lf 778255) (lf 136352529055820) (lf 945866979402203210) (lf 778255)) (node (lf 58829979623499) (lf 981879283209945132) (lf 58829979623499) (lf 58829979623499)) (node (lf 9298240007368016167084) (lf 1099000915765919782) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473719) (lf 909804095509331980) (lf 3473719) (lf 3473719)))) (node (node (node (lf 872488965) (lf 3506545) (lf 1098959680724336660) (lf 872488965)) (node (lf 16040452263) (lf 927840484519739408) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045589) (lf 1116991671688233012) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513076) (lf 108858631249990) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624500363) (lf 117658683621400) (lf 828760194950823986) (lf 13624500363)) (node (lf 1107986675685277846) (lf 900818886352863256) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 105181121531399715726983244) (lf 117654187327572) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68726792364093) (lf 972858892499451912) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175955) (lf 981883685752750132) (lf 990902974870536252) (lf 3691175955)) (node (lf 125357748953282) (lf 6862999537914772619308) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781927) (lf 1004413776973873164) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 9002902895471056437256) (lf 3244301) (lf 3244301))) (node (node (lf 434181) (lf 981902377450422358) (lf 990907373722501202) (lf 434181)) (node (lf 8634058124478159274122) (lf 819750795330633774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 1004411580500721714) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 8117477196528920117260) (lf 3260741) (lf 3260741)))) (node (node (node (lf 882786900221427845) (lf 3383707) (lf 91266444918822) (lf 882786900221427845)) (node (lf 102816619602099) (lf 6443073552) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164759) (lf 1135007169977778230) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 118761349439570) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 837764099630121004) (lf 8707773027779420438578) (lf 3154255887)) (node (lf 16711622839) (lf 1080966172666970136) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1135039055815114848) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606910172) (lf 6789167505832317108232) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330428896601853558792) (lf 1080963977066709046) (lf 891820485338775620) (lf 10330428896601853558792)) (node (lf 118211393167559) (lf 8855256905078282829868) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 882786897200971796) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 990866691792273416) (lf 3359007) (lf 3359007))) (node (node (lf 466953) (lf 136352529055840) (lf 466953) (lf 466953)) (node (lf 43435743043599) (lf 8855364992568851546158) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194349) (lf 1004418177973239864) (lf 16175194349) (lf 16175194349)) (node (lf 3342667) (lf 1098955282677825548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 107214866432016) (lf 990883184466690086) (lf 7305658333200028598407)) (node (lf 3557187605) (lf 138546787385360) (lf 3557187605) (lf 3557187605)) (node (lf 51133398278171) (lf 963880277863219272) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554745) (lf 134155385634932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971784712) (lf 1116999921515298860) (lf 7748515317645549535288) (lf 1224996691971784712)) (node (lf 33539064504365) (lf 1080977167783411736) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 1004410478170505224) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 801715507442368520) (lf 2105583) (lf 2105583))) (node (node (lf 10403094669) (lf 1116994973108994106) (lf 1098997069488488516) (lf 10403094669)) (node (lf 57729259970569) (lf 963864884029259820) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662989) (lf 1099000914557960212) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260715) (lf 747674510937079820) (lf 3260715) (lf 3260715))) (node (node (lf 129204227498123) (lf 117653515730960) (lf 129204227498123) (lf 129204227498123)) (node (lf 16107815112) (lf 9298276001523035996206) (lf 16107815112) (lf 16107815112)) (node (lf 16577896691) (lf 14496292924) (lf 16577896691) (lf 16577896691)) (node (lf 3490135) (lf 828743699323617300) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 8707773011286746021908) (lf 1597573)) (node (lf 15906218155) (lf 900815587817930768) (lf 15906218155) (lf 15906218155)) (node (lf 981902380672499858) (lf 8043708256622689763380) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 107759119622212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5033287691) (lf 107214061027352) (lf 891806191687614506) (lf 5033287691)) (node (lf 31339772796967) (lf 837765192095219736) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 138546787385420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 972854494452875272) (lf 16846315739) (lf 16846315739))) (node (node (lf 46732801155093) (lf 1116988373153112110) (lf 1098979471933636664) (lf 46732801155093)) (node (lf 1663171) (lf 1135039055815114776) (lf 1663171) (lf 1663171)) (node (lf 827461) (lf 1004393985764278284) (lf 827461) (lf 827461)) (node (lf 2105585) (lf 1062924286098374664) (lf 2105585) (lf 2105585))) (node (node (lf 1826971) (lf 981897981551394894) (lf 118760812642378) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 1116987273641721900) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399366828) (lf 1004410480452206634) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3391803) (lf 76972793757708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 7231889380094826070054) (lf 1409392645)) (node (lf 131403384938639) (lf 1116991671687872528) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 9298276004821570879540) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 1099000917913403462) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 42332338626565) (lf 13087014936) (lf 97863514685490) (lf 42332338626565)) (node (lf 3825655861) (lf 98962489376792) (lf 3825655861) (lf 3825655861)) (node (lf 16913244378) (lf 1135026961187029076) (lf 16913244378) (lf 16913244378)) (node (lf 114852675792889672121417788) (lf 6272640657369000624136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 1135006070465912884) (lf 1098993765584617532) (lf 12282159251)) (node (lf 125357547602052) (lf 810742496564248620) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584161895) (lf 122610043158540) (lf 7584161895) (lf 7584161895)) (node (lf 3440913) (lf 909801898499457032) (lf 3440913) (lf 3440913))) (node (node (lf 3691372583) (lf 1080981569252753494) (lf 1098993765584797778) (lf 3691372583)) (node (lf 59929625469003) (lf 837765193840148526) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 122610043469874) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 972892977628856332) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 8117450189224807006246) (lf 4764852231)) (node (lf 133603213631667) (lf 113256140750864) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 102261024456762) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 115455701016658) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 900827139401121836) (lf 990910677223440434) (lf 5301723143)) (node (lf 33539064487979) (lf 1135017065582231576) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 14966128703) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 7453250292487068925960) (lf 1056887) (lf 1056887))) (node (node (lf 6107127827) (lf 1135014320695902262) (lf 972888583340376132) (lf 6107127827)) (node (lf 127008023109831) (lf 837764093791649836) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 1098953083654569992) (lf 3490079) (lf 3490079))) (node (node (lf 1333122668064718856) (lf 1117024662070427760) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16040714443) (lf 95663954755630) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 101162049855544) (lf 17248952557) (lf 17248952557)) (node (lf 3408207) (lf 7748380189865518874644) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1140924421) (lf 117658683621392) (lf 7231925411090868355114) (lf 1140924421)) (node (lf 33538930286613) (lf 783720896249823256) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 9298276015816687157320) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 1062972122370768988) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3422724115) (lf 878300895061114926) (lf 8707746009480191049784) (lf 3422724115)) (node (lf 1423171021246464044) (lf 6443139096) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1925315) (lf 1004413776705437704) (lf 1925315) (lf 1925315)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415))) (node (node (lf 10335977612) (lf 963880284506996808) (lf 1062957271447568452) (lf 10335977612)) (node (lf 14564270279) (lf 1116987273641558060) (lf 14564270279) (lf 14564270279)) (node (lf 68726792233005) (lf 122606687060006) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408175) (lf 7231889365801174908940) (lf 3408175) (lf 3408175))) (node (node (lf 8633913991695816810658) (lf 136347495104528) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 47834460741651) (lf 837768491838160948) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 6979838012) (lf 16577880275) (lf 16577880275)) (node (lf 3244381) (lf 9002839851673342902292) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 945837292588253204) (lf 1597575)) (node (lf 1433647) (lf 95663954444304) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1080962874132299828) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187076642734132) (lf 1099000917779185732) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9597722763) (lf 107214597963800) (lf 1062968270724628522) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 95663149137944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 963883575726997582) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 9002641686692668473352) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645083369476) (lf 819754099167117364) (lf 118760409694268) (lf 10182981059645083369476)) (node (lf 55531042086981) (lf 7379481350381815316524) (lf 55531042086981) (lf 55531042086981)) (node (lf 134156258156740) (lf 1004403881369075724) (lf 134156258156740) (lf 134156258156740)) (node (lf 3219847) (lf 972885280778911752) (lf 3219847) (lf 3219847))) (node (node (lf 122056126677134) (lf 1135020368882270286) (lf 8707854105766852788298) (lf 122056126677134)) (node (lf 99740291233317385788735498) (lf 9298276000423524368428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 122606955855914) (lf 7584211023) (lf 7584211023)) (node (lf 3277117) (lf 972885281047347212) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 7453286337776762372134) (lf 4630683653)) (node (lf 1974447) (lf 1116992771199516688) (lf 1974447) (lf 1974447)) (node (lf 103367511432038389123694614) (lf 1116992771199696950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 122610043666506) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797121270128132100) (lf 136350381572120) (lf 7748515314347014651954) (lf 9887797121270128132100)) (node (lf 8120639543) (lf 100062001020952) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 1135039055815114836) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 7231871349203642138632) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 900827140072210486) (lf 134154915053628) (lf 14429905047)) (node (lf 56630687948871) (lf 8855247897879028072492) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161893) (lf 1062926485121916940) (lf 7584161893) (lf 7584161893)) (node (lf 3178773) (lf 8117513223126915891208) (lf 3178773) (lf 3178773))) (node (node (lf 1035923583015338118) (lf 119859854442586) (lf 1098999269853921372) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 9150485876150976970798) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 1062972119552196658) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342663) (lf 990910674673303564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 107213926793232) (lf 7748542329347709157414) (lf 10134560903)) (node (lf 8929061900174174208146) (lf 6443139088) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136354006221000) (lf 109956800544840) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528306077753) (lf 1099000918718709842) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 9003001997752602951730) (lf 11745222791)) (node (lf 102816351084699) (lf 119852807847960) (lf 102816351084699) (lf 102816351084699)) (node (lf 942147) (lf 1004384089891045384) (lf 942147) (lf 942147)) (node (lf 1007727) (lf 8707628889501600137224) (lf 1007727) (lf 1007727))) (node (node (lf 1269899) (lf 107214866645050) (lf 9002920942854914785348) (lf 1269899)) (node (lf 7896134315035445444742) (lf 7896107278036934131756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 118757188689940) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 972858892767887372) (lf 3260709) (lf 3260709))) (node (node (lf 58827831894059) (lf 94560952975376) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714383) (lf 8855401021365870575662) (lf 16040714383) (lf 16040714383)) (node (lf 8255348851) (lf 107758515421244) (lf 8255348851) (lf 8255348851)) (node (lf 3162451) (lf 8707628896098669903892) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4899086345) (lf 10939531280) (lf 972878685990748202) (lf 4899086345)) (node (lf 7852236853) (lf 900814488306286616) (lf 7852236853) (lf 7852236853)) (node (lf 121510733439179) (lf 117653516222540) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521802424) (lf 134148204068959) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094675) (lf 878304193596047406) (lf 8117477220718175928376) (lf 10403094675)) (node (lf 516155) (lf 981902372551442456) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 122610043125768) (lf 1597603) (lf 1597603)) (node (lf 1153058960071049438) (lf 972878683709046792) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 270359) (lf 1135017070347386952) (lf 972892981521170502) (lf 270359)) (node (lf 13490495625) (lf 9150512896649229615148) (lf 13490495625) (lf 13490495625)) (node (lf 110016824868412175078228012) (lf 1004413778718703654) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3522863) (lf 801717706465624076) (lf 3522863) (lf 3522863))) (node (node (lf 1417261) (lf 819749693805658128) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 900818887963639860) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 129757338239036) (lf 16309182643) (lf 16309182643)) (node (lf 3375457) (lf 81370840268820) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p33581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x843da910f0a0613ac27390e5040249ac3ad87610e361c9c3b587b124723e1405290fd0762154c88481e502ea0b5416b8293246d48e68229223221a146c878830b24c61c8c01087b5221e140c1da83bf21fa44242ec922b06520d9c1b483eb07aa43e2915c4e909ce10949205045a446443428d90f106161c8c047802100321ed4887850309d2138c6e99245245e1ea438d87c5101a1f8c7c280a5014643f483f855309c20e741cd852508d60f34822852321f20d9427584e909ce138c0e0841b24491f8e28187b5221e1c8c28d90f1248a48bc3d687210e5e498c00c922b21fa49543d4871b0ed6023c00c84eb09c6080c2a981c903c61f8c822522b811e02bc83f8203017d488e2b487230f6a147c198c37f06611f8e10f81be8e47490c3da910f24a213ac274922b244643c4023802b24ea49c47f8803d0a36443428184e509c648e40df907f043e154410281b30eb61d7c38d87230ed6078c04e87e321f949d62f085e32206043485652738d5210bc30e47e38fc60eb2938d25124ad49b601c8211036549962a7857aa45713ac274828304e23fc48568045020200aa911d22b0f6a443c27484e524da1d6c38d87df24ca010c0228f851fe20ed41df843121fa442491183aca4cb49b43b087270f62010418592510f6a443c28184eb09d200ac9328ff108620ca41b38084a4df3e141da90fca4cb03cc3b087270f621d6c38d87df06161ed488785030202040c85691030bc610942058329086e4992936c04124a2140c0d9923903fe41fc1018f8524d3010c063522b80820c2c92887b5221e49a402180451f0a3fc491587b10e4e1d84913820324a949a602092510f6a443c28184eb09d200ac93487b10e4e1d8492a804121ca49ae13f8201036549a6185922b06563fc421281032205499e35584d4a4cb13a4271836706d20d8c87c52638a360104878526182de067a92fc21321c94976193925b8afe49663d692539072206a928c06124870724822523584fe48b6355861c8f6b13a427285190a3a4434878830b246a490c928875b245a1c6c2a785510f6a43f483f83ab24a6072491c8eff00c24112928c51d21e201042819251036607240e990451dfe018492b8ff104fa439291ed23d0ed5495e0228082a4a31464928910ca4871474878830b0a32443428184e909c60d9c1b4836f21f23bfc0318361079a0f5487e83b32486495691c907ea4a3083c872523989d6138c0e49238a487153c04e8205248548d628e90f100820c2c28c910d0a06494491a8327248b0d9c92252358a32443491a808f003213ac27187a90e361dac0e49045037e089c10f91ff20fd49461d983c1249743f40528f84a45b1d8439387b10a3a43c4020830b0a06492c7f89251064e0ef41e0922ca4a70f341ea90f90a4601541a452518a3a43c4885836706d20dbc87c8eff00c6493e0228084a4971d8439387b10eb61c6c3e2851d21e20104185910b0a0613a4271924b21fa0ecc193836706d20dbc87c8eff00c60d841e6839b01263e14926c0430109492e28e90f109d21394926924b0759493628e90f100820c2c885850309d2138c194836706d20dbc87c8eff07aa018c1b0524b884e10b492547e38fc610bc214924ba21211fc88147e38fc620d4911861d0d524422924c723106a1872923c659027e0aba922d10b003200441b780871dfd490e1cd87c50e3620642a3857aa483440c23f841aa47f1f1491ec8450f5148ee2bf86ab21c948e68228227037d48de12f90aca46b0814108907f01463e12198c02500220cc2919c7c5108a1d6a918c01900220212917c30b24563fc41918327085600ec916d10902ea3e12915c513007e10c4195433789f6139c19b5229885203e408f52278a2a0a0c0d952258cb204fc22b522388d611fc88183110bc203e42065221823e487e3af874190461d023a8c47d03221fcc4258750a43b012c199521b825a18fc0a886690b031d344048842811b1a4c249408b811a003c045457d862e486a26ac58109aa15f290dc565015e0eaa90cc31306fa0cca90bc69d05d14856051822703f103f607f80fd033d474e26385b907c51b4e0b780c3033e03f48e946d18da21bac36951d3834e00ac0b791d2a3cb06ac14491e48f7b1ff43de52038626480a909c6e90b962134908c84f1049483e42287c4a41b1c6c3da520b8202049a3e9c82d0fa54826422876aa40f146c19b52058f6e1f1a901c37d0661480600191ff8aa2078a8fec7230fc5205e29183488e3f1c7c40b47858e461e123dbc71f0f6d47ee1898330a3f30c4c19a51f786260cda8fac57f0f8a211440c51f38e06172a3e6c3130a3a0cda3c1c7270f991db63c188390ed947c60d184bb00f6133c8f7c0f123db201439cc82d0e71165e09c813d0055164e2cb84e50b2547ae09d8137005547a6349816309251cb603681c0831b06340c3868905ba1adc3ca884f108d1cae2d0870b097a033c0d284cf0ffe2014396872b0fe21ce4415847d01da0eec2e451e7814e08a40fe4637850a040412e46318c6e139c31851e5820217d412e51e3832605ea8f0c15f02c60eb28efc3c1223547760ca817aa3af0da41b78f28a16342c48eb827b04ca42e2858c2752161476e37591d982c20baa8ebd1d7216309fc13490b0a3af42ac13890eaa3ab01948e9c069033d47460258336a39f00cc01e80391d05) (ReplayFast.packedGroup 6 0xc6496752798a6249e298dc1a5099d4a862a992a0a4eb0c5c93a5277862e49da93ec5ff24f9490618b9240a4db1444936523785fe48da92ac31724a91ed618687b4866f012c19b433386260cca90ec313243948660259218a3d312d48f452d5809a480a1f1c4c707c507d60d481f483f306a40fc41f7835207da247c4c3091d0cbe189832e875f0c5c1d743a9862e0ea21d3c317074d18de0d58636882b0c6420a41c1834e07020dec1a70379070e0d381c283f706a40fd51e78352479a12cc1ab04b109760d5825c883b0c6420e44178632105a0ddc1a703750d8e18a836288b7131422d4459898a116222bc4c508ad09860d5826084b706ac12d425f8356097a0fec1a903f90d9618a836486c30c541b0435d862a0d721afc31506bd0eae18b83aa875b0c5c1d6441b8632106a229c4c508a511562628454892f130c24b44938986124a248c4c3092112562618494a3c30c5c8f040df862a037a962c31925894ace0d492b289ff13fc96a5225898a489240dc1ab10354c6602687cca62f053498ac8030e9320fc3a4506d8e5a0e120dfc531037d3f667ec906ca62700fc1945311823e3d4e7a98328a61f13bc3174767907e1d9a3f7c8090fdd1e3641f878c83cf079c173530d82c205da985c61b1fbb0ca43d888369faf3f5c7ee53098452029c0fc4765a4e21d92983c0b923e14c160bb930382c612da980c743106d4bfe03280db24bd4bf62c185870a0102360b5808ca5f701840368384846f1bfc11b819e81bf01b4298836481b7037c06d802a86530c2c19452f989e2007c92f52f7a5ee10a42129006a5ef406c2189160a5eb1a4c25a86cc88330c6420c4fd9a0aa10c47ec4fd7a5ea3f5c2189052a5eb10a42128fd4a5e710a48b152f1886210a48b252ef8e1212fc97683f50fe21fcc427884b0ffe1fac266817f08754bb60ad868d07ea11ea975c69505d1134625d84d0866b011c19a52e9898a117a2d5c5ab0b521402973c803107b20fc41e52e580c2495a971c22703ed4b861d983c11f694b7e8159175084e46ca20cc5ff08314b760af80c302ed4b6e38785890d953f767ee9067084e417289bcd6f1cbe109c70f5127a00244dc21391268833043420c52d9870a0f541b24f5b9f223d6c2138f8ca5af0c5c2b28500a5ab13c400f81c0a5a7018404152d18aa2024427081e3102a1dce3d28772a59f040c20d52cd802e007c04152cb8036020a964c4c508c54b1e03081c0a58b130c2628414a58714bc29586fea583109c78f52bf8632040c20c52bd8d2a0baa911c70f24454aee3888306a4230c6420c4775a4221dd295cc0cf04494ade34a82eca56b05840bd52b38aca02bc0fd52b18b6e16cc280432586160c92957c09103c94aae1c283db06c93f267e4916b06da45327e4c36f06d646027d0d2ab255e3e841d98fc8a55f4aac95783b11f494abe1db92aaa55b0f5c1d752ab9f663ebc1de8f9ca5531bcc3758680a54f1c0c35a52a587720ed48b952a380764a7a950c09d03c94a7e287832a8f631ff43d847438ffa1d0a7a9c7b30e8b1e943a24f3f9e7e3d4c2128f20a53b0ef41df8e9ca5374a6c21784231e894a6e79f84291ea54a6627684ef0d411cb6298872ca52f1c4436752958b420c0c0678222a52721244258826a52316842b985c8899f12ec38584ce8da7030c369806500554a3e28680330ed54a3628686ab0afd4a2e2888551012249b40f19289a4121d6a943d2630e1a1bfa942c315098e13141b25283813a078a3c0c8450f014a0694085730aea325a940cb730ae22e6293fc5150a2245ea93ec10d08390a76180829ca4f700d419341bf834e01b411781bea4f30a843965277814a0ea293ac16302be0ea2938c84f0ee949be90887d4a4c71a443478500a4bf069c0df5255814a0eaa396c1a70e59494634984b50d9d492e2d085caa48b16840db8224a48302941d6523b896a1b42403c809100d48e602480fd005548de346815b05b548ae34e92238b521bfa822c4c30d3e1bfa199c04d0665206e2ff810d04b91f8e2f785010c9618ca3e2c273086203dc08f47b58a4e016c1a543318662442a3b5c27f041e06ca198c3310e4f074c77f4723a4be3e12341c6950dfd19fe34186ed0cfd1c86929875c8e371fa4427874689bf1aa41e1857e86631c8c26f833121e1137e3da910f0e4e178488184df09ba1c8c04780210a0613a4273876b221210ac91b924506461ea438d87c50e423e14052923921f91c8639384df0f6a443c3b591090856140c3919237248a0c8c3d68721103641143f190fd244602bc83f476b8f6a443c39385e122061c8c01084e909ce1dac87e80a5245611fc7c2841d007610dc3da910f0bc2440c23f84df09b6140c27484e5074e0f341ea90f906d20ca41a2922fa41a1ea23b5c7b5221e1c9c2f190ad0bc2440c26e8723011e008428184eb09ce41147c280a320fe48bc1d9910d24c648ec872926b0eb61c6c3b581e505aa098401084e909ce374c20c813f0cb248c41bc8458a4770804872522f8e461ed488787270bc2440c26f84dd011e008428184e909ce491491787a90e361f1491cc39d08d6106a911c7b5221e1c9c26e910d2446082487252238a0648ea822c31b0f6a0ed43f1851e8e4f1c8c911910d0a3643c4822872720fe028c057926ea46f0efc1d8924a8e4f4114911910d0a3643c49318723011e)) (q (ReplayFast.packedGroup 6 0x4ee29f2c04d024d4f8e05193e18ab607e29efc68d26954f760b092bca7b717d431953d9832a4c241764bab90222eaa9ebc703034a12a49c653d5a3da03b29cac70b034a4e529e9c75501d94f460d2935701dd4f3e25d812d255a13429e6c18505b94f2e3a687908fb30f443ec8804a46f091c91b53c98952068c99053c1826a4f029e3c10104b14f1609f8458a78712a499a5321a63a1ad699086b4a78312fc17f8647048e0a749dfc79310a106360ed818ca64b1c1499253bd86320c5c24853bb82c205e29dcc64705394ed69da8150a76f01c407753b58e921d3a99ac57326691d9e3b381d6a7671ccc3d953b18e3e1eaa9d7c04b240d4eb602292a500554eae02293a9a54a020a9d3c04723f54e9627284f50c654e8e3f68802a74347b49b9539f8fe620029cec1a1273701ec077539981a203b29cbd35906514e562cf80d125214d962b89374a56f1fa43ff84d0986f16849228c2f8eea1722615c15d02be00aa613c12b02a130860b1817a98234bd40bc8bfb8be64afa3aac7390ea91f5e3f987d6975720942e44b418a8e01fc9954a37946e30bc61085db0bb2309c5a08c11017230ac5fd823f17552fee0d280cf01da1cd439c9271100a4c7436c8705044630dc0ec81db17f630ce0b092b6985712ac24e8c3724a230aa613c241184330bc9b283ed07e2090c07185b918222d046198c210aea28dc05c870b034a4c6c4018801100a1fb43e8873910560f2407685c9070e062437183e306720d3c21e8c26a727147431953818b42033c3ff880524e21ce44159295270203b29b2c23b26c91cae0ad868d0e554e4637686f30d9d20863998820a6cb2eac6178c330e1628dc0d2936d26ca4c6a9c7c1fd04394e369b6931aa717040c09353898ca21bfa9c3c389270b169c1e853838d320bac2fcc5f90dfd4e0610585c8a6ff47841f1537d807602fa9bdc56303f94de634e82eca6ef1c643ad81b2a6eb033c2d09290a6e7033c07653718df208e29b7c70526394db6402882b0e721ffc93880cf0b42492c42281cd01dd4dae0ec9294a6d314748fc47c38f8620129b3c07d01dd4d966108c10a6c7069403e936189a24d7e98a8150a6bb012c8fd535b8e921cda9acc7630f654d5e8f684d0a6ab49c439a53538d1a0e2423e5351a3d60ac29a7c0d907a54d3634f8496a677167c99d534b82b611f29a4c06124bd4d1e28d832ea68b04b40a8534382c612529a0c53106c54cd638193412635211e34492150b42076c41292710f2a4cd4111418d8d121adc0c6884724e2088a2e6c16d0d3e12522e3c5cd0db2171a9a0c801100a20d441586b70dbe1722610c4a718414cfe40384d0a67b201c3be533b81a20f4299cc73901dd4cde99884d0a66b061c16e53338b3e172a998c807105d4cbe3ea8734a65b169c112532b81de1cf42e55329a3fa1eba993c68708f54c9698e93238d6e4c8641a8800a5ff4c6c977d1ed01dd4bb60099210a5c7201c98e52d98f621d5a95cc7730eb14ab639487fea3df069405c91ef26394a9602e805f033d4a8e3928756a53f47bc98d529181da172439ec73d10614a2e00c8082a5070d3c22c527b81a203ba939c10d0bfe097a369c0490da549ae18b92d8a4bb0c5c956523586164972395c49d0e55489e31f92eea447069c97f44cd8e12133290ac70325212166286927290af145491a44df8a1a137a42ac4bd25d9214e1dd92a4909f0f04951484b8d22488a424c1a725c5211618192b8907f0c2c94f483984224a2a416c30b24f5205e2a9928290130c3440b47fd807a489a3edc51524d51f1601f87c48f4f06a490a42238606088a1cfc30f073d0d16186834486970c341a5429f86020a7a112c30304490886181822087370c3c1cd429b86020a6a14cc30105310c9e185832686470c2c191432b86160caa205c31108150d1e186834686930c341a4434d861a0d32203c311080d103e188840e88130c44204447d897a11f21e8c4c107a111e625e84788ea71e9c3a947938f4e1e4a3bfc7a70efd1cf63d3873c832320240c847a590121f6a39dc8090e751d36404874c801b1e9400647a38f4a1e8a3b1c7a50ec51cce3d287328f131e943c447258ffa1c92398c7fd0e6120ae416882a8fb320b43ec47c3905a1f0a3bdc82d0ef51da641687688fcf20fc3f347ed907e1fb23e0c83f0f8120d642588488fe7212c3f947d190961f423cbc84b0f2d204642788108e53213c39447f1909e1fc23f4c84f0fd11f5642787d48f2b213c3ca478b909e1e2a411c82310691fe641187f88f3f208c3cf47f790721fda3e4c8390f911e7641c879c8e5f20e4397480d908a203238cc8450e311f7e42287de8dd32154374485190b21ba2426c8510dd1205642b86e89027214c3744811909a1ba2270c81109c1203e40784e0901b20342704759902a13823abc81309c106463ab81908eab1d540c847538eb206423a7c75303211ca63a78190801b1ca400647258e4a003238ec71d00191c6638c800c8ed714343b5531f809a47da16dc2ff05b50b7617f82dc88f712f423d4439897e10e221dc4bf087510fe25f843e887b12fc21e43d389820f4a1ccc30f07310e76187839c872f0c3c1cb440d8622103298ec4bb0999132625d84c8899712ec265530983524c22903c313240d0236261808c866b0c4c19a52c7834e4b1a8e8c31323a14b5e0d492d6a59f) (ReplayFast.packedGroup 6 0x164279dc27d244206ca751c55907550cee023802d0022003c19682830676539c7aa433b8506535c19d87fd03fe080c0e48edf1d96089c0fc8e8389da497a232c56507590cb608e832f008e0df47a6411d8096011c0268011001e0fcc28184e50a3a146c196811d08ca10a47418f592536343c74f8f4d29be0844936875b0eba483c929833d1e760eb41d584851d453e6e1078f9a9d07003c00884650852074c741433d8a9e0eec19e8e909d07138c8e68fcf1eae537400781c720ea497c10f8227107242a2232c4e508ca40b48178f6129aa108493690290eb6483c7419015075a0eac2428f61204a483c74190151ad23a8e1eb94d89d07536c748446589c6074c7598eb51d0611940e48ea124be087c11388391d4553ae25b94e982c6125aa6dc3cd07d153661f8856d8bb61bfc1f5c4690c9a118219ec3eb0af5047608e833d03a615b2a41c6a3096d3a46049854f29b515b67598eb51d061784232926d0ebe208c42b8ea888cb09fc754433d89ca140c271802d0022003ca6c81d30bc203e41888283067a3a74232840b081a10dc2358363075a3a4474985230a9e53a2232c2830fca47f43ef876310661ff430e861b0a7215b4270433d8506520ca6b82830bc203e4188840b081a10dc2358363075a3cb479c852301263d2c232833d18be0e3ca74c4e10e8248a2a73c33b24d95396291836d00aa0d22957c55104164abaa71c2a10381538634a86caa9b353640e98e9ea9b353640e98f58a9b300b40e994df01f25362a6fc27d1e31536e1dd839aa9a70a8412e411d8a06534c08e91cd1f9e536ca6ec27d228d536e07c802d29b34884936411d805a04748e08fc129af084414187fd06771d843a19228823b139428184e3005a0044007811d1eaa3f34141833b29071f943a292288677178407c802d0022003c205840d086e11ac1b183ad230e468c02a809308c904762f080f909ca140c271831129ae3a6c14194d908ca0474205840d086e11ac1b183ad1f523ec41c88c5f0676117c32e854f2906138208ec2830fca1f7c3a28763106604743fe861d0aee020462f54d981f201547d48363086e102c3f2874500ea0472232c2830bc203e41888719001a20cc3f28464a9af178407c821105061ff43ad875f0fbe208c232c40b0c3610dc32e8464a9a740b48178f610bc25354936875f1046186ca69865d086e117c81254d584fe3ffaa69c5e124da1d6c3af87df1046101c30e846b0d461aa425b9028a9a30f0419354cf8de61bb4a66c62b0d95501632c9404a997139427183d506c2532600c83aaa98f01040d951f58126153c1dd91f5073553160d982fb0f3b1e743ae54c3807200cc74741eb83d605a417354bd81f609a412694bd03651dbe01e82d701ee07943b792090f0a1d6c12684d703654f6e14493daa98317cc23f92cea97f008406354bd8f021d6aa5dc0fb0bda1032a5cc6c70a3218d2a5bc3b30a9e15fa005c00b0499510e28c9442a96b19dc3184789849a1e243ac54b389ca52c627a862ca95f0e0c04554ad8436031aa55c21b0b2152a62a8857aa94f006406354a5865649642bd522d8852178491654a384361652a50c0632915527e021945ca93b0e0c1f844df8aa2137a390c7210af5514616b9450a9370184a4554998be64842a4bc7bd0ead492692487baa92b48f4193549389da16523a7c78d0e9d5246276858ca91f146431684f50b1952360808260a9170114042c383010952262c0814ca90f50c43ba8844a90b1464363862ca907208c30d548188fe1052a3fc00f024d51f6007947b8036049aa3cc091017551de2b280af03f951d62a8880ca8e7154c1cd547189da0eaa99fd33f0f211c763db871c87d70f342de83eaa8df1564920546d8c4e11a2a35c523068951a623f9240a8cf0df41975465813a154c1ce5463812602faa30c44108c1517e28e833586fe0cd2a2ec0630109516e28e91d0a8b317cc3165457821a17fc13054558ab21632a29d2530af15146001800503ca1db4126544f8efe2142a26c641281e1c1c9df544b8bea096aa24c091017d511e16b8551255d51163638630a88717cc3638634a883028c0fa543f86da148c02a834aa87b110495f543b8a3a0e0419a40d381a60892a1cc1b30c36208c3af54378be64b3aa1ad1ed284150ce03081baa86316842e445f98bfa17e235bc6890d6d4ede9db8384a85f156c2c6538581b24e123ecc1a501a21f64268542d834650ae0a6874910061342a14c16d0d3e124a990c7052641509e34482daa84b195c15954238e0a127c98e5399834a4e62a10c1a509a1507e3238135053d5076096863f08751e663c68798a8371e5c42654198ec61d62a0bc2450c060a42a0ac5170651504e4018805107a20ac33486e30b8550463c9880a84a347ac0158251055d502e2cf85c8a473028c0d49238a503502c9408b94a7ff0b049ff540f858204aca06c641053d502e9408ccf0aee324aa04c63f2802210c40387ef09a2501e0bf843aa66715149995405827e116aa01c1a302a1500631f8664969704ac0968b4aa7ff04ac9f553fd82ba05da9fdcfa110a645641e0919ea7f3042c083819ea7ef46647e183b522d94fd61bf804701114fce98a8148a7e305ec95a93ef82be07ea9f6c37f274d4fae384936183464d82953c68709464a9a9f4c161033d4f9e0b082ec984f01f461353b9826a))) (q (q (ReplayFast.packedGroup 6 0x130ca81484f8202097a409c2711b511f76262836708cd1d462de83ec8c2b1c2c1e784ca88df13141c1846088db08346f043d186ce11821e7d3310b910dee059819702f50cfe6a88159aa6a35820a2c50b007206ca06bc5f502020a2412f40d59bd209a46bf8dcd1b66026e15091e48133145ca6340978986131c93b4095907a204a02bc0571ccd0166a2d8197263205da02bc0572a6a386202bcdfb0a2e010406b94fb1cb2015c73384c508c619dc6ec841f1ce62bac13a80591cfa083c0d987610f625474193405981ae53ec72c8057083e54bc73940578a2e010406b94fb1cb2131473384630cee376402b80f301f203ec6b48dbb0512049c02281cf1a0d015e7338aeb0c2a0ca43d4837b1a7a38c406b84c529f6396418884c3098e015c6508cad01aa0d0438c80590132026c6cf4059898613146568ab5025a131c65081a319ae12e43a987dd279e1b641e8838d1901015e7338aeb06521ea469e8e3101ae53ec72c84c300ae016423784771ce6391ca41884e80b32ad430a837b0346035c26284630cee3764a7d8e5919ae12e402c846d079e132c1c187ff1a0e05143944059956a068c3ef920d01ae53ec72c831119ae12e4723952101aa025420584db0bba17b41a58dbb012e17a402c8750812f035c2628499093e32cc3138c3304be040492d409586220ffc19f40579cce185455a80d7098a118c33b8dd900ae35a40a383831a0d015e06b94fb1cb2131c2628c9f07fe2ad40968e6715d6185419487a906f634f471881a30622335c25c84c30222025402b80550686052c40687470a9a1ca423b83a71c8d02560888ab5098e131464f812d1cce2bac30a83290f520dec0d180d708c619dca7d8e590622335c25c871902b23a040a587470e52025c04a8d9f9b3e391a740c1cf1bb1362602d8527069134f61bb861486f7035c26284630cee3764a7d8e590622130c2638cb5195e328c20083ff067e38c406f837b1b12072c683433f8986131c1a0833f0e32203404783950a9a0ebc7234615898a1852575c4c506ce18562308e6681af13142618e810c2a54f470c950b0a26035c7238e7d07620ed47398d3d15d612dc0ba86a31ad200fc14195411cb20c6493e92c51b76177498055418bc25464914553f8096481ca985535898a54d230ac6151c3254f62628e672a6b0df423046159d022bac02086149b3f54846cf5525a5ce19a230ac6150cba4b2473346159d0254942f095350a260cac3d788230c2a54f435195131ce554f623686a91c8e53bc73e55259d02144c19587b3098a130c72c831924fa36eca92953b8e8a1f12a9cc12d03461c14a9bd317263954d62618c80aa670b2490d528580c64a12575c431084a2bac6b455318dee1bc426186cb096d54a623686a9196d524e2719492a60309cc26193af2a5212dc70c86a30a26187498087c4aa5f1b1ca89552d8a364c7aa95c3b5065554a626284c3086210a470c8e59240e004c20b552786564d64a635525a9fe35a226fc20b09bd548e26284c3098e0ea41d3802109ea1072a90c4c3098e02bc2b283aeaa3f17d412f4aeba9fe396255acaeb0d462ad4a89c4c3096d2baea898ab515d61bdc37884c3096e547456f8adb07ea396496285f30d95547626184b71cfa1bdc37880d71c32545472383bb1a7a516c36555158986131c1d483a7002213948fb40d7aa160ecc72340d581aa035c38c5513aa2a2ad42619513161a1b1c7408e6725aa3864a7f8af5084a3962a89d4ef1c8e545457584c729fe544c1fa8e58aa2b130c26394ef1c8e54545868af107122b9aa8acd6929de391c55a84c3098e1b1c7409507275e38642188af52a272b6c1c48ae8aa0f065c0bb4ab5956a39cc26195071ce6130ca898b08aa0f127ca8a4ab59ce6130c55a8b0d2a0e2c4aa8dc4c5098653c2a8bc3bf06552ad6a8b81971bf62ad492d817b009209a49058dbaaa2f1bdc37895170d995466980861caa2f131431384631ccd54562548af4aa27128c57b550789362bf255ace7309862adc55a849b1565496e0cb8178909f130c2639277074e15f41d494ef1a7a15342768d9f003239f4942820b1c620c34287950b24b6213aa82c37b29cd2bae26281970986131c57f8aeb15ba541ca8283891a7a39f472383c1074e38640bb84e5263d54462628af2aa1f542498e550d81f21784951550b8986131c93b94ef1a7a0f0473e5509a662172aa82c4c7098a2bac2618aff29de5412a83c4c7098a2bac2618aff24ee541656e83891c8d540e081841caa031b1c25b54ff898a130ca7c54fd8cba4b22a7dc5f3258953e60818416a9ef1314a7ad30b0cba118aa79c67708c553c618c927c9a5734ac06f8d16a9df130c26394ed8ab20e9aa73c06306bd537634f816d05d952962a7850f29494d060369340a9b712ec254860d099a53669738664a9af1c4c34046838e1e1a0aa6ac2110ff93cee1018ede9db709c41418ea49daf083479d433b85420962196c32d023a0cec197446b84fe08340d9433b808e01341be8eae865b0cec235832c906f1a4c247474188da3202235c4290bc203e408e8047005a0a0c28a846b24521cfc3a087430fbe1d7c41b840d0ffa18740ff82030d4616542ad85591db611b476b446b8a2a0a0c21480f9005a11ac914529b8ab61642235c5e10e7e1d0c3ef8837081a18742359482a443089c9f0502d8bb2) (ReplayFast.packedGroup 6 0x352429d8cd49a934a146a44d4784d2379267bc2a104ba006ca714cd789a6148c2928cd715d609fc67b40df898a131c06f4cd78a46149464f83ff19ad34ae8f28d7299af148c29281d519a914ee269852304ea3792044c381008e0222269c52309a6335c2929535193d134e29185251aa2134c21884271a8e2baa269cd2b0a46149464f84d315d619dc29d4d55852a0a846d780f7049514ee9648c9e89a7354401f84d309b614ea6a8c5230a4a327c69584d309b60564a7f83ff0082351457584250a7714ec29c930a9a9335f403094e29a8f53ec6a240df9b5e037c6b94d45898a131c6c080df1c4d33ce1c086f10df650ec33e92e899c313142638cf301be3382695c5250a46344e0e88cd499ef379426284c701be35da66ac4c5098e372c06f8d74996713142638d2a982f0a1490547518092049a3a0c0a303f112e610c87a687ff19dc964439d898a131ca73439b8736099413a8da88737370c1348da6871f107c1d8874082b3056419f8d6c87170a8412d433f898e17641f6419d8986131c1c7838b182d05660298d13073a015c0ac83ff067d056625c819d1ade1d4402b8dd90a160c3c3ab87b102b2354402083b3064d06760298d1300ae06741ff839b0a3a35420cec4b900ae142c0298d13033a138c272851d1aa201042f48d5907660c9c3d492091966351c10a81c90f4e3512659c205102e074c10f81c919be4d246a245e98986131c05283ae8973153c2a88d592a42351a1cdc36707fe48746a8419d833a014c6898057073647446a8439b87360e7604b8d5887370104188850b1bb2335425c83b3064e1ea43d987ad2412483c406876324a617a42f285ed1a9232cc6a3809d040a4a8440b839b073a06cc2bd923505e2056c16d85a70b82506a659c1d10392074c6a58d451966337a3a8c4c5098617842f18d5d29e2352230bc3691c210dee0d2929e86831414a3a4207840e02fa0ced4fb1ab9023e9d8832680a7015c0ce80531ada074c0e48d0b25ca3632029c08f00a654840ce837b00ae185c3a88cf7098e13146ec8d5d0392351406f8d550aa2024401c850b03a6337c1a083e907820dfc6a84cf7aa4202cc10e4751aa46014a1ffce1906d235521a0c311098a130c2638b7116d62dbc200834107fe4a8a30bc08f0aa2014ca90819d06f600e402b850b0986131c1d384e50c2e204c3a84cad8f661ccca3c47518ea215ea30bc3c1263e074c0e486169027207c3989448811f014ca90819d06f6351c6d180392a421bdc0cb82ed1b26023c3b0926d0ed609a46d280d71b21023e39895210986131c1d483a7011e139405f931f0782365a1bdc2110406368a0ced4ef00a503569078e9080a737ec0ce881300a603541dd80390126153c02b850506f61a8c2bf881f0e6202fa1bdd51306f51f7602287dc8c2f33bc9728d7a81ab00e402b80530c2e32b406a926c995b015c6568cf708de38fa656c7610f62141402c8e09078220b61b7882c8c2f015c7268de929fe38ec2f085050d561dac13f875f1046185c32e8dba80a7014c685884983a6015a029ce4b008a014c3eed47b24ad014e049830f29fe397402b82630fba0a146df8039028a03ec3ad871900a2014c92b8d0a80a71314263805500a638d406f8d8c8fbb098ca7f8e5d00ae066c37d8ddb0fba0a246ff82af1b7e142c01c814501f617b4a5e875b0e320b5c3c080511b46092c14b8cad1b191f7637886fb0fb9204e0ce8211041a37fa3eec67d259239aa236c641102106766fd837b033a00e4a97820d08da015ca96850b29fe1f7470080570a1653fc6f68425035a53fc6f685e10f5e208c30d865d259237c2236d52d08d906761bd819d1bf50cee2ad81fa833b53fc2619501033903560e881c901a9067602b819d0392074c6c792e51a1d067601c80570a160674a96833b0fba1ecc3b1814504fe204a19dc03900ae142c0ce952d0de21bec7048e0d19ae36b4187809301f617b413881450eb61d843c08719101a1ec4126854d0aa60b546cb8217109235ec029805b19de381471b8d690cf50676a9680570dee065ca8d81011b3e067410b82ed0a1600e419d875b0ec21ec43ee8e091c3e383466b8d97061e17842a9880c8fbb39643ee8e3b084a39323eec6f1098a1bec1da87dd064e0f4433d433b828a37340e881c904c6377419d8d8e9cb3131c1948e4786ce0fa26e6c14503a20724131827f04b2370c1508d769b3f17d414494b88fbb0ed419387dd1b99067601c80570a16546ca96819d1b3e0a1472381c91af6363c6c08d7f076a1094049952b0f661ccc05f4e478bea52e271bd2c91b9b384471f8e6f1ca21094a954d9f80ae07440e48d74833b00e428581012a3606aca9680b3033a13140cb84c3098e037c71b80b103a2074c7238dc71b9e37346e58ce506160ed41b48093008a0184193802b0f52239446d8d9f11c1391e14286f7032e0a8417693c69c6f1bc411393e1003206ec15083069c634ecc19344058e3210144064e19898a131c1b3836f06be018c66f4dfb832e02cc0bb4dd9898a131c29285231a8a037c6aa4dbba59238fa6d9d5351c7d367e20083410e3135a626284c72a0934f606893d09a0f0e0c2334cd7898a131c29285231af6037c7024cb380c20a84656c227037532860e98cfe993f13142638d8301be38aa044c06101112bae26284c71b1e037c71b4ab5898a)) (q (ReplayFast.packedGroup 6 0x134a740c06d24bd389e0348e26989304b40958c489cfb183ca6c84d09ce7183ca004e678c82364272fcf4923ae3c7a72ecf2f1eae0da47934e598e02183c3324e4d8cee147a71dc7091c6f068c2684e35a4b220fa713c2a703811f0e3e184d09c47045c0a64e1f8202097270cc36d06de4542706cb371712183c5c34e05aa4a13426ffc67708d103063208668817b030400180bc9bf70a140bb4deda5ce134204ac0950cd1170e402882b0b8537a67c783b31f1937961da8f989bc3028c0634ddb8c2618445cf4dd9a2f6469c1da8fd09ba72de46e7c2f116ad37361eb92549b9704b49b04dc780c60d82125c0f70495370600c81f89b7f02ac0fc4dbb80360982369c1a70da536be21495409b5317b4a5e476f84d61dba6d2c20b25a1368e2ae925c9b33143c91a46178936185a103c091040d365e140922c9b2700e476b4d918e02536a6c7c3b3294936362d094869b0b1c149e44c278342309a423c2f3108d32ce0d28cb295d7145c5754d83807654aa042c5090109360601d95169aff143ca5b4d7d8412511a6bdc0d9270d35de0ad9352899b12ec2664d75860649126b4c5171ad135761058d5c9ae70104a6147a7842a1e9a10cc21927c535b626191e89ad30104193482d8a1220b229dc4290a75357604891fe9ab311fc1d64d55808a049a6a8c659278935262fa82870c65351e320829c9a8b058c2494d338a520d82695c067033d347e13e82691fd1345e14281789a2717e412f4d07834e0c54298926299e733cc1de83b3225d33ce89083b72235339677582691e2133862b280af096a0eb22d8c5b10a0132ce06793d5263532862b987030b910f4e068859f07a5327e056848707592bae0209526956b028c0fd47878e1a19ea364c49d2635185e42a939f099517a638494008a7700f414195408497178c12544d38e12068c95b941c810b0da4989405980b2021220ec49f15cd037e10c80c6810b021406f830d09a6130c26386170a76142420e805302b20cfca7f86c91a6e39ac7288db7008217b42f4880d0f520c9c1d992771c7d17a62a6854f0bd238fa364c41d02b2021404b91e5054207446e9461b850e097220ec0970c36131426186c90be6107400992d28d93186c29d819d010a142401f80971ca203e466b8d371dae37c230dc085194114ee708808583a214ec02983ff010a347a29dc61b033a14ec28581d3007a53ec364943b1c1a378469380f91dad1b2667d80f90d91186e0e883ff0c351b266758ed719b5186e29d8d1f00a600dc284819d0c3603e476b8dc28c3714ec06f83690a1253ec6998053006e067419487b30ec6014c28494fb1bda09f410694c68a770ffc0e88085812e074c672804300c20212270c27d04f2370a1cec0a3044e07d204bcd83073a014c0ac8d1729fe360404b84e11b1e10942108d7b2a7e361204bcd83073a05640298d170c3653fc6c0850b01be14ec6c785e1012e35ec1b4804129ed025e6c794ff1b021bdc37884c3012e54fc9d78d7f1b0a363436495288c37186c6c7827f1aed186e0cd86fb07fe35d415882651a550e761ce8d8f0a77360c270d2c90cee07446ba439d833a037c29d8d7b06d2010428483290f5e208c2708d811b0617841ce82811aed14eea9a8d8289c3360c270853b06fa35ea29dc4e106ce1314261831924fa35cc0ce8d830a120104a7d92c51b1e177413994f489c306746c180df09c235ec284804106d213846bd84c509860c6493e8d7308be53ec962865d1b1e1774139930a89c3131426192c5082e139c00991f88973516ca9f43af8ffa4a2440b419d833a12e426283af09c23844a79853a89c353ec26284271ca253cc30d43af833a53ec27084271ca20ebc0e88dce89c3067425c8e11075e07446e343af898a19dc683419d8a1612e406f830d09a6131426184c7033a35ec70f82830852383418c927d082e4b146d680f30042006c27785dd09ea0ebc70481d319de4b1c14a925f04961e1427082270aa6365a0cec03d0a1612e408880df061a134c26284c3098e10c41b491371b1e0c6493e8417258a37040798021003613bc2ee84f504de0ebc726819d04960a540e0419d8f0e1e143d884e1064e0a440ce461b9b9e075467d453b99de07546e344b98a76139c962851d0972146ca98453b866a074ca9a8cfe897312e473c84291ca912e621784231cbd037e06f81d319c10e76a7e861a81bf0e746f2839d01be351c65940df873a037c6a484ef0a16014c25c803d1dae53ec6a284271c0a327c1ff8cf28973131426180f301f210746a240df9a9213c457580df09720e761bc839c81bf131426185e10bc6351493e80de897335f457585071a9213bc27684d30a76344c029815919662ad42f48d451c460c4440685530a9e366425c8e349a27344c6be806115d614ec3c082831aaa06ec2838d4909da134c1138d991ab235447024d598986131c185880d0aa60e9c711453b9afa141c3d488330a7600f41418c9f0112381421883290a92186a6a8c089193d35266a880df1a92344a6a8d2851afa01840cd86fb048a354415781c09aa34a146be92c7269214ec01e826f0a16087c6be8d471966089c6cc8203012206cc3ad92090f02078c26e8d549a8f35f466bc06119ab010c041453b9afa4b940ac44d38a42149429184d319ae3384942853b1a8e037a29dc5210a4a148c66b8ce1250a) (q (ReplayFast.packedGroup 6 0x32b41934f999eea3e62af4d5250439579e4dc89c307ea26a27bac20f1ee9429e8538fcc9eeb08441028f74abcb41440e49144abc70724aec55e1869e3542aefd13b03924132903c047240d577603095a6abb712bc3fbc7f70f5957668db8427205d575e21284310392407aaeacfd503924bc48bc506fa0960724891505da2f2072482e4fd59faa07248054f739ee607247e74f6b9ed607247d15057a0ae07248b84fdd8a2600fc2188fdd0c3d0f3e38583cf27c53b1e76381d3038e41baae9c52b03794ae62a992b9102d57462348e5eab9f5014231507d8a9e154483e55cd836e3f22ae5d5cb1d97073c0e28ecaab973c140e39048ab933d240e48ec49d0f084474355c790723b62ae2d5c520e6071c7aa55c583a6072476545bb8a520f6c2dd55c38a8a565298bc1a3262d57060e39068a3130dbc1b59188ab7f1d8c0d95473813a51caadec20d04023d8aaddcf930406421aad8c2d71b5156bead795b0811b023475155b98856107c7a24ec79d8e07247a755b7838e3dbaadac51b2a5d56ce02d92a2ab633a1410195a29d0b3a140e48e9aab5f40e40e381d304063dbaad6c1c71fad4e5e04c851700824e5a9acc09926b235a2823c50b23993aee8238ebb03a207147644ebb9d763c0a823c1cf03a6071c82355ab9e46072475f55a98a16144428b9176ab3b0804ace55a78a56497a75dc1c91d75569602d809d25453aaead28eab1d5a109475a55a5ab4a10c42138f44ab4b3c9c2148f1cab473b740e48eb6a09f178430e4ebda09e3c540e48ebca09f071c0e9904ea46b1bd437786cb246a188c2d5550f8e16543a81cc1d3038e40e2743c2051d0d429e10190a69e773cec74e55a1840244f2ab3c5ff2acd567e01e8eaaab3b02743b7559b8dea1bbc36755998e1654227bbc1db1eed554e1609552a11708447cb4f999f32080c8455597a7f2105a80ed41b0a865422804d01d084a4022acad3e32b274cc42e352bd8c4e19f20b4d2eb02d24af221cc63f0871564618a831307094fee1e487d110014d4e29493529cfb1c2473e4ded8e1237b42f453218aba0f5c1d342db9a8e061416d4fa18c1a12a499048539f424fec42983c3077e457235bc5710d6d563e1a7845aab1b1dec3c7558b8aaa1632855cfef04de42aaac4c4630709561e2c58500ab0b20d435855838e1218fc7025567821a106a127c24f2ace0baa974c05b25d156060d28f8caaff0d64037557d824605daa78c6f50df253c2abdd0f922160da48784dfb82c237ec17547c38f860dc2abccf93225a0ed488f557782560a62abac571239555ce2948364a64b15c499255718bea0972ab7d13b223e0dbc78855258abe07f2335d5250cd54aae955852907090286050809f033d55b6007801101c955ae2af81f8aad302ac0cf556783260abaab2c7012ac712ac98e55618956127c605555f863250a44e3555d8abe07daa93c2c72a4d556e2b98575182555666a387910f16201c3a6883b099a0534217866494fb091c53e5557836e507aa9bc7052a6d104620886009647033c591555589de13d42dd555382561904a4448e186320c54a0288e082770abc156813b24bd36fe1748dbf05d505a60b481f8aaa3200c98e554f8c1e17a2aa6c37708b554de0d18117095254daaa5d315263955261a78452aa8f068c6c8554582c2093c1755543834e06ac15655418abe1d02a9fd2e70ccd54f637a86ef0d9554c634486b0aa5f15542c845b18b6a16c2a95c7010c1a19926f2d1331bca4492a94d10d21e20f047c25527822e1844a44552586320c542294893911e224c28048ef91d623bc28048e991ce23a4280552384a60abaa90c68d02b611ea0a9c11702a5547608b85450e0e054e30881528cd7165c22c46678cd61b5c333551782c6106aa89c7052a09542e072819ea9b31c2430884a729b1541625584c8aa07129c2548b78a8f71164a3d8452aa03029c0fc54fda422125aa7bcc9d0c22304aa7ac1a3094e10c498b47d79aee1f5c6bd54f1892e064c22d54ef8c2628daa73c12b29b71c149b054d9a9b213226c2c1a31b22183436e8d84a99b12d49a15489a912199235cc70905ea15dc30784ab0d71531e38484d0a987008400d80e4a62f4c5c26554bd827e0aca09ac135087552e63c5940ea96f01ec9ff54a5859e19f2a43c70b28f14efe1808647277e507aa41c70509524c722e1c1a30b854c2e09582c126160302a3dc139083551e60959360a8eb04ac6a35453892a123c0b39210a88f1c247e4543b8c7e10f27e4c1a31f91506e38584d0a7c71c2c26453cf8346185a9e4d27d0e8d4cfe3c6829e9f934cfca074e5f9f92397a9e2c04106554ece07e8140a763190416086688b871c2c2e184d0a70f2e242558b6ca6a70d3c2dd530b8b020542352c6a510214c067aa8f3707763a6a974c52706994b461d9883ea58b05b40b2841aa56f1c2494fc1510b021992944c13f0561461e7aa917706d6461a942d4530eb903a68f680e8a4fb1e2c14f525da3463f341da9176a4b747047e083c122d549169fc841a9db73b6c75a826f1de548d637a86ef2999054e33588430e9a053e0a9817f029d48b6141843115d547fe0008326947f28fc8ff89e3057627928ffc2c1058e289a51fca3f146e0ae44fb51e980d207028ebd2730565454602f845aa26f32142b98c889f1b1c247024f2f8ae615d46324ed787ea) (ReplayFast.packedGroup 6 0x33c2d0822515b61df44038af315ea058c25a9251043605ea579caf90d922bda455caf7034a2be495d82b50e220b3c57d85452b062bcc32c813f11564a0c569808b00fe3d22455cafb15ee131c234960d2c5e0d3c3018a9f280a4bd42dc80e32c4e491210cd2bb056a0b2cb0c8abd15f6190410c823b047e2a1457c87070a8a19a4420882b0b8e15d456d4219ac322bec95d82cb157a2a7c10c824113da1dd457c42199bf61c4495d82cb157a586457d89ed153e08645658a8503b606dc32082b5019e090c11087790efa1e34403873b283e0a6c14f8af3048a04a40bf84c50f2e22ac24c84cd15ed22ae8ee88aa9bf72a7c38892bb04322b2c54281db05962af40db961915f6190415a80b313da033c11087790efa1e3439d829f02fe03b2455c9ed098a2a140cf88ab016603b2455c16302be057445588ad1eea37ec148812502e200ac36886cd0aae161c379868f24c60eb420d835b2be137ee145817d0d8e2b6c05c8f7a8f2f07d4053956884331a5461993dd1bf60a1c10c86ca8d3b058414d829f048a04a417582e727d21a74984477785e6076c34482210ef21ddc3c68797279a0a7a9aac1b7019e1684422935501dd5a0e1659288ad030b3c3278680ac5f1684a84c70b2a125842b00c481082953de16182c9146d3ef67de94ef29ed4eceab3940487030e049d34dcf85ea373a453c8a7114a00aa93ec54503ad47362ac83aca2074ecc0cf50d58de6116a863c2011ef539e6b1790c704de403273bc50f0a12144c8e64e63a1e2440c2138ff09cab15d42bb8cbe9c2b13e4275858c9c0b13dc274858c9beb06a4b004db99aa23a049444d65985605da01bc037017d340e3d8836706512b1e07e8d548aff1c242a482bf036e0304702883b02fe49f20cec5510afd025e05292688113022470a95351cc5022602080891bea083c19f8e768113015c0e981c91a06016404b8e791b7235940ce8283158e15249cb8e63011238526b2d2e51ac936e62f185e11b72546c72a4fe793ca279c12389e2881b03e421485e10819396672c8fed084a3f9a72cc431084e435216dc2bb048e190434482db1076396216dc78b0f2a0b6a74fc64d08a51fae3f987ea8b6f16dc37f416b9d1209c474f416782d6059ab3fc6972cb21252b3ec3752cd559ee28c858cacf30b3c183567582da4d3420c9674acef05b4b3ac69f05d559ce72d84271c3559c6326845d250559be40c94a8acdb13ac27e862cacd714741975659862e1464b2c416782ce00aab34d65b1cc1599e70784250856393c23f8e60a6d749c49b5560bac161402b32c19908b54d360b6934c8d2f1a5c34d8500acc711046a953298a264ca2b30c4c10976328ab2fc2271d010e6626084bd073159762158e60acb710bc6af56598ab21402b2bc03b2c7648fc19345d18ba21bfab2ac4c1097a02742a9839eaca713b42c85637ac7a58dcb215651aace36d2b27d20d28d638a2b26c4411c71592e9478ddeac93083c94652678426499aa56c0a5009252b21ccc7b9241a1f243d4839900060c9ab1dc4c1097a58eab23c42b2c8712f425d9642a653109419493292c8b12f425f85e1080d590625e84bf084a1784b20883eac871aa42575641a652101ab1fd20d068d58f626084bd0a9e0e5aa35c4c1097e51aab1dc09307310c9601f8427064a4ca4b1cc4bd097e03e42045637a41e1fd2b1ac103005558ce02a8346a747506c9d1843c8af31aac28685788243036409056318c4218942d8562b8c9e1bfaa99c1a100f654ca232c0af08c901b6036962aa97f004ca5f4023802a008c06351d5a3aa070ab17c28304e23f8a846d08d21260db4769562d955e01ec515562b8a620d82b14c08100fe278aa1cc5f904b52b1e28a943893bb01ec5634939ac5226b44ee8611127158a6a7789ab0c1e24aaa77c60d29dd589e2fd85f70dfd3ef66448c070c1e321a7dacfb51f963e9c1c78fbc948f2b4403d8a46ac4b17c42f786feac471a1c25186b0ac43048c09280da8d6b1c1425486130d121ad4264532d81b24cb2b0fc6f1060d58762d381b71089586e32586490a01561e2c29586ac331c541688306a5fb1c4c97e86490c4219f2124c249053950ee096943aac2f4cdc92556158d261a3c379845d0f0e1894a3d835524c5584e38882d1257958463859420ac1f0e8c1f147758a8a1c1c067924b0eea35d2a2ec37928b9583638394211006201441e882b0cc21b8c2e5560b80460eb2b04c6210f0d546632684588f8b144c3e285e32a31581e308860d1805581629686feac07107c21591b6ac03069c11c55ffa56608e29b8d371056504862d3938502420892a27c4c10606169ca278224a43f487c08c55fda2e2108c8b254b18a3252c42c755d98be6105246bd5d922f1234e46988d7005557ee0ca8178abf301348fd55f78ac20e9aafac6671086201c71d501d8e0e40728ebc13f1aa2489474091d682431e943be405980b2015a08dc121000a046aaf9c217253557c622d85970326066405855ef88624e5aaf6c5470b8d14ee28a853a9b2f14346cb52278936489aadac5cf2b69548e3299522a8eb0b04a3a534f8b4e4d3aa66c69329994a2632c92889d0314c47404dcd8aba3732202c311080930de1818c36a5575644955515180c64542accd5992835490e921910a9a670f6c69955eb83a207148344fbfa2d23efc1da9194995b))))) (q (q (q (ReplayFast.packedGroup 6 0x5a6c4e7870b13ad5a6e383870913955a66ae296979d8e1abc75e569382c20982a99c7070a8a54ca41bc317063220da7c7c20f1f1d5a462dc8315062e038c1f15679832605e2433c07b10cd50ae189831927794f4e8d7842720514ab6956836709f613a418983190c5a11a49ded1a922d210948df50a38402083c85152ad9f2a4ab44df84a113154ab67ca84a70936261a7cac1632779268625684a1138d257e4d393d32856058c4d184bd02c2257c17f819502aa21d40d296912cf226b424f8f9505e6237412088ad13522684956931aacf35a4cb4b96930bb259e2b4bc5890476260c4d4872b12095a4e189831710a6260ab3cc4e909ee0c4c18b967913054f4e43a942b032a5a440598163134612f40b0895f05fe0554b4993d303420862b49c9a104315a4618a8317019e0344b49542b934e5a4449588ad03462684b0c817913560444164870928555a5624e898293430c5418c812b025a26828e9c0e323a5448617682e70dd6345c1834f9586260c5c24f8f95224244bc1da898293432514a0289a0ad27264c8e98904ad23098c0148017024e05e2b47c15d024605e2b46c5fb08295a2e2b88614ad1314642c8568784fe3fb2b42c6ff091247e2b40c6c50d7e1bfa883cff521ea109c8834ea387aa3a8ab3cc59110a515fe320857e8f8715243e15635807201047ce561f89021a82b0bc5550aae1bfaafbc12b0582500aa85c0a12a1557c62f98634ab27409c1388fe8aad318a428f50c38272430aa82c5f30835532e37c86ef0d01531e38a9680a97b193432c82d2a95b1c44a7052379f6e10947e2452d8a5a19341b250c38c9a115a05dc093017542fe01f832680170b5c00581e4a17b1b1cb3d50bb8e1a1b2c3798786a16747ec08e832ea0ef4e7c2644fe38a8e1c2cb0b4f53834a531a2e2c6b1252617126c9cf530235203e407807f0102277a407ca0100f629fa3dec65929791e6623f95668a4b0bc412392370f324ee2201cd930782100ca82852487ef01542918311005e14140488551101e1d5c3db872507ee50fa292cee507064302201c3c11b2643041e08d93077642f4a5685250806006400887bd010e3b92292c5250a4640f49c490ba8f7b11841e08d930786430ca568505077642f420180af20ee15440108019086e3f8c85d830d287e1efc3db81cd0ee6203c81e85dd29963ba43de4fe38782364c1dd90bd1b5b0f541f44403a95a0f046c98403207a022c0e68ee48f7b50140dd44039b260f041dd90bd0786430ca0f8dad08064b0c2ed83f0880752b46c983c1077642f49c490bb036a55a43b892090eb6100c7728061010e01149368fe304fa42ca201c7bd0a460c3428283c30782364c86183bb217a00bc02a94e5287e0f34090857d075241dc23f80911b4a42fc2018724aad30f046c994cb26923b94a82c1d32959532e6c983c1043e089c6ae9076a95b0f046c990c4a83f158424283aca7130f5403651f9ac4e106a86ec0a907b20ea2773c4852bed364e86e95f91b263fac86e83bb0786074c77350dd86fa0dfc9c48eeaa1a7532c1ea91f9001e0044a388360a193024495150b987aa0d826c9d0b91b26074c86c4d939b26004c9014d93a83e42e41dd83c31b26437486494ad065d43261be8d93aa0a432485c81d321a603e42888d93216d544628e8634a193507c1dd83c321915416a0f90b907760f0c86e95052172434421490db271259aaa82d0b928ce52b61be91fb023a074c86950dd83a6437477490cca193432477490d6a83f42e4273832f2713074c9c453cda41a53929c4c37d21b142e61dd83c327da42e477352e38be63ba623f841a9dcf0cbc9d391fb09ca3bb47738011023a356477450b986fa3baa7f0c27104fe0a0c7f04fed9fda09bc13e90b89fdb40041348fec8e9f04ac3a79474a507139427a8634a48b516c0bb4e8381260ee405f4d81885636026becd7d04d248246e0c75b24d935ee262938895f717e41304af589ce1632235c51508d52bce022963481e3089c74187a681d703ac0c080f095d30c040958752959712741c48abda63a4e7c23e483186ee0f8a0e5c1cb039a19a23c9c695252d1ade38186b68f1f138c27786348ef706f40dd84ed1b81086610c8afb2c321dea3bbc2f526690b7638a83068433086457e8777150a1e3c56582f305ba27b411f8af915ee4cd42558ada8f1f0b743bb8a8504322bf43bd878f060e1c5c57c85730dd6551455e91db048a4f9cb0f822927d20afc2a281290b8e351c3c988308f1f1e3c11f82dc9567564c98d478f8ef61ddc5428af90a8a086457e857305962af415a87010b8e20a441e80c08ef71ddc54281ad15650b6e17882da8eef08ec16ecadb153e086457e82dd150a090457c87030ae250c441788072a0a2bda34ec7152cf10b7610c8afd0aee0b741838af70e2a1c5c2558afb2b862be216ec21915fa07fc54f82b5035a2acc1659619157a2bec0db864105ba2b2c0b087770d3a1e3c3bd822103b2537417384b71a2d1a76a0f95110d391dde06789ec85bb0bcc34481db0eee061c0c482dd0f320a7a455c5d90b2508664f68219156622ac120924491571c446fd8af525762be49418a9f15e6168455e82cf11562bec57487070a8a2b6c2e5926f1af54a0e10c8ab3047649160d68a849ef71c2c9714dfb82c6533425a925102f252b40bd4af395f21c4454f8243036e) (ReplayFast.packedGroup 6 0x11b425b422381da1f6418a83191306262c4359405044600a400f8025002e0c5418c94051282229c44bc2c12a8d222e18a831910fb5014435c46304c9117e24c8f95134103b623689d308da1f644d6845f138e21ac4cf8991096e03b495683e512fd21ae24d887910fa1ffa22fc7d90e1212ec236886b2d560bfc7ca845f0932267c26487ff1022169cadb891c88bf11b47ca87d913a61c2425d8499062e0c64a74886b2d560bfcb4896a5123a132413287ff08be20441f285a113b521f63f88d77132121e638484c890d70c5c18c86850d1a53a44e3486386260c5c42fccf3226644941d8914288db11b43f9c3191ad91cae47b81b712411ba61898317063245648c68427202511b63ec846d0dd226fc395824111c91cae4c3887d109a56dc48546e98dd21f6423687090e5656dc3f99227004a09040ad868d002e031c43187090052007c012801711b2231442f88e1034a2334565857f11b60f944694863a5f2009416a84f703fa0c5418c8863120226140ed940510f22502431d2f9004a0b5427b81fd10d6242443194b7112d21ae0ed884d10d621e60db95bd206921360d28f5301724e823f9c02505aa13dc0fe8241002e260c48288dd03b621d406392f923de02e40e38f628d170f94345472b89365a52374c46d134e56dc487802505aa13dc0fe898b094213ec274831309e2005c3eb899907ca22044bd8241063a23a406380b91eed1a2e2348264826b0fd409a446dad360bfc3ec8315063203b44c1898b131a26044c38873244e12ec24d868d263611b44c242238c822502076c7d9062a0c6448c888b2d2203b44d489cb1386244c44392270976056c06781a513723d4ca02880b12a22ba445e40ed9232222cb48969b05fe1f6411184bd0d1a1a2c43c89a7121e572444086e9109a1284067873910561fcc2e4934b077622dc076468b82b61a3425e96912d360bfc3ec8315062e1274264880b100e1a2c40a85990b420f8c48288630192489c0d2890915d2225a345c63f0c822424395886a84470bfc3ec8313062a0c5c18c89a3137e242c481887d094e12ec26480cf2c5e16840d28cb30ffe201430a927110221ce41dd83c104461a2c077914b07ee455248cc3cd07d9240e18a83190c7e19044d8446da80a1ffc236894091175a6c17f87d9132626644cd89970976489c24d868d128613243208807102a1684adb89028fb3263c44589190fb213dc27484fb09e223bc4e781a51356129c12089d72d6a185248cc9cf131e26ac25381a50996201439c80b926e62464b48939913391f6644587d913ae13ec27484f709e223bc4be823d123125f63ec89d7139e263c4d584a7034a132c40287390ffe1f541898315062e033c07780ed07820eec8a59385133a456c1f2836d12f9123e18b8319092e4c0c24747d9939e1c2cb5a898f1356129c0d284cb100a1ce49c689192d2226743ec83bb27314e3638581a527195afe0d2936ca24305848905173a36245cc21291caab03152415f9580ad4b0c5418b83190de61bd4b5256bda62a1332924c50724922022b55c315063218fcb555565834655924cac717060d21e618a83190c7e190443c48b3862e0c644594943862a0c644a19405132921ae18a831910d55aee3848315063219942f496ab8c825aaa484c315063223eca028908936326c4a028948ab0b561440056b7856e555ab43c6950d993dee7bd882e8edb17b43b6566f83b20872ae4c59f0b422664b48890eab83068403d9354ab233eac1e085d92321506612e9686a7ef00a400f8025002e229a9bbc2b5060d3fa60cb86fe9f7f193c156476d81f60b5c126876d25413eb60b082e69f3f205c1d992092cdd103e25f84bd081d3ca600687cf073d3b1601c809326ed25e6288854f283206ca074c1a501d2132a4bbc5d90b1925d618983172d6e45ba4acc27f04fa409a27fd3f709fe455c1dd8f9e927f3efc49f915707723e7a27fc3b309fd09969668264927f0ec41df8fac89ff0f047d6426586260c5472f826509fe249eae481d32b810996493826503a23d22132c26505963bfa493c265059610060e781d32215099618982651e3e0c4c0e9916a84cb56441328927080224fc13481d322751006ac882650802074c0e781c722160a84834493f927e00a400b8126880313ec014801704ba1004093893f863243447f4842712e91006493826904e244fc49f8927048e256427d802904ba13ec27493dd0c690996ac8892709f600a4132825d19c909961328eff0a2e0104ac8892719ca564418a8319280a25dc18b8f331e7a3ca427d802906120a8412f8ec505aa016c4bc840107ea0ca43d4920d0e320e546c4426586323cf4ac8892709f600a418a82651dd6097412f940505aa25dc4bc83f512e95ae678f8f3307663d2ab5bcfc5076a466a4c0c5a10b3e2404b488980ad6b16842cf899d2d22246245bc1a1116d5ace0128017018d5ac6189831925ef4bdc8b79027084e46b2b57c6f30d955ab605c80eaad57255ca0289bcad530c0418188faad4f12743eb56a5acca0f8ab51c1a501d94f560d28feda7aa4c720c6c2f303193f867f08fecad275a4c0bb532b8e0e03442cf854526555a8615481c0ad3f069430a55b7ad2226d611f83ec916722cc9a688a292f30c5c18c8959269a25e24a6c1d32b6d21e64a69405136921ae435940510f15a763c6940ead37)) (q (ReplayFast.packedGroup 6 0xc64012862d049a12dc9a689730c1a21ac8c9915f25c2109c0ba9018804b088c08a855301da1f6427d84e906260c5c18c80250c660934180915522be10a43089003124a05d41fb8f9d22360c8446443018aa6045411184e909f60094319831f0499009611181150aa603b4012824d078e0c0423688d0860303b408a8223004a1f641fb8969060221e44ae87ff0faa08f49c288fe878f0c4c18b8319063e45548af8429200605d47ce911b06430c4c18b82130bb2457218fc31706320c7c8c98431201e05d4ac8431f86260c5c2128427203205d42ec88c4849b0c4c18b831922b2463421291a0804b088c2a980ed09d200941898017062e0c641269159231a1ba418f832127b6432c8978da9041a07fc0638fae849b098c351822301da0c4c18b86c7049a457488d8475078e3e7417d879f0ebe49b21e3c223022a03b43ec80b3078e1f4c402887908da25a223ac313062e07fc10996b31f39093636382630d46088c18b8319049a44ac8c883c11f5611d4076848e849b154c36382630d46088c0768317084e09347fc901707823d7423a848f85f61e7c247447583fe5aca126c55306420c7c363822301da13a418b93db049a44cc8678da9041a05d47d9424d84460c5c1e0824d02ea3e3a126c3c104c6088c076847501f617b41268785091f1d7c04c4475862e05d47be42238aa6088c22fc499115a20dc22f422384461fcc3ec80ed06320c5c111934d12d21c2426488050e72200441a81150aa613ec274862d091e25cc342860d114e1ac423483bb07ca25749cc886e87ef1a5496d4301822a5a4407687d910de23fc426824111a1088e08a80ed0d16088c45483891165088e3ec81150d160c042a9822307ee0e2476b894287ef0c5418c887d12910c064df83891331088e3ec86410e1213249ff8fc9100620f40e541158aa603b43ec8315062e0c6408a896d269a270c25e84a12d36272c11195e7280a2544180864109921ffc40583f708ea11dc1c48811133616641f18887019222f40d28ae887ef1f642a981152d36272c18c831701da25b49a682232bce270c25084c9100620f41fb878d062a50144a8831309ee4562111c115062a0c6411189b9280a25444e5969b0aa60c5c076896d269a270c25087d906261324401878d107a0fdc8b184f7896e4f74122947511790fde18a8319280a254432088bd02560b04a7a8664844704544e587d909a622f208ac56f062e0c4c39584ff0446045424c855301da009427b83150632533443183ed2d2221d40fe896912ca23fc1f8886f196658bc1c183bb078245548478f1b22960fe41fb4875844615bc27493dd0d2a1c4495d8d490d95218e18b8223299a15bc08a84990fb2218cae18317133226fc1c485452345218e3ec870701da5a4443183cf0b9225a44878825186649c40ec92951101218e3ec95c32b9115be1118115093203b427485692be630cc4b483cf0b42167c2b7472b84460454076872a8adf15bc4ae472b81661264b598215186625a41f6886f196615beb4888fe844704542a987d909f613a41898317063218b470282230c1a15c4462917b2372109c0ba9030844704540768317063225cc9a684b6822b154c3ec84fb09d20c4c18b81150c5a3814429845f0e5621d42ba88f3042a0c5418c855308be088c07689732abe0fd44de940509f600a418b816127ce0b9c37596a504ba267c1c493771a2e43fa08ac4e9022a1a542b795f325d61c4495d8d490d9915be3c98115906e154c07689650942234c11181150da1088e1898317063246348b183b323610456301855301da20dc4b284a10fb21c1c18a831907ea258c46683010c82088c2ba856f10c64e4422d812911460b04332884310761d343c5829d1b520454019814e84470c5c111919e91a7154c25080ed09f600a427484f7062a0c642b48591043607fc46c83f511a6258ca02826091b30c4c18b8319231a458c1da8fb891a7154c25087d90e0e03b4189831707ea233418086410446432c8ac912f2c6a0c7c6d44223897a11d41c4895d2d22088c47f48cd862a0c644b19405127922de37986cc915b129c25089be90eb0c4c18c91728e571834aba45538fb2154c4d487070e5656dc482472b92be269c24c84c92d7e21d22a9c7d92b6e241443a824111ba21344d3446dab6e009427b8c33048207e2111c5a1175503b62a982230fb203b438084fb09d211b431689a70e5624e4adb890512be12dc24786eb060e0b2c45695cd12891cae4d383130e56233445b917a8e571a24395886b119b15c42bb89a904822372435c317116e469a395c4ab07665614a894553844603b427d84e908da18b416a87d90052007c01284f706120c4c2788315062e0c6430684ad10d60984adb81fd0386154c3ec80ed044621acadb82d5005213ec130860d09d211b4316872b06260c5c45b88c502ea0a42395c22308da21ac07687d90c1a13ec274862d06260c5c39588b7118b3764970915f07763e9a45bc4e909ee25da453c8a72855154e8d091b322ea461486f90a520e217b407d831f0642149c2a995a48e57007c27881c306260c640ba91271fae0bc4395486b90d63e5418a8319280a088c07687d90c1a13ec274846d0c5a118c453c97502ea5ac2435c319044603b425687d90c1a13ec274846d0c5a13dc189831710d646848ba83b507663ed4a5191ca90d7) (q (ReplayFast.packedGroup 6 0x3bc39b827d0e92053a099c0170aa6033c27e84f309d613e4b05848f25760ad41238299048e154c18181ab034e06a40db8d751ae240cc81f87790efa077c0ee82d9036206bc187878d03220a6c099812f0c8a190c95142998aa6033c24792bb056a05fc0db8d752b1a0a62433c7750aa513ee2a98865019e24cc24792bb056a13ec48f8d750ef21e342a981b7003a0054041889910c60b5cabb44fb9266007400a84fb0106226451b864780f6151432348638aa6069c0d481b700f63ada430c693252d20de0e48646902b16843858c2f2529202e25f84bd135d1fce01d94488f0b17b4a288da889f706ac0d387f2891f154c40584fb0482123c44689d90d670694345c70b26da5842247c6b309f6090440581a70f0a220c0d2881513821a2c24786af0932571410d8c20902b069424f848f8e0a06ac0d381a90d163aec247893305e23eb44b5448f856a586416589d51172253c24795508f0b202c27d86b30f0a20542a985a110b6068cb458870902b12ac43847858aa61c140d381a526da4c6ca1184990f0a02ccb4b93748f0b154c06785a1035208742b485c9105e1cec9ce8c21116113ee2a9821f0486202c2a981ab003a069c0d48015102a13ec478885d106e0694041868b0f0a232c0db8eb91d6e0b5c7d688ce8f0b13f40d584eb09f2069c27987bd11be1e1447787f3859e3efa3c2c12d0e0a0b2431f92b728061ab4aa544fb803a00543f988150e2e154c00e801509f61e1404184f110aa06dc4aa82f3127521560d381a904023ada40ac1ab0352215442e888d10c20bcc40a485580f620dc430885511812186038868a90ab0bcc0d581a91f5a2282426c1a70352080481c483789fa13ac27c84f311251d9638284d0844721b446788a100f6088a0ebc1b71aea1d940eb48159f5a21b2323c1ab0352191a405c9d110fe15bc45a881500f6239c120880a902b06ac0d482f31029202e4e8856f106e24c4b0c89cd10fe007400a89c90e06020c45a81a1101520de0d581a905e220567d689669017069c75d82b50aa606ac2a2921b1d9226cc0db87bd12951fce041868a8fd708f41f647d9abd6490a3e9c5450b951e163c288c712460bcc49a47858f0a0bc417a88ce8f0b23c417789708d17069c75e45538aa61a2c4da4753a092072488a42238352088a395c94d1d091ba60cc82388d67007400a80828d17038c2dc8df48b4f1fac42a4553834e169c00e8552855b13a4156463d8e0615cc35945a7912a13ec47e868b11ea0bbc46182411222218431e82b50b4e06ac0d381a100f61ba447c87bd059e241c48a863f025a1c1c94f46e989f623f434588f5003a0054041886100f606ac0d382471d720724777468b8c7a0b2c47c889502560b4448a8641056a169c43081a100f64adc48646479dba0b5c777463d835618f447a828f25765864b36463d89f623f417892bb1235169e0d586030b4e42c414788f48b4f0ad42b7860309f623f40d585a711ea0a4416882cb0222245447c8895025600740d4801510c2020c03d85b30e8e1e2ca3a940f05ae072476e45b3834201ec0a445a784fe15be00e81a70aa700540418ebc89f706ac0d48fac89ef16cc11c44f185960c1a274c6ed060d030638480c0891f190409587490f1a20f40a694750cca11de088941688eb0bac173846d8ac61d0222fc66d0ce61bfa1fbc5cf0baa58921e3c42d084e4412189c6f90dde19ea132c64b0a6509362348d50804b0094784836d224500961b583691e29005e0128017049a586444d424d804a0994168824c84cb009438a8265002e219c1898306862b144c1944029a21a081483f401f8e164f4200bc265003e01c400b80250052098c09384fb2b6e4be475d82cf0cee506475e401f84ca098cadb92f90626007c1c18eba803f007c00b83148627009427d8029059e19dc12e92cd06250e561b690ec8727070475d43198e2619ea189c0290626005c18c81271d563b6c49543219df20da4781431f86d60dbc87d41358c8e04d218bc0c907c50c560438eba86131b1c2ca43018e1a4af2126c2dd0049088e7438f3a82af1bd436640ed86de425a012c301004a260c076815727ba091412682230fb20c2418b84fb005213a400b8315063218cc093825d2b9e5ac218bc0ed02ae1a54012954512810c260d187090c8204acaac40ed804a03b44ad4301849a0b243ec424d804a4fda0abc157044700944c5415791161f641118321095221e4401883d01da055c126893c82af1f641118321095221e4401883d049a0c6418b934d129256dc27d84e90c5a0c7c3ec87090642088c2548879100220d4b1186870ffe1f5440187e7100e202c18084c1003e0c24278831506325aa40e188fb0b4e03649c2934f102a0e541c986390c7e18ec31e894708b6227c09481a30ea611dc0ab8433086a419c287803f2b650c8618f87d904460c6418b80ed12e64d344e3849b10f2200c41e96bb09f613a43168315057e255ca0289bd07ea118c8d6431f8fb2088c306831e860300944c58301063f00944c843018fb2088c25488790e120c04b48802504ca11a41f28901131a5afc4394301844603b43ec83170632267c4ae8999269a12a443c899710061ffc3f6883d0fe209344a1863f07ea10ec0c29326849b190415f952a844700944c141158c82225a012c55308be088c2a980ed0fb213ec2748313062e) (ReplayFast.packedGroup 6 0x1ec41e8941491a710c42138d0f29f633ea468c19702ea022237dc84919fd0ffe03d8a30873717841a0419b89de18ca0acc39b0336065c04486fb00a605641ff88cf82ea34da37dc39b0336131413e94f31be10e6e1cd8e0104fa35bc0cb808902ea014c6a1439b84fe0a0c467419b8736066c6ee827f1b85138601081fa83370e6c4688da703361bec02c81b50562479427048d184d20e6c46782731b8638041ff8df0919f35340cb808900a605d4691439b919e016415a84e1056a1bec0cd81b505620e6c467c27b04ea38021cdc2b523ca0e6a465d2fb03810676102819c89c313846a582751a991e1616b87849193089c10a82428f8b00fc6c946fd84e61f1237bc509007e0caa378cb89093e2e02261c4a909362e4a1c7ca5d095229aa0cbc4990dee1bc4263819711921b3c2c483ec832f130c37e838f181a065c464438f8dfa130c0d68b72832f12640cb838e898712640cb84c311920e3e1c781788987130c37e88cb119a126c0d68b70919b06b45b648cb9816126c60348c98dfa130c46188c9191d0e3e24c86f70de2130c26386cf0d9a53fca76952d0c4e4b247088e51071e38fa464cc970946320a461c8c30952126c64848c7825a50b220ec41d15bd230e644849f190123064508c12917f13d427385908dfb1bf426383ec9173146c2c846fd8986131c37e83a7117217647258db3118122e62ec83b707623874a9a8e6a8dfb176437e48b5801e529a37ec6fd0dee22d42b388b9117e230472583b11c3923061de83b71c1122fe02588bd842a378245cc8b91a820ee472548b987860edc69748b58986131c93b9515116a38741e18d26916b0ef41df8d409167106c2f9868f0d9922c68fd832f001e138c1b045d78e0a4d8a274cd770fe21ffca89424f859613a412786eb060d17462eb85d0915f004494548ad80864ea2454ce811aa1229e0808289024d002e2f1850d0d56154430e883324121e0400548a3a9ba0982440c88102721152450d561181a1294614489f8b4221da44ec7030ae250c244dc70b0b9522663ff9610912f01ac69548958956133a449c0af0aca07e2447d46f075a1584367488d8e22058c6b684b51821222e070802a911306947d04887818a030c2804883834a4bfa06fc0a301bd22062298d510ca2097243fd2b3047a51da43ed497069121ee34986ca90ef12acb454875809a4e2a439c5292c090fd631f849b07ea501c26645a78b4e04d200bc0172b0d21c600b8af290df005cb3f4697802e1a5a0b3c01702cd21b600b8d6490d7005c6154869802e5852433c01725f9219600b961a90c7005cb10485d802e4d4242dc0172c61215600b92348b63005c2d84251802e0942426c017247120de00b92b09017005c9d647e3802e488a2d5c0170b551b4e00b86d28f13005c943476f802e1f8a3aac01724c5165e00b91ea8a03005c2cb402b802e00aa013c0170a0100560138015024d1d3e07b85e30f11191e81c95a28c8b3d9c0e48f888adf1c0c9b244fb8c82560227cc1a31fc513ce1da9656849304bc124429983460a62275c5fb2c0111ae01c846a891f144c6c04303842e488216cc6492c110a6e1b990d281b7005c10f855301b5054e16381528533129c2654223897e4efa0edc2c92a390646100876e82671c24a0440958582309a011c15d2af900762b78223091e02543878553003a0054120802310ba0bbc43284f1010621a40db884d10a9008e24780950e1e37ec95d82410446154c0d381a9053206440db8133004656f2099c8eb11c612f40ad8553019e0c0c00e8015010604cc44741918aa6033c15a83030356069c0ed88e3119612f40ad87bd11be064444741db85de154c0ed801d034e06a400a8083053613c444e807b106e3ada14dc553019e0ad418181ab034e0b4c49788990f7a12f40ad81a100f624b409693b4853302541208223003a0054b0c869d01060a6446582ef123d0a662a981ab034e06dc14c88c7111e091c03d8eb88533154c0ed82ef10c62262111c095035606a424792eb003a005412080230bb2020c11141dd856a4aea073c07b01cd025604a81dc83bf02e42ba929083bb154c0d581a9091e4bac43680cf12d6077449d8d750efa1cec9ce88a083bb06ac0d4848f25d6069c3de869d12c225bca9988a0812b123c3888dfb003a005404a84f12c32020c0ee81df10d22274323895283bf154c2d08303036e077c43d885b111212f4346944c83bf154c0db85a1019e21143be873b10ce4e7445f41dd803a005404185530606220c4e088b9129e275406784bd02b604ce0d0874f05ae218a04ac48f25760ad43888dfb0aa60c0c0d581a709f6025444189c1019e12f40ad8133129e1ef44db88b9032304b40d0807b276904ce2a981ab003a069c00a8190812b123c3888dfb09f6154c0d5801d034e0054099887b0d1a02544348191848e06dc82081d301063ae204ac48f0e2237ec43d84bd0aa6168495d82b5060606ac0d387bd0d3a21dc444863f0e0e151404a4133891e4aec3888dfb09f604cc32e82d3003a005404186470356069c3de880b0e0e154c2d08303116222bc2a2868d0c7e484a099c48f0e2237ec0998191034222fc34e889c8323123c3888dfb026606442a980cf060606ac0d389c512a612f40ad87bd137622fc09687552739064624787111bf604cc2a980cf25760ad434e889d00f6)))) (q (q (ReplayFast.packedGroup 6 0x550c2cb4dd98f520ca24c3c423130e459a6e1c4ed0032497a42ed54310b936de77b83c11e09095612a82e680b30ee402c4db3a25a44f41d9911e8cc7347c7fe826f2169183e380860f0cc536a628084569af712ac6bd4da79b4e3a4c1d98e9c9b4f0f041da8f389b2702ac0fe4985a5be261497988fe9b03202c4724d7b8e0a4c8ca894d778e0a561498e4983930605626bac70f0d9d35c6432899f0d7605621d4c0ad0751065e0cb82609adf01a492f4d659a162e0a350c1630d41358624084b69a9b2d340db8b269a971a544db4d438d2605626a0ca9109562a0269bce81124d34be091812500551a867f481610d4134ae9ac8f0899233244693c1d1039e3c52691c43108524472393c7272215345e94281b29a271ef4740940492f30c3c4bc4d0f890a12da454c8a90f79342ea81938699ff128c5c74cfb803a05ec0be804510d533ce0c980b10b2d33be1068fc103923db2675c86b11c1337e20c92f699b70b8c084826099233bd40e990e685db0bb40b2892f05d1322628c862c990356ec10682011ef131d64b5808898c714645b44c2f81b2513a615d6930521304678081d322212eae9388b80811f1424047854a970306dc9964b6991a218b257dc0a5283d25ee27a897a95e71954299497d8caa25f2574d043039243d2565d0370392424a563c20f040a42224eac9d51dbd29ae83d820521d10936126846694bb08141078ed093b7098c31849d99f320834863492392463e4a4ebc4e309de18b24eac2011e2d274e7928f59084a3d0a4e8c44b055605024e7d5a1213d2736841820121d1272e2b181f69393158c0ac4921924244f24e3ce8b04223c124e2c20d1f15270e10782111f0126f64de8de8933b0b7c4ce49c19eea429a4dfc019037526f61dd91de8e471c8c88649bb9d7a083cae249b988de06f2037c06f10d526de38786ca936323442fc8290935f19340a049ad946e2ac49f58c0c9357125415946698e0e19a24d4c7090e02333a4d3c8d10c65268e97b8218934302941f14699876246620cbc159032e1a624cfc8650cf5163e474858e933b0224082892e8d4323a4350499b8a320fdc31a496b803225aa4ccc8d3242123ee38a88fa932f01a40dd48cf88de233a4c9d4530829264624a8158931f1c34426498d834a39f24c5c46f0381220615481589037206c4404987885a23fa4c2c8ff08624b7a087c10f00551a6634c8026930735ec32a8026930313d40fd497f88623f124bec3550a6522260d288890dba36424bdc4e70b290e3e1c7849b093e298a274c4ab09d1104634b841092eb234c4b9c80b2421195e218842f22d1125632b8653004d059e0b384948ac315840ac497189ea196a4b7c66f0cea05624b6c55b004d25ae010814092d317e431b4967889605024b2c6710cf205624b1d1871c323c941b48f2c81db42344b180ed1da9258e1b4836b1db925862ca868f004d257e432867c929b00944a6911892b7112c1c2430192b61bcc1804475814611d40fa495d8a5e5a824adc62712af1c3436549558de61bac33e495382e602224a8ca53149a183452a494f80963782184c51906112536894836f1e15252e87582831fdd252636088d0928f0f8c1f649458142031a4a1c46f0385250605280c6927b535c33f851910c924ee080802a92731474af84935816200aa499c105028102ee01c80ba92630a0c89f492f8bf20972245c48b1fd124b617281fa92571a5c24a492585ca07f2491c20f124308347e1491fab260a0c13790da923b0594015491b815a0eb248ad4dd2acd1f0e38481a500fe1f0a489c1f129b924460ac80531a65243e28b93c4921b036c11c490b844e224a034c06900ca0222484c10d0bfe534a263c05f00ba131a483c67709c618ca482d2890831240e2899312849709cc12549018042049a47fc8ff1202408421590049203107c210900c91ff402481548fd8e124ec42c095f691f7193ca5248f791ee2d945ad857116d123e614195ee91ef3cbc631857718e923d61d583a90ac2124a479c64d08ba1a0244bc37907061162029c053112d23c602993a8915b014c456487380a621ca2e8c0530ba10fde02983f688bf014c22f48ef80a650e2475c0532a1523a6029961691cf014cb4248e580a647e2471c0532d01238602991028f2f014c3cb48df80a62bea2dbc0530b6d23760298ac691b7014cacb48d980a6344a050c0530141234e029962691a3014cb1248cf80a64752426c0532c551a0e02986828adb014c2b645f980a617e2425c05327d12126029884c9017014c9fc478980a6202a3a2c05327551bfe02993828da7014c952423780a608da263c05324c11316029884a88df014c961433f80a61b4a0cfc0530f11065e029922a81fb014c07e415980a61bfa044c053033d016679a8f1b077e3a4a02bc053112e0d82029c33f098a11bc1bc8e2b00ae2124728805300b205647374053832e02246b08053119d05662638425010a1ecc3a281589093131419f846f00ae0de471584c729f653fca8d8e6f1ac236dc21880852a761eca0acc4c7007e056491446fb836e0482263c6fb067e131c1bf83e88df73844237c46f067d131626383e88973149c40640598392016219fc849067e12e4088950689730cfc0298cda867f212437d8197011212e467788d119be234c0ac8ceb098a1d8404c820f067e342a262c041098a) (ReplayFast.packedGroup 6 0x8ec16787dd115e0fb42e194450a3218c43198d491fee1614804865305660f5c094893f1a3e26b22e1c3ed059e22bc74382cb0fba01c415a85c3146e39f466f92f7133257741eb897f1fad337e7378545183d170e1678fe119be0a9410c85c322860f5c7d594dd11b1450e4ac95789d6f24fc36686931f55170e5e08c83190a3adc2e1405b80b6022a80bd0870e5a474a02dc383043607fc11d943300b61d1445787dd02e2058c13191cd127e405a82ad35922de3dde210916080b708eca1983790706086c7bb82d11d0e016c808d48f0d8e05f202dc3ed079a098c10b821b03fe0a4448a92f7185640842ee86a3272e39bc02d9054922b2454a2b405ba29a016c8b74f779eee0b4a4bfc97f076a4044218919a99bf337c7f0513d9782293461c8c870eea32127bbc3050706007410d83ed227a19ec3258f77204144f633785b711d2350a899c54522c9016e02d924896030c4c4978fe08a4b2afc5808b13159a14945844d1f9a3e577a897c3b50782468a896c13f0cb2431ca02512982e601a4892c17311d53e1e7c3857a9cbb4a7479283c31d1d24b65998b77058e2a0246bc8d725e2407c212900a8dff39748c4915306da45e2270c0ab12590b862b182e109c2237a1cac697092d07b637f81ed072918762bb861ca14b1d54365405780a6022402b80dd005538d671a84d4872b1bfc852435f82022362190c35d06be13b4a64431f872a0c7c190511f8886239a88ec3d90111446e09585d6a2330d441ab8460a22759dc25b4b23a4f62c8c07749d594ba27527c5c55d24813d7e09e8f8a8e4315443904f2187823c824d0c09f13413d3675784311e9925fe4bf8f5e9f170384abf49c993922ad26dbcdb71d150e5687a83951ded02a605483ac9f0f496419343a3805603741d180b099e706646794f83871e297a6bdcf831af60efc1e091129af73e2c1de8f8695871c2469e4aad8de614ca535cac315591a262bb86891af527364e6820f14d5444687a81d31ded43de06280c310b93e0e87b90f307863e0a390c5110e4206ca882cf0705063a9a0f6c1ed004d440e147948d052543fe091833ea1db003c1b150eb8a8e2e6a874c2bf1575113e2278972a1bf042412e4f899d16074c7c450d38b72474c07195fea1a3033c97750cf96e62dac71d93311c09432e9ac90f0a18f3ee40444fe39fc62a3c15f8a7aa1834f8464050b7a53654bc11c50878b72429a83dc3b323291c9e39381d120f5273e4e7820f040a421a853c0e3047142969bc8026a13f0af461f4dc3844e1dec12781f71b8607d27c0c07b149d1dee113877a938b0564439865a9387270c4e28f80a12f0424130508f80f60684995461f857e2afa30cc61f09ae1862846d35b0b65420e11f8e80a0f7073c7a44181830221da838c84f2161419e051905b845655aa7bdcf7b0b8d412653c807b13f9410e912872d08a6115429791e8a07f1934a6b463d85ea328436f863ca073151c7815035a9ee2a3c1628a78856f0b0c15b8a7a8b8716842e150339dea083c78250318212097a7c0cf81042243a2561d4f7058a2b0a815c5d912413fde15495dd269205642768ff70d2a1aec9c75021a60a05f279dc08910163cea80cc0f701f2434280bd3591faf41540e4916a9247422c8a24921924208444914f759fae405caea8fd6908301140b888f08ed349f42a28769108219a24eccf7513b1405eaeb95e2a027072482d4d719eee14a46b84f678b0a3d9a807c1a327e6133a806d0c122c2455c3b69090a0131b0435d8990a00b064c0bb5003808622bc0634ff984fa02627fbc4e3261d2ab65568a369fdf4ecc2314feb84be555446c4fe385920af45a84c55807e4c424c3c2bd18a925f64be8754930b03f409348ff930a23fc21789869f93193c33d4f6d87823db2556c2c915593f165b3854516c90e9e2ae83a69f7f3efc10c4ee99ab213d47744fbf983a2fcca438c1e9f73122c6c04fb58b2e05740444fb3aae20426084810501113ebe51b85490a8a30027d5c55d07592b0e15b8ac28cfb1c3433e4d438a32188400e85b11ae115863888d428abb15742b0441788fe105a2dbd2832cf508de2db8e27046d3e9e35e8f289f4321344c54f9f85b220dc6b84f9d8ac6157c4b74f9985860862556c2bf15593e5627194909f27164c3868ec50cf5257e386895e9b8f0f54a388dc69f1f1c343664f7d86f2251a7bcd67708c93dde16c80169ecf162c6b84f638e1a267a7aec4b502f93cee241841a9e73118c923879928093cd6457866a9e5f45ac812843123853ca637986eb0cf53b7e232967728ed3b6e22c845302724b8a76bc6f90dea18042d84ed5883e46b2764d65923a60fb26b8c70d1ae13b1628c86c111d2164275cd29908dd3ade643854519093a4e271965295eb13d457a4e8780264b2a742ce8504fa09a47f54e85a16e09bc7ff4e7d935a30240968ab09cdf4e5c8b5400b84da002a711c1a31c4521b600e886c833b14440ce46fd88621bf24d4c7071351186e2fa861a9cd71c44b434cdb8bfa336a728c47f09ca0eb401084e70835392e00e80269c7f14bc0ac4e2b8506537a70ec30f1e51386638185c49c230c3c7624e098e0e504a702c707266538062878f9e9beb0c3c95c46b585e21ad26f8c65923ad0946aa1825090ab007442a4de984fa09fc7fb4de181ca02226eed16922de10bc80342af855e)) (q (ReplayFast.packedGroup 6 0x523c28c85850d76188c1f685b1130506be23185190f7a50142f99459002e1614295900882d7327c88e405987e208ec02c903b02d60d5402d801d04360e141898f67074505ae81d86790ce20d540d788e908ba016402d8217043607fc2b483ed0c02408425b8f9515ea163431b8775257e06f42818f77283e347c779816a9a3f3bcc7378d731d7a347c3958faf201a0ed421281c920c53ebe0e48fae9a3f412c68f9036a0971cac80683b5084a46927bbc96507ae53a2300c01d042e162c35f84b511c630cc1ef85b11eee236c300503b86aa06bc169435586aa0fc27dcc22d054e36360b8808892030b3c23445fb80f6372a1aac23b059e17ec0d7805900b6085c10d890115ea3e5425b94dd26060d9c0ff83851d02014c8108df124d6213c95f897f1f720d5451b490180b600742c585850d7e1b1424a81590b7716ec1c245fb859e17ea3bac011120117ee2fd81af042e0ddc23187bd1f0650122fdc1af00b20aa474081b50932085c2b48463060a501447482e90bf6056423785990eea28dc6c68ab9185a2ea451a81a309964cf44224d8d879e1c1c5d38d8d146517ee35f85fb2c3d06be02c805b060a08ec16581af0d42249a81bcee5038e40f2350c1bd2ba61a8429788e29a6f34dc1c243a3a0420fb49818353069e0f7447041af85a20b2c11d830500b2016c00e82170436118c0d7903726060e8c810503784760b2c18282d100b2118c0d7805b07da3d7c00e82170436162c2c286bf130612d499083df206e013c436503782e2049481b80888747048c09283a2a06f02c4280500da01a0ed4395500d9e62071c82f4ff78522245497b4fbfab5a3aaa7dccfb9201a577a7dcd23726b20ed48c58425233524d61f6835307ba0f5449a41bf8e5a06fc4c843a3896e0fb47af83a29f5f40f482590532b6240da2fec5fd27cd0b8e04482e32061169e349968c894312842d34eb99d72497a76ac1d31da93dde12c88ef04b604241ef95549e7f234c95f4f27ac063c9a704ce0927793c9e8b2842122f13c7679f81d3239245c421291ae9dab56e478e84211e4d127e611849f18353ade60d849d180d3826704842b1eed382676a916e829f053c605849b18192b4e569807b14910ba6a6e956705d20b9c2fd92c499bf15142e34cd18a8a492a660c163092130a62a28e08937f405c1f6497d8d2a23ba46cd08707d91dd6150925f28fa3f8202cc05b042e086c0ff83050476016413182cb05a21dd44be8c2905222364366868f0d264b3c4df8c4f8d9a1bcc49f8eb7015a05ea4dfd3bd20aa0d9c1f8497d8476086c89e88d90d9a1bcc49389bf1d6d236649386a1837a265cae9852f09de1a823bac05905a20b2c131823b060a016c00e821b03fe118c2348367035e23644be8ec719be12b42538be9189e29bc667877519a130a6142891511fd2366182823b00b20b2c1688463035e11a41b3826300b600740ff88d912fb162c36686f512f923666608ebd1d8e1ab49cb905c835f3a040de89972ba614bc0c981951f72116a0a7c4a7094230a202cc23b029e016451b830500b6007410d81ff05a606bc1aa88d90b16161424a817b02be3adc8a948d9946e249c74083851cbe3ebcb0391c286ab307460f870b216906be02c82d304760c1400e821b08c611a40d7858b0d9a1bd43aa835523ba44b20d7c2d308c6196409f830515ea267c3de8e8108b640ec0be414f80b208ec182805b042e086c169814f035e0b4c23184690cb242a43de88e91f0623fca02810126a64ad446c4f83a286559a4cfc17d256a213a0a7c05905a6016c0a781afa296249a0a7c23b00b20b4c182805b003a085c10d846308d204fc32c90a906ce0acc0a7858b0d9a1d5434983551fdd053e66081af1d8e3af43568f73077e417202cc23b060a016c00e82cf00b2053c2c588c18b0a267a0a7cf95037a249a02cc21b059e15a411d805902d60c1402d801d1182162c36686f50eaa053c4cb81bb02fa0574a3f48c19f2a06f4763817b02c6228646088a1094e30c20b5cbf3183a2e9460f8a31036e1c2c6c64059859e08ec02d8217043601647fb8fe102f60574093800f03763fdc7794059859e0c1410b80590cf63ca4189864905da096c4bf4059859e08ec182805b003a085c10d82b50ce223a402c858b0d9a39ac37a868f0eaa096c7f0817b02ba049c00781bb029f099488c83ec80b315a410c8f95037a3b1c0be8fbf02f6058c8f08f8300f605ac02c814ea2a7249c0be8e812076397c82a93bca16b086460e8ba5183e42d4518514b854225fa8a1d4dd24e542d6b5f8e3aa1533a0415094051fc240ee081812702f6058c8ee800f2b4e3602660ccbb14c62f746608cbf0a8a58ba0a7c21902fa04440bd816302ba049c00781bb035e3b1c0408f83029e06843a58739105603bcaf680cf17b1336e0de899719b611ba7fbc91511fe3efe95a93c687ff3efc1ff82189de73af4134827f21c639f60e98ef2835f06bc75e4e6f945a304c6078ba317e21c0c0678c369a3f456c849876d22c90c8eaaa89b0835f09fc0d781b120ba0c8c3d987331ee6081c81d81c92151337e9ac905720ba41bc7b5846b0d5a26b63af879f05f925fe4bf827f04d2436a4bfd13f04e242d202dc05b12370d9c04546538de61be44c145c38ab2246a02dc08b00b60b2c1c183791aa201c400e8217043607fc2b482b5060a) (q (ReplayFast.packedGroup 6 0x232c0d488d8994f0bb4749496d85da1764a58884e92b30bb42ec824302760ddc176801d1d2622fc764493b884643ba48ec4bb097e130465345af8b5e569a358c7010d61043e435810e9183275ca2c839483d70b9c0f5891c914306f4ae992991c7d223e0fe8d93014e31d2437c1590a661a5a3b6c76d183a30c42568c0c8edb1db460384a918251db625384ab184516de0e98ffe85db21bc4478241060a005c17685b72632086c80845b785a219bc2db88e91a860fb2176c86f0482005c28d8305111e007409d88c1048204ec4378305111e19ec3268af5042e0b4400b851b2b1616341769055059e08ec7ca81bd28aa086c0ff85692a5a47dc00989991fc20dcc737876d0432307c6118ba5146206842b7807b1f6d1db60238fe11c221db489f488f90de09044ac486f8bb20b7443792bb291d21f60e781d11e9d21be16e884f8bb204ea3d1c85b07d91e16a47967b0ce619b4474449f9142127a3a7c49d095632da2dad07112951616100858484670de46e3400b8412002a032c065046514ae2da852a846b157c11a46c5835624ea0d4c1a912d91afe186887c8d43029444745fd84e61d3a2c2c2690f09128e28c886e893f127c60e44a1a0b61afa1a9c4a309ce4afa0f8c1011c3e17f412c415f8e5a249a09dc01d0276164c74981f10e22057c27892f5048612841a983ec8a073c7476a8f2686a7218c8e9834f06a633aa250c4650b091146228808883e3057c350813b0d8a0b2c2c987112536146c281855b0522213c13186a3117e0d9c121877b045608a4170805b09421b3416a81f105be3df46ac926911e24bdc0168fd72bbe0ca43d987a319de0be2627c3ed126b474c121484f82be0a4409d86a11d2622fc2c9837707da1b142ad82cb0e22090c11591d305c21afc366865b089605aa362c3ed02be0a4409d86a105963a4c45f8243202e038c08488a30b091afe17081588d430a4c0af45c391ae074c75544a1870a0fb41ed834f138912561bb91d2846f2e0c5a49447170d08d611a9500829f053c75b8c1c82bf04ec0af823706770124a5f8126846f04ec0af94bf117e164c12192bb0e224ebc16992f508360cec7f08a37016608dc47f8c1d180e306c24e8494846f28dc95d82d30e2202cc24c81730d7e125497b84630f7a196411b449584323074518870923e10cee38892bb04be0a8c82986951cd64f644a9415f8276164c3888dfb02be22fc19d91dd02ae01644cf817b11d2170c2c8851b259e12544188e09189e301a24ac83112fd0cee2c992bb05a61c4412188bf0d7e3ee43ba849527ba0cec46c4495909e414c15193d91b190c8e5978b3916662cdc59d84a11659057e0af82d30645057e8028d7102fa04ec45f859306464c340bb90310486057c19d9371055208bc471432382764aec2c9413b84361254825813b02fa005c165801d0522008c57a8711240e08ec19186a10d8901be8ee91e300de05ea3f1c425209d125695d84948b0b53b48e685b90b09125624a813b2a5a048c092801d1f2a2bd4183823b0dda1bac377821704364f9c881893519e60ac492f87e310624bea49ac55923c205ec478893508c63ce474096828b0b37a48534495852604ee24a813b209616122c5c1af07d904ee2c5849515ea3e5410b821b060e08ec37686eb0dde4f9c427813b037a3aec7ae884118413d7625b91dd02f6170c7be4de980320702586c49d161930a661484c8929740046f4894a8b1712542c2c21b204112562c592bb002e412c8fb800f0e22086c0be86bf002e481c9fe9005042e30cc11d858b0b0a007416984951322569c1598feb0d8b1b1449346538dda194a362c58b0b0a05f47ae90050d8a118cab386532b1d40662dc83eca00309e413a827b200124d600e8935070925661be8016926325644984fb7808e0cb4761cf4103923b0a3b6d0a1235a466c3b690da9c23418c28a8429203245fc79e8fb71c22462a831d02503a63aba708c0551c21417e0af80b0a0ab414c12d42ed8aae485c1769053854a23a2498c9311ff9412ea968016928f251c1f845bb8e5a474c2dd503b86e60df46a84ecda04646fc21491a887cf00741b983e707d9128ea7c81631d9908ce11981ba871f0e3c251494786e6251a81bd4d309de538a806c4450886431a07fc0ff02f9402603380e49f5f04942808d8c9eef1b7c30a44a394be29bc2518a6899d704946754415882a4bda332c7090cc90ebe1d7915681ff049c07f817a9ecf2bd47ca85192cb2562c1f14f57818603140154ecda57e53e4277892a9bc301a41538de09d4301ec552483190620fb26b8c19502ed35261ee83849a3f1dd4093859702020aca171c2a3054a0b8c7f48088985730ac13f8cd39eae071c83a4c2b84fe26a60e981c91d9922de9cb91229117072475045bb9d0206ecae9806507c50f9e0d783e28047008c615435593521c143858cd2835f037444541578dde055a02dc10911bd016637688b6802f016400b81af00b616dc33b801d07ce216c7b3405b835e016400b867700b616dc1c28519003a16146b841af802e0164313866f0cea23a4b3d408d811a53b200bc1af00b2146400b86330c62161402d823b129216ec1f841af88d2016400b83770a32352400e81af05a5005e1aa805900b6523c00e86bb0c461b0400b860188de249a295c35715e50e8e0e3905886ab016400e830508c6) (ReplayFast.packedGroup 6 0x1dec23695412506263c9d24f2b9e56073c87d49618a32258422f5095916a44924b0c55712c1423616a9476920710c4481507b85964b1a83ac37326b9037e02180dea0e30184926506586ee4e2273ed23d1ab92d0e8718e7d295e436a397c47f08c902fe048872f017d2cc65968b3116862cf44fe911b14f11dbe0ac845f274a1dba831c24107e1414e1bb8468a09b0f541c2483190620fc2158d0f723c60ac23f5d07b2379180699e92948b1300744439004802f16240f48017257507a60f482ed268d07a60f486010a3a3782300c1e90a3a519c0f4904d02fa087428e91f7002200746b8966b19c2414c023800f06e605f4361821d20ca338400e906b0c021fac0fe84ed20c518060be86bd0d8600740b0860103d941ae2d583eca0cb17d446893dd04565492829c51d06e60f8c8e985b12a4a17d49ee504da63207a6368904d043a3384829931f2bf2138c27292d527da0dcca5681e90fd607f20f4c01903d2418e92f8926a0ab36343685053aa7a412c826821d0e2208ec0558176a09b48ec6f084e524824d74368817306e60df49f687eb09c635bc49347eba3a61faa825c6ed2d5d378606291f6882b51ec20a4cb79bc2265a42fccb710bd408619791fb09c643b23cec2fd007a1e740d94cb7996e428c100820f07624262645c4bf097a322a486c90d048540664b980888fef1fdc1954cf7844e3aea037c01d00dd300e0fd84ed0abe067a366c4b50d261c4436645fb8cba40d44fe8a790e1217ea33fc51b0cfe06a478d467f8cfe3c9a227c44f011119fe2ec85190cfe04ea5e8c59f0b422f425ffc4f10045013e092804e85c70b8c86f4aaf89ce138c67b4a2b97fe300c5988bfd155e28ac631c70509564c1a1cdc6c718c50c46188839aa0230de41f84e11909638424d7c193135e22b40bb49af83261d12426c84d135d36062408d809fd31514b0645d78e0a3fa42eb4fff900a062499c42b982560ae47114ff38e123fae9f58fe983124f427eec45d1f970b3c6dc4fc58e164cdc7024fb98e121c145cf4fb78ab25a226dfc1a32d7a0532172c79705ca02ac2af8dbe9f3f43044904f958e563af4ad7821327c257127c7c2cf1f1b06ec4934f7d96ee2dd48678a809eeb15440f246fb950629ec37d8a769c6300ec718937c9ee70b0ca014f6d9eda41aa7aed1ed01d53c9e04587269e3b1834a9f9482920b241448a4e558892395276ac05d01c92bce2208af29d8b3b1476a85191e3a1b0435d8f1b035256d48fb8159001e25742ec824307da038c85b4f1d9d8a22aa78dc5d907e13b1676a8ec505da59aa467d1d307c606540cc90d5119d3bb629586969dab17641f882d102753b2615481bc9d8b176400b4eb780d22572749c4692a9a118a1ffcb4707fe06dc59041f983a626320fac1f903ea158c8ec4e898ac607e273bc6e31f1939be1db915692fb1c34a9e897d12ad39ae22484609cab01ac0a04e3f9caa44da16fc2a305bd387e3de813f05bf0b7c0444e11a0620aca4b9c44512e537a674484031de13596a9e8a8496e34f748894b6f893e3b1a5abcb6f16ae2ddc5b88b73244e2db2465c8cb1ac9379643983629b4f02ac044498d9b4e2632685d2e70cd112360e881cf1e4502b6056848d1fd1249633c867107c625940568d0a815702ac7f485631249376e7ed9065084e41626e3d3b3248d364e1be935c8aff15fc5c14d598336497a6a1d4ef1bb62d0a608c6c30d7a3fa2199c51d06652d2687983c71fe521f643e8c10891b12341d6457f964a2d242bf8b868337138c0cd4d0b891a3eaa4c0cfcb23960f048ba4881845e220216fc0ab05be260481846538ca6116a679ce85116d33be13e939699d739dc93f4cb78402083c84a4699877a1a6237fc1c520b1121e7e2854921d509ee18f827b0dfd0ea624383a8937b44bc1dd915a918b26f413f88c4937b26f46f24ca7994e3e8c7e683bd1f8d329e6539177077e471a653c3c3078245c25f9cef104e23d622c2d09b2272435c8de91a90aa216125c9d13b1e2207348264b3593b21dec4dd4b2f92ba42da352c5bf0d491ba682282a52ced06e627681b9284a07ec3744aadab8a191c1048ebc950b1b2c55690a494fb3d2c83581cd2381268e77883bd1dd926367928f1b07763a3a40dcd51103525b653e8a7a91eb18fc4c648ef96f22e6424e8b9287ff0ffc54047d7966a2ccc58d8b3b0fae2cba471c4b7260653ac22094fc9197342c2568b98846f08dc5424503809225121ffcb77168e511c5b942d991ea12420d4c3ff0a0606a4176867705b21aec33786750a320074474896f1f3e163e2d582428a070bb40d483ff0cde19d428c82d11336163a1ffc1a9194e0ffc3c3864b0e1a3f24465896d0c9a0b6435182ed0cba0ad41b3850300e222bc74387dd24d2484458089a325ee23646038bf3146204ac05c8f731ed603ac7ee908c8a070ffc0d48ca70f0e192c3868fc91196249a1ffc1a9194e0bb44b685d908ba0e0c338870d056a0b3c12188e31cd63e3c0ab86932d1a23bc121850307fe3bcc7f0822d01fa049c0078e930381238e80c88e2994f1764561c2ed0b2525b616881a892b32dcc5b58a0315862dda46ccf75166d04565408b7316f22d1c5bb811516d9213e04f80e4835325b442782ed0bb2090c0d482d30a320fb494d8ec50552421a0d4c95912da213c17685d90a32090c1658623194e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a125c0270eaa23a436741c39046215a0c8ce5123ee00440098ee8823f14443f287df0ec620cc1a181b28233047c074829b1f5215a49f68e9b00aa3f041be966b216647ec1978fcf1f76004400984e509ce394414183ab24223f1c1e6843703221ff408c872a83231d6c3af920d10460d3426d8858823307fc48589c081d303a41dd81130232083c7cb411981d20ecc1dd81131f46046408fcf6125aa3f0208ccfc106fa519c9f6966b23f642cc1f484e309ce3a6c7e7800f00263eec1e692110ffa10dc220875b1f52474c9068055069a149c92f8f6e8227047c016851101d20ecc19b80492016064408c81b30eba494c3af88230eb61e04906811322f2010c791800f0a9e448c6cb857922ca16f48b583f107da0d9c1bb83cd229e474c02a8d89068e0d2482c84370a4210640e190c5052a092a089c11301d20ecc19b811f0092402c0218f230a9e073c0e390f520b2448c1438961218a56748494113866e03a41d981130233083c891411381d20ecc19b811f005a0124805819100863c8c28881b30eb61d843a18277218a03dc08c8603028e45ac87a8677022628dcafa8c1c84ef047c016851101d20ecc19b80130092402c0c881b30eb648240218f230bea547c16a92a1212609dc87a8147042a29e213bc33701d20ecc08f801300863c8ca6983a2823f03a41d9833704ee047c0ba900b032309f4891411f81d20ecc19b819104ee047c1c6c17311e1064610288bd2125047e28880e907660cdc791803303661d843a1875b24120e448bc82770a9e05d4805801d2246047c45e9093013a078c0c88f75043e431416a85f522d6044c08c80f301f2547c8b2828708321d3c4828445035e44a2089d20d061e051c08990f50cee37fc231836706ee10dc8a780550e320e341a3411f823e046c07c80f7028e4594862916b21ea0a1c12e94b4872303a41d9833704ee0e44805828308163c8c891820f251e1aac4d6440b8bfe45aa1c8c17504ed0d0e2bb904e866f09dc6c9833702ea409219bcd930816516c8e1804b01d20c3c01e87fd0eb648341a191ab23ee4d749f6833709ca0d9c1b98f49230201541c88719013a0e3484e8d890f4e41a21c8cf4901e603dc908841b038e43646a890690f4e228a1a1c0e90c3a10a41c883428817083c89d43438bc203e4141803d061e1ff44bc875b0a421f7c38c840b00a210dc1a1918106e60d8a13bc0e907760ecc1db91711f8e364c8dd425d896a559a0a1d0c3244a0972074c0e91f6215a44de814325aa465a0a1d01501d23ec42b489bd0422050c8c793ed1e6e465c1be94672cd60fa48fd846109c646941e6800f086e11043fe917d23a61d6c02a920d069a149c92f9060828742cc1be9196821b174c1f840f58ada0fc2074d19712e6456c1de919d226205d480a803f0a1e03a48d285ff1e6e043418e84271e76463c2f9827d041e3fe43ad8761241a1d0c07a8463242219dc0799101028e046207ad19d0bfe3cdc0cc8437088245f402a80f4821b46742ff8f37226209dc0868953088a11248c7917d01f20dac0a1427788c2118c1b38677220209dc0a387c48bff0e0c853410da26200fc08685ff039e44022ffd18f01f237fc1b3814384fa3152086c43703324674220917d00aa0dac19487a9241a03d61a387b5079a4184116912881d325cc8ad83bd233a44c40ba9015007e143c0598e431c8a10c414086ab1b5e1bf48c790cd021a17fc20d84190e9e533422080c914c62bf465d917d0342132c074836b0ffe050c62a80f50e513cee2188427232e46948c785f3214a3cea4b9cd93232d1d3e4b989528c3b0a0c28685e1085210343f287df0ec620cc30e87fc89fb129c3a7441189fa1042170c6eb05c13ed625490da84ab0374b07416582ca0952580c2631601347e0098fb4837f069c0df4015802a347a7b3d11f1331385670a8f669f0f143c7c341ed803a07b24d3c51d134d104627784108d130bcc34442e18dea0b82424c16102f2212484d50db83464dba7ffcfff27d5435e33f95f291370bb478d418d8e06063239ec0ef0e7a226a483c4ef120d435610a9308a04f50d4b51480ba8d211fc27a90dd1016106a75aceb5204d40be1bb8dac9d6b52bc8178eb4a18f086c86350cf80865172817c1d3205d431e2ec8593275e43061f890b783524aea295c52b07d142d602a871d287d15b62d6856ca15353c4a7483e30de65992776ceed1305429e926805d00be254a208c651082142962f98972961b3b5c1f1441d883a12ac58650a39d262c666a483f0930f05d4368490d921a261c58c490d85920afc562462da75e06a2041c045010618b4263890c8c5b18b404582ed043a33fe0b788ac8c5b2104457862d042a4ad411d81fc921b01144578e8725ca210448692b50c5a07ea486c307132a1bbc486462d89ea139495d82dd0c59130e2618cff1731206e40d8418a1432ad49f78176a13705840f882e6a0a30744574445188a205627b8c5e10d7d2ce60e48b389ed319343e6867a85c717e41714b39967208441078f68967341441068f709173156445c45fb946e2cf42fd8b38a133129c1e7418d8b4215cc0c64ec98df21bcc376800f00262132702c6f30dda11bc764438987124cec9378e0492f74aa4a658fa092c3085484c4555a4da1d84398803928c50c26363830912f6524c2aa89612909426611387a71b86) (ReplayFast.packedGroup 6 0x154b2787a88cff074c67683831c1d146e3b58dde882f2f6c5d7405583be01541b38b250a2613cc01d80010a3639247198bdd086210ac6b58e75020611fc20b90dd096e111482a451b8a2613cc01d83c1175e1ea43d7920d0ff251ac710848f2c8e38b2247c4bd097611fc64743158976320a0efc05506ce2c9428984f306ee077c0008b25098212f4b2e8e691c7a11fc1e083d518f1077e592851309e600ec00084c1097a0c543d78e691c7a1fe41e0964307aa398423f8c7880ab0d9c592803b2652000472d8baf0f52483402a8e2506ee393a02ac36728d6395a000cb2514d2226c78d836700aa3a5428981df000200ec27988bf265238e42ac85911cae19fc1c181d319f100061b384c1097e34c421293292c8a000401a87e119b21edc1bc83471a51077e5348f1b00aa077c0d48d1d1a6a0e0c69d81d519b1120e241901883bf2c9444d8f1b00aa3a5428d88bf0b261a8c24785590b2219fc1c181a903be11fc7388d0103aa375245fc4c109762f2c1f28c7b0172295a28dc5d9164a015474a85131e360d9c279803b1bce146c18a87b30ec611aa28dc89b164a3c6c02a8e95117e10c46ab8e3d257e117409d40559e360df428d8f1b113601543678e3c80ab0dcc1b38e290a360cd426084bf1d5a51ac1a380551a093ab63dc87c92caa36742ec90d69d533654b2a8e069d2b383c78d8e7f870639de70b81d319d9234e4698f3f259e110c24081589ce7385c1b68cec9cdf173ca974e6d897e12ec994964d18dd123e25e84bb091e0efc21595da9ca359143f28daf8ec611ac6ef432d865a33e26c1c3b52c7648fc6c148cf93063bb42428697090214c44674d0d8b9e17547b34cc986ee11041904bdd86d20c545edd22f28d52f4e3b187fa8fb736547038ddf17a61f6a5ecc1d319c52f5e0e881cf1a0929a610d85d917ae02cc2b485930dce12f40c1818f0db612eca668cc9252229a25ebc5d928de1b342c94bd5885610c46b14bb786d251aa592cbb716492f4e9199654964b2c946864bcb898212ec1f282ed16f5077e37384bd0306063c36d84bb191e2e3c53481df19912eee01d8bae976f52bc7364baf8a1e53425d2c4c1097e01541b5834696770eccb1e4b2583a639fa467d405119d08f611e88ea8d331a64737916c8fd71fac8b44a9f80fa2cec9ad814a8a4314844224a1d943a0b248744a1da13e2b924b8c2d7080521867988f451e863ab474a80371e1d1f0e92084ed248225c47c5449189220f6416c4645807a487c0d945618c8a1bfa123c7c30e2a4ddc5eb8a1d153e06843e18861177601f42eb8bdd1782132cb08849917b2022c1238eff048217641688b250f262e9478882ef176d091e43087c317762f5c50e8a9f00fa175c5ee8bc12c222f6471b86d7034211841f58561175e04ac61387470e961e2c39c829d24f62f2c2d68683176e584c1238ba48ac30b3c9448e810ba615846e34bc180fa068440188050e921ce40a88189167521865e08bd70f861c5454f8a1d2c322e944308bdd25760b3c6fd8baf17aa01ec095849d17a62f641208b25017247bc07586d70e6e1e3414e8245048e4f745db4bd397ae1f0c38a886117ba37ec5ea849d153e4aec1678baf0256287403d870b11060dec8078dcb01a202cc0888bd317964014b38486197ae287454f81a10f861c14255931d100620143a4873900f647c46e5927b01de02cc5e98bcb031259c40a4811120091f0e50e87c3034a2f5a3e1cdaf0f862f6c50e824117ae2c9438483e50bb22f045e580b927321ce4402931d093212742558bd510c22f72721d1d1070936be5ec8bdb153e0b245eb8a1d2c2220144158803107a2f6c574c54504ee250e37186688f872eec5ed8bd7143a1f0c19c84fb175e152403f81a50e122a7c23482c9243635445e9461582b21a4c1d345338ae61852125d3910a66092a3a9c46f1286009c41b85668407080c40b46fd8dfa3b3475a842120351bfe57490510dfd19166d78753078219126d7c1c503a23dbc1e090729a4743140e4903c91b33f8446c4c11845e57720dfcd07037d2d1e0b780531a5d25862168960967706849b34aeb84b655c434a801b02b220dc4a14a47a8fa03944c2459584d609b475a455b8ab60bb42ca4543a03a150c73b4a418346068452749dd8c4618ac01349c186ce2a044078b73168e0af4a7349bd966e2cf424d8d6d16751e6e1de8aea86430f5419042fb90d649120f2c4311d61000e16b82690a221abc2a882fb0f361e7c904875f03ca000c0d949a384fa00f4a6249798a1e0ecca4a88168b6f16dc75494af1ff925ce10294a881ab03543ad496188563ad249ec93d041a08448a4493d9f363f42163c2c71ce52416363878491d3024485a48c38c821992223c37708c20ddc1f483dd07b61124223808918224c0a451c6bd0d8611ba42cc519127a16ac22f485788825262100c20f04023f7a410c2cf03751f4e523807f010227aa01bc3bb006d1f167bc92b28f6b0f5492a4781877649923bcc2cb168d024e4d18ee4806f084c2a78093251a208401b474f9a46449a3a1c4eb25ed1bf6766842f084646b232bcddd0cae10b48df46cf8ab240b22b6c9dd148112e618684b88a4f0a9c4cb4521a67e1de227ece3b1006102e41e8709288e19040e593fe874713f44614391841a3f321a1d61908d10cde49885fa852b168411242778e0e)) (q (ReplayFast.packedGroup 6 0x5d46a78215007a14ec3ed880b1c1509ee25e84bb171e12d45cc411f80aa05d413d805508d60c5428d902f023e33741b58d52823f10a40008b25097a10c408f82e906d6342430e8cf885d340bc0008b25097a38cc174840d0fbe20cc6cb8de28a37015413d8315085211ac59284bd0a3619fc67a8d5706d610c4710872f1c72187630e96408e5f12fc25d8441195d19fe21484bf09760ecc59d80f52c8232343e384310f6e33746ad8ba52cc5146e18a846b0002123e684836f1cf50c5618a846b8bfe000459284bf097610a4994846b05d20ddc8178c6118de39b422083b31cb511ae5928429265211ac247880b1ab5123e2188903023e146c3d4446b964a10a42898001091e10c4235451ba41a2e9467c448f99ba35ac6ab8ba507660e62235c001164a12ec5ee8c83022639ea174c001164a354c7128e330862047c07a8e2084f70154592827b19fa00d40ba8d5f05d211ac99489031c9e1ea423f920d24ee2e941ea8e2888d70d9c1b58dad1c5110a601a803f19b909ee02a827b062b0d9c85342e980022c947348d5f1c7a00fc21880f484f70154592827b086205d46af427b800239a402a8b2502ea357c01f932901ea393c0efc80b1c79015600580551a49047e25e84bb08fe32d207acb3b247e4b4202ac00b000234fc08f8d3101ea34b42a783b31676483c40c8054823f010400580011a7e2c9421296412c8a047c13f8d2081eb002c69084bd097611fc39787991a320ba468d82d718b5015600580011a7e2c94b248d20801703d400581df07820c52005c429001609ec07a81df00aa2c9424795f90a36358c53487fb0ec611ac2db451b964a077c13d800b00aa10a4247851b05063b34730451b81ea077c25d83c31905123e26084992bf206446ab832f274e47eca6a8e4509ce33d4009875b24224834a72867f088225c2214c00b04f603d40ef8055164a10a471c96450fca1d8cafc94d51aad10a600580f503be0154592829b085212fc9d390b31cae3b9467c44298f7e1eec3b191fd2c8a5354afc8d5a801709ec70380f503be2c9421483c31c26123c705847f0016559c6d5400b964a077c07a827b1c0e10a42478e0b0786384c3978d950016377a247c0392c8a047c13f8dde885310a47288e0a8853123c70996431b5e1fea13dc0f503be0eec18a40f580aa2c9428d80f504f65974b3495f91c2509ee07a81df00aa2c9413d842912e3130470795f90322357c71e80d529a910a619683c100760c6c26084bd0976323cb338e3d1d220fae3e7873328c50cb61098dee84f709ec707803b1c9e0f04b20427ba166393a07acb2503be143419680f51b0637045e58e0b0852353c13d84bd0976325c6b68c8e84f7077c592850d00aa0fa45e5800109763a5481783d907ae05c4230846907d6116c09c801d12e202bc6708faf0f12507c6398c3112ca09ea4b8cddf0426501405984bb1b2a25c410e8b9892e312f425d870d096a30cc46f897118b52f2e25e84bb17963a5423f87990e5e12dc20193dd1b2a316c16b8dde979713042478bcb1c0d370602a80f51b062c940ef850d098200ec1e0964108623bb46f58f31091e37046ea4f318782389425d8c6106d2395a6f5c4c1205e110471c91f5042637aa776c4bf09763232774c4c1097e4ba26e0cb250862077c1e0805501ea360c1f484610882123c0008dc107c654f425d8c969b8311a40c1818b031e12ec1ef88d30e1a31cc5898a9f14dd360e196851b164a077c2868e1300760f04b208e531b0652bc6804d838782370401d84f3064e39043d48d83241a2e9471640f58a362c940ef86ab01ea37ca6e0c36f1ce103d6351805507d212dc07a83d7090a11a41f5871502b103d635184b700aa0fa419681df097e12ec6e08e95191a42a46b080f49d2b0eec1e08e069b8301541f483dd0d464c0c471c46108920222196c51b03be01545928e950d46184c766946723f60e0485984e700260cb46e08381098212fc906920f1d2233d471c8e45287e3584471867e865b064472b81d306593b36260926d0eb648349078e911dd2390274ac0550a362c940ef850d09824b5474a8ecd1ac60844a6a91f50eb639049068ee985360e047168e7129ca3402766c50d25aa1304a33819123f60e042738013242211041088ecd0a1a130410894d523ea1d6c7228e21279a33d274ac05503be2c9428692d5098212fc74a8429042253548fd83811cae47d43ad832d1c72483414d8ee5a87e389274ad0b31ab5146e5928055085610842178e950a36382c96a8d5a9d2b10acb2d95f91c1d146e0ef83c3164a1aa428684c10a363a5496a8d5305363752766d1f51aad3a5625f84bb1c061104646451b9d2a353c70b84bf039235e428d943f1d5b526c676451b80721efc3b1851a9d2b4b541c08d6703a633726eacd57179708448fa41df8002077c70d8e6900020e0473d81d31a11077e0008e6900aa00040ef8e331796518472d4d8388820f5448e4bcb8002077c7198b250a2610946c1902f1c91077e0008e7b00762c942898055000212f425d836917ba13cc994842b1c92396c73a847f18e1015600081df1796386c73480551cf52f2e000837d1cd1077e0ef837d06fe295a534c3c32c85295e73281d319f919fe71081911c59077e1b3867f1c2e00ec0ef8baf1c5e1ea49068ba51a0a0e0c732467f86ce19fc01d81df175e) (ReplayFast.packedGroup 6 0xd361b3940508c2397a109c0072c7d06ae004805500760da420b40bb9c7a02ec73440bd9c6602ec7104055817a015400083672cd502f670b81ab1c26015400486e70306063c36d836d1c360f0c6ef86af04260d343fd87f90e66207405e8b4109a90db60d58e1300aa0d9c00480010a321034676802f06da380c6d68e07077258ec3e787cb0bb21ccc3fc8421285e36541038dde884312f425d86a30965103648d8054835700040d58e1b0a321b1c2068af5217a562c2ab83971c1d10360d585d91c350e5e363845f191106ae02a8e4700aa00240d58e071d2a02ea0d5c36700020f5c707846908be1af468740bb89823a4490788190f9e1ccc3738183031e1b6c288821101762d04932405580aa06ac73f839687d71b1c561439780aa383a0d5c0551c1e385c23480010cee07446e24055835601520a2c3eb2c7501561cb837d1abe0df41b98009081a38a400480550f7e1d8c73281451bdd10361b980010a3a0cd46828cf128d61efc3b18ce9028b083413e8144872f59ac000433386e60cca1a6c4bd09761abc25941ab83560d3470b81c925ca35e21a6c1ab1ced0ba600085190ab222fc176859083574c64000400ba8d6015468240098002002c68880092632349207ac6a30c61002669d800101ea34d40048d3f077a34e42238d29035633645d287bb23fa002c68882e91a620d34231940523ca346c1b7c5ed01f6103a1a6c0010cee075468e4297800212f425d8c7108d2121422f41ab800234d41c18dff08d219cc18340f59a6a03d4a578cd881eb34d469d80091a7e20b40e687a91a2a48349078ba5167634a48328d2c8013002c68880010a32002407a86c70d761b0469c841f1a622fec2218159113639ba07ac0010bb21e12004c0010a32002c68884c1097600245fd85f3088603d435d86c102b200742d88ca281eb002c688800117f6110469484bb28b234ec22e836918d1002600085190016344426084bd097e34c407a890f0f52483490787df080e52ec20484dd09b6177468d8009072e06ac14493db01ae0d3469696590c6a19cc34a88731a5103d600085190016344425f80f51a5a156418a832b0d761b04046801d07ae26444c1894902b21dbc62191e52cb214bc1458d1b1a2a0a5c68e432b800214642ec9454862b000428c84c1097e12ec48286c70b9e17544d284b71946233c65740f58002146426084bf09760e1c1d88d39120a1b1ca7585cf0baa269425b8ca3195e155c467400b9a7634d40058d3901ea34a418a8d25085a047a18ac00104670df4b3540f59a6a002c69c800106ee03d4211842d1a6234942f9844125da4da207ac23319b234d41bb800b1a72000407a966b1a4903d61b780f4846734d40058d39000212fca2f8d25085a08cc37b87a90fbe58e4698844118fd08ce000945f1a4a130425d83b1046634b207ac4c118be319c1d883d51a59002e00080f50016349207ac0f5084e34c469a8d3b05d300042f984471a520da4a3587b90f92046c69f8b3b1a5a4b8c23f9481004212dc22186c31f55046e2f986c70f0a52146b085cf08bd03d608d8d2501ea34a469d811f86d202165ed808481eb34d42238000801759ac1be8d348003002c00080f502374fb469d81d319b103d60008d9300024fb452b4055898212fcb194001801600045928055023e03d408d8d251c36384c21784211c1e353c70582e90eb6592a174d20d241e0ba470383b72c790ba608180491282332419f8e031dd235e208dc0f5023e01540008b2508561094b2e8e751ca6046c3ad920d241e2e9459d853b1c59046e9478df281eb047c02a8001164a10a401a8315023603d4174840d1c920ec4195440d8092000459284bd097625040ff8dfd0d5a09fc2588bd3013103d602a8429023e00d418a811b009200045928e7501ea39044a081ff1be64a3c13f875b272e483c3ef836b0a350cae592851306561ebc3fc8001097a12ec17484af0d5a37f208dc0550852047c01a8b2508d6046c206920f0fbe146e28d9645062a000459284c1097a18741748e691cb633242208e49076259541cb8c8b1b4215342e68215156918760008e751cc2394c07a853b9992390208dc429023e00d459285130e7e1ea408d83288a3700045928e2d05d238ca08dc2830102046a235c001164a358c1748d6a88532c940008e1b00aa384c35484bd097612c459280011c36047c3fd87632c9508ce1ea8ca2823f007402a800b00022c9425e84bb0466349470d8e1319da1aa4214846b1c0e025c0ff811f0962353c3fd87630ff911ae1db9636823f12f425d816f09621b4c3fa920f0fbe047cb2288711c1510a61198ced00aa384c0058d25164a10bc707846b1a9d08ce02a8b25085208cc2158bd52cba3404235c4c7291508ce214801d00aa0004592846b1cea34041198d63008203d472080a502de1b446f987890d5609fc0918c228467000402a8e75164a00fc07a8e41014a08cc7168bdd1ce111ae0008b2508d600fc1748d09295e39a2235c46b0082000459282e917ba35ac6848e69294238ca235c001164a39ec02082e888532c9402a800b1a7210ac020831485d3144c174440d86d62e949178902862b2c94289800b000234fc69c82e9877a1fdcb21427b9a020ef4684411f814a028c75440558002047c70d8b251bbe1aac02a820f04f501565928001023e386c02a8ddf0d56))) (q (q (ReplayFast.packedGroup 6 0x323c1e080fb1ad60f5c2328da1096e30cc35e86c3196a316c0ac8dfd2ce6110c16b9650810b02341f283670932015400480010c061b9c37084bf097612d404280fb191a324c64b834f0162392470c850909e502c600480550076130425f850f175e15cc27987a91c62084c7104085896a02341f283670932009c00480550076130425f84bb07aa11fc042850f07822ebc94087a903fe48347188007068e354c1928e24810b009c02a831b0002180c37386e10db612ec6b58e332ce6021465c85c51975023601380550636002426084bd097632a40468c7b07d20f04058847f096a328c06e96731ad5037600483b9000102c61f484c1097631ec0048417117e0fb2046c4bb09820154004800118f60fa41da83c1062a392445f89051c79009e02a80090002130425d808d004e0ed41e083151c92367c28c86c71b622dc46f380b107d231642ad82d71b3502c60468027062a00040048055076a0f0472486c726060c84058829701770f9456140b1803a1464058839506ae42a2058c6c70a320074460864d0be61204a21811b0b6203741458faf02b2535c7c980b103de0caa013c321011a533400080270be6063425d8989098231ec95f8321011a04440c1818b031e4d0c37586f515c202ec1f1825501c20ea46978a4f296a18c454f88f318c102ee00080270be64afc26084bb18f626241908163031a0234004943d06ae0d3c25180ba831b12ec4c484c118f6000401385f3257e0c840468481073603746c6818d089a146470a85ab07c5037607080dd07be0ea4697836c831b000401385f3257e130425d8c7b13120c841cd8c97093202340888d8d089a04fc8e983e323ca30ec5e185b10b5a59dc1a68c9318ae18a40c687752bd22dca1d4c19901c203741ee8d2f2a3218c21cdc321011a5332013c321011a002400084c109763bb463d8cc1004e1b1c35e8497032a0e6c22394f107c50e6e0c984bb098231ec22a834f017702ec6304027811a0c8425d8cc11312130463d8eed00120004a7585f10d3642a42238357069e009c630851901750c8618e84bd09761304654808d07ca03ec647431d897a12ec65a805518e20c74647431580aa00241da83bf1c8103ee02a800900020ed41e083bf1c920fac720408d81f6023420b84c1097631ec07d808d082e3bb41908001097a12ec1eb83d5062a0e6ca1b940518950e6e77681110002180c372818303161b6c25d8c3b280a3544923848908be0ad464a948915c10c561ea83d701f6023420b8eed0222015418d800109760c54a1b848904aa26241cd834d0c9a19ac022904d1cbe31821a6c4bb192a000430181830db60d321cdc1110002180c0c186db0976117c1cd431587aa0c521cdcc95069b554c570431581f6023420b84bb02223bb418a80010c06060c0c5818f0db62b84aa98c9508ba318454f8a4e862b000430184bd03061b6c25d84531d3e115437981930926332caa98b08811b00042ac832b0a3202342f992bf286e122400e89830b5654bc00b958a811b00042ac832b01f6023418a83e505da3eda195c5190d8217542c6431580aa000407d808d07ae0a5c2ac851906561aec174c01d13050a5e25f84bb075631ba046c5590a3202344bb40fb81f6000402a8009097a12fc25d829705d2323466183ab07820e8463783e507510ba614b80fb07aa0f5c1a680012982044402a80090c06060c36d84bb1db63a7c376839b1cd20f045708c3b2aa6325214bc0fb07ae0d3408880550012108420682e90ab20c5418e82968843000430184bd03061b6c25d8c8f15c230ec242955308be3252206c00101f60f54a60832100aa00241e08e331cb636f41b787e10f6e2e947748d0925ca362a07dc00129820c84004805500760c2c26084bf097615f448e840d07d231ec1e0842105d20e0c7198e5b1b7a368473d8d0901f623a2210c0011db63a7c2f794851cd11036000844700aa002426084bb07d231ec1e08e690d8e0ee62ac88bf2cf50d3600094c1069a2474912902f28090d3600094c100aa0f54a02834d075712fc25d8c8d063a32ba1a6c00129820f54a0284bf09760d3463743a9a17a39a21a6c00129820f54a0283d907ae0c8402a8009097a12fc25d83e5136632340b88cc307d60f0412a8e331cb636f41b787e11a3e1e243db800a864301540048001097a12fc25d91e50512035c19094c11b3e482c008941f069a0f5c1ea9405191a330c1e084b51cd20db622f8630869b0ea41d5857d26f10c8600091e501ae0c8425e84bf06da0ee4a14840d069a31b21dcc3b900010db600091e501ae229c008828906da17d495f8421084a206c7518417098212ec63d44258dca13040c1818b0db612ec22e8cab15da5984a938c18884300048f285f501ae0a241b692bf027e196408083d72ce2239c3888630882f015400483c1077e39d21b6c4bd097e12eca14840d07aa105a190c3210002015418d80d7051217d48f288a7001e0044022836d0c9e108431a86950e1a263c2ae83d7075510860008519091d0db61b3828927b6066c28c90b912c50c861b3800100aa0c6c190800907820db220bd4051985103626084bd097632a21b6c00101ae47941b683b98bea04048f292bf0cb204fc1f483d707aa239c22c867308d10db626084bd2852322c63c834d87aa5012190c36705124794a60920b008a0d3422392250641) (ReplayFast.packedGroup 6 0x8acaae40ff81fe19dc95d40ff81fe30cc34a8143042a028c934905b12de1c9a0a1c70d24a203fc9ee95670c4e18840a18695003a18940a791e5241651f498f898f008a216c95583e8829f4c3407fd2bb0cde1c3400e86210c4a053c07f8083031a20dc0ac89c90d7a1c3492886a10d3a26fa0c6c0ff0106053c12140ff8c4a053c33b870d24a20074310892101fe163c31386770cde1c340ac86bd02fa4774a3e88dd1f1d03fe33b866f003a188431286270e1a20dc0ac819f0d7a1a440be91e323ba035c3ba943708ae300c0dc8239037e4b9407f804d20da397c53f8b5f16ba2d545b193cf16c1053e11d814f0c4e06343ba821d1f3a07f20c6c14f003a1884312817d0d7a25bc42d906a829f19dc337870d24a2007431086250c4e0314061814f28f606346d4872d2a0a3a1c493414f810600740a787a312dd053e38692512bb207a431395a90186085404180c50cee1af411d869d289616140a786630fba261458c8a46831b51ec09f8df1244a20dcab381591a0e0aca0c5c51101ee1912000c0010d49060e0009212828b0004394411f8002214208dc0011021044e311862b0b6103ee36282ae81bf01a40e040dd87ba022205ecddd0cae258481140bb92aa3e82049c9df03460b042058803099a024c50887111bf6282424d8a068127190404940b183960a7a049cd91140d02361f483dd0bb21c4c45a8d33219e020c11f82dd0d3a420c23682b50cee0b8c424809314563af40468dcf18c9024eab7808d139e27045bc408d90be203c59882690125020e31382410676189400e86210b564aec337819f01060904313896f0cee02340588e42811b00742d587130bb2067c04186831392487404680b18a62249a046d5a90d263e9c125947b0716169c2c28663139e26f2042c6990fd5020e66b90cf04c901ae02480c680af1aec42c402783a63a9a004cf1f1e8e10b4757400585c63f82000c0050002009c7174001800200240388085004f074c00440018012009c035800080130014000800900ae33f4678806b86ee37fa02bc06b000a52bc7144009800a002402b8ce3219e372202bc1d100ad01ae867800880af00140048e651c5e34141bb949e806301ac00d804902de015a005c4c7249d0016002800b14ad009e0e98e64800b009c0048043001600140008e4f1cca357c9c5828b03a23742013c027001600140048e4f1cca0da45db811f0f7210b43e480830062595473480df1b39020e00481df1cc1009e00580271c1d002e00594af01060da41b58d048107009c7394031898212fc28783b316760e6490783470f5247fa005c005001600c4a578cf88063001400581d31cad002e013800b1cee002c01380310012010c1c1801d097a12fc25d8c6918c231cc63783e918e212b422284131c2606bc4a94031870612f425f84bb18de31c41f884b508261a4ca668d0d1ae9002ea57803104c6020c004800b0f7e1d8c6fc8099041e431c73d4031810600c400085f30c6619dc042cbd71bad020e01880010be652bc04186330cee2f5c5ec40838002074c041828b03a2338a041cbb70f721f24000800919ba047c2168d011016046c67a8b3b1a1100c600484c1097e00c4041800b068e0e0c028924c810748343d48d688063020c5db92050061020e0008519001239ec08983bd101639c2018c0010a322edc3df8763010602140188e48810b00241d896551cea36840ba80a31bfa35ac7fc81ff03a649a46844083976e1efc3b1800907660ef40188e4102ea379c6ab8055841e3fe2018c0010a3213940048dcd10164904244845f0062074c13d4031870611a2013c0010a3a4744004400580120004a2d8005004e01546a74027804e0014b1c87e10f6e3ba46bc80090982385ca728cd719d9009e0028e0f0012015401380f90846384c6ef827d0bfe020c67687bf0f7600c43b191fd081e135c0d980011bbe00740ff820f0612386a041c009097e17fc0418cec80ab0014707805506de1f843db8ee91af23ab425f8083a87e385a02ac1111b5604040048001004e01240938289263236aa013c0090002516c6a7400580120014213841f004e357c0ba8e60804f001420f8427004e074c0048d6702ea39c2013c0550012009c1c1808280ab002466e81751a01009e2ff8d62800b00143d4920d0fbe2edcb1c8054800b12f425f80272c720dbc2048407000a135c194836706d20dac0428d051ace020e0008dff010502160048d5f19fa36d40249231098e1b12013c7e10f6e009c5db80559cca2edc77480551ace526c6c34055974a34141b4800a804f1f843db8ba5023e3994682811f0fc21edc7748009070641c46c34009804e05f4046800100121b1c05d800100121b1c25b8001001214640468055052e0fc42ea83f70b5a021400e88cf0aae0e5a042c6c70a3217542d6899b16d23b1481f4009811a002402a803b000212ec042831d052e03746418c61016203ec05e844707aa38f41968144817b009c00480551aa6109c712847f017903ee0468085063a015414b84bb01ba320c63080b10356399402a8297004e359c2138e57021a0fc424084430bb60562058c02700aa0c6c0008d6b2ce6104c7348857016238ca06ec02700aa0c6c00484bb076a0f047248d6b07aa11fc719967318d202c61b48e7a810b023401380550636002400084bd097e12ec1f280851986)) (q (ReplayFast.packedGroup 6 0x43f483f8f85043e0ed410187710f620c9c1b38f26808f17642008eff248601842ed897b033a010c79383e5008d067692184011dfe018401c85db12f644342de90f100825174043957b07ca011c0788941005241f487e83b31f0d011e20080390e46041c4ac403988023bfc01c8cd7248500e601c8217020e43942008eff033a246c023410788023bfc1988106833b490c20092d31dfd011e0ff84011dfe011c02290cb01e709f40134039a21641fc285819d0072176407940399f0a100477f8331221a00e4083c3352a5100e62a8803903fe100477f94a91032490c90480611aba4fd410f90f11d02041a0cec5bd01e5041eabd8f8681e700742008eff06620cd480883f107da442c878957b05da1424886819d2a520ecc1de804321fa44241ec80a502ea05cc4a9802721ca1b4c2808597028224cc08380f3215a398c1358c54833b100477f83f105da4434885901121f2148c198833521e214241f683cd05ae55ec0ff90cb1ad2490c3d487ab0f5a483438f925310120d1400383631ad21eb492987b10082442c28481ff06ea36640ce854d20fe1e9c7188f8486eb100477f806104c60cc4351856b0eae1774305910f0c5e1c544bd436394a2324c2a588f509a90c860188384854717641d8934684c32d241e3893a8217042ca8b400584c600144a5410985260a4408482a304c103561ba832101aa0e048599347236a074c7a1432f84fa09fc75a432186ea110481040d586ea4e9c1ba832f09c647ec0078363088242ccb3e80d5236e074c7a240d586ea4d7485995f9065e138c8fd800f06c6110445883cd077e0c847c8829b24da03548954321acfa0dd49ae90b32bf20cbc27191fb001e0d8c22091cf0ed61d74929820f0ad20a6c43083eb0a9e0c842bc43eb83a6463a1dfc28304fe3fea102c2050e410ee61aa84d087630bb41b988b9189d0eae26186f117050ea625584ad15ed0e6e4cb816311410e660d2873c872f033c077932f27090e5640994a8804f3fd401394af1fe10c0e457830286df184c75a436d836e2114371829e86d340048824057803a19f402b904a80b303fc3684017a722005c02c435d8d7a1b0c0ac4357869e038c2dc912c869b12a456d433385921904afb812b036e4f2202bc8670b06161c277805712bd0cb675792c11e790c96176821c864316f41f843198672474a11ec05d00be3632086cab114f215d455c409f883a1492041cf5d1ea5002e1208083116a002c04f924d01761c9a04fc8b5249a249a005c713021a020ca5f88b500160074801838502be012c33d8f29018e21ac04f884d01110436041800b06260434801815f870a14747214083ac32020c0058d932006174c19d85d91c9a19c433b823f0bb21c4ca5f88b5003a208447d886f1aca24bc25b8fe10eda3b1a05dc23f1041020e80188b51d7616bc8018ebb2c3222d405d8083047e1e3c92f40bb916a1c4c05d90031d7503766c98926811b1c248134031847e00c2036c2cb1be100c6740837706f2249a005c00b07ca0ddc0af804902de0634029831929ae0a2c0188199130900c611e85028017057c005803102de023475d934100da112406e408d84820ceca5f8503059a3952018c71302be00c41928321003a19eca6b828b02ea05bc488805307d20f7407e8f57011900c600e864b00610c8600e92d506e6487419984e30cf600c6018832082bf057c12094be82bf0cb41bc815f032d0cb60af949f032f420c493415f869a1c4c1bb8d33064205640af8215047e11b20afc37702be0fa40b983dd11c5057e0af834d06ee34cc389832120ea065c33b85d921060c9447d8241125e3f84afd832d201a23fc46c885f180d065e867819682bf433c0af8197a1063aea0afc5d90e260d340af8d3306ae0c8483a82cd0cee1cb4ab489b10522065c295846086af0d34389815f0642535c166872d293e249a0afc34d06f20ddc1f2852d29ae0b340af434d848222d2196c37708c1065e00e85ab032d0cae2e98158864b15743da43218de619346f2431d9d3a083c746431580ba0f8a184c1590d2e3eaa16bc30b061a4532049ca0f13fe024c50540338066567a157cf6713322394495844309150a5e43588ea84f7508459e425f93fa2cf458d81a521a23d4a109c70900f60b247f541efa1a6090a0dcc28705be3eca0aed259033904de237925e81cb06e4315851d03de17d412d825f026e057400d8021002649cc06b80ff0e220c1c0bb817920620a9447886bd02b252fc1188241214603920f7d2bb03de479461981b90a3a18ac27280ff0bea0a8c425930921aa08a44cf825d23ca0a9415181011aaa049cab68241214507be34a8c33037218ac27280ff25760b4c94b930d054643544a941df8036237a0dfd1ed2c2106e607f85f50c660a1c95d418f8d821aec28c801702b217440c741ab87b60d7200bc0170a321764af98c330d8e06fc0be9319037250dc8ee86f901fe3edc2c881df035620c48f18455216e0d641f441dfa6323edc3638463190224fc5ab41bf837e4c642ec90c0837f176428c86c72bf61b0410d88b5060e2cbc12141b98bb217bc00e85190d8e53346b696590ab219545fd94ab02f906ae8ee905f02fa007469793a481ff189407f86bb003a06ac2c188650ba106ae07f86bb035625bc95d41ab81fe18940c7c0172a5d0636029852c829f087c2a988368287) (q (ReplayFast.packedGroup 6 0xfb41f88015070a35245a38984802b0fc41f680030092014c0b788ad027200741b9809f018e0b4c2cb808901c6390c00a84e31add031e02480030272031c0b788ad21fe249a04fc0030092031c0f4931907da014c0b788ad003a05d437686f30df23adc04f82d312d2048c6978167081a0f9c7af8d450f85027e0b78eb70de6000c02480c703d24c641f6801d0b2e0a940b3808880a705bc456813902ea01240598111056a002c02983ed03ce0e140a693190dda1bcc00b86490c9e3adc31b82eb02ce0224094961910ea35147638f69013d059e0b788ad003a05d402481af01c20f6409181670909053609c816f115a014c1c293190e2a19ea029c003027200740b78049168e014c3a8898527160f748618365031a1c5433d80ff0f1d027e24f838f013e06840a6874b0e7201ec0754003800602840b788ad027207ac0188e4309c6389c49341ed92fe17ea0f5c3ed0146029406187750596405c12140038186028c0b788ad027205d40248c170eea3b1400141e780160fc2001c9cf101e3d2c7a38eeb1db2000c78841398272079c005846283cf04e4231816f0e8a19dc1a182cd1b26147c06189870cf2012460b8139003a05d423081eb168e014c9c5898503da55cc16c8335148e00e40f3929883db00741a883e11dae038c0f68489075507ae09c867706860b346c9851f018619c433c8049182e00740ba83ed03d6048c87f81af06123cfc1eb835286133b5c5868265061107ae166816f0e8a0fb406183430cee261c33c8049182e05d49c5898528fa124407183ab042a07aa1d5ceb909090b3609c80490676031c28182cd12d50d0e2ec862d07e104e600e80490966140405284490272474c4da4139809212c40ba84b3182e007428080a31f5a11140528cc102721d44145813d24ae0d0c3168987060a3ae455683ab1d8d12ce28184b1a0c601240b7801d110e022412084b10092305c22e816f003a221c04482410476344c16981230b1512c6081858a895f0fb4af083f089473a647908f508383275c0e04497a8024b9c26644939faa09f4837448f88b218c2245c71124a112261a98cc0890b3bcc5b74475841e422a1b0c361274911b60c9852688d7192c340441d8dd61072056c55d015906ae29481aa88b3063c0724033808200ca208c4e70821115614594b5031e19dc23194bd05a604fc3889251286e3a4a229d04b2a7a1b44469846308b61b2c28f8d06889f07fc7ca444d803a2a121f3c3e707e110be7e48b0088530eec2aa4425803a3592104c1ff1f3d02fe10480be8847065449240018b820002210d66d1181016e4ce805a883b1bd46c041eb803a07aa20bd00d12e9103e0cc90a4881b17dc227440b881640a4805841f203d102eafe842d27a5101e84b829087d712ac99243d18e0a558a1e3d6292c590d8e2c08666869b2b840eb8ae7078e2b8c1e88a8113d60d3456482f327862b6a1a6cae103ae2b9c1a683d115022b840eb8ae7078e2b8c4f583632cee09141f58a9b034a15cc98d8777156614cc4018ab10dbe167c3c69619049e35dc56c8ae51576038c32f8d470252212a1b1c3d115022b840eb8ae7078e2b8c4f581a50ae62b7c20e86870eee35dc558961906c62b921f5c3d115022b840eb8ae7078e2b8c4f585730b422054423969f03b22b24a6e841c87a3075c5738ae1078e27ac571823b15364f5c56d41d7878e2b8c0eb85450a8e2b941f58ad083af4aec15a83c715c6101c57283eb2c320b3c3e983d1157627ac11d8a9b019e075a203c40707a208ec54d92bb056a102c414883d15622b6c308866688170f1c57184098e0e3342203d2bb05962aec32082b50e220f1c57189eb1bf62b8456f8adb034a126c68584cc880358444018805107a20ac57443eb88020fac56444018d2a03fc4ab83f7854642da1f5d61907a227ac386889b114a494407f8ae115be255c0d2886915b6185c56e43d187a22ac21e9c5490ccd0f1e1e38ab104820f460d68a80878f0f1cb0c8ae4878f2b844f5899505962aec27d8ad11ea61ffc938823f07ca2a6cb0e8ad8877f352c07293dc876b0df4234439193420fb218ec31d0422083478b4381836e14821bac33907a62bc21b1c60d15b500ae326845d003a19ac031802a86c303fc94143458be6264a00cc01100321dd443640a9993e3eac0548c74866b0d8422e836486631c141618331062a068c19a82cf141e152478e8a06866b0d9c4078705062a00a41e89289036a26545068e370a8e1d9c401433185861c1418a89ff025654dc503431597825082181c4ef09ce497c4d542e59a86383216bc2e5032a3a0466b8305054e0aa415082d7059e090c2e98303225a25140259588860724044e742e59d020c1415382a905420b5c05082cf196e090c1f2824d139d0b5e11382e508e909ae2be856502d508f600e80a302de1b140158475045203f2043c383008a08f4043425f8b6e09e485542179246083c1c8420380c60c520cec25f146d041e45189d6808f08ec0fe832480732594231402988023bfc921806127ea0674886804721e2100477f8039248601040308243043e089c83f8029020e010c926894106ce25e487e4107833a00e492180470486089c83f821f221a442c878851700823e140838d5d0ee248243d88819064e151c4b9419da486100477f8331008e43c401c851700821b3c18190c70486) (ReplayFast.packedGroup 6 0x3cbc7ec80bd0a6249e4396907b123e0b3c51b85490a8a420c1bc8c00817b0794a578fd902ae147c030895d034e52bc97b80bd02ae30442069433258e089c277841508fe12041828752881b52bc05e8d510e8610320f2c1e5096207247974335841e1aac19a44b18392071ca578f2283cb07240e381b51e5e52bc0f28cd2895b00ec65644a38c1a4a9a24fcf771aed115e74984568923119c0144489869a2de41988b72806b00d419444858aea3dea241c5710699113e1bb8e6a889307fc59a43ef8906106a0fcc1f901d249721eecca703aa00521edc44b01110b1e1bb846108d21124242844f04860fbc48083db07ba0f5480b82c712c9113e242845500060ad41bb84690e2a0204a5085d3047e420c480961912d21dd42278ef3166112161bb82dd08d111de22c82890c61108e0518422888b14440d941df8542077ca714423842a419c744840d860a0562203c2a1060a336a1f3d11703a63c1a1e1cd9326023d541e18f4f03220df48598f4082cf059c7c4436f822e0dba1f0c03303650ec61e388c50fa50eae46d86fc874708ec47543998aca13da1b8c57109562aca1b2c5a1019e0e62161c34d05860af45f843539e96571c74b4343939e1d0449043358a22345a17dc01d00960bea18bc6c30c61080610085b6858f093c044426184c2009a132d3910989039e0d080e6812b0b2c203405984321c54057961900b2297c518870b04ca08ec16e869d048e3e640ab8a3b0b4213e452482c7012a03fca70895708ba290c34293c114b50b1e02c8a5f015e0864132823b048e16840d182c714c5099602c9619146206b45034059843202bc13282dd056a055c18b8499018e01641d1431780f61c2c184c88303124d82163c87700fd099610c80af04ca08ec34e82472b823112132d619183a06b45c140af99722be41638cbd0e2a099465f80af18d6298403e93770bad0b1e1328cbf015e31ac5308af900fa0b242eb4265815e31ac5308081197232f438492bb056a0c5457c40af95f232e40578ca514c2068403d927b0e72201471d8cbd2c32307c39b87491ee634f409582c7059e311a057ca61034209945c280af2c3232f41848e3a815f307c1328b8505da01fc53081a1003a08ec12380cf00f63e6407787370e721e3440283d11c7632fc65e869d015e311caab8cb08613201439c823b048e0bfe067939a85d704ac1b642d981924f52166c4ab23dd0b1e38292bb197d0b0638284ab1fd9099613281ad183d09961329619197a1c442788cb915f213f46234265997e01fc65c9619197a1c0453080b9095647c457c424da7965ada073c0cf01cd06a636a86df0b95067e10e8242832b015c234418f831e164a0b5ce2712a5055e2ec83f1076206a205dc18f02ad02be386864d10d2056442d953c812b03fc85d408187e2015e07f85d90da2007407f83e900ae020427184ed1ec6174c04a8531084601a405d4095803a03fc27184ed1ec644641324081803a03fc38685d907d2015c25a800b0ba60204262867b02b2067c045868f2c320b3c00c8095283e02bcafc851e815f4ff40bb841b032a03547df807f015e263204ac5bb23d205aa040c0ff2095015e07f805680ff0d3452682b918be0204045807f1e3602cc160407f8572317c04080eb0e7620bc163873701160b041f8807f116a1f043a482b90116317c0408b6d0016275464380f10a9202541b8892718720ce412642c78572317c2b485d92bda3212160c07f063a2db203fca4d0476091c06782b918be0904642854700fe16841cc8c8285730d3415c8f991906068c526807b0582090411d8c85048e1c2c10993551b96321c61c8fdd18fd0b0646682b9980e0d346418a4d0426586464340af95a6020403f89ec814f029c05783e2832b06549bf42a580863cd2139c0d10b3e0e6212bca4b042631ca046c0cf011907f627a825703f9093e2b184e083d752bc8e241e78a22411a0b3c1d1039e3a6a08cc1191f99051608093e4826b2a340b38b8d028a2e6cb0c8b3f03ce2e740ee80ff0d9a4aec5ca8b91059e2d3c5c2812d1c461c6c09a41e7828a2e6cb0c8b3f151a0b0c54681451736586459f8b85022e079c0b38b8d2a722e520f3cb75095a2e120a2cb9502ce2e3431f8a8d025a068c3848145173a079c5a7871109e22cfca938b8483cf05145ce81dd0e122a340d18b7502ce2e34096888d172212746df849703d60444301824504e60a4459f41458e122a340d18167171a2dd409695650956200c41e82c7167e05145a782c103d636fc23b8496828b2a345ba956502ce2e343848803107a0b1c59f87ed28760ce43ff87f10956068c096824f09e22d6437782ff03ce2e4427493df02b62df41c383170289079e0b38b8d151a1c245ba9565100620f41638b3f09e21bac16587ed28760ce4a0e83f30cba3514a748f39059200a20b3ca8d141a059c5cd82131729059e5ca81e716ca068c5069619167e0cc40b38b9d178203fc36684cb1722126c5c241e7970a1c545ca845d0c9a068c33d80ff173a079c98a8764852f4ad400193ba83d74ee4a0884cc83cf586459f82b90d3a2d3a0c6c64d2a91059e1618a8c829b07540e6829e827338fc5c28e3f171215c45b640c782c630840018178813f18c45a1406b803a0a5a029cf6503923dfa00ace5d0945000e00a8241000601aa00ac00302de22b409c801d0092))))) (q (q (q (ReplayFast.packedGroup 6 0x62e08482d3009a17641f2823f056a180c046818b141e27ec5028a0b1c7657d43ff927103924cb20c5c2b5034201ec59187370e92062c2389345164e2dec5b98b8b072e52f481d813f070e225c4c6418b8e7220145cb8b7705322e1a084c04d047e0ad431382cb02120f9409ec13d0126057e0d083ff00f6057c25e8b7f16522d445d5873482bf068403d8471097a2d346a6969d0e6d04f64ef8a77151e29ec5418a8b036e12c499641098bb2013414582cb050e189c13182b50c06022c407844702122a3c2a48eb11eaa062c7774109847e024c0848b29163a15241b18c268213068406780ef0e6e1d2441e8c2707a62d4202bc5d30e1e0f9430a404d80ae17643878855009a0a442fc808d17fd01b603d847080af4aec02b81090bb201b4026846311f625f47f041098bb226dc036870f10f61b44084804d295a015c11f84eb08c210341f28247183a2fe460d82b92d4e305202bc13d00da117402b413d8bb201b4825953d0e1e21ec11f82d308c604fc2348e9307ca2394a6181a680db04240268241047e1764a56813d093226dc794815f05a601b43a185d9136e272c04689d912622cda0afc5d9136e272c347870f10f602342da8f2713b20f943eb413d8bb21b42084c10906fa0652084c5d9011a0904a56823f136e272c4ec93ed009a3ca439382d300da0cda026c13d0212013411f8775148e0f948fd413d82120134901815e821308fc38785d9021207b442a86d12096234cb098e9308c604f409f844f03760aca0f6c109048208fc38785d90eea4aec21082c70da254f41f282b302e232da084c241047e1764a56808d0e1e174c0af835f0fba1dd482581f50cf604220afc23f0bb21b444ca8841059605c44cb89268213090411f85d90e4e0b4c4ec806d03d902361328173115a090400585d3257608fc13288b5011a0d744ae810908d2249a084d4bf116a0f94018815f13a24252046d2bb04ca1c3c2ec9251077e08fca2088b502ea12644db868f011a0f9484a842908da00140848aad0fad023613285d9136e1a44a5f870f24a223940ba80b326ba108497b8343048e281c5c3808d17050ace28f844c84cb4aec12080032cf217643688459001635d434982650d2a4e4438788b5297e2ad4801823f05f60acc16b88b31d260c82159c23f116a0b4c6ac82b285af189ca36808b0bb20ad4165828b139e09044078447001215fa158c17b02f25a3c19f82b084af095c15a899484af09042398995088e095c23492250e2e08fc2e9806d11521ba4ab34257932a022c38b84f10bb2119c23a83c705ae0bd41778257077e15b212bcc7704ae2b5a16bc5d9047e2e4c16b892088eb11d47884447888e2d8a23ac5d9041e3d2a239c2cf132911c67ff8e3a888f280453f8b67101e3fca1eec3dd1af510860408468841b083c1068fa487170b2c4cb42258256190c08d85eb0539060e687845e807f00d401f83c101660c740da8b75043a07641138bc514a2033c110877d0e7603bc0d0834c807f0f04059831d0076420c2ed85d3063625347c38c910a9e15447868ed110fe11941138e05208900d60e9802f89ba439c01f84c11e2a00d40ab9145005e448c1e087d2807f130401a80b309ba439c0ab914508ea00bc89183c106ce2eec3d98ebd0e6600fc89884db09ba439c0ab9145006a00bc89183c109823c5403d834c807f0f0401d9462805f135c01a93ed1e2a00bc05984dd21ce055c8a285b7007e44c40748475044a451c3fe87610e62518a01fc03f0305089628e94672275060e01a80b302f900fe0c891352276480c08e9466806b44ec7cb818309ba439c01f80030b6e055c8a28d932246143c1de9141101617fc81791351e2a12fc21380350f5e208c1129147050623e42bb87e2844b1374873803f000616dc6c9912302ae45140c183bd2282202c89a8427205e12fc2ff80a5283e10849f38ac7116e33cc13185f507163af20c1c4dd21ce00fc00185b7030644ec6c9880b224644d4213807e830744ec8a084dd21ce000c2db8d9322460366216807e807f00fc8918d93227500fe01f8215014649a4261403f89ba439c0ab9145158e13748738157228a03a40c185b701b201fc0c185b7245a451c01f9089084e44d489d8447044a098c7c18e84844b0c6c26e90e702ae451410293590b7a52744a6418389ba000c87340d9a282422426e90e702ae451407491311bee00fc216883f0f521eb4907925328e651942398471158e482404e850f0a9e363c6bf8f75102e167c35380d923e6060c41788250f4a49c43ca934f044a509c2f384b889c30d9c9c4894c89bb130469344db9406087411384071dbd135e96a913a898f3e749d2423d809208f2078c06901e113161138e050845108645e80490b6e324410a894f2246145c2238677129a108489a80f9084e31541318e8508b252d2210c21502e652fc2f9880b07de541498484b509ca1082261c215116a03c475e44c1a95e44ea25fc367214e25320aec15d107d12f6b568b22866b0e0c01441c38ed60cd43af84dd038512ee0d181a513d112ce2368da689631df44038f5289031dd4523447f89564fec1e84429909e35c212fc463005103ce12f827501e5079e28a81e6882b084421441e583ca165472c8e78881b4bdca5785c283cb1d3c2db41a7860a105a05ec0bd034e074c79741a79e9a3c7a05ec1e5295e) (ReplayFast.packedGroup 6 0x656089848a831f044c229417984160e520b4c4f5032901f603e85d6829f176c195413b837e5a8a089c5d907e217641fb8ac281ef09840e8840a81eb040c469818e81870d3403d8a0280d719dc14583170c620d843ba92510759019e162854504ee1b8c307401da526337a00bc4b7035e4902004c0090c4e005c23140098c4618ac0048043011a055c1f6901101ee335c478830502e605a2004c01728b6188c315828b011a055c1f883ed209a0e1407b835101ea392c2b3801d00fe019c1a280092cbe077a033c6270c461b0c1ae89c50552249a00ec1570c4e188c04286c30596271200bc1f501ca516c311862b011a005c1218711029e06e40dd80e302e61af41ae895307e211444ad401781ca0a1c311862b0516055c2c480c5018608540358d6d003a006c00b806706b20d6c4a9927701ea392cacd8566802f35b409d845b0d221be400b856712a6047c93b406b81ca188c145810b02f20314072828b0b12188c25a89530836006c0fb844306ba08c4089806a83ef039431184b50836006c085828b0b12254c04681f528b62c641d141f581ca0a1c311828b2006010c457858903ea042c47841f5808600748a8805d12a6005a0ebc8811315039607281d683db0cb40efc1d3038e376a072c23b01fe0b4c0ab80e50f7a22a4689848b120e541400d925e83af02340eb84b5035e49041f683f1069e24d20ebc1b90377055cacd80032bf602340dd83e3069e0fc20ddc305018e1a820dcc08d07d906be07f93a4834f45bc84883af200d043e07491c0803b0074087419d803a0a920cdc01d13b9065600e8302831f0074157418b803a3d5a0b4c01d0495044e00e811282870074697413b803a194a090c01d1f5d047e00e81ae823b00746d4411b803a21a2084c01d10c503de00e85b081eb00743aa40d9803a140201fd1db060d00f67408dc6804b2ce410b400180023c2401282a31e2d009606c802500023c240be92d51e2100960008f0901b23a3478892d52406519c2db851d023a38ac78784150079000606c8e8d19223af40ab8f17007e32440ab8f17004a3af406c8e8d005e00047688227080e3b8c138826f1e3216dc22a8f1081b33c440848f1702360854768855103fe03dc6c98f09023e0d9c09085b711f23c6406c8f131a4e3bd407a83b31e1a3734052941f10164f9c7878427272e098c1378ebd062e066c0ef8ee281eb01049ac8d9904c603d206cc1210b6e364c784810901b23c5a090c0031921047e1f88241023703dc0128263023622d4012826302123c5c07b804902ea000c11e89411e263bd44ea8f0d076e24b208dc5b7050609bc78c848f1dc5042607b85d904363c6c0c7813a81b30ef406c40f79922007475e802504c6000c2db828304de3c6477186750cde17d41508aaf15d618d201ec1911e190006282820b016615442b481d90b7a151c29b8001013a3c240cf821d043e369418688d506e63c2a000c5bf19ce03dc2f585c10bce047c3bf85ed1e1e082c00081c904c609bc01e85b710ea3c2207bc5dd0b7a02cc2b481d91dc6324475e8001033e0a84131822d21bd027618592d9177500f61e085050a8e16fc5dd84ad108a39f2012cc911d7a055c78b8001013a00f4012821f044e3b4407b81571e2e20e40848e8c81ef055c78b88391d1a00bc2858f090082026470082050ec23c341de87b10006138478983290b6e109c4058f0e804b055c78b809d005e142c70280251d1a49b43ae92530f023c3405585db0ba602b41c540ab82ae01940cf40259d02055c78b809d004a0c1416581bd1372138c05592191e2102ae7848d2b077a0ecc7898afb1e1900967858109004902760ab831d098a297201ec001005e072401e809d185a2ea451a80cf034a03bc39a873924e2201442286d909a102760178001007a072412089fd1636033c53c81a101de1cd439c9271100a211436c827a807b08fc11d8134800332440ab8f17005e07242858ebd03a216f42a385bf0b8214dc2a280ab13aa3b440a1809d043e08bc01e8a3702d200040908df501ee3c34185830d1e120a6c785400182ae3c5c2e085bf0a16339c08d868512de3c644ab85df000224dc07b41698e6a03ac11d89fc8243179c2f28ee312123c3a01ecc91005e074475e850b039216f42a381571e2e16fc2e085370a8a027405589d505a200f207bc551101a1d643ad87732402111201ec1571e2e16f405581431da21544673823b0596283c4768b51151e03ac09587370e6a1d243c682250b661d6401e95be813b055c78b80ab02863a34768855113aa3a047858407060a3b8c04e82d1059606ec4dc80510d0a03dc3ad8445007a000c2db40f7861a4834406834b0692179c1118c2f176502761868a37059e06ec4cb89b900a205bc34285b7007a03dc0d9875b241a1c641a58349013a088c0908ba08157089c0328e05146e1c5416789972ba602aa0a1c0b30ad23b440cf821f107101961138e0505960c1403295d3096504266c98f1080af36ec0dd404da5760904026808d0bb208fc02b810913b2370c10b85d9167104262ec808d13b2042438784c7261207dc1718168821316a40a18235037205a202bc057101e022c084818b009a08fc234845919ca06720c5c0ff0099015e02680ff009a0424169818b151e277c2ec82b50c06023454581d7034a37b454394bd207604fc44b805703f1)) (q (ReplayFast.packedGroup 6 0x1f61a68995056a01340d5815f00fa05cc7c0807b14a6361403f4173869a01340d5815f00fa0004a57808b06ce090445781ab047e002c0bc82090421057e4ca82b5192e327452a870900f634f418a815e80fb06ac120823f132a0d3400585d900fa075c0b98071032207920b9c995048208fc0d5807d03ae05cc00585d9063a065c04541d7869a2ddc59980c316e62c84199877880fb09041a6826305ea030c5b9807d140506ae120823f132a0d3416782d10356075c0fa820f043601f460682f516e5086e120804d001617642248b7880fb265415a807d0e0a34f410882f5180a0f945fe421196b60f945b5420f932a08fc12082cf05a206ac0fa804d0016176404588af295e26bc1f28ed51242212c6e98b3283eb0004a1994af2bbd075e120804d14aa280c516817305ea52bc00041ab8482002c2ec80710892030a0cbc00b0bb20e0c18e4191859611220bcc04d048205cc5b98a031f72030c69e4173801640aa0afcc6507ca31f20aec00b0bb205ca08cc99502320b440af85ad02320f6438982b507ca022c0ae800b0bb20904167804d047e203c598889305c606442448de90356065c5058b27169a06840bc41978662065c50841ab9f5a25b20cbc07d062a2cac5a986d70db204ac1c0419196c628045a28a7f163e12ec0bcc12b019e04ec0774119848206440af82b507ca022c0ae8179101e01340cb8119035615245cb41ab9f7215245078315151d046600585d91e920f0c08c417982be0f940ae8178832f2ddc5b98a03069a2f047a9419182be0f940ae824107aa022cae88179856a111a0afc00b0afa176410e899502f20ad40ae838705a20b2c11f809302be1bea0bcc995047e174c93a81790016065cab68190832f002c04482ab05a63b240c8c48102ed05e638b800b074e05647738c2082bb002c2ec89d90afa0f940ff92b308ca1a7c485814f02ba05e4045892682f319c4234415d81163aea09ec0cd01dd002e00588af048249a206ec9b1012902360eb82388017023411f800b048222d47c6408d81ba002c1908257032e397a018c0e903a6072476083b31d7d002e4ca815d00620f9400582b50e2e08fc12088b5109e174c0468163011211b4231912d0896108c2ec8aad027902361208995000622d411f8717011a176425b9679052e1e5c75c81792d322ab44774179811a090445a8717047e265425b82971d723b1a0aec00b08d103764ca82410096251411f846d01b900d601a8000814318442ca8b42811f59d425b4055800e00ee19a808a806f4fb4003c0071dee00dc1518f04806f00ec02a8e8b0ad240cc28880071dee3c1c047802706d21ff43ad875d2412483c9298f031d7600dc7678839255e137c10f82d51e023a0477c830d0a460c441a08efd0bba178c0c88ee11df6015c20c903b067900de2b490331d76023c0138f0700aa3a2c2888227000200dc3558efb211a268a047c0071dee4b540144055800e3bdc6c980288077001c77b851d28ce00a2003c00702263c12003c31b000e015478083bd0082000410786af0076057471a8ecf0b7a232475d403b8076000410780551e020c6c20f808f1dfa3aec081833e80ab01540ba803a80ab0c6c003403b863600ec10780008077001c77b80271d7600ec780842d02f21e6a01dcef700763c1c91688f907660d9c77d9389063d00ee77b803b07663bec4058efd084e00a4832831f19de000201dc07f1dee00ec77e842702ea009a01dc1751dee143c0138029007642fc3d9876300aa0002047cef7011e3aec0508f0102ea06ac01383b3084e52fc77d92e31df90286216841f004e00a477e80490be6103c9c580a103e906ae0478ef702ea009c01484271dfa00ec9ac817984fa0002047cef71e0e10c4215802702ea3c0201dc367063e110424884eb0356117a003cebb0ad236dc745808f0b7a084477b803b0a1e3c0c81c83270f521ecc906873302f23b3cb2f8ef91c62001c48c880882f308443f9408f8ad236dc74589c71dee05e4767803b0a1e597c000821b09aa15ec93386a309b23c1c781831f011e4d6432e89da84373bdc40f87b1063e35a20bcc03b0a1e05e2062c21b027e0b2ca9192472d0619644ca9619060e0fb42578e930dde0d3cab3810b04aa406403481f504a208b40bb80c50485086e165899507e107d6085814380d2050a0f5c5450e0e4c2a0cfc1d320b105ce7998e9707763d2a09dc7370e6a1e34938836c8237052ca86843a81535424a0d86e31a15016631f93a3031204ea00cc01903ea0b4400cc0ff0102044c825878706fa020407f811312ae23ec08d904b0d221b44386887b0152067c026808100b203fc08989570236169c82587870d2a54f4368870d10f600640b9821b108226341a68c09181a302c5fb8a410c2d05ce0f58173115a3aaa00cc04d0102016407f811312ae046c2d3801903d6074c46b4019833e03fc0408113009a255c08d904b0f0e1a4434a953d0da21c3443d8019043735c4418401991f6044ca3e817111c2479c4ec801911f6011c19141e580f628b20cfc0ff0102044c4ab86910d2a23ec368811b0b4e25f4026805903ca05c4a3e88e123ce07ac1f680e3033d085e2af888e84171c2424b42059d42287a027c0c5009d07de38282cc83eb044c18040bb8176566a0f5c113130d06fe0899296837707ac7ac41b982261e4a0d7c21520cd) (q (ReplayFast.packedGroup 6 0x28dc1098a788487043409e803b00da1c2c16e869d14f2412415a9479165904f611d8243027a01b401d8a1315264c6c4028739007601b4385821300f64e7451b818905ba0ad49b0424380761264253849b04961db209ec03b027a1264253849b0486092e0df86931815090e3b6813d80da04f451b803b27c62014107c82b081104f603685a10076006409e8a3913c6068c43b8a2c827b01b49c6803a810b0c0c042407380e604f20c9d35f1f6901b601d8193146e01b412541938496043409a8193019e08ec15241938076006410787050486092c0d2939b0e72201471b415f825604ea086c10d049600ec0c9815f146e00641078c630485057e086824b00761974036c243034a53dc036410d821a057c2ba8a2c821b0a7c00c8a3702be00ec10981ff02190a7eaad815f853e1db40af429f861e171c414883d0226057c24c86d10c06006414f8a36861f00642a28a36853f0774333415f80760c3c98d880510560a7c0af8c130032337c51b430f8076057c187429f8076057c14f830f94720064ae18a36859b052ca66429f8e162acc0e991ee84830c3c120839f1c3a483c3c187a90eae0ff41944241880a1ea419483fb07f24a8a0afc03b0e1607fc2b98241034a0a7c98d93352d3e2acc24f8803100a4e0417986e30b3e16742cd85070e921e34415815f03a607da0afc92917462fdc0af80e31096337c0948a3705ba1a741a682b517e216cc2fe829c853f1a8c3b64241807628b425585732a261a241e795951006201451486e30b3e16843c6882b145e284c071884b0252337c51b82dd0d3a278c15a8a27029a536a01dc03b056a0b74a7b8ab683d70f049ac403b956e00ec1208a3303d6044c03d831d13aa0b3460685752b8900ee1208a3300762cf455b823b053d07ae01d824114662adc0f5829f974e033cae0939d17ea1cec167882f081228da0f5cab700760c14038814f048228cc11d8b3d03d6306414f8a3705a654cc1ab8c24853f00ec1828071156e08ec59e81eb183216e407182e3029e09045198113059e00645fa8c3102560a7c3a6873b0b6603ac08880b313b24c343bd837903dd0a7e3c8882f19421b8c14f81b5210e0de43e291d283d728cc0d082410b3e423c93d8a370e7600644178ca1186100ee01d8007146601ec55b4197a3ca0c4c4b4417380fe25440d0807b02e6183461f81972b822f1a0b9cc9d02e607ac62043338496184411a40c3869a030c5998b7703b604d2198c23d13ca0d9454a432d85920afc11e89e526da2a52195c2c90c3d0c860d582bd04f50c7e91e8bba82ef0e8408c414b8296003c0bd414b80324aec15a81950e220c8461981130da2412ca9e831f093204640568fab21ba05dc1ea808902221dd409489d909e207bc04981b5064601ec0d0814b262e1d1c5a694b9172d0c8e09a8a8f08022a2a0bdc1132722566c0ca87110d4202b40bd432199c206e4959431f82261c440ca904b1f150c6e16b8f54862f064408b80ae815707fc00d400b801602aa057c00b015d04e60058138862b002c1c84311801612ba09ac00b02690c3600583b883df002c0f7410d80160432185c00b1ef90c0e00588308603002c24342f58016251a177c00b06a90b5e00588f6859b002c46442b980163122159c00b25010abe00589f48557002c56742a580162ea2151c00b154d0a6e0058aee8533002c5e742838016296213dc00b162909c60058c4c84df002c587426580162f7a130c00b14c9095e0058a6c8497002c51a424380162ae2120c00b185908fe0058b02847b002c560423780162faa11ac00b14e108c60058a3c844b002c53942238016288210dc00b14a108460058c3c841f002c61a4209801633120fac00b18b907960058be483c7002c58541d7801622ea0d5c00b18a1066e0058884832f002c64c41938016303a0c8c00b162d05e60058cc682e7002c64d41438016333a00bc00b18a500460058bec801f002c0a1800f03221b1c25a8ce1043a002400b400f801600441f683d907aa003c0b9835d02f20224155819300160a1c0f787c525d5064e07f82d282f305e40c8c00f0fb105e6005814380220fb41ec817306ba03fc1ed84628023002c008819304d61b1c1f68c9f001e0f641cc8051843a006e00582428023002c0c983ed07b2254a007c00b0d861af42378011033615340b988d10d8e0d74a6792d704c606d431c80ff0d4611641f8836707da0f341ea83a5024e0a3415a82a912ba4b1c00481bd0cb6003c028801b239e08744ec821f086e1f349718135012608dcad4814302f22ddc061876882f302d40d9875b0ebe4824906879f03c60d1c17e908482873d6c17e879f0ebe0f82093c171028500463618dfb01fe4e9464f8017075a0044010812702ed05ce00583d707d90576021838c829f002c1f8411980160fb206ac269168501f6ae286ab009b26a4669400b8bb20134005807d023213fca5781f8809b01342ec811900fa4fb40ae81d3021d01361da8173009a0df40b9807d295e1764005811903f101360b9807d132a19c40a785d307d2022c33b82b50232002c2ec804d04820b3c16885bb02f2263400080d518562cc20bcc2410232002c2ec880f07620356120823f0016176406a89d9014e3a220b9c07d0bb204640878179011605ca0bcc07d0bb20464087800b09fe0dfc0b9c1d302b9057e5b582f51809) (ReplayFast.packedGroup 6 0x2c202cc067003a09bc0d28113026a02e41e884ab03ee15dc160880100e2032406780d10fa20a8c14d83c90b720e1c8e98303029e0d443938a7d1f8605ac8de401d8036016400e8b13032a2c24089809d00ce15141c48aed0b72038c0a58303021d007604e80810aea019c05c80590d4622ac00e809f154a337c414882f104e1e3439d883501d6028456682f307521ada050c0711226537482d8229044e212c0e781c70252572ca0683050dd22afa04fc067108e4854566882526d6537200ec09d010215d404f84a50d0e0864306801d0d61027e02c8b08813b016458880812c32027a042cb1100322c4a040ca8b00b3019c02c80b9112202dc05a81a501022a446a0857107a2127c43b8ab31006201428386e30b3a166c3c687390a8a01cc54796190d3a00ec53d82b70c160924951408183ba019c02c80b900320c8a02cc01b023201642ba8067034a02040a7834f23a60e1c0a5847f00ce0274042931a813b20043e883c9010b129c57e408180b2019c0d28085013a2c1c0ee80a101022b542a18b04814301642ba8067272a06943858367059a2bfc24e86c9090a47bc9ea969f0ffe20040c380cb019a01dc36f859d0b361fc43e88abd08f60f2c2848240813b15d403381a507a212ac3bb8805007620acb0c8cdf16090216033814f010a1fa444c408580ce01641b3809d093212ac253808502962bf2042c0e30b72044c17a8084813b15d49ca81a50e164c6c24291ef27aa5a7c40081890196033403b86e30b3a166c3e883cb079214241208387063210fa02cc067034a01645488d410ae20f442b78803100229dc3f687d107960f241c3814f06ce02741e691d306720d3c54382c1093e21dc0c480cb019a144c371859d0b3610fc1bd80770481027603381a500b22a441e88805105615c4385940b1505016603381a50232053c166814b151212746598a7723a6006419c834f151e0164543406780ce027400c89f9055e27cc385823b0d3a27841a689e50b4215c40c08c3680cf277c033809f835a00ea04ec067007627cc4fb802113d9019e157834d00ce27cc385809d13f200644fb89ed094e132411d8805041e278204ec2af069a27cc3858571095658644fb809d13d9019e157834d13e61c2c4ef857513da129c03389f92c3227dc04ec60d2132132436f8801106a1ac2033c2af0e1600640ee8c2913ed0086308865d00ce008404e83f30832027c05080e5047e5844401883d01c103963088021013a0fcc32e80670832027c09940a1826627ba04fc26304ce077404f409d8e12027405081a502fe584498e8d6d0936078a050c02113de0abc04e865d08c6044c384861104c60b14a0088430fde0fd41528631065227e204ec803107a02740108611047e0b142f4409d8042019c308865d027a09e412f4021813a1974121865d04c6019c08880a1013a062c0108105021a18e422b900501ca4aea086c1dd29b20d32082c61104c62d0c7f381dd1ea6200c402883d1056043412586648043090c12d82590ca2004c01081051d2604720c5c0a102b7044c9ee845929590276050809d037209749ee409d81420fcc0ca815b034a02740f182ab093654849cf84cc82b71c244f389f102b6126c346907708f502760ee87090c220694b0696110a8614f429a88030ffe20143f3883d0fe220ac33282a50dba1b8c31d849b08f611e42e48433030e153c04e93d4827b0ad4070c5450ccd028608c865d0c22019c131820b01c205fc401883d021a04f40c580a124e604fc0888709069e0a7c1a684a702c64c3404480b305b1028630880e102fe200c41e865d04c618c40338111168602841338244853f1844070817f100620f4086813d04161974131863100ce0444ab38dc701420ad4122c8890cce151418b418b88d20c42070c20b0cba098c3188067022218444fc82451006200441e8835021a04f409f829f02c6104c044811900ce0444070834d0d721ad44ef89e703164c3214fc2af2ace27c405084a2848b27e42548878841719743848611048604f415d88c31086201c0bf89f9095213220bfc1a52c22520c0c8413d93ca08f456284a90eee04f2033c2630c22197414f86310226019c15789f902fe118c194417f853e019c4fc830f04c6184432e86311d6a1c2410589e5147e0b6c32088c31cce279c41d817f0f160a7412282d3007d082e15782630eea04fc26486b51006200440289e70fce20d4415884b086a18f41f989df244a501411d8469069e4022033c611061e06942668803107a0434033823d053e1f9c21a83f304c619743188eb50eea0c4c1059225280a0c7411d82c68417019c0d2830f0c22082c11f431da44a196409f940508d23634ac79008827b29ec359813c80cf0c3c18e81a5099a200c402882b107a019a194c48323890c76308830f034a133440187e7086a0fcc41e810d0ffe1f5432e829f158a0c74583820b858a082a18ed2250cb204fca0284692b1e0dd2189d1bf0486118a187c611053e12a44fc8fe903210a7e14f84a706990a960ca89f11fd2078a14fc7090c2219742648803100a1f9c41e882b086a04341f981dd0cca5004371824b048609dc11f424b8dc609dc11e4243a44a414ca02413d84762a52086c2bb118501b630680ae807704f4518810d027a091c01d81a50d1601b2086c23b027a043459b413d821a04f401d89fd0486)))) (q (q (ReplayFast.packedGroup 6 0x2a941648055011e0b2c01d81db048d023e0478aa4803f032c061821300b20d9c06c83cd0a8a5844b069509003e02a440188050dc6166c2ce8189019a0b1406887ed105600ec2e3850d018a2a849d18f710875030e06587070a8a019c16488fd00aa030c50a40d98196151406c805901b6084c7e28a1a81b7019c1398a9c81b32a9450f908f1799034619582c9057e0cc2065c223054607940d282c908e1030e165803b02a6091a047ca1f17620684985408d95322efc50b82131779021e02a81d3220d01fe7ed81c71d6101f6111807b054501ae512807b155501660d281a300cd01465e18a19069a01ec0d08213178e0064b0c869d17920b0c5d6812b0326091a01fc17500a2077402882b5022600fc043930305ba118c02c8a1d1fc6243411d899700d601be19082c9057e08f2035c5711d9501660099247027e04040928d8d023e0462028c01300d60a14145814f0226021c03e82cb060a016400580511dbe01341be83770a3e07e4212817306990166009828b029e044c02c953d002608ec0a58109060501662318013050a0a2c089803f010e126408884b7024604242088d8d07de04a409f823b026a016400e8093022a4c5c03d857100de2e0a03ec01305a201ae16e814f010e004c75d806b045e4aec25b837702320954093406b80264aec981825f018a265a01cc07d1d79004e063806b0476053c1be801300061dd4035814f05da014403f808d08ba1a74a3e8039052e0584470819904d6023a01cd37b042e00e2046c06b00260b4c0018775060a053c176805128fa118c09f94050cb202343de8169026e4b3c34f937a811b040ca3e801300061dd4182806b029e0bb40288455206e07f428f80d11c220f7c08c4013807601fc0a7806b00260b7431890b102020bb41c18c911d760cfc10e81d9011a09fc1f3408d807653dc1628067155209ec0468b108027053c03f8383019618c4336878f0eea51f4061801301f60e4a061c06b0706030a065c03b029e01ac1c190b10202030e67b8ebb067e0c9203fd2bb00d611540f486cd00320b4c23183051fde04fc0c787bc80d74b5400e877501b2055c15a814f007e0e0c01d811100d6117433c86770ce201fc50582cf0032032c159807b17e501fe09a870b285a23ec5a5406b807e01ac061807e80d703640ab8003029e0e0c0fc80db08c61dd406c8157283e01ac0a5851f060a12dc0bb811907ae0ba206dc0d90006055c01f885302960b9431888cb1301036695d814f007e0b741728631070640d41f340d181ea2bcc79f40cb894207c2063c377029d02ae1b3814e814f123488840599522016450840a5814a3cb41c19182814b202435f920d0c12376204ec8392125020e05e8082802b329c0e98014811b1804b08406f86fa274a01fc0c7022607fc4ec809d018e044c4ec814f0156586406581ff00de52cc01f80a5214100fe06381ff022627640559619029e01bc06594b327e2020414480fd05163634156803f1caa07bc08c406f818e044c4ec81ff003608ac04680ab2c32118c1c180c703fe02ac1638081024a01bc08989d9003608ac09080a702310236052808c8157031c08989d9015608ac114814f0076032c0ff80d1060a0b8ca5a8fe128fa036434e845d12ca093c47040d9818e044c4ec80ab045200ec11580d1060a0b8c06594b51fc203f49f2893d03fe3ef43e288c481a3031c08989d9015608a404081ff13860b745358e1f08c5031e05581ff005a031c08c40cb83fe10840a5801b092a0462063c14f010207fc84392b3092902e6089820c81630a3c858803a814b00b4986409f84f216da040c081013e044c4ec40a3845a3eca04fc1ff044e006a040c09f02ae13144e781ff003608b411780810605027e0ff802d073a027a050c28d01e600ea04fccd703fe044c02d8201139a027c4ea4097845e08b4046c083060a001600280dd007502060ff81131216006c117822d012e0c144ec80a5116a257404680811f55025e0ff890b03fe044c4ec89cd012e016c4ea8201013f051c00e4081a83e031a02dc33b0093000c16e830702461bbc00d816f0006012406d8cff01121c9c23182c7062a0362016c02d0096012400182dd007e05d4231801b0202482c89080db01460364425404b80b64eec00d815b005a52fc45a804b096d016e0b0802d029e0e0c0ad82dd01060c1c31886eb13ae551406f8eba80970c14040402d82c200b44568726805b012c01d802d0006016c169809d05be198a04ec2290035012e016801b045200b400d81f301e20a5c4a988ad0006056c08994bf129e012cb3b82912a0a07b409c95c4809752fc16588b50282253c0d7830502260b84143851f05d100b6001829700b6044c16a8fad27ce4de437a801b013a0b2c0b28287115a00b411c8069083a027a016c9cf04c6087c07180db24aa00b4025830b19d63fdc0d38db32d720bdc4078d030f41027e4a98239208624ca04ed3e70dd6006c37a8fad05c6038c08c405b8e2a0b7416782d100060a5c02d94bf0139016e00d81af0452016c5b8409d85a200ec167871505ce186c217408392960a4c01d4081a9ba1a7c0b681af045205643748967011101665cf8213173100761a6801d026a01640c8806704de02bc25380b9015e019c13781a503ba1c4400c827b0e121334010808327aa200c01d81890f1a20f4278823d0c82) (ReplayFast.packedGroup 6 0x98c13e8269241a547c7f28d891fa50036035807100aa33540ae806f023201cc05990030476008402188f102c605840088603001a005c015825703ea03ac0af82f1003e09c2015c5a10e0615c42e4882f104e1cec41a80e7071e54c452240178022016444f8016801b01ac038808b19aa057408c80730166400c11d8021008623c40b1801102aa3a1c457806700b2005c006870b0b42372c03a82ff14ea00ac53340758e161ce439d8805105e133c1de85c880cf050c53780cf00ce03aa039c17b0176080a033c73b105e1cd43f89271052a07240d485c707660ef4074847d02f63332010c01100ce00841a680eb04de1cec2d0882f04ee2274042406fa00607fc0358071011601541c1836700860c1466a88f119ae017c02e806319fe05744258163000a1be40ce83ab00de098c04a939709ce37847eb406f926200ea036d01322ed01ae04581c503a20e0c66b90688053055c000827d04d209fc7598ef1013606ea010c01700ce1acc008401780520084008806d056a01bc00c82d10cee0b3c01d801300d60ae4057836f1c4605e4126801680df00a4010846280db00a4010805185ba118a014c00d00a209ec036800d00a209ec037803b05a200a2037c051001a09ec010801105ba01ae00c8191047e0b3c11e96b70f22201c02c9483015d0146010800d00d608d4130801900da04b4112802905a2014401d406b8022016403d806b003201b402a82cf00ed01b638a82b508d6531c0de95ea80d7004402c806b056a4aec177935705fd01ae010800d041204b4008807b00b205443a5873905fd0086039806f0042004402c80191f9601d403682d1007601ac03bc2ff0e7220140af801707a2084203ac2b500d901ce037845d029d01be010800d0022044c02c823505fe1cdc39a87390f1a49c4402806f09a20c3426586d90932211436881b508b21ef2037c23500de0bac0d5406b844a01ac118406d8c9a1c54340406b82560146a9b80ae8043053c08c800d04f61934008845d2ce20d3c0c695e1025208f403380cf00b2006438a83070cf60ad4168813b12724eda006c01100b21974384805100da134440187ff100a1e3441e92710e72053c006806703ae033c03996a301de01dc03580af004200ec062806f047a06dc1b680c111862114110812f0a8214e430385a3219101ae03380590e1213444028739019e03bc03b96a300e6075c1b387ff24e2200c41e87ed022608fc31f81cb265a211411086df0b461694048807503aa198430180790bc201ac1be8cea80f318fc21c843b069204c438e40758c7e075c02c870909a21ffc3f888030fda044c6f695830c06141c03586050bc2064421d87110da221ec0c2849908f6078a035c7570d7e1c94098843c801b01440a7836700b21c2426888050e721ffc9388803107a1fb400882c905fe066c03582610c7e134c6f68dcb2b06231ca1d80f90bc2141c03c8075039614e499683490d7e1efc2d180d3001901ae27e80510022016438484d1100a1ce417f82310ffe1f5440187e70cba01f40629405015e0fcc01d8333022e01ac21a407d86724d3c0a7834f050501b6028801b0022016403682c909fa38ec01488050e720bfc11882cb007601f4141808d04c257840a7408d9c76200c41e87ed0e12372caa7943b029e01c4112833903d20e1203ec4fd046238ec3ff87d524e2200c41e82c90e124cb49a783391aa2098431f81cb1b9501b603e80670022033c028870900b23d4c0148803100a0cb441e87391b7203bc11f81d50c7e198495d806d032101f603380510e12004402c82b500fa0a6c7a98d3d0ffe49c43ea932d17024d3c0e6823d0672560c6a8823e80fb0ad402880670022033c0a7801b022601647a987ff100a49c439c96a301de02cc03e966f044101f602c81b7039a08f4ac195e1047d01ae10d84a7015d01462a280110b420164acc403d859600f4b41401f859600ea008c01f00320144008806b17d22aac38582dd056a0b3ca3c8bb480a3014400f807d054615c455280590956127c30188fb10ee1b7c1f5811305ba586401d80a505e22a5a03ec01f0032044c38a807d00f6053c0468571011e0b74b0c82cf007602945dc839b05e25792052c161052e265cae288ad10824c32047c07d003e01ec0a7808d0ae2068443b84ab11061b7c24f818907d60b74b0c82b500760a04807408d8342006c0f2870507a2200c40282dd0e921ce415a939b24f6372c0c4829904ca0524b3881110b11007e00f8be700a2007c0468bef0e2201f411b870b155201ec6fd81dd17c61274184408d822601f400f82371552068403d891700a20dc443b8895095615c4055814f0a6e14fc37185990b3e166c5e8880310020dec441849f0e921fb43e880b7016a03240c480cd02362f841a783e3070e02941e2407d80ce287c02c807d00a2007c5118019144a287c111857110ee2254255849f0dc61b7c401860307d61e3447d8a1502560af414e805504da0b4401d407d803e288c00c8a1f00b2019c111805100d615c443b86e3112a12ac24f8803100a180c3c6882b11f6171c50a812b0299007e028801f011a01ec03e8545040a0dc40358059011e543c371931b100620f40ee8668811f126424e81bf0d262a8a046c01f00fa151403382c9040a016471d88032b3220f44a1401f8cba007c055808c803f032c3838545003e)) (q (ReplayFast.packedGroup 6 0xc005803b00120014011400980760b2c05580030036087c0058005002e0a4400788b500120702007c03b0156003400881f9002a003c08394b3193e037a00bc0030036087c01f805b002a0042002d2d50071000e006800305a2006434e803b0066008401b80172632249c006872d1cbe0e1440782d70051000e00280ab0036002c00680330042571409a8511003a00dc00b826900064c640298403004d0076010800501560074011c0250095007601d800b003a016c45a82fb0521007600680052b8a0084019801b043e1cac93688390ebe191c3cf801d26324c3417e90a10d4652ca00ec023000b02ac182801b001a0204116822f003a016c45a802d006e001401d800905f60b2c836880f06020c6a00ec081026a006c117822d01560c140068033003a098c0d8801704d2269c16982a9054e022405681f9004f2ddc2a28026803b006c113821f00760b2c00e8081001a024c03d8352806300d402281ff015601240268d93004b0034ae2804726b24e5c01883bd00063b1c012880b084e077c761404d815607fc02582330076002c96a82908093011401d8065009a087201ac03500920854022803b009b002c0018fad0522002411d830505960e6a024c049008a00ec10e806503fe02ac025c00d2b8a1cac0f5804680930114024803b0016000ca2d829080930874006803b00ca249a022c263006e00cc00b823b2632004c0068d37029d00560068014807308cc1484037801600dc0e98e848023098c0068d732b5200840d993590eb6011c90480650021009e0068d73001643147778f7f21c20c9c0e387ad208202fc1139078804700cc010800d2b8a1cac01c89ad24d9001e0068167004e008c003403d839e00f2021c00d03a2074c0034001801a000413a8006807b09a4857403780160034000827d04d23a9200bc00b04fe0352005c0170bea002c01b40178016005c0a2800b00760cbc0194037802e544407f93928017005c005945b0016005c01b8285007a006c02580971b2600d201ec017006e002c6c9800d0476101c49340378016005c6c9802a806b0034493400b84c6005c005801b006a055c1428287060a00dc117822d261a001201bc1e7001a473c010803c806b044c00d821f04c6003475d81671b8600d2005c263001a07fc11d8113006e0a14143800b239e079c01ec1b3006600e44d6403785ba003439383b5002d00d60138023006d009e00681d1039e3b7441c8f54804700340b381d3222a20e48404017802e00860898081001a26ea00bc023001a005c010803b060a00cc013803523ca25a41178c2a806b00ec13e832f01460092013c021007600cc13e827f002e00f40ab8023043e003415080272b8a011c012804d0156191c00180d70aa21cac16a831f03c100ce0068034804b00340194021802e055cad48023043e00341318287050a0f843ad9209007a0c1416580ab004a0194116822f000a012c00893970b86105c05e4011801a00840e98010802f003439380430026005a021c03d001a1c9c011826300860a2400f8ebb045a08bc1138045122a02ac9cb80f70606021c00781831fc501160068727018a0142021c263022656a400687270526012401f8d7303661d84398801f1d7632440b383dd044e081c9ac80c701d900f611d802280570034393402784520b7a011c027004600f40098407060a00ec021802b08ee0112023c047038e067a023c00d2b5501160068c2a8087531c0cb403d8046101c013803b001a00ac13e803380fe074c445402b801a3af2013c02302ae098c14382850156006c0ff82cb080e00960068ceb07c21d7c3cf882300663af4ae28039009a0be416a94570b864e5c0e18619209e44ca011c025001a008c00b40258036044c0558025004e0a4c0068ebb005605c44cb402b83fe098c006801f1d764d6487f83dc804f00342fa8ebb132e058402b4025860e1bb4055800d0036094c0128727060e1bb416e801b007e118c15881630079009600692bb009e07fc13192dd04a2217400f8069272e058c08584b701ed008e0098726802f003401d8017004e09f464840219d1e3c946ae8ed2803f0034053401784ea027a008d177013a3e8a006c08b06fe007c92b805d00be0114972801704c6022ca57811306ce3a1c457800d002200949ac93970ac20c1414588f11b1a058c70488531b462392008c01f25ca0044011801f25ca044c010806c8047007c972800d1ed5008600680b9003e4b9400b826324da1d7c3cf86ff0516417435582fc803f005c006802105260c14165801f182226c4011401fa95e007c7eb4021803e003400b82630116044c457802120de1bfc7b5806d004a0b44143926d0ebe1e7c17e82f70d460b546918f6b20de35f456594b3008e07ea010d4af003e45ac00b800d00e2074402a82d120f601840838cfa803f005c131808b295e044c1b3800d00e200840158081003e074402a82d120f6041c0be402b804a4d6400f81c91ed9008600b8263011652bc0898367001a020c9cb80810049007e92d9358802f1f74006930d007652bc74389310076547c331400d80d601c402a8cd700de400c0ff815719fe0574006801128b656a482b8fd500da124c357879c80234fb4837400d81160e0c66b95df01163354031806f02320f340208517008623c40b08cff19ae3a1c80181ff06ce003419393590f52) (q (ReplayFast.packedGroup 2 0x3aec002801b1b86087c02d8006800b00ec0048003001a3aec11d802b007e43fc006800310fa010c75d8e811e5600140109319003e02643b087310082002c0b3821d07ba3a0c76f935906d63cda004c00300160282002c003001602c2001c0310006002401d82d100060014004c263002600da002c0210156) (ReplayFast.packedGroup 0 0x2260014001800b0086000401e802e800b002401d8003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33581 : (runProg 6 (evenMask 217) (s33581,get4 s33581 0) p33581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h72 h76 h78 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7127 u94 94),(R u1 Z3 1)⟩,⟨(R u18 Z1081 18),(R Z4789 u72 72),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2096,Z5548,Z2096,Z2096⟩,⟨Z2961,(R Z6532 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u20 Z161 20),(R (R Z4036 u72 72) u112 112),(R Z7431 u116 116),(R u20 Z161 20)⟩,⟨Z1307,(R (R Z4943 u76 76) u102 102),Z1307,Z1307⟩,⟨Z2327,(R (R Z5797 u102 102) u106 106),Z2327,Z2327⟩,⟨(R Z3122 u116 116),(R Z6708 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R Z7664 u116 116),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5043 u76 76) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6015,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6825,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4592 u102 102),(R (R Z7788 u44 44) u116 116),(R u15 Z728 15)⟩,⟨Z1859,(R Z5398 u106 106),Z1859,Z1859⟩,⟨Z2779,Z6272,Z2779,Z2779⟩,⟨Z3553,(R Z6971 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,Z7162,(R u65 Z28 65)⟩,⟨(R Z1150 u24 24),(R Z4810 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2142,(R Z5570 u106 106),Z2142,Z2142⟩,⟨Z2992,Z6571,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),(R Z4074 u76 76),(R Z7482 u44 44),(R u65 Z225 65)⟩,⟨Z1369,(R Z4960 u76 76),Z1369,Z1369⟩,⟨Z2353,(R Z5818 u106 106),Z2353,Z2353⟩,⟨Z3175,Z6732,Z3175,Z3175⟩⟩,⟨⟨(R Z485 u14 14),Z4372,(R Z7693 u94 94),(R Z485 u14 14)⟩,⟨Z1730,(R Z5318 u102 102),Z1730,Z1730⟩,⟨Z2594,(R Z6059 u94 94),Z2594,Z2594⟩,⟨Z3322,Z6844,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z763 15),(R Z4652 u106 106),Z7814,(R u15 Z763 15)⟩,⟨Z1911,Z5418,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6343,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3603,Z6997,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3862,(R Z7329 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z4839 u72 72),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2217,(R Z5624 u102 102),Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4118 u76 76),(R Z7592 u44 44),(R Z273 u14 14)⟩,⟨Z1404,(R Z4988 u76 76),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z6771,Z3214,Z3214⟩⟩,⟨⟨(R Z562 u76 76),(R Z4436 u102 102),(R (R Z7727 u94 94) u116 116),(R Z562 u76 76)⟩,⟨Z1783,Z5338,Z1783,Z1783⟩,⟨(R u20 Z2662 20),Z6096,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3417,(R Z6871 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z967 u84 84),Z4698,(R (R Z7846 u44 44) u116 116),(R Z967 u84 84)⟩,⟨Z1943,(R (R Z5474 u102 102) u106 106),Z1943,Z1943⟩,⟨Z2870,Z6448,Z2870,Z2870⟩,⟨Z3654,(R (R Z7028 u44 44) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3990 u72 72),(R Z7374 u116 116),(R u65 Z117 65)⟩,⟨Z1287,(R (R Z4886 u72 72) u106 106),Z1287,Z1287⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5757 u102 102) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3092 u44 44),(R Z6675 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4292,(R Z7630 u116 116),(R u79 Z344 79)⟩,⟨Z1491,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5968,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3239 63),Z6806,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4490,(R Z7754 u44 44),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1814,Z5377,Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R Z6152 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,(R Z6898 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z1045 u17 17),(R (R Z4736 u72 72) u76 76),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2016,Z5497,Z2016,Z2016⟩,⟨(R u49 Z2920 49),(R Z6496 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3699,(R Z7096 u94 94),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7133,(R u1 Z9 1)⟩,⟨Z1085,(R Z4794 u72 72),Z1085,Z1085⟩,⟨Z2105,(R Z5553 u102 102),Z2105,Z2105⟩,⟨Z2971,Z6540,Z2971,Z2971⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4042 u72 72),(R (R Z7441 u94 94) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1324,(R Z4947 u76 76),Z1324,Z1324⟩,⟨Z2338,(R (R Z5801 u102 102) u106 106),Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z6718,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4348,(R Z7678 u44 44),(R u65 Z449 65)⟩,⟨Z1659,(R (R Z5047 u76 76) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6023,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R Z6829 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4606 u102 102) u112 112),(R Z7795 u116 116),(R u15 Z735 15)⟩,⟨Z1873,(R Z5402 u106 106),Z1873,Z1873⟩,⟨Z2794,(R Z6284 u116 116),Z2794,Z2794⟩,⟨Z3561,(R Z6979 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R Z7167 u116 116),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z4814 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2146,(R Z5577 u112 112),Z2146,Z2146⟩,⟨Z3006,(R Z6583 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z233 65),(R Z4092 u76 76),(R Z7487 u116 116),(R u65 Z233 65)⟩,⟨Z1376,(R Z4964 u76 76),Z1376,Z1376⟩,⟨Z2360,(R Z5828 u112 112),Z2360,Z2360⟩,⟨Z3194,(R Z6737 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4387 u102 102),(R (R Z7702 u94 94) u116 116),Z512⟩,⟨Z1736,Z5325,Z1736,Z1736⟩,⟨(R u113 Z2632 113),Z6067,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R Z6851 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4664 u106 106),(R Z7833 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),Z5428,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6408 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3632,(R Z7006 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z7341,(R u65 Z66 65)⟩,⟨Z1238,(R (R Z4861 u72 72) u106 106),Z1238,Z1238⟩,⟨Z2224,Z5640,Z2224,Z2224⟩,⟨(R u127 Z3045 127),Z6623,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4260,(R Z7607 u44 44),Z300⟩,⟨(R u20 Z1414 20),(R (R Z4993 u76 76) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5863 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3224,(R Z6776 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z586,Z4452,(R Z7732 u94 94),Z586⟩,⟨Z1788,(R Z5345 u106 106),Z1788,Z1788⟩,⟨(R u20 Z2667 20),Z6120,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3434,(R (R Z6875 u44 44) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z4710 u112 112),(R Z7850 u116 116),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z1948 u40 40),(R Z5480 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6459,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3665,Z7032,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3998 u72 72),(R (R Z7389 u44 44) u116 116),(R u65 Z128 65)⟩,⟨(R u18 Z1293 18),(R (R Z4894 u72 72) u112 112),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5770 u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z3096 u44 44),(R Z6683 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4300 u112 112),(R Z7641 u94 94),(R Z375 u40 40)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5029 u76 76) u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2528 113),(R Z5987 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z6812,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4500 u112 112),(R Z7759 u44 44),(R u79 Z658 79)⟩,⟨Z1821,Z5381,Z1821,Z1821⟩,⟨Z2753,(R Z6160 u116 116),Z2753,Z2753⟩,⟨Z3512,(R Z6921 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z1052,(R (R Z4741 u72 72) u76 76),Z1052,Z1052⟩,⟨(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R Z5505 u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112)⟩,⟨(R u49 Z2929 49),(R Z6504 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3716,(R Z7102 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R Z7147 u44 44),(R u65 Z20 65)⟩,⟨(R u18 Z1095 18),(R Z4798 u72 72),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2121,(R Z5557 u102 102),Z2121,Z2121⟩,⟨Z2981,(R Z6552 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z200 1),(R Z4059 u76 76),(R Z7448 u44 44),(R u1 Z200 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4951 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2343,(R Z5810 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z6722,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,Z4358,(R Z7682 u116 116),Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5052 u76 76) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6031,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z6834 u44 44) u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4620 u102 102),Z7806,(R u15 Z741 15)⟩,⟨Z1880,Z5409,Z1880,Z1880⟩,⟨(R Z2802 u102 102),Z6300,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3578,(R Z6986 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,Z7172,(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R (R Z4819 u72 72) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2156,(R Z5583 u112 112),Z2156,Z2156⟩,⟨(R Z3014 u106 106),(R Z6592 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z244,(R Z4102 u76 76),Z7577,Z244⟩,⟨(R Z1392 u95 95),(R (R Z4970 u76 76) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2371 u14 14),(R Z5840 u106 106),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3198,(R Z6745 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z525 15),(R Z4406 u112 112),(R (R Z7709 u94 94) u116 116),(R u15 Z525 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5330,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6079,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,Z6857,Z3378,Z3378⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z4676,Z7838,(R u20 (R u18 Z879 18) 20)⟩,⟨Z1929,(R Z5439 u112 112),Z1929,Z1929⟩,⟨(R u127 Z2846 127),Z6419,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,(R Z7013 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7351 u94 94),Z88⟩,⟨Z1264,(R (R Z4873 u72 72) u102 102),Z1264,Z1264⟩,⟨Z2235,Z5650,Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R Z6656 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4268,(R Z7618 u44 44),(R u15 Z309 15)⟩,⟨(R u96 Z1433 96),(R (R Z5012 u76 76) u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5871 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3228 u94 94),(R Z6782 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z590 u44 44),Z4460,Z7739,(R Z590 u44 44)⟩,⟨Z1797,Z5350,Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z6132,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,Z6879,Z3462,Z3462⟩⟩,⟨⟨(R u20 (R u18 Z985 18) 20),(R Z4718 u112 112),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R Z2001 u40 40),Z5486,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),(R Z6475 u44 44),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3672,Z7036,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4014 u72 72) u102 102),Z7394,Z141⟩,⟨(R u18 Z1297 18),(R Z4901 u72 72),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2303,(R Z5779 u112 112),Z2303,Z2303⟩,⟨Z3107,(R Z6691 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4310,(R Z7647 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1507,(R Z5035 u76 76),Z1507,Z1507⟩,⟨(R u113 Z2532 113),Z5995,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),Z6816,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z704 78),Z4510,(R Z7763 u116 116),(R u78 Z704 78)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5385 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2767,Z6243,Z2767,Z2767⟩,⟨Z3524,Z6930,Z3524,Z3524⟩⟩,⟨⟨Z1063,(R (R Z4746 u72 72) u76 76),Z1063,Z1063⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R Z5512 u102 102),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112)⟩,⟨(R u113 Z2943 113),(R (R Z6516 u44 44) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3733,(R Z7113 u44 44),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,Z7151,(R u65 Z24 65)⟩,⟨Z1112,(R (R Z4804 u72 72) u102 102),Z1112,Z1112⟩,⟨(R Z2133 u106 106),(R Z5562 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2988,(R Z6560 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z211 1),(R Z4066 u76 76),Z7466,(R u1 Z211 1)⟩,⟨Z1362,(R Z4956 u76 76),Z1362,Z1362⟩,⟨Z2348,(R Z5814 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z6727,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z480 u14 14),Z4364,(R Z7688 u94 94),(R Z480 u14 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5056 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6043,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,(R Z6838 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z4636 u112 112),(R Z7810 u44 44),(R u79 Z751 79)⟩,⟨Z1893,(R Z5414 u112 112),Z1893,Z1893⟩,⟨Z2806,Z6316,Z2806,Z2806⟩,⟨Z3593,(R Z6990 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3854,(R Z7304 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1181 u95 95),(R Z4825 u72 72),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2210 u44 44),(R (R Z5618 u102 102) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,Z6607,Z3018,Z3018⟩⟩,⟨⟨Z263,(R Z4110 u76 76),(R Z7587 u94 94),Z263⟩,⟨Z1397,(R Z4976 u76 76),Z1397,Z1397⟩,⟨Z2401,(R (R Z5847 u106 106) u112 112),Z2401,Z2401⟩,⟨Z3203,Z6766,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),Z4420,(R (R Z7723 u44 44) u94 94),(R u79 Z551 79)⟩,⟨Z1765,Z5334,Z1765,Z1765⟩,⟨(R u20 Z2656 20),Z6087,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3395,Z6861,Z3395,Z3395⟩⟩,⟨⟨Z961,Z4684,Z7842,Z961⟩,⟨Z1933,(R Z5450 u112 112),Z1933,Z1933⟩,⟨(R u127 Z2852 127),Z6436,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3645,Z7023,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R Z7359 u116 116),(R u1 Z103 1)⟩,⟨Z1282,(R Z4880 u72 72),Z1282,Z1282⟩,⟨Z2240,(R Z5683 u112 112),Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R Z6664 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4280 u102 102),(R (R Z7624 u44 44) u116 116),(R u15 Z320 15)⟩,⟨Z1455,(R (R Z5021 u76 76) u102 102),Z1455,Z1455⟩,⟨(R u49 Z2514 49),Z5955,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R Z6788 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4476,Z7744,(R u15 Z633 15)⟩,⟨Z1809,Z5360,Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6140,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z6883,Z3467,Z3467⟩⟩,⟨⟨Z1023,Z4726,Z1023,Z1023⟩,⟨(R u104 Z2007 104),(R Z5491 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6484 u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3684,(R Z7063 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4028 u72 72),(R Z7420 u116 116),(R u20 Z155 20)⟩,⟨(R u18 Z1302 18),(R Z4938 u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2316,(R Z5791 u102 102),Z2316,Z2316⟩,⟨Z3116,Z6700,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R Z7655 u44 44),(R u1 Z415 1)⟩,⟨(R Z1522 u32 32),(R (R Z5039 u76 76) u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2536 113),Z6007,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),Z6820,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4572,(R Z7767 u116 116),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u104 Z1851 104),(R Z5389 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2775,Z6255,Z2775,Z2775⟩,⟨Z3539,(R Z6941 u44 44),Z3539,Z3539⟩⟩,⟨⟨Z1072,(R (R Z4750 u72 72) u76 76),Z1072,Z1072⟩,⟨Z2089,(R Z5525 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2953 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3746,(R Z7120 u94 94),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7129,(R u1 Z4 1)⟩,⟨(R u18 Z1082 18),(R (R Z4790 u72 72) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2099,Z5550,Z2099,Z2099⟩,⟨Z2965,Z6535,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4038 u72 72),Z7432,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u18 Z1308 18),(R Z4944 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2328,(R (R (R Z5798 u102 102) u106 106) u112 112),Z2328,Z2328⟩,⟨(R Z3123 u116 116),Z6713,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4340,(R Z7673 u44 44),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5044 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6016,Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R Z6826 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4596 u102 102) u106 106),(R Z7789 u44 44),(R u15 Z730 15)⟩,⟨(R u104 Z1862 104),(R (R Z5399 u106 106) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2781,(R Z6276 u44 44),Z2781,Z2781⟩,⟨Z3557,Z6972,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7163 u44 44),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R Z4811 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2143,(R Z5571 u106 106),Z2143,Z2143⟩,⟨Z2998,Z6572,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z226 65),(R Z4076 u76 76),Z7484,(R u65 Z226 65)⟩,⟨Z1370,(R Z4961 u76 76),Z1370,Z1370⟩,⟨Z2354,(R (R Z5819 u106 106) u112 112),Z2354,Z2354⟩,⟨Z3177,Z6733,Z3177,Z3177⟩⟩,⟨⟨(R u78 Z491 78),Z4374,(R (R Z7694 u94 94) u116 116),(R u78 Z491 78)⟩,⟨Z1733,Z5319,Z1733,Z1733⟩,⟨(R u49 Z2597 49),(R Z6060 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R Z6845 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),(R Z4656 u106 106),(R Z7815 u116 116),(R u15 Z765 15)⟩,⟨Z1912,(R Z5422 u102 102),Z1912,Z1912⟩,⟨(R u63 Z2821 63),Z6344,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3604,(R Z6998 u116 116),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,Z7333,(R u65 Z62 65)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z4842 u72 72) u106 106),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2218,(R Z5632 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3031 63),(R Z6617 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u78 Z281 78),Z4254,Z7593,(R u78 Z281 78)⟩,⟨(R u20 Z1408 20),(R Z4989 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5853 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,Z6773,Z3215,Z3215⟩⟩,⟨⟨Z567,Z4440,(R Z7728 u94 94),Z567⟩,⟨Z1785,Z5339,Z1785,Z1785⟩,⟨Z2664,Z6100,Z2664,Z2664⟩,⟨Z3418,Z6872,Z3418,Z3418⟩⟩,⟨⟨Z969,Z4700,(R (R Z7847 u44 44) u116 116),Z969⟩,⟨Z1944,(R (R Z5477 u102 102) u112 112),Z1944,Z1944⟩,⟨(R Z2880 u40 40),(R Z6452 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3656,(R Z7029 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3992 u72 72),Z7376,(R u65 Z118 65)⟩,⟨Z1288,(R (R Z4888 u72 72) u106 106),Z1288,Z1288⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5758 u102 102),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3093,(R Z6676 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z346 79),Z4294,(R Z7631 u116 116),(R u79 Z346 79)⟩,⟨Z1492,(R (R Z5026 u76 76) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z5983,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),(R Z6807 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4492,Z7755,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1815,(R Z5378 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2744 113),Z6155,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3496,Z6917,Z3496,Z3496⟩⟩,⟨⟨(R Z1046 u17 17),(R (R Z4737 u72 72) u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2029,Z5501,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6499 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,Z7097,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R Z7134 u116 116),(R u1 Z12 1)⟩,⟨Z1086,(R (R Z4795 u72 72) u112 112),Z1086,Z1086⟩,⟨Z2107,(R Z5554 u102 102),Z2107,Z2107⟩,⟨Z2972,Z6547,Z2972,Z2972⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4044 u72 72),(R Z7442 u94 94),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1330,(R (R Z4948 u76 76) u112 112),Z1330,Z1330⟩,⟨Z2340,(R Z5802 u102 102),Z2340,Z2340⟩,⟨(R u63 Z3137 63),Z6719,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4352,(R (R Z7679 u44 44) u116 116),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6024,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3272 63),(R Z6830 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4608 u102 102) u112 112),(R Z7803 u44 44),(R u15 Z737 15)⟩,⟨Z1874,(R Z5404 u112 112),Z1874,Z1874⟩,⟨Z2797,Z6287,Z2797,Z2797⟩,⟨Z3572,Z6980,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,Z7169,(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z4816 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2153,Z5579,Z2153,Z2153⟩,⟨Z3009,(R Z6584 u44 44),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4094 u76 76) u106 106),(R Z7567 u94 94),(R u65 Z237 65)⟩,⟨Z1377,(R Z4965 u76 76),Z1377,Z1377⟩,⟨Z2362,(R Z5833 u112 112),Z2362,Z2362⟩,⟨Z3195,Z6738,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),(R Z4396 u106 106),(R Z7706 u94 94),(R u15 Z518 15)⟩,⟨Z1737,Z5326,Z1737,Z1737⟩,⟨(R u113 Z2633 113),Z6068,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3335,(R Z6853 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4668 u106 106),(R (R Z7834 u44 44) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),Z5429,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3633,Z7010,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7343 u94 94),(R u65 Z68 65)⟩,⟨(R Z1259 u17 17),(R Z4867 u72 72),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2225,(R Z5643 u112 112),Z2225,Z2225⟩,⟨(R u127 Z3049 127),Z6624,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4262,Z7608,(R u15 Z302 15)⟩,⟨(R u96 Z1421 96),(R (R Z4995 u76 76) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5864 u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R Z3225 u94 94),Z6777,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4454 u112 112),Z7733,(R Z587 u44 44)⟩,⟨Z1789,Z5346,Z1789,Z1789⟩,⟨Z2668,Z6124,Z2668,Z2668⟩,⟨Z3436,(R Z6876 u44 44),Z3436,Z3436⟩⟩,⟨⟨(R u20 Z978 20),(R Z4712 u112 112),Z7851,(R u20 Z978 20)⟩,⟨(R Z1950 u40 40),(R Z5481 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6460,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3666,Z7033,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u72 72),(R Z7390 u44 44),(R u65 Z129 65)⟩,⟨Z1294,(R Z4897 u72 72),Z1294,Z1294⟩,⟨Z2295,(R Z5771 u106 106),Z2295,Z2295⟩,⟨(R Z3097 u44 44),(R Z6684 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4306,(R Z7642 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5030 u76 76),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2529 113),(R Z5988 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R Z6813 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4502,(R (R Z7760 u44 44) u116 116),(R u79 Z659 79)⟩,⟨Z1822,(R Z5382 u102 102),Z1822,Z1822⟩,⟨Z2755,Z6163,Z2755,Z2755⟩,⟨Z3517,Z6922,Z3517,Z3517⟩⟩,⟨⟨Z1057,(R (R (R Z4742 u72 72) u76 76) u102 102),Z1057,Z1057⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z5506,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u49 Z2930 49),(R Z6511 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3718,(R Z7104 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7148,(R u65 Z21 65)⟩,⟨Z1096,(R Z4799 u72 72),Z1096,Z1096⟩,⟨Z2122,(R Z5558 u102 102),Z2122,Z2122⟩,⟨Z2984,Z6555,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z201 1),(R Z4060 u76 76),(R Z7450 u116 116),(R u1 Z201 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4952 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2344,(R (R Z5811 u102 102) u112 112),Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6723,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z463,Z4360,Z7683,Z463⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5053 u76 76) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6032,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),(R Z6835 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4624 u106 106),Z7807,(R u79 Z747 79)⟩,⟨Z1885,Z5411,Z1885,Z1885⟩,⟨(R Z2803 u102 102),(R Z6308 u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3579,(R (R Z6987 u44 44) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3842,Z7294,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1167,(R (R Z4822 u72 72) u112 112),Z1167,Z1167⟩,⟨(R Z2157 u44 44),Z5584,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3015 u106 106),Z6595,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z247,(R Z4104 u76 76),(R Z7578 u94 94),Z247⟩,⟨(R Z1393 u95 95),(R (R Z4972 u76 76) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2372 u14 14),(R Z5842 u106 106),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3199,Z6746,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z529 15),Z4410,(R Z7710 u94 94),(R u15 Z529 15)⟩,⟨(R Z1761 u102 102),(R Z5331 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2645 u116 116),Z6080,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3380,(R Z6858 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4678 u112 112),Z7839,(R u18 (R Z889 u17 17) 18)⟩,⟨Z1930,Z5441,Z1930,Z1930⟩,⟨(R u127 Z2847 127),Z6420,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,Z7014,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,Z7356,(R u1 Z91 1)⟩,⟨Z1265,(R (R Z4874 u72 72) u102 102),Z1265,Z1265⟩,⟨Z2236,Z5651,Z2236,Z2236⟩,⟨(R u127 Z3057 127),Z6659,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4274,(R Z7620 u116 116),(R u15 Z314 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5014 u76 76) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3229 u94 94),Z6783,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4462,Z7740,(R Z591 u44 44)⟩,⟨Z1798,Z5351,Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z6135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,Z6880,Z3463,Z3463⟩⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R Z4720 u112 112),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R Z2002 u40 40),(R Z5488 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6476 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3675,Z7055,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4016 u72 72) u102 102),(R Z7395 u116 116),(R u20 Z147 20)⟩,⟨Z1298,(R Z4902 u72 72),Z1298,Z1298⟩,⟨Z2304,(R Z5785 u112 112),Z2304,Z2304⟩,⟨Z3109,(R Z6692 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z406,Z4312,Z7648,Z406⟩,⟨Z1509,(R (R Z5036 u76 76) u106 106),Z1509,Z1509⟩,⟨(R u113 Z2533 113),Z5996,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),Z6817,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z706 78),Z4512,Z7764,(R u78 Z706 78)⟩,⟨(R u104 Z1845 104),(R (R Z5386 u102 102) u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2768,Z6244,Z2768,Z2768⟩,⟨Z3525,Z6931,Z3525,Z3525⟩⟩,⟨⟨Z1064,(R (R (R Z4747 u72 72) u76 76) u112 112),Z1064,Z1064⟩,⟨Z2083,(R Z5514 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z6519 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3735,Z7114,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7158 u44 44),(R u65 Z25 65)⟩,⟨(R u88 Z1118 88),(R Z4805 u72 72),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2134 u106 106),(R Z5567 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,Z6563,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z212 1),(R Z4068 u76 76),(R Z7479 u44 44),(R u1 Z212 1)⟩,⟨Z1363,(R (R Z4957 u76 76) u102 102),Z1363,Z1363⟩,⟨Z2349,(R Z5815 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R Z6728 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z482 u14 14),Z4366,(R Z7689 u94 94),(R Z482 u14 14)⟩,⟨Z1712,Z5313,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6051,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,Z6840,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4640,(R Z7811 u44 44),(R u79 Z753 79)⟩,⟨Z1894,Z5415,Z1894,Z1894⟩,⟨(R u63 Z2808 63),Z6319,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3598,(R Z6991 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,Z7306,(R u1 Z42 1)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z4831 u72 72) u106 106),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R Z2212 u44 44),(R (R Z5621 u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3019 63),Z6608,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z270,(R Z4111 u76 76),Z7588,Z270⟩,⟨Z1398,(R (R Z4982 u76 76) u102 102),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5849 u106 106) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,Z6767,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R (R (R Z7724 u44 44) u94 94) u116 116),(R u79 Z555 79)⟩,⟨Z1773,Z5335,Z1773,Z1773⟩,⟨(R u20 Z2657 20),(R Z6091 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3397,Z6862,Z3397,Z3397⟩⟩,⟨⟨(R Z964 u84 84),Z4686,(R (R Z7843 u44 44) u116 116),(R Z964 u84 84)⟩,⟨Z1934,(R Z5466 u106 106),Z1934,Z1934⟩,⟨Z2855,(R Z6440 u116 116),Z2855,Z2855⟩,⟨Z3647,(R Z7024 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3974 u72 72) u76 76),Z7360,(R u1 Z104 1)⟩,⟨Z1283,(R (R Z4883 u72 72) u106 106),Z1283,Z1283⟩,⟨Z2241,(R Z5698 u112 112),Z2241,Z2241⟩,⟨Z3068,Z6667,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4284,(R Z7626 u44 44),(R u79 Z340 79)⟩,⟨Z1470,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z5956,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z6789,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4480 u102 102),(R Z7745 u116 116),(R u15 Z634 15)⟩,⟨Z1811,(R Z5373 u102 102),Z1811,Z1811⟩,⟨(R u113 Z2733 113),Z6147,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R Z6890 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1025,Z4728,Z1025,Z1025⟩,⟨(R u104 Z2009 104),(R Z5492 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6488,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3686,(R Z7065 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4030 u72 72),(R Z7423 u94 94),(R u20 Z158 20)⟩,⟨(R u18 Z1303 18),(R Z4939 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2318,(R (R Z5792 u102 102) u112 112),Z2318,Z2318⟩,⟨(R Z3118 u116 116),(R Z6703 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4320,(R Z7657 u116 116),(R u1 Z426 1)⟩,⟨(R Z1525 u14 14),(R (R Z5040 u76 76) u106 106),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u113 Z2537 113),Z6008,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),Z6821,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4576 u112 112),Z7768,(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1853,(R Z5393 u112 112),Z1853,Z1853⟩,⟨Z2776,Z6256,Z2776,Z2776⟩,⟨Z3540,Z6944,Z3540,Z3540⟩⟩,⟨⟨Z1074,(R Z4784 u72 72),Z1074,Z1074⟩,⟨Z2090,Z5530,Z2090,Z2090⟩,⟨(R u113 Z2955 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3749,(R Z7122 u94 94),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7131,(R u1 Z5 1)⟩,⟨(R u18 Z1083 18),(R Z4791 u72 72),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2102,(R Z5551 u102 102),Z2102,Z2102⟩,⟨Z2966,Z6536,Z2966,Z2966⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4039 u72 72),(R Z7435 u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1317,(R (R Z4945 u76 76) u106 106),Z1317,Z1317⟩,⟨Z2329,(R (R Z5799 u102 102) u106 106),Z2329,Z2329⟩,⟨Z3124,Z6715,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),(R Z4344 u106 106),Z7674,(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5045 u76 76),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2542 49),(R Z6019 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6827,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4600 u102 102),Z7793,(R u15 Z731 15)⟩,⟨(R Z1868 u116 116),(R Z5400 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2788,Z6280,Z2788,Z2788⟩,⟨Z3559,(R Z6977 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R (R Z7164 u44 44) u116 116),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z4812 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2144,(R Z5573 u112 112),Z2144,Z2144⟩,⟨Z3002,Z6579,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4086 u76 76) u102 102),Z7485,(R u65 Z227 65)⟩,⟨Z1371,(R (R Z4962 u76 76) u112 112),Z1371,Z1371⟩,⟨Z2356,(R Z5820 u106 106),Z2356,Z2356⟩,⟨Z3182,Z6735,Z3182,Z3182⟩⟩,⟨⟨(R u78 Z502 78),Z4376,(R Z7695 u94 94),(R u78 Z502 78)⟩,⟨Z1734,(R Z5320 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2598 49),Z6063,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,Z6846,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4658 u106 106) u112 112),(R Z7816 u116 116),(R u15 Z767 15)⟩,⟨Z1913,(R Z5424 u106 106),Z1913,Z1913⟩,⟨(R u63 Z2824 63),Z6348,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3613,Z6999,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7338 u44 44),(R u65 Z63 65)⟩,⟨Z1235,(R (R Z4845 u72 72) u112 112),Z1235,Z1235⟩,⟨Z2219,(R (R Z5634 u106 106) u112 112),Z2219,Z2219⟩,⟨(R u63 Z3036 63),(R Z6619 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u78 Z290 78),Z4256,(R Z7594 u116 116),(R u78 Z290 78)⟩,⟨(R u20 Z1409 20),(R Z4990 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5860,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,(R Z6774 u44 44),Z3217,Z3217⟩⟩,⟨⟨Z573,(R Z4444 u106 106),(R (R Z7730 u94 94) u116 116),Z573⟩,⟨Z1786,Z5342,Z1786,Z1786⟩,⟨(R u20 Z2665 20),Z6108,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3420,Z6873,Z3420,Z3420⟩⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z4702,(R Z7848 u44 44),(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z1945 u40 40),(R Z5478 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2881 u24 24),Z6455,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3661,(R Z7030 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u72 72),(R Z7385 u116 116),(R u65 Z126 65)⟩,⟨(R u18 Z1290 18),(R Z4891 u72 72),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5760 u102 102),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3094 u44 44),(R (R Z6679 u44 44) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z349 u72 72),Z4296,(R (R Z7638 u44 44) u94 94),(R Z349 u72 72)⟩,⟨Z1493,(R (R Z5027 u76 76) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z5984,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3242 63),Z6808,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4496,(R Z7756 u116 116),(R u79 Z656 79)⟩,⟨Z1817,Z5379,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6156,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3508,Z6919,Z3508,Z3508⟩⟩,⟨⟨(R Z1048 u17 17),(R (R Z4738 u72 72) u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2062 104),(R Z5503 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2926 49),(R Z6500 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3706,Z7098,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3765,Z7136,(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1093 18),(R Z4796 u72 72),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2108,(R (R Z5555 u102 102) u112 112),Z2108,Z2108⟩,⟨Z2977,Z6548,Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4046 u72 72),Z7444,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4949 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2341,(R (R Z5803 u102 102) u112 112),Z2341,Z2341⟩,⟨(R u63 Z3140 63),(R Z6720 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4354 u112 112),(R Z7680 u44 44),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6027,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z6831 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4612 u102 102),Z7804,(R u15 Z738 15)⟩,⟨Z1875,Z5405,Z1875,Z1875⟩,⟨(R Z2800 u102 102),Z6288,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3575,(R Z6982 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7170 u116 116),Z35⟩,⟨(R u88 Z1161 88),(R (R Z4817 u72 72) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2154,(R Z5581 u112 112),Z2154,Z2154⟩,⟨(R Z3012 u106 106),Z6587,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4096 u76 76) u106 106),(R Z7573 u44 44),(R u65 Z238 65)⟩,⟨(R Z1389 u95 95),(R Z4966 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2365,(R Z5838 u106 106),Z2365,Z2365⟩,⟨Z3196,Z6742,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),Z4398,(R (R Z7707 u44 44) u94 94),(R u15 Z519 15)⟩,⟨Z1754,Z5327,Z1754,Z1754⟩,⟨(R u113 Z2634 113),Z6071,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3341,Z6854,Z3341,Z3341⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z4672 u106 106),(R Z7836 u44 44),(R u20 (R u18 Z875 18) 20)⟩,⟨(R Z1922 u102 102),(R Z5434 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3635,(R Z7011 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R (R Z7348 u44 44) u94 94),(R u65 Z70 65)⟩,⟨(R Z1260 u17 17),(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2230,(R Z5647 u112 112),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6628,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4264,(R Z7609 u116 116),(R u15 Z305 15)⟩,⟨Z1424,(R (R Z4998 u76 76) u112 112),Z1424,Z1424⟩,⟨(R Z2477 u44 44),(R Z5865 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3226 u94 94),Z6778,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4456 u112 112),(R Z7736 u44 44),(R Z588 u44 44)⟩,⟨Z1791,(R Z5348 u112 112),Z1791,Z1791⟩,⟨Z2700,(R Z6128 u94 94),Z2700,Z2700⟩,⟨Z3437,(R Z6877 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u20 Z980 20),(R Z4714 u112 112),(R Z7852 u116 116),(R u20 Z980 20)⟩,⟨Z1977,(R Z5484 u112 112),Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u40 40),Z6464,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3668,(R Z7034 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4002 u72 72),(R Z7391 u44 44),(R u65 Z130 65)⟩,⟨Z1295,(R (R Z4898 u72 72) u112 112),Z1295,Z1295⟩,⟨Z2300,Z5774,Z2300,Z2300⟩,⟨Z3100,(R Z6687 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4307,Z7643,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5032 u76 76) u112 112),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),Z5991,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),Z6814,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R Z7761 u44 44),(R u79 Z660 79)⟩,⟨Z1828,(R (R Z5383 u102 102) u106 106),Z1828,Z1828⟩,⟨Z2762,Z6164,Z2762,Z2762⟩,⟨Z3521,(R Z6927 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z1058,(R (R (R Z4744 u72 72) u76 76) u106 106),Z1058,Z1058⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),Z5507,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨(R u49 Z2932 49),(R Z6512 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3719,Z7106,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z7149 u116 116),(R u65 Z22 65)⟩,⟨(R u88 Z1105 88),(R Z4800 u72 72),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2130 u106 106),(R Z5559 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,Z6556,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z206 1),(R Z4062 u76 76),Z7451,(R u1 Z206 1)⟩,⟨Z1341,(R Z4953 u76 76),Z1341,Z1341⟩,⟨Z2345,(R (R Z5812 u102 102) u112 112),Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z6725,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z474,Z4362,(R Z7685 u116 116),Z474⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6039,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z6836 u94 94) u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4628,(R Z7808 u44 44),(R u79 Z748 79)⟩,⟨Z1886,(R Z5412 u112 112),Z1886,Z1886⟩,⟨(R Z2804 u102 102),Z6311,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3589,(R Z6988 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R Z7296 u94 94),(R u1 Z39 1)⟩,⟨Z1171,(R Z4823 u72 72),Z1171,Z1171⟩,⟨(R Z2159 u44 44),Z5585,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3016 u106 106),Z6596,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z251,(R (R Z4106 u76 76) u112 112),(R (R Z7583 u44 44) u94 94),Z251⟩,⟨Z1394,(R Z4974 u76 76),Z1394,Z1394⟩,⟨(R u78 Z2384 78),(R (R Z5843 u106 106) u112 112),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3200,Z6747,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),Z4418,(R (R Z7720 u94 94) u116 116),(R u15 Z531 15)⟩,⟨(R Z1762 u106 106),Z5332,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2652,(R Z6083 u44 44),Z2652,Z2652⟩,⟨Z3392,Z6859,Z3392,Z3392⟩⟩,⟨⟨Z917,(R Z4680 u112 112),(R Z7840 u116 116),Z917⟩,⟨Z1931,Z5442,Z1931,Z1931⟩,⟨(R u127 Z2849 127),(R Z6431 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,Z7015,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R Z7357 u44 44),(R u1 Z92 1)⟩,⟨Z1267,(R (R Z4875 u72 72) u102 102),Z1267,Z1267⟩,⟨Z2237,Z5652,Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z6660,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4275,Z7622,(R u15 Z315 15)⟩,⟨Z1447,(R Z5015 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z5882,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z6784,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4466,Z7742,Z618⟩,⟨Z1799,Z5353,Z1799,Z1799⟩,⟨(R u113 Z2727 113),Z6136,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,(R Z6881 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z990 20),Z4722,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z2004 104),(R Z5489 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2899 104),Z6479,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3680,Z7058,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4024 u72 72) u106 106),(R Z7396 u116 116),(R u20 Z149 20)⟩,⟨(R u18 Z1299 18),(R Z4903 u72 72),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2312,Z5787,Z2312,Z2312⟩,⟨Z3110,Z6695,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z411 1),Z4314,(R Z7649 u116 116),(R u1 Z411 1)⟩,⟨Z1518,(R (R Z5037 u76 76) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2534 113),Z5999,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),(R Z6818 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4564 u106 106),Z7765,(R u78 Z715 78)⟩,⟨Z1846,(R Z5387 u102 102),Z1846,Z1846⟩,⟨Z2769,Z6248,Z2769,Z2769⟩,⟨Z3536,(R Z6935 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z1070,(R (R Z4748 u72 72) u76 76),Z1070,Z1070⟩,⟨Z2084,(R Z5517 u112 112),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z6520 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3742,(R Z7115 u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,Z7159,(R u65 Z26 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4806 u72 72) u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2135,(R (R Z5568 u106 106) u112 112),Z2135,Z2135⟩,⟨Z2990,Z6564,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z213 1),(R Z4070 u76 76),(R (R Z7480 u44 44) u116 116),(R u1 Z213 1)⟩,⟨Z1364,(R Z4958 u76 76),Z1364,Z1364⟩,⟨Z2350,(R Z5816 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3165 127),Z6729,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z483,Z4368,(R Z7691 u94 94),Z483⟩,⟨Z1723,Z5314,Z1723,Z1723⟩,⟨(R u113 Z2575 113),Z6055,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,Z6842,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z755 79),Z4644,(R Z7812 u116 116),(R u79 Z755 79)⟩,⟨Z1896,Z5416,Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R Z6331 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3601,Z6993,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3860,Z7322,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1212 88),(R Z4835 u72 72),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2214 u44 44),(R Z5622 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6611 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4112 u76 76),Z7589,(R Z271 u14 14)⟩,⟨(R u20 Z1402 20),(R (R Z4984 u76 76) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5850 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R Z6768 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4424,(R (R Z7725 u44 44) u94 94),(R u79 Z556 79)⟩,⟨Z1774,(R Z5336 u112 112),Z1774,Z1774⟩,⟨Z2658,(R Z6092 u116 116),Z2658,Z2658⟩,⟨Z3399,(R Z6869 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R Z965 u84 84),Z4692,(R Z7844 u44 44),(R Z965 u84 84)⟩,⟨Z1941,(R Z5469 u112 112),Z1941,Z1941⟩,⟨Z2859,Z6443,Z2859,Z2859⟩,⟨Z3649,Z7026,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3986 u72 72),Z7361,(R u65 Z115 65)⟩,⟨Z1285,(R (R Z4884 u72 72) u106 106),Z1285,Z1285⟩,⟨Z2276,(R Z5702 u112 112),Z2276,Z2276⟩,⟨Z3071,Z6668,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4288 u106 106),(R Z7627 u116 116),(R u79 Z341 79)⟩,⟨Z1471,(R (R Z5023 u76 76) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z5959,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),(R Z6790 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4484,Z7746,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1812,(R Z5375 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z6148,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3491,Z6893,Z3491,Z3491⟩⟩,⟨⟨Z1037,Z4732,Z1037,Z1037⟩,⟨(R u104 Z2010 104),(R Z5493 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,Z6492,Z2912,Z2912⟩,⟨Z3688,Z7067,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z159,(R Z4032 u72 72),Z7426,Z159⟩,⟨(R u18 Z1305 18),(R Z4940 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2319,(R Z5795 u102 102),Z2319,Z2319⟩,⟨(R Z3119 u116 116),(R Z6704 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R Z7662 u44 44),(R u65 Z434 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5041 u76 76) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u113 Z2538 113),(R Z6011 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),Z6823,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4584,(R Z7773 u116 116),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u104 Z1855 104),Z5394,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2777,Z6260,Z2777,Z2777⟩,⟨Z3542,Z6963,Z3542,Z3542⟩⟩,⟨⟨Z1075,(R Z4785 u72 72),Z1075,Z1075⟩,⟨Z2093,(R Z5542 u102 102),Z2093,Z2093⟩,⟨(R u113 Z2956 113),(R Z6527 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3756,(R (R Z7123 u44 44) u94 94),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R Z7132 u44 44),(R u1 Z8 1)⟩,⟨Z1084,(R (R Z4792 u72 72) u106 106),Z1084,Z1084⟩,⟨Z2104,(R (R Z5552 u102 102) u106 106),Z2104,Z2104⟩,⟨Z2968,Z6539,Z2968,Z2968⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4040 u72 72),(R (R Z7439 u44 44) u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1318,(R Z4946 u76 76),Z1318,Z1318⟩,⟨Z2330,(R (R Z5800 u102 102) u106 106),Z2330,Z2330⟩,⟨(R u63 Z3127 63),Z6716,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4346,(R Z7675 u116 116),(R u65 Z447 65)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R Z5046 u76 76),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u49 Z2543 49),(R Z6020 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z6828,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4604 u102 102),(R Z7794 u116 116),(R u15 Z732 15)⟩,⟨Z1871,(R Z5401 u106 106),Z1871,Z1871⟩,⟨Z2790,(R Z6283 u116 116),Z2790,Z2790⟩,⟨Z3560,Z6978,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R Z7166 u44 44),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z4813 u72 72),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2145,Z5575,Z2145,Z2145⟩,⟨Z3004,Z6580,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4088 u76 76) u102 102),(R Z7486 u116 116),(R u65 Z232 65)⟩,⟨Z1375,(R Z4963 u76 76),Z1375,Z1375⟩,⟨Z2359,(R Z5824 u112 112),Z2359,Z2359⟩,⟨Z3191,Z6736,Z3191,Z3191⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4384,(R Z7696 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1735,(R Z5323 u112 112),Z1735,Z1735⟩,⟨(R u49 Z2610 49),Z6064,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,Z6847,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4660 u106 106) u112 112),Z7817,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5427 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),Z6404,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,Z7000,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7340 u116 116),(R u65 Z65 65)⟩,⟨Z1236,(R (R Z4859 u72 72) u102 102),Z1236,Z1236⟩,⟨Z2223,(R Z5635 u106 106),Z2223,Z2223⟩,⟨(R u63 Z3037 63),(R Z6620 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4258,Z7596,(R (R Z296 u72 72) u102 102)⟩,⟨Z1410,(R Z4992 u76 76),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5861,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,Z6775,Z3220,Z3220⟩⟩,⟨⟨Z579,Z4448,(R (R Z7731 u94 94) u116 116),Z579⟩,⟨Z1787,(R Z5343 u102 102),Z1787,Z1787⟩,⟨(R u20 Z2666 20),Z6112,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3432,(R Z6874 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z4708,(R Z7849 u116 116),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z1946 u40 40),(R Z5479 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6456,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3663,(R Z7031 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3996 u72 72),Z7387,(R u65 Z127 65)⟩,⟨Z1291,(R Z4893 u72 72),Z1291,Z1291⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5761 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3095 u44 44),(R (R Z6680 u44 44) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4298 u112 112),(R (R Z7640 u94 94) u116 116),(R Z374 u24 24)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5028 u76 76) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2527 113),(R Z5985 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z6810,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4498 u112 112),Z7758,(R u79 Z657 79)⟩,⟨Z1818,Z5380,Z1818,Z1818⟩,⟨Z2750,(R Z6159 u116 116),Z2750,Z2750⟩,⟨Z3510,Z6920,Z3510,Z3510⟩⟩,⟨⟨Z1051,(R (R Z4739 u72 72) u76 76),Z1051,Z1051⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5504 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u49 Z2927 49),(R Z6503 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3710,Z7101,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7146,(R u65 Z19 65)⟩,⟨(R u18 Z1094 18),(R Z4797 u72 72),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2109,(R Z5556 u102 102),Z2109,Z2109⟩,⟨Z2978,(R Z6551 u44 44),Z2978,Z2978⟩⟩,⟨⟨Z194,(R Z4058 u76 76),Z7445,Z194⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4950 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2342,(R (R Z5807 u102 102) u112 112),Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z6721,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R Z4356 u112 112),(R Z7681 u44 44),Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5051 u76 76) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6028,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),(R Z6833 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4616 u102 102),(R Z7805 u116 116),(R u15 Z739 15)⟩,⟨Z1879,(R Z5408 u112 112),Z1879,Z1879⟩,⟨Z2801,Z6292,Z2801,Z2801⟩,⟨Z3577,(R Z6984 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R Z7171 u116 116),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R Z4818 u72 72),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2155,(R Z5582 u112 112),Z2155,Z2155⟩,⟨Z3013,(R Z6591 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z239 65),(R Z4098 u76 76),(R Z7575 u116 116),(R u65 Z239 65)⟩,⟨(R Z1390 u95 95),(R Z4969 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2369,(R (R Z5839 u106 106) u112 112),Z2369,Z2369⟩,⟨Z3197,(R Z6743 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z524 15),Z4402,(R Z7708 u94 94),(R u15 Z524 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5328,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z6072,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z6855,Z3375,Z3375⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z4674,(R Z7837 u116 116),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1923,(R Z5436 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z6416,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3637,Z7012,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3881,(R (R Z7350 u94 94) u116 116),(R Z87 u82 82)⟩,⟨Z1262,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1262,Z1262⟩,⟨Z2231,(R Z5649 u112 112),Z2231,Z2231⟩,⟨(R u127 Z3051 127),(R Z6655 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4266,Z7610,(R u15 Z308 15)⟩,⟨(R u96 Z1427 96),(R Z4999 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2478 u40 40),(R Z5870 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3227 u94 94),Z6781,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4458,(R Z7738 u116 116),(R Z589 u44 44)⟩,⟨Z1796,Z5349,Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z6131,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R Z6878 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R Z4716 u112 112),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1990,Z5485,Z1990,Z1990⟩,⟨(R u104 Z2888 104),Z6472,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3670,(R Z7035 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,(R Z4004 u72 72),(R Z7392 u116 116),Z139⟩,⟨(R u18 Z1296 18),(R (R Z4900 u72 72) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2302,(R Z5775 u112 112),Z2302,Z2302⟩,⟨Z3101,(R Z6688 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4308,Z7646,(R (R Z378 u24 24) u40 40)⟩,⟨Z1505,(R Z5033 u76 76),Z1505,Z1505⟩,⟨(R u113 Z2531 113),Z5992,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R Z6815 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4506,(R Z7762 u44 44),(R u78 Z702 78)⟩,⟨Z1834,(R Z5384 u102 102),Z1834,Z1834⟩,⟨Z2765,Z6168,Z2765,Z2765⟩,⟨Z3522,(R Z6929 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z1059,(R (R Z4745 u72 72) u76 76),Z1059,Z1059⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),Z5508,(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨(R u113 Z2940 113),(R (R Z6515 u44 44) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3722,(R Z7107 u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,Z7150,(R u65 Z23 65)⟩,⟨(R u88 Z1106 88),(R Z4803 u72 72),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2131 u106 106),Z5561,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,(R Z6559 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z207 1),(R Z4064 u76 76),(R Z7458 u116 116),(R u1 Z207 1)⟩,⟨Z1343,(R Z4954 u76 76),Z1343,Z1343⟩,⟨Z2347,(R (R Z5813 u102 102) u112 112),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z6726 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z475,Z4363,(R Z7686 u116 116),Z475⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6040,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6837 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4632,(R (R Z7809 u44 44) u116 116),(R u79 Z750 79)⟩,⟨Z1892,(R Z5413 u112 112),Z1892,Z1892⟩,⟨(R Z2805 u102 102),Z6312,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3591,(R (R Z6989 u94 94) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,Z7297,(R u1 Z40 1)⟩,⟨Z1174,(R Z4824 u72 72),Z1174,Z1174⟩,⟨Z2189,Z5586,Z2189,Z2189⟩,⟨(R Z3017 u106 106),Z6600,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z260,(R (R Z4108 u76 76) u112 112),(R (R Z7585 u94 94) u116 116),Z260⟩,⟨(R u20 Z1396 20),(R (R Z4975 u76 76) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z5846 u106 106),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3201,Z6764,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4419,(R Z7722 u94 94),(R u79 Z550 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5333 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u20 Z2654 20),(R Z6084 u44 44),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3394,(R Z6860 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u20 Z922 20),Z4682,(R Z7841 u116 116),(R u20 Z922 20)⟩,⟨Z1932,(R Z5447 u106 106),Z1932,Z1932⟩,⟨(R u127 Z2850 127),(R Z6432 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,(R Z7022 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,Z7358,(R u1 Z101 1)⟩,⟨Z1274,(R (R Z4879 u72 72) u112 112),Z1274,Z1274⟩,⟨Z2238,(R (R Z5676 u102 102) u112 112),Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R Z6663 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4276,(R Z7623 u44 44),(R u15 Z318 15)⟩,⟨Z1452,(R Z5020 u76 76),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z5942 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),Z6785,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4468,(R Z7743 u44 44),(R u15 Z631 15)⟩,⟨Z1808,(R Z5354 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,(R Z6882 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z4724,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2006 104),(R (R Z5490 u106 106) u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2900 88),(R Z6483 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3682,Z7062,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4026 u72 72),Z7413,(R u20 Z153 20)⟩,⟨Z1300,(R Z4937 u76 76),Z1300,Z1300⟩,⟨Z2313,Z5788,Z2313,Z2313⟩,⟨Z3113,Z6696,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z414 1),Z4316,Z7650,(R u1 Z414 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u113 Z2535 113),Z6000,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3255 127),Z6819,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4568,(R Z7766 u116 116),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u104 Z1849 104),(R Z5388 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2773,(R Z6252 u94 94),Z2773,Z2773⟩,⟨Z3538,Z6936,Z3538,Z3538⟩⟩,⟨⟨Z1071,(R (R Z4749 u72 72) u76 76),Z1071,Z1071⟩,⟨Z2087,(R Z5523 u102 102),Z2087,Z2087⟩,⟨(R u113 Z2952 113),(R (R Z6521 u94 94) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3745,Z7117,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R Z7160 u116 116),(R u65 Z27 65)⟩,⟨Z1129,(R (R Z4809 u72 72) u112 112),Z1129,Z1129⟩,⟨Z2141,(R Z5569 u106 106),Z2141,Z2141⟩,⟨Z2991,Z6568,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z221 65),(R Z4072 u76 76),(R Z7481 u44 44),(R u65 Z221 65)⟩,⟨Z1366,(R (R Z4959 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2351,(R Z5817 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6730,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u14 14),Z4370,(R (R Z7692 u44 44) u94 94),(R Z484 u14 14)⟩,⟨Z1729,Z5317,Z1729,Z1729⟩,⟨(R (R Z2593 u82 82) u116 116),Z6056,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3320,(R Z6843 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4648,Z7813,(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1897,Z5417,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z6340 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3602,(R Z6996 u44 44),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7324,(R u1 Z44 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4836 u72 72),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2215,(R Z5623 u102 102),Z2215,Z2215⟩,⟨(R u63 Z3024 63),(R Z6612 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4114 u76 76),Z7591,(R Z272 u14 14)⟩,⟨(R u20 Z1403 20),(R (R Z4987 u76 76) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z6769,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),Z4432,(R (R Z7726 u44 44) u94 94),(R u79 Z557 79)⟩,⟨Z1782,Z5337,Z1782,Z1782⟩,⟨(R u20 Z2660 20),Z6095,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3412,Z6870,Z3412,Z3412⟩⟩,⟨⟨(R Z966 u84 84),(R Z4696 u112 112),(R Z7845 u44 44),(R Z966 u84 84)⟩,⟨Z1942,Z5471,Z1942,Z1942⟩,⟨Z2860,Z6444,Z2860,Z2860⟩,⟨Z3651,(R Z7027 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3988 u72 72),Z7371,(R u65 Z116 65)⟩,⟨Z1286,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1286,Z1286⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5754 u102 102) u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3086,Z6672,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4290,Z7629,(R u79 Z343 79)⟩,⟨Z1490,(R (R Z5024 u76 76) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2521 49),Z5960,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3238 63),Z6791,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4488 u106 106),Z7747,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1813,Z5376,Z1813,Z1813⟩,⟨(R u113 Z2739 113),(R Z6151 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3493,(R Z6896 u44 44),Z3493,Z3493⟩⟩,⟨⟨Z1038,(R (R Z4735 u72 72) u76 76),Z1038,Z1038⟩,⟨(R u104 Z2013 104),Z5496,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2917 49),(R Z6495 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3697,Z7080,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4034 u72 72) u112 112),(R Z7429 u44 44),(R u20 Z160 20)⟩,⟨(R u18 Z1306 18),(R Z4942 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2326,(R (R Z5796 u102 102) u106 106),Z2326,Z2326⟩,⟨(R Z3121 u116 116),(R Z6707 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4324,Z7663,(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5042 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6012 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6824 u44 44),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4588,(R Z7782 u44 44),(R u15 Z727 15)⟩,⟨(R u104 Z1857 104),Z5395,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2778,Z6264,Z2778,Z2778⟩,⟨Z3543,(R Z6968 u116 116),Z3543,Z3543⟩⟩,⟨⟨Z1076,(R Z4786 u72 72),Z1076,Z1076⟩,⟨Z2095,(R Z5547 u112 112),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6528 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3758,(R (R Z7125 u94 94) u116 116),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33581 ok33581)
