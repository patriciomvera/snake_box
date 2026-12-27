import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 7674647266661679644710) (lf 57349)) (node (lf 1564827) (lf 702640714760290320) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 9298023806540972556346) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621357445551800420) (lf 7231754255613330292744) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1188963496839159812) (lf 3359055) (lf 891820483057057840) (lf 1188963496839159812)) (node (lf 12684976269) (lf 131952670539800) (lf 12684976269) (lf 12684976269)) (node (lf 16174948559) (lf 16107110512) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 1098955282677268492) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 882806689014251576) (lf 82209907429036952849072136)) (node (lf 7852236837) (lf 864783497901375516) (lf 7852236837) (lf 7852236837)) (node (lf 5839151175) (lf 81370236190740) (lf 5839151175) (lf 5839151175)) (node (lf 8389615731) (lf 1098959680723877908) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107144219) (lf 12215148598) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 14362673238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 115454224236580) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204359) (lf 3359023) (lf 846770192460939306) (lf 1204359)) (node (lf 6510092321) (lf 837748701971038224) (lf 6510092321) (lf 6510092321)) (node (lf 13960265924) (lf 1080966172667281466) (lf 13960265924) (lf 13960265924)) (node (lf 16846250155) (lf 828737101985251336) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3211609) (lf 111057654333488) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 12214255640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 1135023662652194900) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 9002839847275296391180) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 113260637044803) (lf 7305793462074738245692) (lf 5570207763)) (node (lf 101717107957911) (lf 8855274910680699322396) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967253) (lf 1062930883168428052) (lf 8120967253) (lf 8120967253)) (node (lf 9298289549712696230074) (lf 7453331363877431509012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069837) (lf 105564055797824) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 9297996778346138517550) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 990895278490615868) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 891813885987192868) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 7453376411968333201450) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 7822347307946563190800) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768011) (lf 9298113881832055013440) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175177957) (lf 1062924286098276360) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206980094371930116) (lf 3473761) (lf 1099008059235991600) (lf 1206980094371930116)) (node (lf 1369155862660497424) (lf 981890277923356696) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 64327672045651) (lf 74773166424072) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566565) (lf 945837291111481364) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704458261) (lf 89619862323216) (lf 1098981670956892220) (lf 5704458261)) (node (lf 66524279136281) (lf 927827291588378652) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 129749620613156) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 8707773011286746021908) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638229) (lf 1080977171206242382) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 963865985822670894) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 990900776048754758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 107759119400996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 882806686598234160) (lf 9597689991)) (node (lf 11342758024) (lf 783712100156669976) (lf 11342758024) (lf 11342758024)) (node (lf 113813078204559) (lf 117661971955796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 9002956938666584981512) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3260781) (lf 8117504239017405317170) (lf 11745222795)) (node (lf 3825623077) (lf 1080980466318344216) (lf 3825623077) (lf 3825623077)) (node (lf 134705007206611) (lf 105012756086796) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 7453250299084138692628) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 67623924883483) (lf 95668786888750) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555767837) (lf 107758515421232) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 828753594659684388) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 837748699420622864) (lf 270359) (lf 270359)) (node (lf 614467) (lf 12214599734) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 115455701016658) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 1062970465587003428) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548869) (lf 3309861) (lf 8117414160427787976742) (lf 548869)) (node (lf 1564815) (lf 11275468816) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 12483035194) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 666607514862911496) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454789) (lf 3539279) (lf 990899676335603760) (lf 92918464454789)) (node (lf 12617859212) (lf 837765192095219736) (lf 12617859212) (lf 12617859212)) (node (lf 131955422773392) (lf 8855392031758801862734) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507124990160) (lf 882782497342357516) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 88520417976457) (lf 3375485) (lf 9002902921859335503928) (lf 88520417976457)) (node (lf 11363716799950966112292) (lf 92369446699036) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 118211661586583) (lf 860290892853379092) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 7305712375291212873748) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 16912810108) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 1098983324385181746) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 134148203610148) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335435) (lf 3522863) (lf 936842186350526506) (lf 1335435)) (node (lf 105563922071696) (lf 7896071233846752313360) (lf 105563922071696) (lf 105563922071696)) (node (lf 13960265864) (lf 113262583201856) (lf 13960265864) (lf 13960265864)) (node (lf 68727060930667) (lf 936823494652755976) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3342681) (lf 990906273405468720) (lf 11476787339)) (node (lf 131403384938639) (lf 864793387331960856) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 117655798022230) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 8117504218126684389388) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 92369916657680) (lf 9002893916859104002108) (lf 12013707411)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956272724) (lf 105015708942372) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 70926889558109) (lf 8707709960891962720276) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51131384569869) (lf 14362632278) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559197) (lf 864786794020339758) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 909834883244310596) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 101162049536036) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 828760191729549360) (lf 9463472261)) (node (lf 100616656707719) (lf 8855391997673941401616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 981890278326222912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 8117369107938839773192) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 3162467) (lf 9002839868166017318962) (lf 10537279629)) (node (lf 63225878470707) (lf 1135012667535654936) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 909801897895477256) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 1098959680723779604) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670547) (lf 102265520603160) (lf 9002956971651933814852) (lf 117108525670547)) (node (lf 66524816023577) (lf 9298113862040845713436) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 882796792805621798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 8707800032884510294036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719763613) (lf 117658683899990) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 1135002771931267118) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 936859779543466058) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 108858631045156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 945857082320945200) (lf 11208351879)) (node (lf 32438747488267) (lf 963856087935844376) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 14228062292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 666609713886167052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892968591) (lf 3375473) (lf 8707854092572713254962) (lf 13892968591)) (node (lf 4094058517) (lf 1135024762163740696) (lf 4094058517) (lf 4094058517)) (node (lf 134704470319253) (lf 891789698409218060) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 9002776801278559600660) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 963859940924637212) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 1135007172930797622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839366271999406669852) (lf 114362027737136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056891) (lf 1098969576328445988) (lf 1056891) (lf 1056891))) (node (node (lf 221199) (lf 954842291477086224) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 927841585239539766) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 120953259155548) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 1099008059235991588) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 7453376409769309945894) (lf 155659)) (node (lf 2214830097) (lf 7822203192758487072784) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 927843784262795322) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 7231790284410349322248) (lf 7181262891) (lf 7181262891))) (node (node (lf 756683911430455428) (lf 3260753) (lf 909835981346619440) (lf 756683911430455428)) (node (lf 129754989936780) (lf 954858784151683096) (lf 129754989936780) (lf 129754989936780)) (node (lf 102157552558725185994768402) (lf 113257751511118) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 990868890009862156) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 3359103) (lf 7748569360841078079544) (lf 720655664502898824)) (node (lf 30239992635415) (lf 9297942725255005323292) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 909808494965243924) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 9002812830075578630164) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 131952670539872) (lf 8389107771) (lf 8389107771)) (node (lf 6510321745) (lf 882806688410271800) (lf 6510321745) (lf 6510321745)) (node (lf 1958111) (lf 891810587452260388) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 1098971775351783466) (lf 7158066364012550996100)) (node (lf 352291) (lf 113259361976336) (lf 352291) (lf 352291)) (node (lf 50033081278475) (lf 12885688384) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 1098953083654012936) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624500363) (lf 3178845) (lf 990907372917112880) (lf 13624500363)) (node (lf 1071961176664227982) (lf 981886979388424216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 1080983764853325914) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 81367081975828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 10939924496) (lf 8117504244514963456060) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 113260167282716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 108858027065380) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 7748515297854340235284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 16107462768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 11677925422) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 107764958167108) (lf 1990887) (lf 1990887)) (node (lf 141304157569216) (lf 891816085010481188) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 909824986230177840) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 981863890047156240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 1080969471739166784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7674674271766769500168) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3178857) (lf 8707709977384637136946) (lf 3154255887)) (node (lf 133602945163411) (lf 14630469656) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852433477) (lf 74773770788872) (lf 7852433477) (lf 7852433477)) (node (lf 134706416615636) (lf 7453232284685629177876) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 116558232961156) (lf 548888) (lf 9003074065242245660740) (lf 116558232961156)) (node (lf 12886417590) (lf 1080949679992864796) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 105014769811498) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 990873288862040084) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 131952334995552) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197728441) (lf 102266795671606) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1062960569982378058) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 990906273405468708) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 1098979471933243440) (lf 13356032135)) (node (lf 12550791339) (lf 85769960259608) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 138552827412566) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 8707529812508821061644) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175854093) (lf 3506545) (lf 7231970454783723536440) (lf 26939175854093)) (node (lf 7852154901) (lf 131948912312344) (lf 7852154901) (lf 7852154901)) (node (lf 134704470204565) (lf 990868890211549196) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 882786895388868628) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143619751945) (lf 1134996726765027356) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399583387) (lf 1135009371954053178) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 12818645040) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 1098971775351734308) (lf 1007735) (lf 1007735))) (node (node (lf 778255) (lf 79172890460176) (lf 778255) (lf 778255)) (node (lf 1459212463387459588) (lf 981884780768084022) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911047) (lf 134148204068959) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 891803990382477350) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8707773021182350671910) (lf 1204357)) (node (lf 4362346521) (lf 100065222246416) (lf 4362346521) (lf 4362346521)) (node (lf 14027382981) (lf 963872581281824826) (lf 14027382981) (lf 14027382981)) (node (lf 15906726059) (lf 8707529810309797806088) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3195219) (lf 1062958370958917680) (lf 5033271307)) (node (lf 26941189316623) (lf 95665565057048) (lf 26941189316623) (lf 26941189316623)) (node (lf 120410953392339) (lf 963886874932985940) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 7231925394598193938444) (lf 7986896947) (lf 7986896947))) (node (node (lf 936836693155233928) (lf 3506559) (lf 9002956965054864048184) (lf 936836693155233928)) (node (lf 93696104730989123407855654) (lf 7084387479601361141788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 990896931314827284) (lf 5839167513) (lf 5839167513)) (node (lf 16846315707) (lf 8707691946493453205524) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 12886237248) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 819750796135940142) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1098983324787834936) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1062947375842476068) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 7453313361573549899818) (lf 2483101701)) (node (lf 1466531) (lf 9664462864) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 927847084408291392) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 846751500763267080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3318163) (lf 1062970465587003440) (lf 15944059559941)) (node (lf 62125695688721) (lf 12885426200) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933445) (lf 1135039055815180400) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867093) (lf 882786895388770324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 981874338628845584) (lf 8117513251714218213436) (lf 1220629)) (node (lf 4362543159) (lf 10469769244) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 120952655151140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 9002893894868871446548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186381) (lf 1597560) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 8855392014166615818286) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1098986069003329604) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 990895278289027108) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 97863514603568) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1080943083460100112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 13825212494) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 8707745983091911983112) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 3342697) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 1089971177395601554) (lf 16912449560) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995510293) (lf 666609717040283660) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 9002758786880050085908) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 10939531288) (lf 9003002008747719229510) (lf 3691192343)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 105015708942384) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 1098959680724336660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939724) (lf 702640708586242064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 7822284278442500816950) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 114356189388880) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 115455700910116) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 990895278289027120) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 105564391079960) (lf 15772115115) (lf 15772115115)) (node (lf 1513271053890756686) (lf 138553095848026) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225344864161882050265136) (lf 882782497342259212) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44533509398541) (lf 3277173) (lf 9002857885863061717048) (lf 44533509398541)) (node (lf 3825508373) (lf 1135039055815114776) (lf 3825508373) (lf 3825508373)) (node (lf 1098995421161226388) (lf 1098983321835044876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658034793) (lf 945837291111579668) (lf 8658034793) (lf 8658034793))) (node (node (lf 84626873552489231146975240) (lf 11275624544) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 105564391538752) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944788) (lf 134153237332016) (lf 138553297944788) (lf 138553297944788)) (node (lf 909407) (lf 107756703318052) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 7600761199080276983824) (lf 1319055) (lf 1319055)) (node (lf 15369674949) (lf 1135007169977974838) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 630578717843881992) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 91266444820518) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 9002812839971183280166) (lf 90117)) (node (lf 1826971) (lf 9297861653864642740240) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 113262180548666) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311524) (lf 8117197971152999383048) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 92918464454791) (lf 3408207) (lf 909834881834975280) (lf 92918464454791)) (node (lf 15906349227) (lf 11275272216) (lf 15906349227) (lf 15906349227)) (node (lf 14027448465) (lf 138554572243056) (lf 14027448465) (lf 14027448465)) (node (lf 141303419347153) (lf 801717702841729036) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 79724190736521) (lf 3449251) (lf 9002893914660080746552) (lf 79724190736521)) (node (lf 7852236821) (lf 11275567132) (lf 7852236821) (lf 7852236821)) (node (lf 7986667591) (lf 860285395295158292) (lf 7986667591) (lf 7986667591)) (node (lf 8389615723) (lf 6789203541226405904404) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959644179) (lf 927841589735833654) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 1376352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 882803389875388466) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 120952453464100) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335431) (lf 3408175) (lf 882798990016774186) (lf 1335431)) (node (lf 10805813393) (lf 837748703581650960) (lf 10805813393) (lf 10805813393)) (node (lf 114362498449544) (lf 1135009369001033786) (lf 114362498449544) (lf 114362498449544)) (node (lf 15772246187) (lf 846751500763168776) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3227993) (lf 1062960569982206000) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 100062001020952) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133604958691475) (lf 1080980466855444564) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 7674692288364302270476) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 10939531331) (lf 7748515319844572790844) (lf 5570453523)) (node (lf 135802102669491) (lf 837755300651417628) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510256153) (lf 1098983322371915796) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 7674692292762348781588) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1080969474624847936) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 7822284274044454305838) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 105015977771068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 936849882931986468) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7674755355251759988778) (lf 2483200005)) (node (lf 100617059377319) (lf 927820696129224720) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 963875879816708160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980517101) (lf 1098953083654111240) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3490145) (lf 6936804531906789441586) (lf 9731940491)) (node (lf 1466419) (lf 105559559241752) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 846751503112175624) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 990873288056274964) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946329093) (lf 1134996725959720976) (lf 9002947964452679057476) (lf 1946329093)) (node (lf 4362543129) (lf 8855364982673246896156) (lf 4362543129) (lf 4362543129)) (node (lf 138003407855819) (lf 134153237332004) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 9002920916466635718676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 1135020366734786638) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 981880382721572910) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 108858631249990) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 1062957271447273508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 891813885987192880) (lf 10134560903)) (node (lf 101166412513416) (lf 837755296490422296) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532717199) (lf 119860995244116) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 9003001974662858768392) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3309933) (lf 936846586007912498) (lf 13892706443)) (node (lf 3825623061) (lf 117654187327512) (lf 3825623061) (lf 3825623061)) (node (lf 121510330785941) (lf 860285394758287372) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 7674611227969055965204) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 864780749122306076) (lf 9003074072938827055186) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 864791195288076342) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057693) (lf 108858027065392) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 846767993437601828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270351) (lf 864770297587499024) (lf 270351) (lf 270351)) (node (lf 680003) (lf 131953610063926) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1062964968028889170) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 1098999263142838308) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3326245) (lf 9002857875967457067046) (lf 90119)) (node (lf 8191210140627507527822) (lf 1080956279210246160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 131953878499386) (lf 14430101703) (lf 14430101703)) (node (lf 8255283307) (lf 6567707497755597504520) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731907717) (lf 3178833) (lf 107759119401008) (lf 9731907717)) (node (lf 15839232170) (lf 864786790262095896) (lf 15839232170) (lf 15839232170)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 891789696731316236) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697043081) (lf 3391869) (lf 7674755362948341383224) (lf 114908697043081)) (node (lf 11363716799950966112276) (lf 1134999475544096796) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1108007568553951430) (lf 882810540257738772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332411) (lf 7674647256766074994708) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361555) (lf 100066497855542) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 116559507619924) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 860290895269298232) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 828760191729549348) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3211569) (lf 990885382684278826) (lf 1597579)) (node (lf 1335331) (lf 864770299735310352) (lf 1335331) (lf 1335331)) (node (lf 13960249480) (lf 116561118134336) (lf 13960249480) (lf 13960249480)) (node (lf 68727060930661) (lf 990866690986508296) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3359067) (lf 114356189265968) (lf 13624270987)) (node (lf 855780147877691534) (lf 12482723864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 1135024762163822678) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 9003074034455920082956) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 819744752043212816) (lf 7674737350748855124028) (lf 14161191059)) (node (lf 135801968418983) (lf 864776896805077020) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054145634328) (lf 105015977410596) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329366109) (lf 9002857866071852417044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 14631067738) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 9298023799943902789678) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 936856481008582724) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 1062950674377408548) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 846774590507466800) (lf 10000343173)) (node (lf 127005875314855) (lf 963849491537641488) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 1080969471202164800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 8707664918298619166728) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246853) (lf 3228003) (lf 7231970451485188653106) (lf 10537246853)) (node (lf 92487031319406406267060242) (lf 13825064984) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241820741) (lf 936823495659749384) (lf 6241820741) (lf 6241820741)) (node (lf 1135041812513980628) (lf 747678905225494548) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670533) (lf 105564055535640) (lf 9003002007648207601732) (lf 117108525670533)) (node (lf 106115288719529) (lf 963856088607408156) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 91266445205542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 9002947938064399990804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386137229) (lf 117660831383638) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288176160) (lf 1080959576134516782) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258149) (lf 990902975072010314) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1062958370958917668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 990893079265738800) (lf 13355835527)) (node (lf 58827831894059) (lf 981870486713761816) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125265038) (lf 138552693194836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 6567707499954620760076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 9003001997752602951730) (lf 7600842263877932630150)) (node (lf 7852236851) (lf 119853210615832) (lf 7852236851) (lf 7852236851)) (node (lf 134705007206597) (lf 909804096918732812) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 801722100888240148) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 981874339434151964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 864793394311331898) (lf 103916399648939) (lf 103916399648939)) (node (lf 105181121531399715726983196) (lf 114355585286192) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056887) (lf 93461709930532) (lf 1056887) (lf 1056887))) (node (node (lf 778267) (lf 963849490866044944) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 954863183003811894) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1062970465587028060) (lf 7986798663) (lf 7986798663)) (node (lf 3473689) (lf 7231889380094826070054) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 7674737338654227218470) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 7895990169053459496976) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 954865382027067450) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 7305577260705321746440) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3293521) (lf 936857579513495600) (lf 1138699)) (node (lf 15839232140) (lf 963865983540641816) (lf 15839232140) (lf 15839232140)) (node (lf 102158438002440724053245970) (lf 1135020364117311566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 76972793659404) (lf 7852679251) (lf 7852679251))) (node (node (lf 7674566190327676371080) (lf 3383707) (lf 8117504242315940200504) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 100066027552796) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 936830092729516052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 6936804515414115024916) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 102265520914490) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 11275272288) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223393) (lf 936853738202202168) (lf 6510223393) (lf 6510223393)) (node (lf 1958079) (lf 936846584397053988) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3391797) (lf 6936777505910978658346) (lf 1089541)) (node (lf 417827) (lf 116557896908816) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 131954281152576) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868458) (lf 765686706665242632) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 1062964968028782640) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 102261024309272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 131949449314400) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 801722100888141844) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 927831143100301328) (lf 936852083566051388) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 116558702215196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 111057050353700) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 8117450179329202356244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 983075) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 927837187193028654) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 107759119622212) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 909830483788398628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 936846584397054000) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 1080943082923098128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 9298239982621621616704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 9002839845076273135624) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3211625) (lf 9002857882564526833714) (lf 5301739535)) (node (lf 133603213598867) (lf 786456) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704818709) (lf 1062924286098661384) (lf 5704818709) (lf 5704818709)) (node (lf 1135041812513980628) (lf 7674593213570546450452) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 1597464) (lf 7674755370644922777670) (lf 954848892909928580)) (node (lf 12416630952) (lf 85769960816668) (lf 12416630952) (lf 12416630952)) (node (lf 53332555817045) (lf 93465468461098) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 8707854076080038838292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6936696433977169445004) (lf 10939727968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118368) (lf 837769592691966006) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 1098989372571549770) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 114356189265956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 882808885621522480) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 1134992876326060056) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412305) (lf 14630518874) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 9002677717688710758412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 3539313) (lf 7674692312553558081592) (lf 26939175854089)) (node (lf 4094107685) (lf 8053850136) (lf 4094107685) (lf 4094107685)) (node (lf 1098999269653364932) (lf 105012756545548) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147497) (lf 891794094777827348) (lf 8121147497) (lf 8121147497))) (node (node (lf 1677893641) (lf 95668787241006) (lf 1677893641) (lf 1677893641)) (node (lf 138001394393259) (lf 12886278208) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 6980100144) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 97859890708516) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 1134986279256260624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 100063611977782) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 1099008064269221996) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 909818389160394790) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 8707800042780114944038) (lf 1335429)) (node (lf 6509830169) (lf 819734303461523472) (lf 6509830169) (lf 6509830169)) (node (lf 13356277897) (lf 963872582892437562) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3227987) (lf 1098987168514752560) (lf 2885804043)) (node (lf 25841409253391) (lf 1135002771930857496) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092925651) (lf 963886876543598676) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 8707664920497642422284) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155217544) (lf 3539327) (lf 990893080071340088) (lf 936836693155217544)) (node (lf 93696104730989123407855638) (lf 102265050841116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967255) (lf 990873288258060308) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 9002839851673342902292) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 13087801408) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 819750797746552878) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 882808887433527356) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 1098976173398310948) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 9002857878166480322602) (lf 4630585349)) (node (lf 1315106069256880132) (lf 131951059927056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 954868680561950784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 882780298319101960) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206973497100812292) (lf 3375457) (lf 1098999263142838320) (lf 1206973497100812292)) (node (lf 62126769446929) (lf 927847081589604376) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433491) (lf 630578720997998600) (lf 7852433491) (lf 7852433491)) (node (lf 8389599349) (lf 891794094777729044) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946329107) (lf 89619862126608) (lf 9002956967253887303740) (lf 1946329107)) (node (lf 3825655833) (lf 131951865233436) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 12818645028) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 7453376399873705295892) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 16912769148) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 954858786567913518) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 909835982755938374) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 103361072824356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 1062947375842476080) (lf 4764803079)) (node (lf 101716168335497) (lf 9298239956233342550032) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967751) (lf 131955220676686) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 9002902895471056437256) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 3178861) (lf 8117459203021131530290) (lf 9731956871)) (node (lf 1089973376418857106) (lf 113256140750872) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045589) (lf 105012755988492) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 765693303735009300) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 131952334995480) (lf 9003074066341757288518) (lf 5838675991)) (node (lf 33539064487979) (lf 1134992876326813724) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 105015977410608) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 9003074038853966594068) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414155484147122316) (lf 92368640606224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231119008) (lf 8855301946572114755638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 1062963868517261392) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 1062964968028782628) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188959098322862084) (lf 3260747) (lf 103361072824368) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 1376280) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513262256791076880) (lf 16107044960) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 111225898279995991998988336) (lf 936825693676011532) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44533509398537) (lf 3342709) (lf 7674728341350577111096) (lf 44533509398537)) (node (lf 7852204069) (lf 138546787581976) (lf 7852204069) (lf 7852204069)) (node (lf 9003002017000365523092) (lf 105013292859412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121032761) (lf 990873288056373268) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 11275624568) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 1135012670488936512) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510666338460) (lf 134148203995184) (lf 121510666338460) (lf 121510666338460)) (node (lf 115457138689183988937637950) (lf 108856349163556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 7822122127965194256400) (lf 1564833) (lf 1564833)) (node (lf 14295801989) (lf 105565599039546) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 6567671468958578475016) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473695) (lf 1062940778772693030) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 7231952430489609371686) (lf 155653)) (node (lf 1237135) (lf 783718703803252752) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 116560715481146) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098150) (lf 9002641686692668473352) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 9731907719) (lf 3457359) (lf 936856480001851440) (lf 9731907719)) (node (lf 15906201741) (lf 138549740404760) (lf 15906201741) (lf 15906201741)) (node (lf 132505178595473) (lf 16912449656) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 828739301008605196) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697059469) (lf 3187075) (lf 7453376419664914595896) (lf 114908697059469)) (node (lf 7852040213) (lf 92369446502428) (lf 7852040213) (lf 7852040213)) (node (lf 5839052823) (lf 801722103908155412) (lf 5839052823) (lf 5839052823)) (node (lf 8389615707) (lf 6936777493816350752788) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127827) (lf 963870386754863158) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 16107503728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 936846585403932722) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 6979715108) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597575) (lf 3440943) (lf 891806189405732906) (lf 1597575)) (node (lf 12953329821) (lf 105562780467216) (lf 12953329821) (lf 12953329821)) (node (lf 114362498449544) (lf 1080966173204283450) (lf 114362498449544) (lf 114362498449544)) (node (lf 9224444023324234301610) (lf 882780298319003656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3277145) (lf 1098989367538040880) (lf 11476770955)) (node (lf 96218744414351) (lf 1080963973643681816) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 981902372954128470) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 9002857861673805905932) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 89619861536784) (lf 8117450201319434911804) (lf 10134659219)) (node (lf 101717107859607) (lf 9297996768450533867548) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120868889) (lf 105014769303588) (lf 8120868889) (lf 8120868889)) (node (lf 68727732084829) (lf 8117414150532183326740) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237020685) (lf 1135012670153392192) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 7896071250339426730030) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 1062952873400983612) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 945857082320945188) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8707773023381373927466) (lf 4630683653)) (node (lf 96218610196615) (lf 9298086833846011674640) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 8855401031261475225664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980484325) (lf 7305712368694143107080) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246859) (lf 3514795) (lf 7674674294856513683506) (lf 10537246859)) (node (lf 3959873587) (lf 1080969471201902616) (lf 3959873587) (lf 3959873587)) (node (lf 64327135158341) (lf 882780300131205128) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 81370840072212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5704491029) (lf 89620666875928) (lf 8117513256112264724548) (lf 5704491029)) (node (lf 8120705081) (lf 954848889352650780) (lf 8120705081) (lf 8120705081)) (node (lf 120410684874907) (lf 134148203995172) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180221) (lf 8117504222524730900500) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 116559172075604) (lf 103914654638221) (lf 103914654638221)) (node (lf 96716463925156082222497824) (lf 1080959575597514798) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315726437) (lf 1062958370959122502) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1098986069003108388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 909828284765110320) (lf 11208302727)) (node (lf 12349415560) (lf 864776894657298456) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092566125297862) (lf 14227865684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 9003074032256896827400) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 3342701) (lf 9002947954557074407474) (lf 11745222791)) (node (lf 7852204083) (lf 1080981565829988376) (lf 7852204083) (lf 7852204083)) (node (lf 134704470319301) (lf 801717705861644300) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 8117333085738890510356) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 10940022812) (lf 1098999263142936668) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 12215189558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 111063492804656) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 91266444738596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778273) (lf 9663873040) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 12214796342) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1098993770618060882) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 129749620686884) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 882796793409601574) (lf 155655)) (node (lf 1318945) (lf 92368641392656) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 12483231802) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 6789068426640514777096) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520453) (lf 3211601) (lf 1062957271447273520) (lf 11342520453)) (node (lf 15839084684) (lf 11677319192) (lf 15839084684) (lf 15839084684)) (node (lf 63227757748243) (lf 963883576398102606) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663541456) (lf 936825693676109836) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114909770817677) (lf 3416479) (lf 8707773031077955321912) (lf 114909770817677)) (node (lf 11363716799950965997588) (lf 783712103512260636) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 999917328870719638) (lf 882786897200971796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 801722104512135188) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 116559507816532) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 846777891391242296) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 846774590507466788) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3244337) (lf 93465468076074) (lf 1335443)) (node (lf 303139) (lf 864770301345923088) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 117660629778496) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 74773770305544) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3391835) (lf 1062963868517138480) (lf 11476885643)) (node (lf 1071961176664260774) (lf 927843783054671896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 1080981566367072342) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 747678904554389524) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 837759150552727568) (lf 8117459208518689669180) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 864776898415689756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956272664) (lf 107764957872164) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 68727329366077) (lf 7305793440084505690132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 1335392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 113261375242286) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 1098979471933243428) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 882803388063301680) (lf 13221568645)) (node (lf 100617059360903) (lf 8855401004873196158992) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 105561170116672) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 9002812823478508863496) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3309923) (lf 7674692309255023198258) (lf 702640716170477700)) (node (lf 102816619585683) (lf 14227767320) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852499029) (lf 945830694914506760) (lf 7852499029) (lf 7852499029)) (node (lf 138554908754148) (lf 6936723450620822208532) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 286744) (lf 1062957271447568452) (lf 85771907383428)) (node (lf 105565532897448) (lf 963856090218020892) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956933029609626) (lf 882798991828877354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 8117513229723985657876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 119857706958938) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268019740704) (lf 9298239972726016966702) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852630117) (lf 111063493050442) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1098987168514752548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 101162049536048) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 85768349646872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 14362083414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 7231790286609372577804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 3457393) (lf 1098976173398753330) (lf 1187857)) (node (lf 3422855189) (lf 119854821228568) (lf 3422855189) (lf 3422855189)) (node (lf 121510330671253) (lf 936825694683004940) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 828743699055116308) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 89620667432988) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 12483625018) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 120959097602096) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056879) (lf 801734195516096548) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 79171279847440) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 954863184614424630) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 129749620686943) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 846767993437683750) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 8707755006783841157158) (lf 1106053)) (node (lf 6509830173) (lf 783705506442493968) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 954865383637680186) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 7453151213295266594824) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812045835) (lf 3342673) (lf 990900775847247920) (lf 1812045835)) (node (lf 1433647) (lf 95663954444312) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1080977168320561230) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 1062926485121531916) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 3408255) (lf 8707800052675719594040) (lf 936828446616682632)) (node (lf 65424633159703) (lf 819740900531290140) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 945860935041040404) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 7674674278363839266836) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 131952670605424) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095471648) (lf 105015709335608) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 990889780730806308) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7674647268860702900266) (lf 872488965)) (node (lf 1368227) (lf 117657408552976) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 12885884992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 801715503818473480) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155085) (lf 3277149) (lf 1098993765584617520) (lf 1155085)) (node (lf 35737416622097) (lf 1080966172666970136) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 1135039055815114848) (lf 1744981) (lf 1744981)) (node (lf 8389566579) (lf 828743699055018004) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161436819) (lf 954852740864573456) (lf 8707800054874742849596) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 117658213859356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 114355585286180) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419772) (lf 882786897804951572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 1335416) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 927837188803641390) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1062957271447494724) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 936852081955274788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3473729) (lf 945853783786012720) (lf 882786900221427845)) (node (lf 8486285992611741450374) (lf 79172891050000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 1135012667536113728) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 7674692286165279014920) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3228009) (lf 882803390479368242) (lf 3154239499)) (node (lf 837769598262853778) (lf 16107044888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852433429) (lf 1098953083654496264) (lf 7852433429) (lf 7852433429)) (node (lf 138554908639444) (lf 8117315071340380995604) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 116558702747780) (lf 117658683621400) (lf 8707773038774536716358) (lf 116558702747780)) (node (lf 105565532897448) (lf 1134992876326617116) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057755) (lf 1062942977796333610) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 9003001981259928535060) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117288054694580748428) (lf 138549404860512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151800) (lf 837769594302578742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 945870277333106768) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1062963868517138468) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3162443) (lf 909830483788398640) (lf 1122313)) (node (lf 15772016811) (lf 95668786282520) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434513) (lf 131956025983066) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 76969035464716) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 26939175837705) (lf 3424627) (lf 8117414170323392626744) (lf 26939175837705)) (node (lf 4094107669) (lf 138546787385368) (lf 4094107669) (lf 4094107669)) (node (lf 990909030104334484) (lf 76972794044428) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131113) (lf 909808493555744788) (lf 8121131113) (lf 8121131113))) (node (node (lf 3825410069) (lf 105564391891008) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393243) (lf 105564391342144) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 129755190755376) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 101158828245028) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 7084252365015470014480) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 1135007169977778230) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 936839987327270950) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 9003074048749571244070) (lf 1597573)) (node (lf 4362346513) (lf 819734305072136208) (lf 4362346513) (lf 4362346513)) (node (lf 14027382921) (lf 981886979791339578) (lf 14027382921) (lf 14027382921)) (node (lf 16040943787) (lf 74770012209160) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3277139) (lf 936859778536783920) (lf 2885902347)) (node (lf 61026049810471) (lf 837769590141796376) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 981901273442500692) (lf 118211795902611) (lf 118211795902611)) (node (lf 111830139851395719213236274) (lf 9002812825677532119052) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1204243) (lf 11275624515) (lf 8707854095871248138296) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 7822257242551085383708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 105013293416468) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 7231970434992514236436) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 927847087293972544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 837765194645454894) (lf 12953559227) (lf 12953559227)) (node (lf 876647) (lf 891816086688284732) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 846777889042399268) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 7305793452179133595690) (lf 1409392645)) (node (lf 1368103) (lf 9664659472) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 8855392024062220468288) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 936823494652854280) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094371930122) (lf 3408225) (lf 129749620686896) (lf 1206980094371930122)) (node (lf 1369129474381430800) (lf 954868679756480536) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5704933397) (lf 666607518017028104) (lf 5704933397) (lf 5704933397)) (node (lf 8121131109) (lf 909808493555646484) (lf 8121131109) (lf 8121131109))) (node (node (lf 46731190509587) (lf 107212048171024) (lf 9003002003250161090620) (lf 46731190509587)) (node (lf 8120639543) (lf 10469965852) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 6980100132) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 8707754996888236507156) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730843) (lf 981897979403911246) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 963865984212058158) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 936857580520210502) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1062952873400696868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 1098976173398310960) (lf 2617434119)) (node (lf 101166412513416) (lf 1134986279257047056) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858267791) (lf 13825409102) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 9002920909869565952008) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 3195245) (lf 9002902918560800620594) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 113257751363608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 76972189581324) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 6567806583544469602324) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 10939727896) (lf 9003002014245277368400) (lf 3691175955)) (node (lf 32439015923739) (lf 864786797241565230) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 103360468844592) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 91262686642212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615890572) (lf 783705503086870544) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 864791192066850870) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 990907379560972370) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 1098993765584617508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188963496369373188) (lf 3293515) (lf 1062952873400696880) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 116559507521560) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716473473078771728) (lf 983136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991730552880) (lf 76972793561100) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 7748515317645549535288) (lf 82209907356971112272592904)) (node (lf 7852204053) (lf 783718704608559132) (lf 7852204053) (lf 7852204053)) (node (lf 1098999269653250196) (lf 81370236092436) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113643749955258445950943288) (lf 81370840170516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378259) (lf 11678277678) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 13825802318) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944732) (lf 860290894866645042) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 111055640854564) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 702640713149677584) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044900) (lf 6789032397843495747592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 6936777503711955402790) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 7231970444888118886438) (lf 286725)) (node (lf 1564823) (lf 864783497096069136) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 117660227125306) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098148) (lf 666607514057605128) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11342520455) (lf 3490127) (lf 945863679390810160) (lf 11342520455)) (node (lf 15906349197) (lf 819750793317302296) (lf 15906349197) (lf 15906349197)) (node (lf 16174948497) (lf 954876377143345230) (lf 16174948497) (lf 16174948497)) (node (lf 140753663541484) (lf 846753699786522636) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 114908697059465) (lf 3219847) (lf 8707755016679445807160) (lf 114908697059465)) (node (lf 11363464596172407341076) (lf 1080956280015552540) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 135804116164807) (lf 828743701672427540) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 7231925398996240449556) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644171) (lf 100066497658934) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 1376376) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 105015306682418) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 129749620228132) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 3506479) (lf 909820588183650346) (lf 1204363)) (node (lf 12953329809) (lf 7822284257551779889168) (lf 12953329809) (lf 12953329809)) (node (lf 13289160840) (lf 1135009369001230394) (lf 13289160840) (lf 13289160840)) (node (lf 1941613) (lf 891787497707962376) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3293529) (lf 945870276460675120) (lf 13624254603)) (node (lf 131403384971431) (lf 100063611633688) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 1080981565830070358) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 9002893890470824935436) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 734172510832263184) (lf 8707746011679214305340) (lf 10403094675)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967193) (lf 12818186276) (lf 8120967193) (lf 8120967193)) (node (lf 68727732019293) (lf 846758100785922068) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569877) (lf 13825761358) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 864786792409727022) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 990893079265738788) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 8707800044979138199594) (lf 4630814725)) (node (lf 127005338443943) (lf 954842292282884112) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 963875881427320896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 7748434226463977652232) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940485) (lf 3539297) (lf 8707691962986127622194) (lf 9731940485)) (node (lf 3959840787) (lf 105561169854488) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 891787499385962504) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 1062930883167944724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980732527781374738436) (lf 100066497314840) (lf 8707809066472044118084) (lf 83418980732527781374738436)) (node (lf 8120639513) (lf 954848890963263516) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 860288695038050342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 936830093333495828) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682637) (lf 117658683703382) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241712) (lf 95665565466670) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 1098987168514957382) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 990900775847247908) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 936849882931986480) (lf 13355786375)) (node (lf 1400875) (lf 10469212184) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 131955623329876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 666609713080860684) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 3285391) (lf 990889781536456754) (lf 13892706439)) (node (lf 4094058533) (lf 117655797940248) (lf 4094058533) (lf 4094058533)) (node (lf 117112149942421) (lf 882782499154460684) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 8707628896098669903892) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 1099008059235991656) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 100066833399862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 114354578513968) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 1062940778772611108) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221207) (lf 927820693310210064) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 138550679928886) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 120959097700444) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 134148204068900) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286727) (lf 3211559) (lf 9002893904764476096550) (lf 286727)) (node (lf 2214830105) (lf 95667175669776) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 138550948364346) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 6936642379230459625480) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342585993) (lf 3244369) (lf 1098986069003108400) (lf 11342585993)) (node (lf 129754989936780) (lf 927837185984806936) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438020456222141603906) (lf 981897974907617358) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663525072) (lf 945832893065068556) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 114909770817673) (lf 3539325) (lf 9002920936257845018680) (lf 114909770817673)) (node (lf 1499191) (lf 783712105122873372) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 891794096455729172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 8707664924895688933396) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 12483584058) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 117659019247702) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 882810542673657912) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 882803388063301668) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3162419) (lf 1062942977795948586) (lf 1597587)) (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 58829979639883) (lf 119859653066816) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 1062924286098178056) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3490139) (lf 1098992666072973360) (lf 13624369291)) (node (lf 1071961176664260750) (lf 963872580610506776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 1135024762164019286) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 765693303332306964) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 9002902924058358759484) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9298023790048298139676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 107758515421220) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 7453367392674450538516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 1597536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 11677728814) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 990899676537126980) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 882808885621522468) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 891810587452260400) (lf 10000375941)) (node (lf 127005875364007) (lf 963849493148254224) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 1135012667535917120) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 7231952413996934955016) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3342691) (lf 8117414167024857743410) (lf 1171471)) (node (lf 133603213631667) (lf 14362001432) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820693) (lf 990866691188293640) (lf 6241820693) (lf 6241820693)) (node (lf 138554908754132) (lf 7231871355800711905300) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 116558702747794) (lf 1335320) (lf 1098986069003403332) (lf 116558702747794)) (node (lf 105565532897448) (lf 981870487116922908) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956382669815962) (lf 936842187357421610) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 9002956945263654748180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 1135026963804553306) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 1135002771931463726) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 111057654505546) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 1098989367538040868) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 1062950674377408560) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 1080949679992307736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 14362280022) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 7674512144379207122956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9346855575561) (lf 3482023) (lf 9003074055346641010738) (lf 9346855575561)) (node (lf 7852154917) (lf 1135026961187029016) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206549) (lf 945832893937762316) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577650871) (lf 846758097833033748) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910025) (lf 89620667629596) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393267) (lf 102265856655418) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492372788973043740) (lf 120952655151152) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056863) (lf 846770192460890148) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 1080943082922508304) (lf 778263) (lf 778263)) (node (lf 1459221260487139394) (lf 963870382258569270) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6912794663) (lf 134153237332072) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 882796790993518630) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 7674755353052736733222) (lf 1138821)) (node (lf 2214797329) (lf 783705508053106704) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 9298113878533520130106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 7748299118475156291592) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3162451) (lf 108858631045168) (lf 2885787659)) (node (lf 26941189349415) (lf 1080959575597105176) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222074355730) (lf 9298239990318203011150) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896979) (lf 1098955282677366796) (lf 7986896979) (lf 7986896979))) (node (node (lf 936836693155233932) (lf 3441023) (lf 9002947957855609290808) (lf 936836693155233932)) (node (lf 93694038668630720082395158) (lf 819740902141902876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120885333) (lf 945837291984273428) (lf 8120885333) (lf 8120885333)) (node (lf 16846315739) (lf 828743702276407316) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 102265521111098) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 138549740404856) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 101162049855544) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 97863514603556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 9002812842170206535722) (lf 1409359877)) (node (lf 1400995) (lf 119856431841296) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 138551351017536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868452) (lf 828737101985349640) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 15944059559947) (lf 3342685) (lf 120953259130928) (lf 15944059559947)) (node (lf 62126769446959) (lf 102262634922008) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820755) (lf 138546787582048) (lf 6241820755) (lf 6241820755)) (node (lf 7852679253) (lf 846758097832935444) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 963859940119330832) (lf 9002947960054632546364) (lf 7748434236364146507923)) (node (lf 1515577) (lf 119857237147676) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 115455096930340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 8707745989688981749780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 983107) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 954858784957300782) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1098986074036666436) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 945859281344233508) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3506497) (lf 990889780730806320) (lf 1105927)) (node (lf 8486322021408760414342) (lf 1134986279256850448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967755) (lf 119860592590926) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 8117414143935113560072) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 3309929) (lf 8707746006181656166450) (lf 5301985295)) (node (lf 1089973376620322978) (lf 983064) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045637) (lf 860268902083624972) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 8707610881700160389140) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 117660831105048) (lf 8707800060372300988486) (lf 1237015)) (node (lf 12886417576) (lf 1080949680529866780) (lf 12886417576) (lf 12886417576)) (node (lf 53332555816989) (lf 1098983323848310826) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 1062930883168501780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939732) (lf 131952335061104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 105565330604086) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 990906273606893648) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 1098992666072973348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3195211) (lf 936852081955274800) (lf 13745036271623)) (node (lf 12550758539) (lf 102265856147480) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 14630715482) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184944) (lf 801717702841630732) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 44531361882121) (lf 3195253) (lf 846777891995222072) (lf 44531361882121)) (node (lf 7852236857) (lf 131949449314328) (lf 7852236857) (lf 7852236857)) (node (lf 1098999269653364884) (lf 1062926485121916940) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131065) (lf 936830091722620948) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410057) (lf 1376419) (lf 3825410057) (lf 3825410057)) (node (lf 102816351084699) (lf 1080969474960392256) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 129749620613168) (lf 139103053717661) (lf 139103053717661)) (node (lf 974943) (lf 103358119936036) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 85771570872336) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 1080963974181027894) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 630578717038575624) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 990883183661023270) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 828755793683021866) (lf 1138823)) (node (lf 6509830161) (lf 102264245534736) (lf 6509830161) (lf 6509830161)) (node (lf 14027366537) (lf 981886981401952314) (lf 14027366537) (lf 14027366537)) (node (lf 16846250187) (lf 801715503818375176) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3178841) (lf 990902974870536240) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 864791188308672536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 1080980466318442580) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 7674674273965792755724) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 105564055560256) (lf 9003074058645175894072) (lf 3422724115)) (node (lf 101717107957927) (lf 837755299040804892) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120885273) (lf 81370840555540) (lf 8120885273) (lf 8120885273)) (node (lf 16846119099) (lf 7305757411287486660628) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 981890282822516800) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 837765196256067630) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 936852082962071612) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 882806686598234148) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 7453367404769078444074) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 138548129792016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439435) (lf 954868682172563520) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 990866690986606600) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206980094170578948) (lf 3440993) (lf 134148204068912) (lf 1206980094170578948)) (node (lf 1369155863667154990) (lf 963875879145439256) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 51132995625029) (lf 74773166325768) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 936830091722522644) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946361877) (lf 1080953530431176720) (lf 1062952873401057340) (lf 1946361877)) (node (lf 35737953558553) (lf 138548935098396) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 129755190755364) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 9002902902068126203924) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 113260637192270) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 8855401021365870575662) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 945864779774967878) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 1098981670956531748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 846777889042399280) (lf 4765048839)) (node (lf 12349415590) (lf 92369445945368) (lf 12349415590) (lf 12349415590)) (node (lf 131405532717255) (lf 138552290541646) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 8117504215927661133832) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 3244397) (lf 9002920932959310135346) (lf 13892722831)) (node (lf 4094107699) (lf 116554675683352) (lf 4094107699) (lf 4094107699)) (node (lf 121510330785989) (lf 765688908842614796) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986896983) (lf 6936741465019331723284) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838921751) (lf 819744752848519196) (lf 9003074071839315427408) (lf 5838921751)) (node (lf 67623924949035) (lf 1080959579355742254) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 107756703440944) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 801731996492808228) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270363) (lf 819734300642705424) (lf 270363) (lf 270363)) (node (lf 581699) (lf 117659958689846) (lf 581699) (lf 581699)) (node (lf 134156258156740) (lf 990907373118521426) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490065) (lf 120953259130916) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188963496839159814) (lf 3342667) (lf 1098981670956531760) (lf 1188963496839159814)) (node (lf 8633913991695749628042) (lf 11275075608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 16912449632) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225898279994892218925104) (lf 1062926485121433612) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 8117450199120411656248) (lf 82209907429036952849072140)) (node (lf 4093943829) (lf 837761900137103388) (lf 4093943829) (lf 4093943829)) (node (lf 1761367) (lf 747678908379611156) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1062930883168043028) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 107214061436974) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 14228455508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297895580) (lf 846774592856358962) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105591) (lf 114354578391076) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 8855139796094808195088) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 864793391090106426) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 6936606350433440595976) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 7231925408891845099558) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p33840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfa94cc5250a42145c57152978caa194c2e04901917e240c48052959e7212f48a452939eaa452c2639160a5231dfc3c3875c895f1abc257528f831a03140e9528d8f56190c3af528b8b1a1bac2088510a2773cac89d84c722514a268478f01098e42d2257c135095d0e061de8380903f213440f5287825612c2942c02101214a0e3c086130ec5095e0328256a50317dc2f98794a4ff09c41bf4ba985722ea293ec3eb025612ba93dc715070147fe3d591fea4f31eb41eb527787d612ba93ac5e700b6180c03e927391ae1f2e45c87caa377426c852844f215d20868dd8820a4e3034415046998bda1a6418985a304821f144674383877a0e0a937c3bd0e2a0e0a936c7970d761cda935c2230192045a158c3c1056149a61dd822507a5499e2e486028cc30ab432ec6610cba17021f8c3dd07e14996118809704dd498e215842708b6105a930c33b067a2b5a92fc5c907e937f66fe8e3701ee3a126fec0f901f637f292eceed02e638da92dc7990e6d496602083f6a4af08c404f826e87ef173c1fb4865917221923f1c8b90fc549562ec87570d991f9642687e4a4a716bc2d88720a4a3169c2d48720a32317e48c8481b828a06b2408c7ad0ec51f7623b821f0f4a160c32783b901a20d6445d88c1122623bc3fb882112221f74476924f054203fc080867b0cfa099c2f48059012e00d430785c504de207440d88b911fa1efc46588110026168c120815d0dc207cc3bd817b0dfe0e0a927c64f07720ae4068829e91d7242c48688eaa49b0eb4925c7ad07b149263ce83c8a48f160c3d284770b29491611383d88ecf0324062876700d200c2921c3dd0b9e0fca920d1b5100120be04f826c823724144174115823607e408a523f82e63bc291ed23d0baa17448a8523d9f8617347e2523b826a12ca18dc3b7063548e63e4885ea40b0ecc902523780760fca91ac3e700d603a420b5233863e4642918c031232e0b44198522f814e1112916c191031a1112915c58d233200c40c5820aa45311dc2388a30a44f213c912c9131041488e45e9221921a1fba387c7110e1e170290fc22701ba046290ec61b0cc9095611a8254a437029c2235191846a464290cc61f088e110c01487170b810f6e1dd83daa42f089c08d5215830214e2234c58f01d211a2909c0a70891484638b849f0a95483e2ba83af0ec948362c18221240a1654905c857118723144615209844e0462903c3ab0ebd481611083cca4071c340c48366a4030ef438e91ff8ca61e528fec58b077a1c7c3ca51fb8d5e04d416c51f981ba47de113811083bb1a7c36841db83b607d40ee51df8b46477c31a51f58bde017c20351f3847647c603d88030f93241c3e451ef809e05328f6c10b019947ae02781cb029947a638a8794a3cf1eac3ae51e591be20128f1c72b0c6947863da885ca3bf236c48288c8a3bb183431851db8c1e18c28ecc3f30c6a475643088df91fa237a40bd1d5102d475e3778169066121d643a91d5920a21728e9c875120a20028e8c5d3008a13741fb51cf8dde05a428751cd8202242c48687daa39702fc8e4c875120a1f3a8e3c6570d1547160fc81f705621e3419951c18cb20ac20aac7130a95053e0aa8019029d18de1f491c08c6718dc2cc86328d1f46dc0a646898d121e0434751c38c1a18d28e0c6230162111a8dfc59d0c0146de0938125041520362f480070c0646dc40644698cc611a2157c3c1055d45ce2c7866308d91d9e0d981bf018a082c09291728ecb1d943be8766a2e708d40668031036606fc8b951ad80de00c28c7c239231d00260048003235920562c784688f8b1f1440a4871917221c28dec77b0cfa24448ddc91311d121a648288748f6b1ed44344007800e00042f4823ea37321a48dbc90511a121f61f2887ca36b241440b51a990d621da81fc60f23512276307860d207d1ef63de889ca367002400085e70809234e30187b98f72234a8d8c6030b3e1b12435c7b910d540968148419204946be20c8e8aa35b183421b51ab90f223f444d51a991b618d28d3c7c11039469631a8875120a236a8d1c6350c621e6433e487d8bba13c41fe42ab87820aaa3e0c7c110f9203e407890710314686482880ca33f23f440d519d9182466e47787dca333058c0b38030a32f05940b0803087b30eec1ec51958e2606442a5519381a20ad4080519180e2095a1e5c3b307952f7609482d896cf020c04480308dab1e143c08273055d1b3e36a85a90d9d2d8e5b1834506722d9a5b1cb79067a2d8a553caa7153f2f741a3833d153d2f765538bdd06762b1a553c34506720d0c5534ae78a46148428a8ae6a31f04a435282d8a31b07dc0fe81d8a3172b5c8c4cc7d0a3a31ba8c3c18d032211228c2c1f903fe07628bfc31f06a108ee116823aa2f708d42d882cf04b145de8bd917722fe3efc17090d2a3071e143be8277070545ee8bd82f705be0bcc7cd5179a2f20bdc1798f88a3031e143be818f070145fe17282fb1f1945f67bb82ef209545de8bb917ba2f60bac1808f8aa2f73eb417390c8a2f33dd41809070a2ef3e7486182ef21f144fe89f86710cda41ea89fd07d0ce644fa8bac06922e701b41054a17856e0aec50b47838f061df40cd854aa2e301441fe516f809e054a8b6c4b909963d326fad16b1bea00d401c8e669beb45ac703803f1be945ae01b803d008637da8b4c2210791) (ReplayFast.packedGroup 6 0x4c92993c7af0d194c961e593238e7223e442847d1817e180c3dc87d08cff033c0f4867ea4e31e949389246a6431ee446e531f9016219a98ed2250fb14c6e04480c702294c668cb8332a62f035c22953158e3e153a0bec17d03594c4e243808f0d120a1c08a53118c821702987c0c7018600c2986c54f0a9a12642bf530b88ee0aec96652cb8c9a4b2a984c2b501a24c12983c04f01994c161e592d701fd4c0e94b868ca5fb193c15b92fca603037497fc271055d4bf696d92fb91e619ea97cc7390feb1fd448752f7811e045297ac0df02314bce0c4870d06d14bc613f828ca4d7037493552ef80ca0952976d271086d4bae0c8854ca5d3193422852e7a3ca18d2972d225053d4b8e478867ca5c3066c38f854ca5bf102c23592dd8f1a144233fc36904ce0aba33cc67f0eda19e296dc21325b31e9c1e552d78fbe215a96ac0dd055d4b4e3d483caa5a3069477e52cf81ba4b12966c7a90796482e9058436a597034c22848f390b223ca964c437258f230c47852c58cb20aba961c663055d4b0632882a0a5134a8494452958f7a218a93fc7050a6d49c639c925f91f222f240fd247233a04023ffc81f0ffd49260308063041548de3df87fca46307cc467521981fe19ec3f088f2a42b007c048520d881614428ffc0d3020147ce7bc85d31f11478e07082aaa3b3121c34451c58cb20ab2463c84b118d46c609a86af05b5464e00a802102a51f761de87dc8ecf013c3b35169877e48c248dc3dd23b124662e391b08d3308bc34c46618782198248bc03923e524569509294922717348f1491187664832486c03b24bd242e38891fe920f0ee49384905878249fa481c3b324910fde1ee83f691fb0f7491b482f8c2220ba477c585242923160fd91c491730fa490c48af8b9608ea1e6c3b307990a7e1dc829e84df08c4137426d846209b221dc3e10875165610e9192886f160c2ca440187be1002203c3df080d0c761db831c848308bc120423f845e08fa150c3b905410d961f0843686330edc18c4317876e0c5a165c3b506c90a8e1dc82a2846708cc165485b876645a21e4c3b307910f1e1d983c6878b0ecc1e243f387ba0fca1f7c3dd07dd124e1f1849288070f7c201440587be1012204c3df0811123e1f1848e892f0f8c24b449187c6124229cc5850a7111462c484508ff3216c3fc485990b62162425c85b1095210642d88409053216c41447e190b61f820f9c8c503e51fce46287f2910f2314443484d918a22ba3efc8c50fbd004e42680129017213440547d7909a1f5a3e6c84d0f991efe45c87be914f22e445348939172224a3eac8b90fa923b647788ec910b23bc442469d92061a7241ac903106923e6486890a915b24344564845921a2112419c90d1065232e48988ca8f87244c3e148ab922622aa440c9131101210e48988429073244c41c48e791ce23e245ac8e71169229647388a4916723f4459488f91fa223a43cc8fd10f120b647e882c8fa723f43e948a1920e2282446c907111920ae483882a9193241446447b3920a1eca44bc905112d1dee48d877a91eb24543bd48cf92321dea466c9170ef5232e488877a8d3b23d434e45a39196168a464c8c90b451ffe46785a28ffb23342d141f38ffa07ca3fdc7fb03e51fe63ff81f28fef1fe40f947c38fee07ca009c7c300251efe3df80128f771eec00947b78f6e004a3d9c7b300251fbe10a85830b2a22f448687ef02fe06b448587070e6e22ec489884305e20d9a95fc05309da0ff21b1c3b506c50d9e1da836686d30ed41b445378b0a14da229c58908a510d61f0843488730f8421c443387c210ca24ac3e3092945b6269916ca5570f94955529b877a4a6a0aac58b02a949e61dd9278a5071e249414257846a095a8b8c3e522e149ee1de927aa50f0fac94352338bf248ca923c21f248d48163d49204a4af184492b522d87d248b2917c3e9245d48ee357923aa4270fa490951d187ba4742901c3b52405486e1f4921aa3eb0f7c8fa52118b1648428e0c3c1238146562ba9194855b0f0415642b387820aca236c58f08d94af61f491708a8f162c2a343fd87ca0ff2225c3e9089511161f4844488870fa42214bdd84722f72233c58f08cd11962c7846488d7163c235432f877e0cba199c3bf06650cd61df833489570fac2554385877a0e121bfc3bd06fd0df61de837c84a708d41294259846a096216ac23905a90b6611c82d889670fac25944ad87d612b2128c23504a1144e2c685128a231634288450f8b1a143a196c3bf06590cc61df83308dab038436a42dd84720b7216bc23905ad0b6e11c82da84ff08dc13f441787ce105a223c3e9088d11261f4844889630fac258450b8b1a142a286c58d0a190f561dd83d487af0eec1eb43d387760f4a2a7c58b0a9d152e2c5854a8a93162c2a4454d8b1615328c3c3e9230d4a9e1f392a6a49b089492651cf8b1a473a8fdc23923f5475e1df91d690fb014c43e52bb80964a140a647e992061fa295cc12b02a54ade02283f4a56b16c4366483d920620f2959c6590d0d4ac60c781d2a55f08941ec52ad83a606442bc52ab8bb60ff231cc6390c7e1702954c06500e2109a953c0710bf2105a952c0e501c200c21fac3dd07e94a8e77d907903463a428c1c19723054a8625d84d509a23cc2257c3eb095d4a7e2649144a53b085446381ad0feb216c3fa529b8e2a)) (q (ReplayFast.packedGroup 6 0x484aa2fc09f0c2210e2a2ec099017d51662ee9458a8b71a8c365545989d645c2a2bc3bd077e515609a86af05b9514e30b86468c5f237c31754518e46191aa27c5c50cde18c2a26c6a505ad512e04b80bea89313bc0e6814ea88f009c0a854458c1e49923e9c7d31009510e0e6916ea8831a8ca1fc7550da550f62ed9422a8770efca1cc3bb06a150de40187b9100a237c2e5866f286b18c42ce85fea867179ca18c05b080d50be2f39266a85b1a6c0918492a857012ca14c4e9284f04ac0a84d47877e0eec1a88aa71a8d5096391819f0761508e02683fca8431a8c943541f877e0eec1a653bf8c9e4efaa0ec3971205506e1da87071195506641c884ea60b1e9c10e82bb2609505e02383ef263f4c7c11d5415846e08d41565413894e144a354c6ad0d51504636e82c5067a0c6278acf15222e0c147d1538d80624a949c6540f8d8e1b2432e540d855e0ac413a82470b814e4e3379393084d502e30c8646a6a3035c9a854098efe1e34343540789021a229d3c5550e0a1e6c10a933907364e9a8d6c20b27c246b2a02c19b0e3e152aa01c0d901b600c296bd2d7079950060bf870706cd4ffe1d2926ea7fb1bb419a53fb8f36155421b53f9911221640bb9204a7ef0ea41ec536b843e11cc9b5415f8dca057c18e53f58ac606ba92fc5d707e91cee92f873aa5f30e4c97c53f38aaa31da9f8c5270a3a32ba9f7d1990a214fb62ae855b19414fae1a081590dba0c729f4c3b50e0e193446553e782d2144a539c55514e54f9638292eca7c7149c8c553e1826604bc10553df894215f29eec4990a154f6e56c856314cd4f660ac815b17bd4f5e10c83970f3a0d0c1e4537381ce195c9b953d5831e0e0a9e9c77d0d1932565168473187132462388c5c9487290c6598a5908e63252521ca4308ee11d46484a4394aa11c452153d18cc603a423553cf883609829ccc15f27314f3620d8264a79707048db53c9a75645da9e3c36927860f2a9e2c3692787211442852d384424b4a9d9d3b314794ee60c7927aa76731f423b8c80a7631a94368481b8302156c40d535b91964d6a9cdc0d3042211cc99c9363a33a03fa938c18f26c548663d2821f2431496e0af86e503e620fc18d47fb81ca093415847838efa1e0a3f8c7fb01fd03ce24c850e81e305fc1da821101e606ac07880f50fdb1fdc3f4817881e71fc43f687e90f8603cc0bc464b8c96065416a4187a76632040c38c34a347176436649b780b209024d9c663273519fe155866b840a0cd2325d1fb27620b5a0c3c187073e31f49dc85510aaa157c63b864b18d1061e60681870aa231f42aa855f18ee31a41d4864b83220f643be854b0932462a0c3cc7d0e0e0ed44db89b30f32067c2c1821f08ee491c93888bb117a230431586290752210c47c88ed07b20f4c92d8781030e192c8d180d10cfe2ec20c3d247117a23e492d88bb10861c1c93886290c56160c1da89b713661e6415c866b170e232c1a5818717c94ece61a93b314794f060d693bd83ce05e29d9cc81277a4eca9dfc2b90cf54ef69da93b8a7770ae458753b9936626dc63e9247073a4cdc3ee8bb0a7674ecc640538fa71e06b29dbc2ef1c854ed663e856316794ece63e8477181a1e643f78b3ca7631ab42a5432d82c20cb2442c8851181062e0c5814903a94ebe1629048a4070b1490153ad858a0d9a9d2c15f27494eae09482d4a75305a428853a7a4be1cda9d2c587076a1b94162831b274721043bd4bb581a603445da52ed8f364bb29d0c2b1048a09341a9539fa54a0ac29cec6490cfd4e6e07482b0a7331b9418d5397804205329cac6c3028a3d529c9c07502014e460ff8814a7170d2c1ed877f0f024e2a9c7c7f310914be60bf870725f206ba3f7c5630fdd4e3613982aea33f0ed442187c306ce055c16183308dc708f413382ac8b4707fc2a64187858a1b8c16585a3233e061c1b3532b84860ab4155878d265519ae3b9866b24e11f0622984510bce1f0421c538b84860ac4995c20506651e0e0cd932b0f054e2624c91ce830f061c1365337873a4cda8d1c8c1233622ec421810101fe00d405f8187012e0da2325c7cf0faa2324471864b2346179446552c381d24b0a92dc6b50e02496a9c3c0bb270b1f5c433417d827605f29c1c7b910bd4e060ed918503b2044c025808526c14dfe02892aaa69f0ef49a7537d80964924018537b83fe0462966c22125994de60948150a6ef066c1c053758b4e16dc368536784ee4d9a9b9c40f08d54dc62058420a6df22b445e536d8fe6215a9b5c0d301fd486632680d324314cde99b827107b207d40fc9330a6d31e2497f5367859a00c29b2c7af248906360c5818d16cd4d8e138926ea65f05fc997536183160634018535f847a098a9aec62705254cbe1c9932ea497089c92547fba3361fea441c8ad11054d6e474867aa6b3062c0a481d6a6af1dfc3c3876291cb1f5c47253558f56190c34353538dce1e529a8c65108a14d3e38c83810d531aa43ca534d844a4d2e3d783d8a693194414f53478f72200a999c18f26651f063e087fca68b010405f53438e3a0e0a9a0c0d10c9e486299fc27125fe07fc937533d8f56190c959533b81a20ad407f53398ac61e6c21b533784e21df43c0838303fe4bfa99ac15523f649ea3eec2b90fb94cce1389331a5fe1e241c1532f8e0e0da2996c54f265747ec1c053298f3a) (q (ReplayFast.packedGroup 6 0x14646545579858a0c2aabbc623016215d422455758756492aab9c65b0b8155c63c48814a6c70ae4068847726c6491a488c7a9122155be06984750c9a114aab6c7810f121d72963c64d258d52260c08215035d12b6a4484acaad714c459b55698a0250b2ab3c6a309655376352925e9913322464f847314911256298849529b9559600083f4aac721c44044dd39ba62362ab0c5dd22e1557e02480a523d9095e12d8256aabb46843e3555b839645baaacc7cd10e553e625f94f8aaaf0c7c16b54d18b965342aaac5cb263d524e11885c52925554e16c83848d8b1cac3625383a7060fca0a9c02702a55546013814caa9f016448b554d861620d4423554ba92a08eaaa4c099033e02faaa3c80b2a855516094814caa8700fc4575541889e54b29c2d385017d54fe2ff885eaa7b17a402c823eaa774e141f95539967a155c63e5537a54e109a955c053255554d62988d08aa671a94a98c12905b554be18f918ea8831a94a20552d80be17bc202548790f20d928c5d18b290e1634a42518b8b1a462aa42c51f290954ae8e58438aa5318342988432a91316a4a4455278bb64afaa92c7230d99112e05886230895548e35282daaa3311c456a5487a90e5462577caf50d762bca535ca6b2a462bac2b18aeeaa47155c2ae8af4aa431a94366534981ae4d22a8fc52b2a3b228442f52c78f4a11dc92392c70cf9546e9c294ecaa3316345675517806a03d4a39d473010154561878352aa270a5c11f55118eaa13bc367523b87d648ea69fc6011a7e01eaa87c6170885543638f819b0705542e1cc839315514c963ce8705264929ce11a825e94d729ac5398a6ca3d31eac8f4550987de541e9c18600aa0b1bec301517b863e45ec16c547ba8f6293aa81c05f047d51463339450a9bb0264a6e550191ea53fe42283669c3f387c17782f11c0d387e70583051c3d12562d084948d0b1e3434254fda8fa123aa7dc6f50a5153e62988c62a9ef185c22354f5959a149c63254f38c461122a78c5c529b253be9a3823aa9db026405d54eb8af215fc0c8854ea9d318343368630a8830dac16d4365813218341b254178bd226da9f3c5e70c05497e18f82d8a34b1bbc9f34e01882e019c2154d81813218348d283649afb00fc01c8e009a8709dc0cb837c9a334a541fa4d0b877a0eec0e78d429a0714ec9434ce3808e497a66bcd2919ae1ff46c082ed1a15335e6818d291a32335c3fe82ed19c534666db84cb1b6e134c68c8d7d09a2348a684c1231a1147462eb8047047536de2eb94169afb0ef41dd81d11a871d641d84d098d361252681cd290ffa340c6be82ed1a11340e69487fd1a0534fe15c823e9a070bfc1738d029a5b1764a204d2ba8763562692d26711ae21941f74cfb8b4e16dc3654cf9877e0eec5534cdb8f8a219a3feccf91b6e336c69683bd077e0f0416a93ab05ae009c67d86910b6e1a9413f8d431a4a34ac1438d3f0c1e47441ee8d47045e1ff42f48d3aa3a321948e84d2b9a8633ec1818d2aa9cf468411f4db799f236dc2e98d2c9b6f33e41de83bf289a350a67cc2c319f2175c2ea8db6a9cb0b54a71c019004e033267ccd1519f23474a4183051bdd538601382d49be70efc1dd834d1ab134561de83bf275533e61de83bf27565384a2b8cf91a2a12e402383f510ce374e40588ae9aaf16dc16b4cf9a9c2011c6a385e928ae0ef41df83c1060a0b5416b811d004e1a442db86a504fe33e46ab8de5098e22bc1ee8d47045e200444b88c9092a183c308852f1be651ac6e954e185860ef41df93ab1b6e0c1468554df8c1e244aa6ec5310871536e8f28630a9b3179ca6bc66d0c0153562f394d0a9a749cc30054d18ce61802004c44f001246a48d954cf8bce1802a66c0bf11ca470aa65c5c50bce19b430093210c6153263e7886906c9531e8d48364a98b20743ea944aa9870ae43184a8b85720aec54554c1877a0f04a5e54bf80760fd491c807aa97b0a4c144861904fd52ee43887fc8fff18443ff9256902f205c1f94db19b62172c2e48d2c9b6336c42eb8d3a8fef20f43fb54b98b5e191a2ffc7b90bfd0b761de83bf02520b72410c2b9277e20844834ba385760ae45d154b78c2e486aa1fc5d9287d34a61df83bb154e34a2a5ac05b00f9363e1df83bb154e0d446c754b38b6e1b32694c3511a5152c6351812b09d249daa57c01500420542a56c3bd077e0f04a55c2d705aa16c4a54c02104b136de1de83bf1b6e51346c054a784fe0a2aa52c0a504fd528e0e8828aa943025c05d531f808e4c7c1f9549f8b5e0962a4bc5e700b600e4a4b549d877a0f04a4dc623016209faa4cc66f0c01525e11d88011012200c3da87cb0f72101c03e851f0c0552569a38600a927183c46454918f1e51b4103851127c7521c63693e3159d523e30883649a8f521c6a3548d86762f92a45c6f515ad522600c83fca90f13fc8c5851b0a3e2b4a6a3c78f1a8e51b41038511159e31bc3c78d4728da081c28894858a4e31b2a41c3bd077e5132a40c4070b3e124aa3fc49328fb1ef4437547b8a3e149c5254a4f949e27c428e8a54a8f3171c37a9274a8ef162406b81f2a8eb01f4a39c7c928e3200c11d546f82e601f2a36c3bf078236662fc807104b136566ca86fb0dee37ba6cacd950dea3662a35c617242551a600f80cca8cf026440487d5017d519622a8636a8c7179c20054618a76) (ReplayFast.packedGroup 6 0x8dc11a82390cfd38067008420acef084c1ca83c8aceb1294358567382b255e41629619106159c62d885b70cc959be2a78637070959b60d687f58fea49b2b35c58902b203c2b34d37f0855599e1cc870702fe4cbc39a81ab0ba2528208cc205023159961028116acc70e3c07856618936143ab2fc1f507b116e62dc8664acbb1b1c3ae565b811e098ab2cc23504720cbab2bc3352cab46c48e7538fa6720e4c0bf938ea3e300e48f89412aca70d2caea5651881658eaab9c65f2ae5593e24f9590ac9b4a9c214564b87d60f9c285564982d20cd48e7964784720fac35785c0a7170d2c9c582431189591620b806f0669590e20b8426ac8308dc11a95ccac7f1a8c368563d8eb21b3ab1dc49b0a1558e62e096378936473ab1ac01504b158ce075820aac63176c21556178a22585c285562f8d7e3212b16c54f03fa144ab15c7f503590b2e38382caac53149c5c35627885a153ab12c83d0635588e2ba92eaac4328e4b0fc52713c958765d784731759586e5cc82c51739488e09f9222ac3320e44218317052e0b2a9d1c1690669488e1cd92228e771e8435d856324b20e6c39d529da53a10da7c8c24304bd3c362938b449e173c347c893a31fcd38c67858fd71d7e0bc47c94e1f9c3e38c29d1c2f1060a3e5a372c3b70dca4e8c0af4b47827e2d1ab0ac2230b1d2dd6b0a8b74ac2f058c25847c982b256723dbc7c90f6d58565bc852714f1482e3d4920b10b53e467868ec49e133c247c8561384c2090cb08c35104c949ce93994cea8e700e4a39560f852a0962b06c40b0cc9582e098820aac13090c1a856078bde1022b02c19b032612c2aecd5d90475580e01c941300b647c2b00c1690665539ea7388008c5f18bc40255d9abb22002a81c5ef2a054e9609893a4a8e320aca3855ff84260e6448148ad915a2142a50c03f29421f4e3e9823a9c3338641768e4aabfb04fc0bc4e1f9c3e386c1768e4ca3a7474c21c53c1808608ea480c6bb24b2240437e48bf8422158c92c9223117e22f407a87e924424f0274dc2ef1d35488e2b19259244606c2afdc79b0fdd57e69539235055557de00083f2abeb32cc57b8cad8a3a32b2af9d5f3068e0cf44ef55f3943a0cec4f855f1abe20d1c19e8aa4abe32fdc19d8af69f9b0bc47574f919f9a3aec1788f90abdf46c419a55ed8dea4ecaaf5c49d0061328e5708af71946148c65955e9958e31342918c3eabcf066c1c255e580e20952af1c66f1d8d524e419883a9c63387c71854198f460864a0c4ae1a9262bc42908ae0a927149c2928c9e830f061c65c53a586da0b6a7abc52713dd3d2638393a49e8f3d1c33986711ead3d1e7a4866f1e8d39ee20e85109c5339ec07a8e289ebf524c468480f85e23d7a11fc80f047d3f56409887123e93f4e7ea86711fa53f567f286731fa93f4e3378fd2a8334faca0c83c8abc31ed420355df806e3892aeec1cf029d576e2f48600a3c7115c31b91e2abb346d441755d7840a0442939d27300f5575611383daaba7016c91c55d18cc61222ae7c483023139c607a8e70aa37090c19940c188ae18da05ec0c1000602f291cc03b24710f76020951b07b948e603d923911f9573606e82aaab97572c1a2834315ed572e6288347158957261538664ab8f147c20355c583ea07fc08851e38cca478c223555d80760164a9e955d00f5570e11181d2ab83115c90d55bf8b3a513aadec6f50c0d56ee8fd850eab73541c1f955b78c1a246aadac011017d34fe111811090cf016442e886710be46843e687b91a7d503615c86008ecf08d43b347ff87c21ffa9c6d41527194f4e32e940ca4b7161c92d53a18f124f4a072c0e527414d0615c9340a2d3186c22445bd8b7a45a248dc5cf1235567e373959eab6700fca7846c58b9a1b12a6bc5c529ad56c602083f2a9331714a4c53e58aaa4f92410c64f1041486623a9218a7eb08549fa52fd8f4e4bf2984c21d26114e562b293948fdf0e443f7558189a2568a94cc1312b01146694c8518a6c7087c9b154898aae5222ad7c03f04754ade2e492b6a3d30ef48f455ad80820fd2a6cc5c529b156ae2e791c2a9d31714a745477877251da9f6c55727d94cce1d19332a677087499d530b843e4c2aad4c5d72b5134b62708d2cab0f1ebc1ed542182ca561aa09c039115d35f60238d7ca8031b9ca09533987265002938c3a524e1496610a933887bb0f7492c490d87ba2432417c231105d216e3d4885aa6e713a4a10519589024dca2c5c58b232956a602383f2a027179c2f490129807287c60484731805569e307826cab4b134c1fa55a38ba60fd2ad0c53b0891567e2df85bd233200c42098510a703088c9c053a98dde4ea29fbc22527ed56562b99594ab3b1b7418d559b87465666138950cab2f10dc4428452ab2b1264ac85593804e006408681c7019956460c8854aab1f0be417e8e30ab1b1e343c486b1252d562e0fe81f703a95626035820aab0f092419955858446036c10555838bd208fa785cf0b05da0c148724f0b9e960bbc7854f099e120bbc1768f3e9e133c2418290dc9e1b560c87683051e19560e17782ed1eb1560610182012aff1aa416d458f8b1e037c1054957846a0f9c2fc870e92ab25544ab85c0aafb084c10e821913b155ee459889a9393272428e89d2968f29c40a08b4695cf2b9c0a2813f15792b9e5328141165114665738af315ce)))) (q (q (ReplayFast.packedGroup 6 0x22ec45e839d110248841ea83d926a252241a581f5085a4cb457641878f025c1c0c393f72e09061eb83821b016a1e04b8681870cae4a0c4e59223066e0f541ed839d03ee099412f8065169a5a3a4e5c5b32dca1e041d583d50696190c5df851d0a465bb44e58c9b2d6e5c22911d707030e195c941970d043602d43c0878d24460d2ca1083d507b60e740fb8b4dac6246c48e78b4ca50711cc62e5223816a2cf410d85830f121e043c6813f24462fe40ac9663184e2d341ce83d903ea07dcadd8380830f5c34b8380b5078616cc3c681870f020eac1ec81f70f1a14745e0928b241a143c33296712d46184c9418bbf09c21b425e0cae505722f020c3c21b2e0632e45ab839b2446061c52181f7241a2b92b86d7072e0b5c1461a570b965a0ad458757098d924a5ab83c5b314795c1615a8bb0a7eb2f3c15a8c548feb1e845448a6f156a2be40bf85630e0e1fd49fa4a89857211dc5308a890fde2a6ab81c2b908ee2c3c9118bceae030ae45cd56ffa39e293ab7ec34713b95beea7191eeadf3102c9d456f78a3e284a629c135096128b66298a2d068e278a629c343068a27c25d5cc5305722eaab79c4771865581e02f9606ade31e6cacb567387562042501c397072a280a659c2b5043a329c53083991535314649f82b7125d31165e382b919652efe3c48781240d2ea635d9672949f51ec52796f50a3627aa5d2ca17174e28a629389dc94272e945148a12974f2e9c6284ba5974a0ae415a8c44974f2ea415d8ba6974b2e9415d8bbe98a35bcc5294a2994520adc5264bcb95860ad454a4bc5978e0ad46264ac7958e0ad454c4ba998960ad45e24a17ade2285c62882b51795285e50b8ba8ade35bc452c4a97954a0ae45434a8b95ee2a6415c89f093bb2a5c54589e3056e27725d3c2b9174d2a5e56289ef056a2a5ab7aca9515e20ae44f64b11adea0ad458856f5872a27f2b79ca15056e28aab78ca17145959463c696512ae55bbe24c857caddb1e0414583d9014a1e340fa81f7079e143c14591fb2d9d5bae5de8bc70a3a2f025dec5270a3e2ef2b74d4e328d203340b59694adcf04ac27956e5803600a40665469802a51a2b71d4e305b559763c487812cb95b8600f96c4ad9b32cc65c856316ad5ae652a8a5d0ac62802b59ca5119620ae45e1562d8f121e34b1656a58c821a22b41c2c5271d2fc658a8bf52d062fc2b4cc797189d59ce09f87072ce55a5e2ec8646ac171e4c3c8812d2c1516ce04785b29ea33d447ef82ed21cd5a0e1079682acf709dc05956698f4e0f22b29c33104b60cd2b26c0ad2d8958c63c683312d1e097aafad1cf06a1329e3d183c88b671e042d98613194e491411382872b9e5a9408a84870cc9329e2d98ca70c821a0408a931b0232030c13095f5046a1e34b25850f252e129cacf55f584c2195cb26536da76a3212653c5b30c265a943328ca70b660454061931b0c2610a41f3840f04ca098411a917f006258c432395732cf659a2904d0e505ce3f5a657cfb5219a0bbc89b4ca78b66184c24196a50cc90c5e0ac83168b671e042d98ca72ca6482406d96be994f16cc08a8119263647643c68cad2c964a2c288850f0816104cb5186650b764c3c24e83fd08552b96afa8aaf15ca2bc22d9d1d90b664f8a557c5270a3e329a534c51b15d22abc3f78a68969b14745a69223195d16ce24196a30b6659c43c987890f221e043c68261046a4a042e0861d051a031c06193ef23325b32656d697195a4db457296b2995b5a5cb4c8cad2d715a5eb4b936d2d66146c55f82b715254db6293851f26d95a5eb4c96b90a3a5a5ab6fc5f1082d44d689a866f22655b7615b8bb0ad531e243c0875f2d521b42b6dc2b717915b46b68854eadb33fa4b6bcec705e23e62b6ac6a505b15b4e1778f0eada31534250857eacf71e243c684a32cf55b3e3c4828107025b12b66c071046a17c41f387930f221e342418665254e1874287828d020a04349f0930ead970a5ca8156c98bce5262b63c221042a086c53256c58c3a09fab50d6a116555b0e11180c902215b0601382daabaf07dcaeb56b9ad722bdab51c5a52d455afeb478260ad7b0ba486456bba1f23c4c17890c2ad732b1c15b8a98ad6f1e243c086c70ebd5ad615b8a8cad672bc456182b7152916f6a1085bca7df592c9f74b2587120e541cb8b24823307dc08c56b1851a0a4c1d1827ead5f2b0c1078b2aad0f1a94b4356ad846e0a32b55c5d128e55aa63c487810ae21d8ab4bcbc1056e311a9b6d6971779498e93185f1084d06c61ca967726da06c2b53c38104fd5a962f98260ad435a845a856a38b4e1992b50c2b71619307e0c0817f183d5a7e2ae8c72ad3b1b24ab652398b9e48e22dcc213072a59dc9b681aa8b6716cc2dc4b11872a0e5c588568f8f261e243c887812d1d5a6e30d8446ad3332cc62682b7178d5a5e65382b718855a563c987912d27028c050820aad23005400b80ea86db04c41b682d4ad1f4a0412c49558a362552b46c14514d94dee0fa937aad17186c90d568989ea13f435186ccad0f591c27c55eb87d657aab42c1ff070930ee2938c3aad0704fcb365681846e08e44cf95e7131959960fb9664acff1e243c083a10ebe4d2c35281f524f559f60ab8334acf71b1c35855cf81be023cae7566d8e0a15740c0966cacf314946324c3b8a4a30ea572c51b15c9593e2b9964e8cff) (ReplayFast.packedGroup 6 0xc340d88bcb0f1216cc3bb8657061a06c43fa8bc5118230c41a38217030e0ad45888ab727ae2c345d9885310ae149409f87e9110e2edcb368bc3093228b407c80fb277a16e2516c64908a611441ff842d2c5906c63c485b30eee195c186864903621e845168a4914c22aec53280d308e61aec3f79259274e2aa445d8ac11102066c228842d14dd2a2602f824094df146c9868abe94c30d1415a8cb314c22a3c42b847311864962516c6490b661ddc32b8789061a149c0d8d6c7158e5c2c9fa8bb5027e0e6c3cd8563036230e464a9597117e0ffc553851d2752311a0d8c5630f360e6c09f8343036203e445f430d945a293c5158a5513da230452b89fd2afa280c65386bb0a3e04fc292885310ae213c4288a4b2cda291c41a87f3108623e4528830b061a126416196671442066cb374a4f93ca28a62938a3c8feb313c15a8bc88eef16cc3c0877727ee285c5d3878127ee28a23bbc5b30f121e043c6877715920d2c1ea83db070e0e741d5820d03ea07dc19882c323625bfc5278a8b2dea1e843fa8a8901f229bc55a87ef15f1293e5278a97187a0ae42938b50952f4eec5ab4a4f949e2a5c09f8527184232d49c7966d0aa2152cb594a9785720d1c09f852717922e7435d954d2671293e622813f149e30945878cb8949f0ae43d28477173e1fbc5e74a1d8a4e28823bbc5b30c92293c1c38ac9073a0eac50e877716422a5c1db86dd067a2d645378ab515f20b14383879717812d663cf8a892de92c865908be30572149c5cc4b218c920edc1a086dd17423b545ac8b210f2e0b1438387c9107620f442288cd03d60d9a76acbf70a4e30825fbc13f02b20d045fb4ba185722e8461ec52716192e8615c8ba10a4e04fc35d8341173a586cabc94930f912e860ac8341174204fc5fbc2c502fe598c3e48775175353fc41d477795161ddcb808bf68eef085c3bb82b916ae309465c813f058a2c3eb66938e8eef056419d8b9f161e2f3c162813f2672598c42387772c49287632495f3143a2ea44f789df13b227844f9879f076e1b74162870717834ce44238845107a23d40f7959c975328745d4852714352ea650e95f30a4e285652b8a2113fa2ea450a4a1d951628745008a2314ba083c09f82c52d724e3a564c5b31749293e07e85b30f020a4c91183d903ee2b245278bc12dea184c3c68c3d0572557c5724c3d8c261e34aaf8bbc9783293c07e829324461e041ec81f71592149c9964a4f81fa0a4c911878107b207dc30985b3149d2b2630985b30f1a2a2c5648c450a3a3b5461e8bc09dab311428e920d17812b263098a4f8f1a293c5648c3da5161992597c52715a92b269068a4e95370e3c1c88b2e94932a6c15a8ac881fb1e0407e93f714912ade15a8bbc93971f9446c48c18f465a620c3c0d301a22eca07ec0fd030e2b4a3f5c049019903f60c380fd16710a6628f8b4a81fb292461e85b311821e04a7191ef28d2061c1a3813f2e0603f41a583d507b63c5c1ce81f72c62548c37a8f1a81fb1e0402480cd0146029401580750cae194c90d8ab7027e1e2451c820f29c647bca3496e50caa1e34b4780fd0d020a1c32083d907064a5c0fb851f05324c342be87eb2cc24fb23f5cf451daa3b9414b961c8533105cb51968281fb2adc329865724361a2423780cd014602941a380b50f12272c1458387073a0f3cb749695261a055c5f881790dba1f9c3f5883923360c6c9f580fd0532586ab81ca4904ca0d2c2d994692d7d5bb61cd966cad471e243c685510a9a5a8cb1d93eda7da31cab51cca50aba32aab41cbef18325a0c655561f83ee0f6255bd4690f02190c1d5868907aa0d2c55b4c3d830e31f20d8c13f036129265248187186129260c38a4917730ad45d74b4d84ca0c941304aaf8ce619c48b3497face25a8c36848c18b661e0446093f7177124f617f8f4a9183061c2d9878111822abc61e83ab07b207dc49e96f52dca538c8f78c7b0a4a1e3415c8bbd12fe2c345db850f027e2d3249ec78107560f640fb96f50f1a294c49d893d13fa04fc2928a4729c647bc527850f169b144424d85f108162d342448f46aabf4a2c9068664987b16cc5dcc187174d2e8e5d18bb918792b8610c820f13e92abe55785b3030e5bd2557c1870b66230452482170f121e34aaf8b5115c232d4557813f073659b465880f327ba07f42f8840b243a4c32aafc2b9175d2f365d582b51799488e1a889ca97730ad45dc4a498b66061c51c4a27841e04fcb414a11944e292415b8a109937184c32348c1988a29520c3c1872446195c64d88c108e652962938aca91831e04b0f93f72446061c3d0878d2dda587c1a587812446194c3c488c10c860eac3b1868907b20a2cac981f5014a5294b67967f05b12306b0f834b1936087c3c093f72446195c32a81870f4202d42d9852728d24f6c12c843704c2230403a919b2abd5bb61ea83db050e0e741d581f704ca272c3448331236210748d2852714d1587e0c38527193656ee55c82b51519557e10f80fd0a4e034c0688a8ea9133c4c86182ed1f39488e64d9223265b2b5415c8a8ca447149c0c34c9b8b66587c0c34b4d8c262bb632285c09397099412f80652d1d061e05a85b30f02061c4f88a8b15322b1c32b93f725062b744e58afb0c860eac34483d5069651a455bd68f04c2557c14549cb8f024fdc53887890f360e6c3f79259156e)) (q (ReplayFast.packedGroup 6 0x4e4a60fc3e723592a7654e9262983b17c42e04b2f965e320260dd1d507dd2cbe5978c7a939354e463b495d8dee1bec85f495592aa27244ae495592aa256428f89c692ab149c4aa4b0f961e13442698f009833186c2214b8f97262e3c28f8a7e982b42ec82b82f11df50956032825498271e243c68513180707f42a54bf5916621825becb7d17092fc65f88f0109ae3bc25f8c4db09b2423a5f7c48702292fae06e811095772aec6264be98f4a4b2433d4a79950229e415b8a7491e723cc1e645f38be657225e9c60d0c1e40e25becb8308e22df25e7c5f108b619925e6d2d911e723cc5584bcb813e523a5e2ce751d6206947c14bc380be48da5e0c2972ab9245648a92a109723f725d9c5d31fcd2e065c0851d14f52eae53d8b8706922dca5d4c5d521812e8601b817328f12e7e2e5916696b3173c2e48fe496af172c2e885d7229909562f982549647430426e8efe964347cc2ea85d7211d2c4634986951c8d2c3e84784d51de12c3602784e325712be677a8efb1de253e477c4aef95de454425d914695df12e4268916295c71abc6294ac980863842560c5d529412a2e5458ac0910b22149a84ac78aae318a55fcabf18f92ab6af48c3b15592b06b6396ae957f59e45694abd9e9a131479943cd8f4e0f3255dcc430a3e2b0a55bc5d7263d2ab65568ac295631e9c33d4aad8a422af2554c1f7040a044a54ec3e707ca109a54bc27301860a32545d6c70432084c5364a6f826a13e2530c271031e0e8c1c14a5184e20e941454a4b816a0a2239cd62b0e71231e92c88c7265d2926079857c945f0654b684a2d9922320250eca1d071a0e645914a1d96b60e2c6134a158afa13f2480c49f0afd22f62ec9520909717c4b064841ae0a28f241bc84f1086079cb0c47f5975256723c8c7930f22187413f964d0152082a3bbc3b50dba0cf4162877b1082212c39dd59d03cf079c1b345b3979a0aec5d540fd87222fea007c00f0f024fdc2d9400f8eee003c2d980fd0c860eac147873b0f1259ccb5686570caa194c31b87f52d8a2404015857b2d6e17023fac78107560f640fa83d50696190cb3f883724f600bc16c45b38b661fd4add89e4906f190cb5686550ca61e241d2873b251a22f42e047f58fea20dcb82490181fa190c3c4873b251a0a3cb54964d0d46153a41bc837117f149c61848bd8f021e243b196b70d4a4ddc2bd4837856a149c5d747f58b661fbe51e852714711cee32082928e073a7c07a8e508e0308dc14441b1873628ba007c7770cae03f42d987890f0206c4007870115e627b45368adb15ea2bbc54a818704220e6c2c483b90e760e741ea83d903ea0e043f783370e051fbe23780f92d4a5484752473b95ea29b41cd87890f0219243c68ab302fe1c1c39d8aa306960f6c8cf81f503ee2424198926d236215442a58a6a8e771c1c3cb86dd058a23d442293388e070ee42c4839b0f2e1e243c0864907aa0f641a581f503ee2a8c36e870315c61cec8fd8381156605fc38382c52a011cee3c6850e8e072a8c3c486490e060e047a48ab28e072a8c3c48649058647ec9cc925b107e06044438aeb2c4e1142380c00f18fa0d1c59c87770e0211bcb52870301f206c4007873b01fa195c63e85b3027e1aec1cd851f0fde0e7463687f506963a84a9091d68feb300c5fb8be08fdf1e043c683d9117a3a940fb86cd2cc24f8a380c00f1672003c63e83470eee06c400787030e76195c0c38c7d0f0219243c68701027e1aec1cd851f0fde0d2c1ea83db073a07dc19882c323620c2c41b8831110e210c229933907fe469460c47ef8eee06c400787030e76195c63e8701027e147c1cd85890f1a1fbc1ce87f517e22fbc5e9966302ae143c24c852517d51fd61cd8bf718111fbe3bb81b1001e1c0c39d8657030e31f4380813f0d76147c1cd87810f121e341ec81f503ee1fbc1c087f517e22fbc07988bd829e1b3c79547f5842e04fc1cd966d0a3e14945fb8c13183203cc60e47ef8c921e3416191fb061620dc41888871072114c3e483ff0a262fba380c2170f021e2409f839b0a3e59b46468c8f0fde2fa41a583d507b6475c1ce81f5058646c43808c108fdf085c09f839b2cda323c28f8c8d0f021e342928bf7190e3044079839d2c3d1cee32b8cb716aa324c1a385890e7604fc1a387890f021e345fa81592cc6308c1ce83d903ea07dc1c091fb0a3e143c655473b992616245aa8781027e1e341a583d507b60e740fb8c230662598c8d8815b239e32aa381c00f03621ddc32b85b30f12295452b89fd068e04fc1cd820f2cda147c5288a4b0e06286c50a839d0336543431b930c8e07083c09f87810f120d2c1ea83db23ae0e740fa82c323622874380d38f0aa2152a007c1b10eee195c07e87f5117e2b6456b800f08e62b2a007c6570cce299c3cd821f0f021e24324878d0ac6496445d88810d761cec3f793a70c4e28b4069959708a210b40078337067a0f541ed839d03ea07dc5588a9d066246c42a7400f87be158c1cd9259117a23e493687030e021dc439d879b0a3624042f385c5299e23443da88c9001e101a516caad073a0a4a45fc5b313c91fd629387f503621ddc32b8c8525062cf409f839b0ac61e6c10d87810f1a1fbc92c88bf117a0cdc91083d507b6147429181ad073a07dc60d8c1501e6307a3fac5272e0d0c368d891a483631ddc32b85b30f12) (q (ReplayFast.packedGroup 6 0x1a2a2e3c051014e033223ec89508fa19b42e385890b061bd423c888d1126237446b9434800716242c280029b8f13346d7489ba776331a445c0e7006111f623e91a528a211ec44a804d07fa106c25a889b1b8e4fb426f888b0f6a225c9dd94631b7d4fb66b98dc09b8f16142c1855109ee31cc2c38583093231b244dc47b009a0ff425a841b112a4afc27393ed262e540444d94631b7e35ce9dd8dc71ae5540630a86170a8d4fb69f68ddea9ff4beca315451a9f25142a7dc4d5197953e62c3858318da16242c1840b18b153ce26a8d1aa943185c2e0545188de10a28d2c8950b0e160ca288deb099a1bd4294847d113e225ca318de308f6528427391a4a9430ff402991a4a8a311f423d8895257e469669083051a8111f68d2847ca7db518c44c88a11ae50fce0208d5310ea0fca8d2c8950b8e469223ecdb527da339c6b0847d1a5d4fb644a82871123224469753778b12161404f86110875340e6a2937727ad16ae2c485831a8a11e4446887688f716ac44a8d0308f54fae5868d209ae7161c2c194fa9a07176c681866d0ce635da681c5c30b12160c23c889311ae56f2445c5870b06227ca7d45ab88f6176c6f6858308de35cc344867118f511f62c485830ce6550c07c847c88f716ac44a888b1a5e11ec448c3011b3511ee6978db308f60a1c673447b8b12160c23d9542911752842d588950b12160c6da88911a06222c9f584789a07169c43488971a8a36a4a3093ed1b5922462d5889119cd11ee404889328a211ea448c5ab1b6a22542c1858929e611ec44588691a8a36a444888a5294216a46d985870b061bd429484b509aa12ec6868d031b5953ce2d59450a94316ac6d985ab112a36bc2c485870b061bd426685291146223c23c86731ac1524e2c485850b0619cc23c888b112621a446b84330b3a53429c9c5890b0619b423c443590c60fba001c86d0f6a21e442e843500060fca2d5c8950b56170c8d2c5870b06134437a83ef2a3a14a26a9c5890b0a4e4a2d5c8950b56170c6688d531bd2135c8d280fb1ae5354e2e1803b252a37842d485870b06354ca3c8d1f09ba0fd4a47c863114a33526a9c5890b0a14ec6e788fd10ba21a46a284351bda026404f8cf5050a354a2d5c5ab112951e62719286a8e3138c68153d78b0a160c9eb45ab9a7a56a442e87b50b12161c1828d1f0b56015c03394708b57170c02392951bc256a442e88690b5637a4ad48863116a22942c285870b06134429486bb0acd16ae2d685ab0b5216242c2804b09c604ac94380310a76024c21a8dcea52b131494a54718806370a94ac3f5252a518e2c285870d26123a8d2c5890b0611ec8d283ee8a8301249098461014e1504105810901994fb634985850b0e4fb2a28c0f91ac150062c285870d261304a00957b091d50062c285830e5613042b353f5814e00c29f6c4bb091d4fae3388d60a78f16142c384c50d264f1c1fb53d78e56159a9e3d295091d4ef63da8402a65b161c2c18173097a14ac9c792fb912e227a6f8d47d271d371e452886e9b7302840538814912b22549964d458b121614306843299ab05cc29548959be236e466a88951016504c6a24db99be24cb444587b525f636e49dd841b1b8d4eee2c4858728c54cb69968df0a77322942955393813210d21f8c045098e0fc494a938f8b0a161c0908490a6ef21a4458532d8b12160c23c86731af54c7e0958030a62f16142c18c72a623016c201489b8b1216142c1889911362234459847928a2159a97dcab71a8911f623e888f100946b62c485832359060e8da809d04de060c3d952d98f5a0f5296bc60d08714b464059412a593158c1cc930aa417088490552c18dae1e3418e823d05614a8631d9310a50702c4a795175a2ea09627c7cf8f060a0bbc78352738dd614427c7ceb905e23e3a931c6a905ad1a9e35586a70f29496e37387950d56144a91bcc6b0d7631a2911d4f70c6e47ce07082aea35b56a48d28478857f51c415f51a5911e21828cfc6a10d3e1e528a6c0d725812bb631e8aeca28f193423a867a9edb08747b64e518dde394281cc40b241a08142354fcda9da47241b24f6da5ae04027a6c43f08d939de73382f11ced2e8e7e68f6c96ef088cae1875b03a92d7e27283fc810312a42a7407f8102000403f4a05940a2d7c50582b516ed2d7685d84cb211d28465d18a10940f17d43ca4a05940e0aec15b8a04940f2d7415c8a069e93505401892a500ca0ac2159c23505653c5e10e8bcc9dcb13f4ab384f49dab08741e54bf1a5ae03fa3facbf1211242ec26e8efa83c311d498241df83c2077c3fa41e790a6213c41e884303ce0c6a752c5770ec93a7eb2a91d69ca305a49d491cf184e57ba708d13f20ed208e3c4877d0d0d0a7e1ab832e83c71e9c3278823053e078c0f493c69047208c9128845109e0da40ef92d8960f4d249a88887104d0f1e3d392fb078d2c0602d866f0b8a49ca57ecafd160e0adc5804cb3834a06a47774cb1a5a23a4a64ac5db0c8d30761f38c1c96d72c045bd839316d532466588cb50aba2d42647c0372b4917ce30e85f296b3175c5ac4b0d839a2c32460c7a111812b8610b8ae0991b1b9cb3047c986821f22629c6e72c75311e3289316988b00ecac04c438ba256ba61ec7172c9d30ee389962298731bbcb004c278bf25792612c61b2b81308e0b19400874f0e9c9dc4c218cda) (ReplayFast.packedGroup 6 0x56fc30040bd8b9203e405e562b8efe1e3434656278c860a2ab11c41d0d11587e646961d8cae5b7ab0dd0af09a24212b0cc0dd0561583606f8657090a2052b00c2150aae10da33bc73311d619da9d1c6ef274557be82e82ed1e0132ce6598fc4a98b5314a22550588164fb624193ec8f6709e438e83848cc309d4330448d8bd254121f1c05b07c61ed43d9848d28652f0e5e192a6a9fb53f4a19521d88ae48722d5c0350b5557a694192c308894ee69dc886eabcb02ac22c8444aab35564a5a55c9883e3932ae0c53b096156961778301060a3c12abdd57b05da0bfc869557b9e560b9c788557184860ac2ab3c56112211fde0ac87f70f9106be0bf8393035d0c3618691d6aabb13acb1e554d89e2053aaa5c1d728b2074a58ccb2515362c62a9dc4d72b5954e629d9372aa330eac1ec50c3858a430a9a9d18b233d16362c69352a9f316a432354e7857611d45e654bf8f561a1a1f5c22507d552861218356a92706542508548a84713ac9fac5dd07f94f1611181d6a63f012c98f47f9876e05643fc5393899e1334780539195a64e1ea8c8aca83c3034c0f0536f86ae0cca29cc43726de14e29b8c38b25b605fc9e252bf8ee20d9a94cc7af07a9204638a8810a46f0eac96c51ad85e23e22880c0590b9252fa0aec39102b940e691b86c32c5d266e4cd89990061254e4a9894f006138161a2834315ad378e3c682550665185e30b84489aef304cb564cb39f1e43641768f38993b175c2e591009933173c2e485d322cd2ece2e48bb2817b54ec05e4c618a322b34630851f18d1304e2dd85ad0c8d0ace11b82b29787473c8c849cba752309c61c49c5868a0e5c35d830a92134d840e948ffa52e1a1a44ac5d129b6310a445c04b02a120c610c821d13d90dee1bd92988e77183c31a46fd996639a40d38e868d972ccc635856318c919a6472944a845f08bc5e145ab81ea2c022d1c47518b116069c388fc8a271404a19447d8bb6514a184c051019908fe11f826c83df46d413641eb8b96504c9a393e683bf539c11d415d867a0b1436e87070f2e1aec23e883111fe2424abc83090dfa1cd42e2815d108e0d9c0f587770cd2178c021954a82bb1aec3838797058a0cf423e89090e6a189c39b86dd11fe1bf42e288312af20c2402181e703be240c41e83190f9256742f481ef02ba1ddc32486690a262b0c24f8af08a27133c2b181471396180224fc7af0d0d077e19e82c503bd11f641c88430e75118e11180c903b1117e6fd8e0505de37da21ec6a309ca1b2a0ccc1992b49105602493f487d70ea49a543e5ab020f9423e85e087d3089c1e943e587ca11bc2f083e90d460fac205954c87d317841f2846f07d217749b843eb88de127c231888b0bc10fa623785e1093e0fa422f85810b0610544e284990b550fa61f583e907ce54e220ad573082a55ec38d85c1087a205410485130f29127e23185e108be0f942c2858308de225464e4463a62e178423784630816168a231c5e108be160c60981ff08c6127c3c38c990a95304e23785e108be160c205846b1826326624c8c6491431c6c2e0843d0a99225627085aa911714ec2d545e18b06161c636454383361c7c1c044c79bc6131c6da445f8b0e160c636845f040a12d41f2846f0816150c0ee920c8a8b1084a1184288a87177421045138f0e141cab3449f841208142c0846f0f2a102c289854308c9117e1f2846f08be127c2a286a30b57102caaf45458f1a12d42059616893f11bc24f44a587d21764a50445f88de117c24fc40b08d5117e1f2846f093e17742a2845f0841127e1f2846f094a1a8c3c6964b0cb6197c24f85c08a8b0f942ee85450bc236a46d9866d0b5517862f08d451b9e34cc33691ac8bc321a442e8877111a4e4cad48d3c8a8b0f942ec8dd11bda3504a498d76894b1e34aaf850f08be55c224fc4b500360ff4237937088fb11bc211c7810efe40e220ac5b10b6a1054abd43e588fa22541f2955d084511ee61d814e88470f94ac09317112a161c2c1842308f6102c64c84f30ae232ac35d8ca888f711bc1f2842088470f94ac0931708f616042c3858308de0faca7c8423094a271c64c84a1093e55cc232846b087e151429d81f904124df427e43e5ab024c5c23d85870b0611bc1f292bf0bc2222c205840f138e3264250849f07f600c4ab9843f01c62052445c3e50b0e160c25289c71932128424f83fb09be55cc2d1846b087e222a252c4a509322714abd45e188de560423d847d262e4afc44a85e107ca161c2c1842919a23784996840b081e103468f89c719321c6c27680532722152c21f95a48bc316242c3858308364f446e18de128c6226443588a1080247d429485e11a961bdc977825b1b2d4afe44a847b08fa4afaadec4d51a3d56ee02983fca57f133426a8de9257e347aad2c195006153ce26694f2ab2f134426684bb1b5e14ec6d65551802e5542ac0c5890b063162220c49918a64f7428687870dd607f48cc85c10882153aabdd57308ca11ac21e820524e61702ab8c1fd040a55c42a7556783fe11842a7555f8a1a142c102878d08d54c8e99183c8aabb13446d9554d88ca119c3c682050a25168e23284670f12168a9c8c5470a921e249c8531583364c52a9cd62d08c91c6e38b871b0b81514632b8814a86b5b7464053ed81be11aa94ac5d3252946964058c4282a7005c0a948938f56))))) (q (q (q (ReplayFast.packedGroup 6 0x45f41778f6f052e3d8a4c1d5ff10a223e43ce862713061cd24bec397019e16fc2d68235046e1b344be896e924b087410c8925019225124c1c239046e1bfc383837f131d1a6634c899892fb1aec83f900b052e40ea4acc0cf047208d411b903320960a5c7fe495587ca367a49fc6d72cf920362ae89aa8d335ccc34c47778a4e274234cc2370eee5cc2148c627016a0a42135c26b0d311dde3d793f72e3519fe05a9744819f25f411a82372b9a033a2ddc239046a4e8c2dac5bf0b5a16ec2da895486c31e040fc83da86b73b1c1718f988627140c49b40cf819e25f4ba4974f0911033e4be8361019e5904ba5895908e65d3c49f40cf92fa033cb208930819f25f41b094150f1a19fc06789470a4e262a159c5111309033e4be8361019e08e4a0a8789046e08d415581ff070a0acc4c682c520023e4c4a5852721c6172c2f48603101a53ba159d415046e08d415581f90f020f643c085bf047200b42d6801b27ee0eac0a686cd1c61033e1b0821f0b0625f4ba48235046e0acc4c882bb06b64b4c3bb941505561e3432480cf0cfe0c4c4c1435b92fa0acc4c882bb047208dc829835b20512646ba789b0856725f41b082b3047208d411b9415238a0aac3c4968513292566ba48235046e47144e042b3843e5d2411c82bb05664b34969877713225c7c4de85570aaa259c1d389c28eef215c44387df057647fcab7807507fe10a2159d749046e0e1c15989910e020a2c05a862724310d864be9749137e5d3c4e8864d0b1208e411a82372c825054155893b2e961e343c08789019e07fc0fc867f070a261c4c983b7062626841ec838712b2274c10b879f0eee0b1481a83610fed0c4e1db8239046a08dc15d87a7043a414c8148ff506ba0c461af8311062648c2ba7c235046e47127b6c0d31ed95d2e4be97492e9e5d2c49d574f92fa5d2423b8475137d5d3698592cd2e9711c449942b3847208dc1be837f03fe1e2415952fb843a4beaba4c0e90cc60acaba3c64d08e22ac2ba2c6272d595d0e3219741adca5ab2b9fd13d1f720bbc867573d847208dc1d2929aadeb08e411b83a32de95cee05a96acae73032438057378756589e11b9626ae6b08dcb9996e505115cce11b957526ca5cc6609828aa57f4afc18d571f83365c7ab97ca2d18f95cb60539306a33f1a04341919e9bc719646f1572b8bd2172c30157298bae17247c25727a7263beab92c397167d2c465888e4d0d363982b91c03b1235451626884bb22894a8e26684cb096e452237ec6fd25455c867519131034a3c8ab8fc239046e1c7c1c2571d84260844497571badca1c02b8cc423238d5c5e1cb839516915c5610f934188ee4d02b89c86917955c463c48760ae1f1c541d2928cae1b1e1c3b047b78f6e01f2b85d1b927cd5c263d695d49dbb088c0648bea9d5f3abc76e82ef1dd15c1e06e9570ae0b099c16182caac4b0d24aff5519ac4a211aa73c7ad2a313cce8b68f33097a451297dc64d29cd446625b8f3097b73dd455b906093732f6c26884b92231124e97d8492935f1e747b6402f85260a341ce827e80571e9c15b867c804b308433e401d805e0094015801d12a626bc29389b8ae074c542be41ad842606040d6420384061e52b80c0470bae3464a9a56ffa3422a22b7ac18f06f947b60e891ec892f161c2c28496a9b700e42e894db047547568f083f491fb173c31891d511f92a262f78a88add31e1c3af55a5839e13e28c0c39f230155eead2957aa33b467492352799fc60bb487543ad844a0eb493c56dda0ae42ec1778f82acbf1ebc95952e987560a4a477c7ad0742597c93d4883a5d2220c47756d184e20a22b66c1fd03ee075a98ed36b263a4d228b9c0e922e546068c092ae82ab548c8d8813102a95b1e88b8fd705e644dab5ccfc522060be479c56b7ad6e0c04abd56b7ad6e3b241758eb2ad6f0ba41818f9aad671d3c3a18794949329242bf52b187464ac2b48c45d2d215abe2428688acf7065cb3d5633842a155c94e530da61a15f21b9c62106e609fa7c7c53d0e4132ce7c78cb292eb184c30a879492e725d449482b512e529d6b49963293b729d415c89da9eaf3d5c1ec54b98b4a52e2b54c4112c931bbcb244b73970a2dcc15d8a08ad471764a2d569b8cba170430c82ae94fb148453e56998e921d3c27e56958c26186496a4b8b94fe2e4c2928b8a94fb29f42938b8cad0711a45e1567f854e0a32562c9b32d362b12a59c5a7296559e69d18135239d2e4628e8b90958b18dc1564aa5954a0cec562513f87620a4a5d3c6a309612d664ee8523174d2d5e5ab8b591f8617147e05135875249a2562c33915892e6e19d8b9a9803300478e84d11e55300626984d522512c664d9863695372a6c58c839b18012c165828b090a4e297a5c7d13f22692e065c08b8eace72d8415c8a0cac532e0cb148a7aa1fb1bbc1a94bdba1fa12ec8814aa5954a0d0c5ed566f9e721334799566d89a613447ad43ef87de17a4a8356678b920fbaac1c2970c1e560c005826c911704ac44556638dea403ab30c57f0afa14ec27c53dfa7be15fab27ca2f0af958e627795dc8cc316dc33043e787ce1044b1c4f5783f20ac2529cf5714a5593606f80d9088d592ea8780b2894f0f9c20881630a1e129c2e0563d8b9217a4adc563b8f561a32b18cfa90dea3eb20a9c0c502a558be32c800eac5b0a4c052828aab7f) (ReplayFast.packedGroup 6 0x5c7cb9e899f134a06042ab92590f36241c09d93e48a730a441c380cf056a4b342b18557131e5c7cb9e89ce845f0a441c380cf12c2376cb8f839d12e2258c48782b5259904eeb7893a7117614e4b19860d11961b0409d4143835e0614493893b058e24b209dc6b51bb210c40a1813b0bd608ba163d71f1272155c0c08291070e0e74b9e892f12861ea490593a705fa58ca0d7c185136226b43e183c32e6e06bc16347c386b2061414883b1030a5d0c4d84313819e0344148838706720f1442b87df2e7603fa163c239046a258cb9b897112de25140ae851f12be4e8c4b441afabf626ea0c2c291075206bc1488387019e0614499893b125e162432887a925a64b3442b884f0aa2221c9a88c47085a0d744a1855f0aaa24d449c81912e3e152449684990626506a0c2c291058e20dc0c283af13a906161488185075e270a0c2c0cf05220e1c3d4930925a6215c3ef8595006a213c9128887259a067c3289351188e4d248a68099030a14cc409418580b60f84148838725a6216442787a9043e160c06780d1077208ac3bd850323ea21cc436801310f2517c0c287c3127e240c0b78946906f0a441d789a4902700d406793512692027c8e5945e817f1f5c05f47db85220e1c06789a1137e1e749848ed510ae213c3ef8887244a1654623914d006a08d411c89872746271c544881313a61f2c3ddc51f29690b1e1488387019e0b1c4d0879d1daa215c3ef859500ea25e411a8260858f033c14883870f36266496992cd2612215c42785550fbe221c9128595006a269c134d351188e4d248a6945f10fe21dc3e6886b296a14748fa41af819e3d8c0d782b5133106be1488239046a24ec49783a3075e24b44a18707035e24ac9d189370a3625020d7c291070e033c19c82c5106e216a02ec17f0422162406780d105220e1c1dc822b01fe1fc43ec87db244a210c44092212692453499c9351035e06ac134805d058e15740a187bb10f2517a9c0c0cd2d5925ce067829512e54df638b84a92b211286250814909e901be0379588a66b066c99a5367a06607529b0d22703a94cfe7df82f11f194c7e0738030a633032c0628ffca61f1d64351960524f522b60c0927f115a57fa29cc181042a14e240fc477043e207a981c50b27521b9c16c52bfa97610121bac37507614a961d781daa543014c09584e702a13f567ea8a88a4ef1a8c27292768c4318842e0529d807650cc02d88730f6a1f34468807d0a4a50ba303c67301f601fc3e688d90c0b181c2cb8604a53700dca374a078be2281a00ec01d2d352bb600e8aeca52f00749cf4661803a1982918c01d263d105600e841491430074450471b803a1c6a220c01d088123fe00e88fe833300740cc4909803a2422915c01d26053d2600e8f48a44f00749b05219803a4c628ffc01d254147ce00e9366831b00740c651ed803a59428ccc01d2ae5465e00e958ca2fb00749c05145803a503a871c01d271940ee00e9402a06b00749e9465d803a1972819c01d26f940a600e930e8c73007431c5021803a4a5a3b3c01d0ecd402e00e922a8e1f00743875001803a465a7fec01d23312d9e00e8b668063007401845c1803a1702740c853109e20f442192be983318dcaf48c1923e539de73b8e809fdb0ea40a64f6fa35a3dca7b1c3a90521376e148973d075e25826ecc239046a0c144074dd7932a105a101c201040524962d489249bab13348a24dc9897e5c02015c64f005536f602491ec9b570e9499f4d9f870e5ada6c2cd4726a535ae05296ce8b7b16fc2de4d5d8cb255c25d9c5d32a7520c62eb8bb2832b08844184081832a0202689c3e51a25353e1f28d6a9a6b0f946d54ccb87ca332a676c3e51bb131461f28dd697ef0f946c24ab187ca353a534c3e51a6927461f28cec93830f946ed49bd87ca37224d5c3e51ba9268e1f28dbc9313007414a80cf254926063d08a6892d7085494e4959871e2fda492c5b12d0d16f637485bc8dcb161c37247ff84621ffa34cc33f28310d7e96195f886bb0ebc148c96b1356260434c924d05220a6e067829b056a0ae44d1429b98a2033a148c2370516189c14489310522087c10e89a0852308d41488fed046e40844ac8d5d016a0a6c1ae87a50f4e26821aec9a30f52274214dc0cf053624941af829d06ba0a441dc8311137a268c4c4893f13a126f6067934113590a4614889abae7226024cac0df10291c062ba8462852325ac4c08699249a1c041c48701047208dc34c929b019e24b44ca8993056a0874327847705220f341a289968e0308dc067892f13461c0414580b50c4e26844c8c7a52e29262e016801b0299260e0fb833493035cd44c08239046e1a6494d898312c60e3c4c64983930208e411b86992536260c1c4896093070e544c0c5bb1302260c4924985a5a6489c1504983858a25624bed3a327c525aeb138698927f160c06783b9047208d43d492d310ae213c0f9893f1195249611c82370d324a6c4c7490f901a25ac2aa896c8523215447688570fbe033c11b8ab105224cea483c6ff0e0a1c1cb404903909e489442b83b901a20874483831503e509ae1b3826b06d11a6634c897714e626ec1cb870112fa067c3ce8337046e0a2c3138983130a1c1c39a890f10b224944814985adea263a4c1c959019e08e411a8237130925f619b839712fa256411b828b019e08e411a8983130b)) (q (ReplayFast.packedGroup 6 0x4b249df81430cf9008e14f82b30056033c32b81a10522008c00d84810d160244163834f053624a407b828706250b1e011801b0566024401580cf090206841488239005a25cc1d4835d029a38c407d8928853f0acc06781a1047208d43bf87af12e60a7c163435d83420a4411c802d00363fb470f42b38b7600ac0678a7306a209ae3d7822a819f24c44da80cf034208e411a835d04d60acc9d1835085670acc28f89a884d709ac1a283471295033e06782b913ae1ddc4ad435d85220d741d58d7686bb0a44014801b075203321a7c239062b414c85782ef1efd0c4e11c83119cea3a0c1778e96858f0d3c5b1826a856700b401180290036254a150c419209d0a6e11c80be84d708e4117d0711eea0bbc824422b8cae120434641af8902471a0d0c5bf0b5a1b34148875706ba5d020c1c21f01fd05f63d2867c8277157445640bf9c3a4edc71a402b926200ac4d38473135901769d1841680570a441c380cf077204ec327805d0b061e940be822f0572034410f8183017e3c5c98292d3130a215c42788550fbe48944768595249e00ac01a80590c1e17142f4863511b6238c46e91b523421f2c3ea87b9288a505c03e944b0c0605fc18887f68307087c06882b90f4a160c3278889110220a43f088e9249e0a8408080ff277e19f402c80350c1e171431a88db11c646d48d087cb0faa5114a0b807d289605fc3fc40bf827605f411781a100ba087c06782b90f4a160c32792cb2ade02fc0c18be90a6614d414d4183819e0acc217843107c2034415c822b035e491c40f9363258e22ec01a805b0b8a179c455863523be236c384818307c614da0d7c0cf0566155c2998535035e087c06780d105720ffc3d28583019e193c1dc8239046a0b1c33e91bd11e223a436b850328ee48940ab826b05410b1e2e285e72386236c47188dd0f6a1f543dc944b0c06000428d8406856710c410f80d105721e94327924f263a209c91288c30fbe23a4b008101277e19f401a85c529990a6e1ff80cf0572193c1dc8239046a208433d935b11e21b5c281947702ae09ae18a8335056506be10f80cf01a20ae43d285830c9e0ee49b587f10fb2141491288cb05420c547ea40bf845e04ec0be81a12596017406782b90f4a193c05f882711e2493c9df867d0b8a06ba0d0c1a1052102fe0678291017e06864e183ab133902fe10f80d105721f7c07f8101006a1e9446184370b060ee4965956f013209ac282851503e606842b780bf116d09ae06882b90c9e09ac4749225249e0a84a2f91a923e909ae15c864f277e19f496b91a9286508be0be8291128608bc1d5892e84d31264286422f82fa250c499805d019e04ec3278291070e0adcba692d304422f3442b884f10aa221c91288ed26a24d2401585c506ba249c2ab81afa8be21a481f417d827601743d28583019e193c1488387077205f449981af056e5d349698221179a157c2aa872710ae213c49a89391196221c36b8c4707fe140c9ee8936835f24bc7b18927058e57ec496417d80ba04ec0be821f0f4a033c117934101a20ae4327867b11e21f7c080803511d248944438be90ac60a441c393e504d206ba117c22f0c4e033c2b1973b26c508be06782b90c9e03443d281af045e4b8c06782b901a2193c10f822f104e0a8492786290c561e942c18235053622243f0810101fe01d402c826b04c2247214dc0cf05720344327822f104e0a8492786290c561e942c183b904564b2cab783e1013e017c14d826b26d64d8c3ec85550e4e232c3e086e10dbe3f5214dc0cf104e493c965809f07c20ae4068864f054217a4314862b0f4a160c1dc822b103e1554393945f0f82233c43b86d911a509ae4248291070e033c1dc822b006a5314a2587070f9e233c0c1826a845f18a410f88c30fbe221c9fd810101fe00d496580992a5506be1488967075226720a1c62b0572193c10f80d10f4a160c1dc8857109e230c3ef9225086e040407f924f05421c9c01a80970bd2050c465417d819e04ec15c864f00ba03443d2858305220e1c1dc92c91e2e4c14ba692d3130a18ac3938857109e215446587df244a23b42f68595249e00ac01a809702871bcc3e8405d827600a402e8931005a008c00d81431335017602e813b05220ea433396e51aed017602e835d12c9017649d829100ba0eac067813b0572067c11c80290036050c4c5817d1dd63ac417795ef0eae4e020bec13f1295050e06780d10572193c148838702f9017609d8143134e27542c48211019e0ae432783b9047208d43cc899302fe1c1c491805d016a5ab43138821228e4d6c47886d728ee055c18a8335130d06167808eeb05de3ac20becf170cfe4c120a1c1432e7a26ea0a1c13b0f325c7c1ac80cf0c9e199c148838707720e7414d971d028624cc49c892f0b12035c0c087050aba4c941e588830c56215c427884d110e4894465927f188e4d242f5817c82875c7c4068359005a008c014801b0286266a0bec6970ffd050e06780d10f32193c148838704563c5c9828ed50c5202dc05c8857109e1fcc3ef8887244a05f42ca924f05420164932881d0f7e0f7cab7892082770a441c380cf030a06bc0a1813b132625b4b8f839d2e7a08444e689a113aa1c1415a87db121e4ca4313831282770a44117853902760e744cb8527129104ee10f8583019e034414883870772247c4ce898d0ca2) (q (ReplayFast.packedGroup 6 0x4ea49f1524f882600c204fc611013e113ca639540a4931eac3af522d9dde0c1483f4aa382ba2a8a910cad9155605745505215a9a601fa900c5c90b8a42328f4d03b1a7d479655c8c350a3e30b28efc0451d61474e0478beea39758ac19851c7aba6418a8e1cb4d06a12ea62e88ba8a37b1bbc1a84341868252324e7c17502ee38224bac9cf12ea0bec7a5466b8cd647028dbc6e9066946ae19d8bf297370894ac34a87950e0d1c5cd4a87950e2a62611c5070eed189631285c0977b12742864a95ab3e129c6114901920215f23d0ca95177a2f1a3cbc7a10f2e32d238ec3850e321c728d4cac71ea92ede1598bb7152a14945e3519f80aa40ea8cdd3530d4e13e26c2c2a704b91efe1de87770f7e36128c5c78f040e14428c3c71907092a1e19e8a86a2eb1c7caf3472191061c828a6d3532345451e09f96eca2834aa412c513783f60824088503f8d1e0534314903ea1ef0d2c1324c918a2a3242863c515175d430e075900aa07f009c07549d993b20982819c22303a93fb63c3836f06693dbe3e088269ec752a416c4f4fa39e105a3a9c419275232b23a3c7470ea53d26086810504153c6637487768043007c0104ed594f604fc5814ea393661222548cfab15223c625b4c33f16d11f863ca87e09cab47ec06744d989b2243a702c90f09ba4a4a6edc1370061376630a8d858e32170263cc4f318c1008600a802098d7163437585c09843435c1768f36983f10442fd4bbb88e630a25c6cab9117f22fc61a4b8b947a2794512869914312d7e213842b09024a9a523c21b13c51c7638e85c0948329042388a4696b71c6cb3a47538ea61dda1a0c94306822f5a59bcb5b0abe2d4a563c4d309aa133c8a546e98dda1ba42e0462ba8f618aa55ec1990a99187e30f877695230bb48634a838fee1ac253ecd8524a929d63a287510eed29ce05480ea946f28dc37d86f72281298e3c287930d0d27b64f683d8946f43e437a90f6940f5714ae149eb93d63a8a4fdc6f5190127b63be838093d703e407a8e5493d308f46a386a90656220c2e049d99b32109a4ebc23d1a8e082c8008826804300847a449d5838e06ec10549d390ca323a4e7c9751d7d27369618488938f52841a8416b82d6082a4e1d0f9060a3c4a4d4c5e713510b4e16985c092c7258c89b49bf8f5a3d5a4ddc74926a526d62368488936346aca9a49ad84b64bba4d4c5c92b71269e2e495072b61269637a8fbe822f089c08b49a1863e36624cfc2fd1f7d26763e082589337023c1324999825200c24cbc72b0e6241fa4b9c9731edd10f62ee843c9327264c0a0814513b1264e4f4813f13f5263e387875c931b0be417e8f88931706642a54987816600c2342c77f0d09261630694c292f304b40b5497585f20bf47eb4371851a0dc41494973860a57ba3e9d06b034a3a122ccc7d30b3225ca3e9c0f9007e1f4c4b7497381f20264a64896e92e33ff4286496f807e53b24b4c8a50a51259e306889492cb18348e94963860a3c8a4b0c6a905b1257e398863292b71c6c2a64953a3624b8491d494b85fe0c0478049498eee1d741de83b0928f065c0c98030928b1ee43024943867e0d245f24885910a49624a0c161026d24feabd933f1d6d24ee19d90c284f709ec0cb93309273176c00e493786d646c249ac4cb0a5524ce22a92a6926301b4034820a8cb707fc91691870cb611aa497c47113d924b609a86af24bd165601d859492570ddc1054929a7fa058425949278bba2d7a433c5e910cd248e0d9820a92430774288491f89de510a48ec50f02c60542487c90f123a3d3c26b8f30923b12fc2608f38921f2af47aa490b8e2a0e843b04907815a082a481c213068657f2222c447088a187c2a548f1854e5b12474c20b244e1a3a469c4e92d45233e467817702e63ad2467ce2102ea381a0bec47301a6087c8cd88ed184205f2037d18b00dd23268c58a069177462c9b348b7a316467a455d18b24c522268c58a749107462c4ba485ba3165aca2a0d18b0a8121668c5925a909b462cabf4837a3165a4a353d18b0d4d209e8c591749027462cac2480da31647a2354d18b0d511ffe8c58c1e8ff3462c9e547f7a3164f823f0d18b20651f6e8c5934e8fa3462c92447c3a316242a3e0d18b25011d9e8c587668f7f462c900468fa3161a3a3cad18b236d1dde8c587948417462c1054709a31606cc34746e18ce2536a36fcc5d147a11cc63e46d9a3ca477236bd71310011b062f788c88d6b200c3dc94ce8d2f0604b19467f87520d5a33ec4f918c1194625c8db68c6b169495a462b93da27ac28d89f08c5300549cb427d84fa0e0a2f6c04b2a8912564348897092917ae28085ad28fa50b22ddc04b029916b628091f48b2b03dc2c042c7858e321a2b7c21915a515667028c35068e2ae22a9ca3f0aaa28da29cd3f3190914de29b8c7318fe156463245378a6e157c2a98c788a6f31ac2aa8c628a6b145463f8c730aba2ce228ac431167e155459b450595b2155456844318aae158c63c442f885e1584563442f966e154c59941a180b606821f1d6a524550d76a858a63071a29921a7d6d7060a5b4a189c01724290b1e2398475193d0ace1598a910a4e2eea159c5210a462a6214fcb8b14fa2e342918a828537309c9d441a18a0205cc090852b113e1ed444b94808287139c95540cfa606058c286402b90aa23b43cc864f08ee) (ReplayFast.packedGroup 6 0xefc78c5181a2623aa40d18f44958b2b145c94e6dac2e3182733c54311de46042be4b7b9e8a457417890e096d32da45bd424f84ea093a625c04726c930460208e66978f00fc0218e6c972f28e462c847518f502b60c780ac827704ec59d4b93a506150ca4d4b6f8f6247f25aecc65146611dc6334b2996522d725a4cc4b178e32d2594c4d1099a422258ecb1d16920e345944b51a7265c9c26a90ba96873fd484990530bd6429a584c47708ea30424aec95d20da1bd483849ff968627fc2398b50918f2c245c98b97118e2dba5cad673172912ce25984f2a6df46642355365808239d2504cb85141211dc5c153398ff6438a989cf7b1eba5bfc42e424f849e1702987c24f29794c3630c8288a60716dca7c528580324a1209dcc83186604ec63a52ef8f1a0cd2967c41b24b54b2e3068630a52f3bf47c282ed20b11aa618f86a91e290dd62e48374a34f20bc8d3945e86eb54fc1fa420384060dd290cc1f703a524e68ec893880570aec01549098522242239dc5d10e75485e270930e894315cc25040bd808202f28f9d415252d19862d38660924b16dc4925035a3b240d23cbc79f0f2d09ee070827a92171eb4485471788ea4b2a040c71701014766b208022a3a714ec26f85a70892009c2d484b0a3530234043808f004600c23e0c23d0f81260629389808cef1e6433b45818076160247ec60f11f93c5e15d8f16a2fb1204b8c5149ad524ea28a3c23923e54126148917c9f2b3bb47ba830520e1293e5278473294a31725ddca25177630c278ac641003a008c8ff90210bf5378e17f83011e35313e075820a97df07dc9a542d38062064e0c982d29337132c4cd4ac7958e59ba5e4d50d24752cae76782ed1ffd2c967bd8f7d1eba3dfc04f8f6a95373bc47bc82ed2099189600e80230c49266e26891a892eb2c9454d468589f213f42b984b28b7b423c7bc83051de112a64ba8f14890f1a9499c4485841e451a1bdc4a9072e16f21b5c30105d63e5200ec48713360dec06380c316560a44800836b003a1214342863b0c820a1437492cf066a309c214468586f62cac9b2899b018e030c3424b2ba61a0dea342c01d090a1a141ab84d986625964800436b86f6030c063801d090a266c08584d905224d94800836a89b30dec08582870d110dee1bd8bee8987153c2a684df0afd0dee00e84851336121cb32962b06620cd4824932706ad0dae1ab91ca861b0a34084827e822f130c26c914882130a341b58292820718dc146401da3b200744cd80c30472031c80086410c761ba41df81030d061a047a4837b0eed040e4cd83bf003a030c11c80c72002190431d86e9090a0a1c9b283570666040c14292cf184e2f241868b80820708e4084810300ca4edc105401d890e2cac08b8641133608e431d86e9090a599408a83331bc60194144808b23e6313c87180dd049e0b4400e4c4fa5de09fc2d896c096570a0c9678117133612145954b559f4636dc87d4b2b93964f8a2dec39b165512a65aa8395189d0c86620839b1651045e4cd8321063e190411c863b0dd212149b787af090e485c08b922b01164c0a242c99b0b7a474c989829127961214b0692192d5e5a9406380c3200218eca3586e9066a594c125824926f647fc38d90290952152c4a095110d61486614892192d5d4f2e4cd91d3018e030c9898291200216f4047848723b25a94b15863b24320cd412591ff08522a54953453f8afe15f429f84f8a433190431d86e90186031c1a5917f04c204240818083260932ae28f8caa98932a2c5618c4f165631248a38c4c8c4318843bb45bd9336476431d864123a6031c06182870b7a0a448ff86e9049648629dfd65924314ede0989028a73f153c26f895a95d70b140bf8e809567488456b499bac522bac4cd4aa395e62acc5518af4a72f0e9413f42d385220b4c1c1538d97020a7c9f7850f2703104caf553678262082a9a8c5152415216642c91fe97934e845e44197804e065caa94b6996d22a125a9cb1516a54c8e0c9902897934dec1c14b1f84320e5c5e34b1596aa2c540ae8b1e973b2e745364bc78f3a4c8a5cecaf5272a2b7a575d1d906a62bac0478285259e4d42575d1d306a522b657a8a6d15d629ac4564b9997922e645e3815d17390b4e13c82d307014d462438429269f366413053419ffa143a1aec35d15b118968108624a61b0a1c8ec529f8ab64c3427e421b84362ae2949cb3d190a57ec60640ad815a09fa253c02d094d38169498e05253e243a5b5c7f7205118fe5928b6a8c731b2c2af8561167d16361b9828c821f18fc3d586390e1e1632083c10f020e082a635cc6b0eed25ce09c8972a67f582c16a53398d4604da924c36f1099080e0c882029143103445051238e2a492260dc7130eed1c863c4876284070804101818f0e41132626e84c9224518c62e78c1b0c614cc6b4e93308f83351c3e05331acba408214dc29b27454ca664696dea64b07f40599000a60b0efc8008031041604c419a455b89fa13e40de853f0af905ae3e8816a885f10bc6398c650ab62ce2981c2d120754b8e42c92730b81399e0228e66977b058c5de50698b82307e3758c1e8af315f4ad28578a093196412a4dc9a0c24194835904920d237247ba52c7a39e4f8a95aca7b0a4e2e0a940cf79211e0bbc826527f877a082a932c7950fee13e2634d4f518d1498e8008354a4b7)))) (q (q (ReplayFast.packedGroup 6 0x1d1431e864506ae098411a824904963c64576849b15395706ac88426aadf2fac4e64aff87362bfa7ddc3ff2add26964d28fba8daf1b5c11d55b9a31e47ec27a4aff87222bfaad6cb3f07222c6a8c8d1912b4b0f9c953498782960524913898695e34c7c2364adb8d5e13ca23ac92f15b611d457855a1948a1aec5214cb987360e3c607479b8f2e1e6c3d28cb88ccb19943bb531f81c64c7aac8c883179e1ddaac6cb27071e2feaac4c93d2a62070aac2d53b24e555fe3c0971097932f248d84a0f9476289497e8a0eaae71dfcb8649f988e227e2782c7c115d932be61f850e83873c1465741b7838606dc105544785fe0c0479c5125802e511a332c7c10cc93e3e3a186ab1f1d308ea3c853d18464492ab4c0b31ff944f65ad857a930f103c22e8455130d379626884b91bc94036b31900c872717a40ef435d86ba55a489e435d86ba14941c955718522191438787608d5b4eac5ee86ad27a94a8e800833487170e2c3658b8894ff1e2453f51258d4e49f25c4cfb91b6e4492581cb030aca2e226ead2a31ba955a626584cd225145863bf953ea297473c630437faa1a2b8c1bf4dd59baa452c25c9160a27b44f4268912486ff0dfc1be86ab2c09554e0c88548aa7710aca9d8426aa7f1e1c3c68c6aaa771034244436b86d65cfaa9acab721b154ae76283031fcd544616b96711155542e41895aca7e7176431e914529e94826363873d11922bb2875c4f921a747ec49f4f05a7e648221b5c36b1fc60b9c87549fd93fe27f423a8b40987f1e1c3c6878f18d504c609882d892c723242e0493d92c624f47eb83031d7d2fb60e381bb11112f6638d854e867b0cf41a2833917d90cf65ec833d187d3c0e87d84c522210bf678182fd05ca3c12781cf2b05c6434a5bcc7db16f23c0a544cfef151242026ffc06f041602a401849eb93d603e407d8dfea2333a1c83b80f71c712d8e5b18d58920f02a44834f038fb64462426c129109931a683f907d0e5641e2562ce6901ee3bda501c0b1158927d618091028363280c0d889f4989b0814992497992f231a45614979868e0d0c626492b92f224aa175c2eb06063c0a634c34515e5311e0a481b300de00c257ac2632c512ba65748af50a362bea55fcacb188e2a32291cc69157e148c2908ad6a55b30c42938ab8a4e71b1c36485c0a4c313e42848f32a4bb032c06293be9ca708a441bc8370199381670290609c1b394c1828e0c96f309e42e04b6d96da2c0c5c495fb17052d865bc82b516c145e68ba857c9bfb05248714a1d893613e2317c62f04750e4e50e8392939f273c92e4c939b6e43c2620cc932189305e8bc8c17188241fa381cdfd0e06419a8b6c66d0c0944669a185c0a0bf17a4a4a4f3389f213f42838a48833b007c0ce89309d834984214496990c61bd44b44cab995632da1e6c21907993abe18090f29927445c1778fa293971d6421e425193960944613825302ce49ca62ac2e51ee5270e4e18f9c98830bec7bb4c17a2f2417a5ffc96123f604a427b4a85950a15fa5fed19908c92a169568a8481fb03f461b4b2d87120e5c6074393965a2ffc1c98c5486435c5c1904b1d85da432a53bceaf14ee0bb41829036958f45b479984cf2231266e4cd8ac687170e2c58e8c4107262ff249ec3011279258e4b18fb487172c741cc838b182d296e25d84d51d81291652d8a4514ae11d46494a4588e211dc5224eab85de435a74dceab1d3639fa9e1c1450282299a979c7e91205367e9e192f2927f367c49f5507a9f230dc1cd8b26a9f30e54b924b2d943a2cb2a7ac7490e7a3c62a77c6632dbd53b6b4b92198f62220a0e4c1fd243106f60e481bd0415534e4b88c60a80719b477f5367838a06e41055261ad06309a196c3bf17320cb25b2d26116c932d6226952c992f5cbca664a5b94b632d42398c96a09736dc7784f71a8063ac2702cdb71ee92e8e0188b99825a4d9a53fcc1f0e1d243e777907f05e2412a26dc79502a1045e702890f09b6045a159c2b31731297e52f8a7e92d704fc4b54a7797463dc252fca7714bd2a161d481da94ef29dcafd8a84a7c30a349f08292a99b4a4c63e54c99fde41342f59086a98f107492d54a190ba225ca5054c58c36110aa61c5b7088552eead085b72b8149feb6a86a5026304c4096927f05ad26364c68f94996332c485b54a9a36213ca772c57d1dc95296b7793e2a91b0bfca4654a19ef63e04ab48f72a91b0bb48255481a7522e02a17cf771b6e41ca9c1c4cb09a63bea540c5c9285e01049c149db93b62a02a3ec2f905c63dcaa3dd2df27c5306e3d68c1aa8ef1b4c30fd67126a5186e30d861ea453183c7b54b97a4522e5aa37c40b27c5517e0269422a88729bc3585419827e3beaa0ac5e91eb9503ea599696a287450c55b8fd6a45348a451d847318b526364c68eb105f63c021b0c46706c21192a01c3031f114ac611192b0a7e70bac1808f92a7cb374cb955393a7263e129f0c27107614f768a396c1297948b69168f76a0a33df482882ef214929be09585ba8b33113c2cc49efaaea191a4f3c12914dd24be4f7892f13cd4f4e233846527a207e41028790a797042416d53b78212548a2d1cb2f27c6102c2d18972a7273bf418290bea5c7279456a847715a525ce8428ab71efd06164b981848b47293c2d18a38a5bb4b749714bc7808e2f1a9b2c8830c8d462e8c58c6a9e33) (ReplayFast.packedGroup 6 0x3c625cec2ad0ffe0d7c3c684a6953348fc71d4a93a64a0d42211c4130846430a52ac1bf188d27ae1af8ae505721e824ecc9d913bf277c52a47a18f425bac5498a988c7327ac88c445b8afe053c36786390d96116c2928b9c859f0b3c64841a9a9364f4a035c06b01d5069e0d381a91cdd0b4e148949b01620b4a63cd6e709f92cde6c78db71a512c6678c835091e7065447940a993660a24a5e8993015129760118351077e1ba4b249001066a46c416886a5006201ac4ea8c78944715dc6304a21a0ee42bc1808f7e93272c64a4d45178a2e06121aec9b3195902a6054846c80bb18a4a98805c855352ac45582a9267d045e08b835d13260a1cae291f9079e0e741d594b913c22806510835293c30eec1a5882704c1264e4c98a09022e264c1ae83ab07520e745b649df94022974afd8a2293b3277c29389e093270d7408b83cf05060a1c215956f13b126267a28e5f13251ffe4c482aa8acb0a9c8714561848a00c222dcb370ac2159465b435d822e0eec3ff9575281e49143c0877f044e0d74928835323d20a1406180c701924b5414884270856309c082930508b648d28f4c28900aa47e48fb91e90c3202a406d914704fd494608b87ff2aea49143c094b906960984928828525aa2762928c227077647e4ae2882686bb045c3ff957529724c0cb1492450f020d2c1308bdd23d20a1406492d506b947a68fc91e8a46b104c63051e9a48a1df414491f72b8a186405496a6a2e72ec42938a8c997332e4ad64ea986964d3a5e0c6370511295e2a18e67178128867288b8094375be49f149e194ae286c0ae8a2093bf277c4f889e102ba27ca342d2650d0929fe53f8c6a9cbf42a475480f51cbd41fe1a596be93b30d2c4ec4a938a36149c5494a138776306c2b895728a2f285c50985171421308e91a82b0941f283c4fb45b38b6628fa4c3c2bb1855219e433890c925341cc83f84d1285d1306843908f09824222487d2c3250645ca30fc5b1247624a21c5c03b008a381a08bc11706ad0d763148258827757148f495c2822f187c3d889d70ffe045c142811509061864323835d04c211bc89b82370c4e0cdc21392a9130e36648e793890a0e122c24e95910dfe494413b803100aa47a4a83813a86bb045c14182850ffe187c30c969706ba045424182610be64c0c3d895c5226e109c9548987134236648e7838b08c6308cae1438b8afe053c456890e86bb3b74138857f06ba0e2a30fc1170ffe098414281150906275c3228619046e187c2138dfdab4a366230fc1170ffe0a1408a848313ae1914ae291370506187c3228261084e255c4d08381297a449449f4bc18a2a0daa5d1d46f0911275eb048260938f052c6fe40e781ce09623ffc7ff085523a611e8d47046e0a94122827317451ffe244853fa8de109a22dc4fd09f214fc3ff440f818a032c018434d863e52aa101c2e9291a3dca08bc4b30406045c20794b90192032c06282870522503c21584272552122422e922700624b0c4eb89a10699103e10181170966032c06282870522109c064842b0912103c018922708b64b0ca9d8aed08ba51b44d089d713760d36ac981bf09fa23a208bc203050e271ca76826108564bb41a683bf281e4d445e089752a1a15f427e811697830984600942f140a2bf453c80ed027e2f02a76c203138e08f46a39303050e0a44215842725524d44ac294e324be53b2ac2c23d1a8e120c086810520524a9ca82c7f72be953b698191a3127d4d468f792fdadf604940938f4896d74bf47c1461f8e92187c36849c7840612cc213842b0c7a191414382912552271ca3689570bf22f3c6cc89a115da53d437486b126a204340828b6aa6a30a1c14896fb2b0a23a297ec3011b6e423a976d2c32b9a1222766c4d31b6d2f0676f8f1d1e4e383c5e08ecc856f2ebc15b8c7aa30f0c9c1a844259b321092863cab72101313e7c4837f956e423a190c931064a313a08bc32112ea0dfc08b490f83b61fd4190890e9a872bb438786b099b739d46db8e889923350c9514c49848609825dbc57725492eb666d941696b322f4a598b49a36e0d4258fc1ff142b07e40e942038406148a4c3d4b92c8523a61058184915b2ab465182b7176d1c66215845d084d12ce130835684172d6450842038512574c1ab820304160e8c1308351064e1ec411e8d471106090ca7684fd09f23e3cae0420b84060d5c13082892ba60d4411e8d47063e0c9c1d8917529da2852101c28906ae098411e8d472ba6304c19b835122fe2d341938243040607040a4814b036a082c81d898684070a241c38627076245d410195c5022a461c1c2846f24aa1bfc3c4857d09e6122c09584b32a0a04ee545813b0e32312428a92ed186d1c665459351115a5a8438c8b1f2db62d2238cd0c725fa324209dc13b171a0f1c327864d1759080e1d887b1182608a4441842b084e57045e787190406082c474842b2d22109a8f4c149029647a29b2c32726c957be45e91fb09f15706ae0842aabd7262415755e99b6e3dfaaf3cf83156e4222259d30329da15f42595585ad3218f4a9d9585084e2bb427c8bcf0d4d53de05594f6a64b44940a8900102520cd24c3c42b11d30efc244842708aa1174207932511d2261c11455d386a2574c14483af0ea21d143ab863d0c8a0d5c1308243046a45fc0a78f19001e0612ae9c35105121d6c3ab84f30ea2)) (q (ReplayFast.packedGroup 6 0x23412a878127ee019c0eb814f029a184c3c4842118f252e48f1964e84ab096c12a48318152045c04780671061216e0928149094d20c633184890841207e8da91a1105e40f4a818fea8cfb019c22c45178b923492235d31f08d512be2dd83b1024e04947f68384878f3c7418291288153019c21081d72606045c04780750c4e58a412d80a92346216c1c3828705060ab41e383bb06960f441ce88ab095e061425a9303234629dc7848f0b1966179c6db8e772a16217442f91a10f72499c37a96cb1ed112be0c28a771e123c2c65985e7106212bc5668db71cee542c42e885f0f6a1ee4933851f0dea47d47b444af89a613447398ed91d92010402f8f44878f11bc19b8351275219f425784fd0aa22e943d0862b15ca0344327881f078e2aea257c4af0a2d216e0eb9303234602a4b14806710b60d2c86984f9127e033c63048f3827e3c345a3485b83ae4c0c8d180a9022e58a412d80670842023c1a893a90cfa3a8c5d287b1030a0c8c91d91fd236102a60eb93032346045cb14808d010e096c033842103ae4c0c0478023015248c4537812b284e03144e384b509c623cc1d483a310b60d4416d8cdb061e4a046db93132a1527b68458db71f0923ce047835d230a26d2054c1172c520234047802300ce02a4b7d80c5039a46a44b88c7918c10d7614489eb016204a48d440a986ba045cb14808d010e096c03381d72606023c0548c4f207213cc0e785bb177a4f8a054c28901522f748a39530815310846278459207213cc2448e670151116692d835086bb045cb14808d04b6019c21081d72606023c479835d13d60a0c156885b07760f3c1d4868f08b253da4f5ca03051123ceb14808d010e033c5ee81290696438c656435d822e58a412d8067011e0d7414182ad10b60ea40a785bb177a070a42dc351142e27749d496f686bb045cb14825b00ce1084047835d091211b405481ff03f227b21aec42106a24ea41ae848890973e0c6db908880cf045c04780668fff06645ec4067822e58a4046825b0046019c309878d27c6212c3ed80272682127429147db811a46a42d1c2730ffd019e08b808f00cd108e3bf8cae856336dca0a406783ae503cb1481d70562168c1a5842300ce57bc8758185075249840e140678846168c8f482b100cd070e3d0862b05722b92033c4b52c520d2c0eb930300ce311c6db95e91f0a57b47c44067ac520d2c9818bdd2972019ca378b9680cf045cb14834b0776023403381c305060e741e783a913b21a3c2dd89eb004e102c0754423ac52168c1a591e90562075c211930318c2102c5cb893d1c620e7416b44238776045cb14808d0046053c89293f7044a108c63045a3a3d20ac45d285a28ddb008cb7d80c514a90ac608b9629011a096c0eb82ad056247cc14182850fb6279c63c885b06a23d5c3bf86ed163e4f7c27c46ed855a09cc011806724624d04376485b85620814b3c93fd18451f6e08b962904b60ac40fc82ad050a0a0c1388273011a26cc8f481d70fb63d5c1a5877f10b62c7c9818b9708b62a1416b8b7a90b7008c0339231123a1bb23edc1172c52096c04691f306a259e4376d4b9184517d68458ab71f09146679a82ed21a9129e1a895452ca50b4e98f841508cd075e08b808f03ae0b4c21084890cc61e3419b9629001e129ca7381f7241a4f8a253c6450842122423786270046192425391ed27c5129e65188f31559075e08b808f05a610842449629011e008c58c863d0c8a096c04384a7011e008c31e864503ae34a43c2878b1b1e36dc8c5851883af023c011863d0c8a2f3c322808f00462c642fa8087011a096c31e86ed0bf6216c57681d708da17c420a937d28d5075e01181ff03f2081498f8e5318f22a4c0eb46ed80461dfcab9953f0dda11b42f8857528d51bb61028a231ca517d612d828901521c5413b91a9032617ec3768350894f1eb4a73834b249a07d40fc846d0be20a2405492830fb64cd42b886d1094e0eec53f45f18046538c20a44a7a506284c63042d3822e0b4c047c08f2c510b4e08b863d0c8a0b4c25382832c5217c412d808d0be9129e16996290c8a18f40118c1d0be2045c033825b011a129c14285f5973a17d2253c289094e17d642593e2894f1e34a778273094e567a169c023022e10742fa8b1905a60eec1048d69172e2054a4e828914ba0d5a58cc63d0c8a0eac3a2875116310b4eb1481170bea48d420e8067011a0b4c52e8b9712e548d612d9628a4131d2490445f5822e58a412d863d0c8a023404780230bea0a0c1d587450ea248fc58c45f5822e58a4047808d23d2096c31e8645246a0a1491f82ad0bea0eec5d2523f8be22e7400745f5850a045cb14808f0046096c31e8645055a29742fa914914fe1eb41a845f5972e38042fa8cad0f5a49343bb96fb0e7a24f252ec117011e008c046825b0c7a19142068db915da1c3c8d480cd0326493452e5235822e58a40478023011a47a412d80670c7a1914144923528760b4a91ac78d001e30741398a9529dd0b4e011863d0c8a0b4c91a93e30a46307c93984f309362bb291ac7430e9e31ac4648e0085a70a2420689b30e1e0b4c40a80e3263e064ca5e51e9883a045a88cc3d10f61430ea9893a29e8b0a5c0ef42b7856e30c265bc35706a209841938243001e29d2623c5bd17ba4a022d9ca170d7616ca5e7d4f506a1255e5e78d9912ae) (q (ReplayFast.packedGroup 6 0x19041a8914918c12fbe34086830c82098411e8d470d564dfc95583fd002e00645f78ca992c224fa5f7c2610d021a0c31d86410496312478c8dd929791aae11e8d470d021a0c31d8641084e2d7c2fc8c6b23fe1aac8e78caf17de0d4242cc23d1a8e092c192885895ff2bfc14f4c89a5ba318257fc265011a2bfa61fd03921f1131685884c5217530e614493ff29c92ece1528a728d7f1afcad84a37aa0e28da5cac0ab26dd2e0e275943e96f31b1c39e87491e0927d617989f48e13080438448678076219a0d0c4bd034117c6a3485f0886310c473649ef803a27ba380c1910e012c263be8b088dd71bac6b44b738c2a3e3a5b8c0c9256119868ec8660933308e44cc417d8c9a05f254ac5a915292d1e1ef92be96171c6c9cf49e9847227a2384c1f50e112c263c49248858f0b1c4fc939514892c0ea9b82629483126c83442c799120b1c5204aff85ee4de48bb4ab585ee55148bb4425884a09824ffc92f16122ad24fec1fd040a55a2412c6e9104927e64ff89fd08ee27fc4fc89fc858f11dc1634a93849617ea543c77f255d285e0a581490061069e0d39180938703ec07c8e02933f2a1caf882b92be5209662683308ff7096c21543d5a352098216ec243187109365aa8f03222d064e3fd824d0f1a4efa074c2dd140224fc16e806707aa176c323861901d218549ea8a55260652e40c991b10696473c5c04767847a351c3b342dd85ee0f5498180e922ee54c40948bdd05ba49a460b899f04ee20948d48264933f0a249ea87670f0e49722c5cfad156e440a17bc58b142e0bdc4cf8eb685ef0bdc17a8ec88b17270c6f18fad06063ad21eac0e907aa493452a43d58b1603a41d683d524e24f2460b8a099f222dca4edcbab1f222a9a2c5c0e907aa49c48bb8b792362162c961890f050a102c5db8c6092731dfc61f4815a0d6407c742907120c22ecc04b86bf80824e121eac0e9075a2d1a106cca92d8e0bdc17d8fb481d3083498180e900ce176c23e86471936185430c828929c601440668a930146028440a8383172e5622074cd25041a4c0ca5c80e91412305c1ea8b83172a149c4ed43d587aa1e041e981f9266e24e41578a5f04ce231c1a386bf15fe2dc41c78b0a841b03a410692368d972c0c3654d259a4a083403385db0c8e03a498194b9069618540c98a01127d349669280e925b20f543bf83d303ee3a8c98194b904ca0a24046808704be09649ee83309d47349407492d9260652e41ea877d0efe0f4c0fb81f529c651a4142838305b60cc412c825e9a4b03a496c9303266e4e2c16b917681d303a4b144ca9ad8e3abc7d14c93aa6245da60dc6e90b824664125840d0bf52fce6498f9c97d3475c9f140e994aa03a47c88be916f25be46568c1697d329548bb8bcf8bda099235fcf9d21f243c435f8db681d329540748b47974a305a074c22914aa0f048bb8b4716f24b0c07482710f3d2de62448b9709512d1eb7d96d12791108e9a08ffd0845285e17c82f305f63caa410c7a115ca2084315456184e6158217ec2fd2d75064e16c819305ad20961388a0485375bf450b420d85362e5c1068a1b06a51e7e5cc82d485371e7c106863d00ce176c4128b8122924ea44d0829a92170c7c49f482580ce176c31e80230f3e1ba452a8a01127a1eb61dd84190912243c3318c1a8f3f0d4c106ca5529ce07dc0fc820d08de51ec5cb420d94aa539c0fb834b0f5a18f41dd802300ce176c106953f195e4a2c8fd85c12ae2126c89e420d94aa0d2c3d68a0107760834abf890b115624fa106ca550696280403385510e862d1c49f820d183a24f2106c2c314aa539c0fa820d06961eb401180670bb6189c19b823d29561f049ff8b7904ce192400787a115ca18ac068882105462fa43cf882517e632a441e9398968f1eb41dd9337127e22ac33184891279280652a802300ce176c02995bb14020ea40a4924d08fa326c32393031526185430c8bcf27aa2e5c5a34c238a1e4f8a5a3c3a92b11280652a8c2307a20eec03385db0756191c441952702865404981839d1a4a52e4add8053004605345a3834b064e19845004b478de22ef420c840b172e2d1c58ac51526da2c54736d69f18fd35a6208850a9847019c0298c2329c60532611c0670bb6014c0a681251846019c52a81430046176c31e87ad1a8732bc9f14a5b94b63f7425e8ec888cb103432f84649a4b0b5c1df8323110528fe51f8c370576320a65bd2791ea9311eb8183b098474c343234c1d883e09825e7d31f233220525ced5632a8129561ab835100ce29549678260813f42847fc902d013e425a55dcb971ad1295611e8d4704b6295403385db06a20c7c1938abb16312dee07c92f8968f457487082ef1fa1069e0d39720963348643234abb95760612578ce3f01ee3a4255ec41927512aee65b893e955b0aec5934a9380461064578848894bb297485b4565848a1592542c24521c529fe177905894eb28f461a8c8125f6317252ece3f1f0607ac84a4a5580ce050c511d2c706a126d620c89b49427438c12c4831aae6350a33ec12b12e10956abf8c9a83af29d4a5c411780464c0ca298bfd172d02a62f3851680cf075c05486132d2e58a408b8831015219f450981d700ce023c011878127ee0954043808d0696003c21086130f121e34a5c930323c6288caf78184944739b42bf8abc942720c4054867d022e) (ReplayFast.packedGroup 6 0x12d404091a30d461764a90802306a22d6464896cd12ea18ac1c0913120f2106c07d8e5685b31a8c12d842900e2008c1a885150c560b641bd4553a3461a8c2ec95210c6a10ac21087fb011a2d641a8900103ee08140b4816107ce4a3c772843f28a11516351802326961ebc0fb8d428a2b270c0ed44a381021a0c340943b22990f9e8e7964486f31b3c04040e9a4362f02040c0810c8603a2168d4550496591a167d0bb216e1bd452e41fb8c8218ec49c81f503ee07e4945920d23fe2d6cb258a94815f152c4c58547015e465422341b18aa628e2040c0e90c761904011854501020eec9a592990f5e07dc0d89629069607ec875841b049f4b749f141fba69607e494c962904b647049a6802314de55442f696fb297a465c7339327083e13ca0d8c24f01d2020494c81fb06a64d2c0fc81f70f5e4d342a2863b0c82008c16883fb036251a406680a706f24c9c214922b28a24ca20d8c545004603a4320863b01024d343d7929903f60d4c12782d107f61ba49a581f703ea0a241bc9327085248ac32b8659265206c416796e086f3093c2a2802301d2190431d8081269a1ebc94c81fb06a60b4437483bb0d02106430b42d188565a2427c86810afa14f478c424f81d202049a68629269607dc3d785450c82008c12793270852587c915424f81d202049a696fb2aa2008c320863b253207ec1a986e9269607dc3d785450d02120478c824f23225202127c2891eae0cd41bc94bc83f707ec07480810f5e08ac94c834b269a0eec2a2863b0c82008c13082990d02093ca718ca885334c9c21486591bf9093e07480810f5e08ac1448637253207ec1a5934d07761514340893f12c222ac1bc964f17fd07ee07480810f5e08ac31d934d2aa2111c94c834b269607dc0fa85450c82008c13081fb07f6139c2769545195e15241278a5706d629ac218829926d9093e58a836a83f71aac21541b1a322309c91986572672128c1274081ac521514074802301020fec0fd81b1050a0b442e380cd01460f9c20f93a10706130c2be84f705ee46c412d897d06a10f9e1fd82d984c208f46a382650a2a0d42168c3fb018a0b6420f841b235258ac168835105ed0b46800965305a2209216cc26104ca45fc1a8824b0492270c8ff42638eee17ec38d41b181d21ac4b15868d03f6151404083fb0362021c20d826305ee096c78a86af127d098e9d0802309ee15f40cc84c305ee096c1a8828913d6451c4c941b18d621a340fd8545010203a431d8641004610a416c84df03620d441f393e2836318ec3208263146e17e49b69647125206c417e42d98d6203a421493a12c56151431d8641004609941a883e705b20982358c68d03f6151404080e90c76190401186830d02107c20c86b10afa13dc1328351077e1ba43538825a3fe092c78a46b18d021a0c31d8641004609941a886e91e322a4c38d468d810215140fd81db09be0724074868d2c56308a346c1fb010203a431d864100461a0c340841f083209941a883bf0dd2185e354893e894f092c41241fb8a8a02041fd80e909ce13b40fd84a707aa185a253c0810a8a13b407481fb09ce0fec2538617a74258ac32080230c5255440a695450452262c30b91970d621a348ff878508ca1e540758247279e3c52253c5450102139c07481fb2c5613b48c68c2285b30d448bf92a70d62306a0fdc545010203a40fd96fb05b10e068679139225a17ac80442d981d2151404083fb090207ec11495510c52307414494c117661a3a0fdc68309da139c31d8641004607ec8c68d4283f718e460e408181d21514011808108420e0416c80e90c8215141c0968909f207ec040842b010e1084b0e868d27be46a48c191b1127d0e060fd80e9010210ac0468087274258ac2108545004655440a692312a8a049c092885b0d620e04b2991ff12ea2a9c51b840d0dbe43ca0fdc0e9010210842a2802303f64f8c16cca1d13d107ee07480810856021c9d0962b0842151431d86410046285c06293e30822102c1f3959523fe543c24d8c8d0d620814b3d93aa810307ec07486810d06151431d864100460204b4484f90afa4f7c29e89011e320b641a8854312ea0bf2040c481004655442238081084e22e41f39610810302342dd8c792c9e04942be87870e3e02042538c9291732d7c13041fb81d21a0434185450c76190401181fb016a032c06283d52d12335c8cd91ff117224e420893ee917315cc27c923b127d0f5606281490c720f520fdc54501d218ec3208023117207240fd8939143a14444f4c41123fd07ee074863b0902151432088b92d1215cc0e484f90d021a0c011923b13d2021c046890903f6466c8ff82f704b64ff41a849e996be2d2458148b981d2151431d86410046052c45c841d27c624e4629850b08821444a3c918c917315140a5814901d21a0431d86410046109c9f183e70822104c1a88a1304c518e60a487668a2b2d34729437b925218e44ba837b280a1452412c6830d02120478c89e911722092578c0f51cdd270e06580c5244e00c4251c4a3128124a672f89c315e11516b1480e915fe19040118bef0a8a376412d841b1a4a4c9c9a6962f08b615fc5948b6b12513766074864100462bfc5f785451bb24c9c32c8ea89bb303a40118aff17de10ac13092ab1ad345fc49f4bef8c7619043418bef04b6107469283bb269607dc6444d258c76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac0fd80bd274258ac132808d04be0a1c14184210bf247fc16882998bda510a05ec0812c5205ac0fd829904ca18ec3208287050602f492a952106de106c1f1cc5327c50dbe132808d00461084b44819705a330f4158d3e30816323422189fc832f45e41d840bd810258a40b581fb05324e84b158265011a097c31d8641050e0a0c0cb819f074602f420d93e30a22142c26f958a817b12d412f863b0c8213e416880bc832f008c1d882b108364f8c62993ef2752065a158c4210ab613e42fc964707090a6699382992c5e22f44c64299a742561c3d7932703ee19648e585fa83f758a4040816b04ca0234011841d053207ec892942729a507ee320825f04ca0234141863b050e129c20e823d07ce1a0434182d91a8e021c158836f074607ec9b0436f88b60dbc5538fa721fe266c6db436f84ca097c11e8d47011a0a1c141839d2b0e07ee45581fb18c10ac62bf83a318c224e46358b730a150a6601186412c5202040b5825f04ca0234141863b050e129c20e823d07ce1a0434182d9010e0a641b784f318f229bcaf58a13074617ec158925286df099420e808d0046138c2bc82b188824f8a14cc23d1a8e1904b4484f9233647fc3e08b730a7a0e8c2be416b82d6148a0ccce2b1cc60bbc724416b8c82008c0b58351053206648104299ac520a6412d816b06a218ec320802327c629048e740bd9c6206146598f0b1b6e02f473b429982d60d44b14802304c2092c8ff8199ac6e4f8a0b5c16b096a58a431d86410cce0204143802307760ea43d7834b079e4c9c11583e30cb258bc0cc808d04b640fc9f18c53279e57bc4f68cdb15360ac44d34263abd242120ccc7af04560a64130416bac5218ec3208081050e0a0c01184810d061a040b583a906a20efc3748199011a096c20e82630d52543c62696528333008c34186410c761a04040816b07520d442409629189209846fe885927c505ae34086832c5218ec32080810506008c0b5835107620efc3748f190e3e45343df836f0afa092c60f861f183a098425784fa82d71a0434184812c5218ec32080810506008c1dd914d02d647149629223048e07fc10291ff0d4e2f642be84f30832093a0b5c6830d020eec8a68081079e0e742409629050e05ac0cc808d083e40fc27e419987760d2c455848108de199c754842707f640fc30b416b8d060eec3408081073a58a41a588ab229a0f3c24084b50c76190414180230afa197c043808d04b6107c20e81990882098c0b587872c9e05340c28a7719661e8414b8db71ed2203c756465f81021a0c1dd8681073a58a41a588ab229a11bc33382871d52109ca9386179bea3c2c0c289d91c3e3c2407a8e770a8b22bc2e586b482d753dc223802702d510be2a2914087cf1a043418a7c81d3190c07441f9a81e2952074c3ab0eae2952057c87d1401020601180810bb202bc07483c103f258a41f386d1137610bc1bd83fd054e013412e442f804607e404085d9015e03a496c962913b60f041f386d11376198c35186430eaa12245cb842f16a90f9e31e83e724e5128e0278150885f12245cb84a283f302bc040864300ce03a42ec80230c2e07e41a893f304864ec49d18c6083f30204057887d01d20f043a4873d0c861d542ec924d07b207d40fc90350d8e1a8c34f89bb26fe0ff42a587ad0cc601342178b971311185e31e864300ce1d242ec835329ea1ba49f993b106f60d5c153898307b11516b1a83fc81d3008c04080af01d258a430b85d904be2de42a24617810202bc07496290e921cf42fdc26504be021c2a9c7c104b114562658db681d302bc040864300ce18f42ec80232c5203a41a894f5001e14542a2c6d10d46452a28ac0af0c7a008c04085d929ea21f4321927316f2197c60e8b97034f3dfc83b82ff1ded03a6b14834b2c5202bc1dd864300ce02043a4873d0bb203a40ee83fd0eee0054046907e81d3008c04080af0c8618f41dd874907b207dc0fc81f5249a21f439e87550bb212d49398b790d8e1394904928b183a152c9b780e9172e069c1428c3903862d0a0d3c1a70386429c84e956b2151128e88990fb097e444221fd06b0b22419a1f3c24704bd0dee9bf828886f32ae456a835f8576279216cc41f04c902be057940f010102be1bc9629004618ec1af83fb0102139427582d923461a8405785d92a4221f494c826506f615641f3437b810e0dec0ed43e78a6a541c87a435f896a0b6494c808100460f9cb14808d23461a8c34f835f09de097c11e8d47116e10843768559171a2fcc9f194f9231a143a1afc08105b2008cb1491a30d3e1764a90863507ce023404384b52d12097c11e8d47116e10fc210863b187a0d7c14481c9163e4a0c64694511c010d7e14280c513862a541af8258887f02048d186a30bb2548431a82d9253218ec011857d0ffe150c07485f112ea10fc5f989db29790f9e57a823d1a8e0f9c8ff88b708550f9e2fc84268703489c6ed435d8b92219a16cc08105b221f446996290c76176401186cf234618d4a90869f070210ac21085450ff60d4402583e7077e216c98f94510dda0d721c0d1a30d4217643418681116e3c64a1c42d985b20de21bdd6cd244e031409b91a885b318ec04085d923461a8c2a295f5004618ecb1484a327420204b1585d9234615142a984eb0d460fec057952105b20dec29a96cd16b10dee1fd808109d6) (ReplayFast.packedGroup 6 0x85c5154137840a04dc98f4299864620320b4c36101020a643d5816910461d7c3ae84e3039e02041ab8351045218a411583bf239e4acc343903f011a2a721b0c2990f560204411920685330f5404081690532279c1b08371039e13cc1d191b086e347ac08483b086c305a414c89e707aa02041b087af1a2a2c248f595510b76104c1a983230eee194c32c830c86c3073c1cf94a885330204344816907aa1114240846d18f213cc040802306a20d5c0de84750532052c0da81c1298e50241df842706c214246ff828c85330efc2798a6f045255441d88371053111d6222816907aa1204236836f09e511b627181cf032e18dc6234445810205a4011849f088a13cc9f1849b0bbe4082222c02309c6177c8cb427984f20a2a217c0810d110f56217835702d210fc1ea96fa887f0204149442f82d202043d792af2df60a4a209c7af0696127c1e792b306da19544f043e79c7e42e484488fd205506f60e596fa82d302043448169010210bc27c970f23621eac34383572c5e06120b4c081085e1204411940914c605a41f380c5019606f41ab84f9087e0d420dec4fd038e06ec2b984f900460d4480081bd17da48ec03793a8837b008c8008321066905a627e83e70102298ca048823085e13e4240835106ae10fc9f181692752104c149828d14e606f221fca61048646c433543e787ce13e2217c081085e2efc24f442f89f20fac1f3d4a509f90dbe24c93e281fb2cb407e4299853209820b5c19502d62b0a1b0c42724762d7c30f9644867b509c6ea42e5ae523de42e5908a85a3009c24e9340858f4ea472a42b185ce3baa14dc24313650a666248320849b45fc0c2420b989e1bd44f641fb88162ff20b5c21f148d045e777948d1eed03a6222854881cf220c4b140cf89ae12fc85a4097836a0532040c081012e03a43a287510c8a0e943ad863d0eae0eac32183af2c520a1c14180cf05b2039c9618f91172e276c88b8fa305de43149d584a881cf156401180e7172e045c3c6800f2332263421f82990e0628e208bcf190bf5039e9e68d93041612a4620800f1099033e040809701d20e943ab83ab0c860a0c06780e725862e5c4ed81fa81cf020404b80e90756190c2ac8ba517b5033e040809701d21d143a886450eb618f43ab83ab0c860ebcb148283070e189c011825f0f822bb44e6825f0f82033c90e823d1a8e1f040118f190d4e09642798dd523260cf45088f94819f008c12f895704be11bc011848901ce003c0678b2917b6314cb7c833c81cf1f0478c80e708d9033e3248a0f15ca3c5c8f240bdaafa2992057cc31177228e204bc097017a503a04bc081050e58a40578117012e4f34067820b017a11f4141816b1d2e46ec81890a51f122f2c01f887f101622bc85f416b849a05ac2ac424d9d0a407c8318f7520ca175401f844f0dad082e7bf8e8d215e419c84985d5007e1bdc11d88030f724f9c85540cf810258a408b8097279a02f423e80af050e0a0c1c38627019e082c1268361172d082e105910f1f5a3a842cc910884170b440b5c3612b41033e0409629022e025c9e680af017a0a1c067824d07520e740b593e31fae082c17090e4819f310425492a1019e4f8a04bc08105362c8408b80af050e0a0c4b98c4f17b6263417d82e51cea3dac7bc8f73012e1afc2ca819f0bda387214dc117017a0204141862705620b1c12683a9073a0a6c4fc8a43148a1e5c1a3847513fe24bc2c9859116f50a6e961829a858f0ac408b80bd01020a0c1c386270b160b1c168c5b3258628fc35d8a74858f020405e839d27c62e5c9d996f90d764884159c52718fd0ac608b80af017a020414382b1228609341d4839d02d705ac25442b18b162d5426890fa8537267cb7c81c2849b276c14d41fb849a46c4620416b85f605ac17285ed1f2505ae17d816b1c52277a0b5c34705f61aec71489f2822f02f4a0780bd00ce176c04080af2c5229541d4839d02d6053c0fd93cf18c2045c105d1b1019d07ee05780bd14aa02041d4816b0afe58a40a783d1079e0d2c1ce83bb0506096c15484291d524b0c1638e3082d702bc05e8a5501020f441e7962906960e741d483bb00ce11f42ed8023260652e4500864719360b5c30a88830de205ac9e78117822e38c20b5c3fb02d601c42838a132c9e13da057c0bd281e02ba0cecbd52bf62fe2057c0bd29724c0c0409629033a02bc12f823d1a8e0b6423782870506189c24492c304162e940fd819f0746073c0e081b5102a54c4413897923ae1e6c41041fb81020a0c05e8489258652e4b14819d015e097c5e781fa84170ea41ce953103f718a45f48258815f02bc033419d856607ec05e8081033a503c14184892586082c15842b3833a02041ce83a903f602f4a07846f050612249618c6119465be44c689d905720aca0fdc0bd010258a40ce82d9281e0a0c0fd848925862e94158c5591f2907eea07828307520e7427c84fd16e65984244929f2586070c4c6419d817a58a404082870506008c03385db083e106464a8c1d0b5e16dc30994b3047a29546a383a9073a0d2c1e783d111061bc40b5956f085d05ae11e8d4707f611045de819d142502f62918023010258a431d816b03f602f49d08265011a021c143828305a2495446984f12c7210844c582b085a358a40b581fb017a58ac13282d108364a8428593e285a3008c04096290c76)) (q (ReplayFast.packedGroup 6 0x164167462f8ba218ba262c5af0b4e4dd44c744c197ea0fd2067c4c1019e1312374c25f2c511b5e89b80c08d63026435f46af807e519cad746abac621bec37b8fe68d530eec02e868e8d4f1a8406083568d430efc1a846138c2658a234ac01d0101192e8fd94050c9505a600e81688d1b59549d14681ac6e430a310c3a325e1020e04196288bef4bdcb14458b839a4d42089c08f0225076608287091e91017634086210bee0eec025804f2b8a089caeb858f022247e400b801d05260a34017858b06a60f441ce85af0b6e076402e86858096014c21346818c420eec025804f23f2005c06092e90c7752cc017462180a618ea2fbc04f00a600742fb461387761b3c06045f780ce04922f9c01b005a05422f7c41f00cd15be271942684df183c1374221978e304210dc21b0ade30c210dc22104351586146962d04ee0ec211fc5ef047d10963c0872088270eac4df43d5811e4bd2193c777064622aa167c03928e9043e340810e85070184075413783fe04da12ac4fd16e613e2105cb232119076619384be83af072c9a84199844657140ec4143942e3182092c3a9052503060928115024a093400e95c50182019ca9392ab0286014c241819908c65544aa28291003a1664ae2828904c2186432389ef24f620c498783508333575cae2824d04c2158411a81d703320d2c14140c1824a0a4c092824d003a03040a79125295e0ebcb618edd07464464130828d0b1623c412a40c1824a5ab4aeb95c5049a03040ccc8132d86036450b40c1824a0a3413084b5070e5714237824d066e0074aa880c12aea0e941a88a8b11e23124193868506e61d1c2a684830c26109c1ff8b8d165e59a442b8887157e0664af3820b139106661b08527056d0306092828d04c25714126801d2232066427180c1044e0d2c8fb91f90d1903062be83510762311c19380c123f9066600e9119049a049414682612d5a575c0cc85df090617cc2799537084e1a9c94585070c41066631495512bae571400e80ed2542014c4cc8483083203a42868535059e2b941ea8413033219bcb018fe084ab1ddc193899c824b1a54212812505220934027801d01921664033828504c218a4aa29527028610a412a85f925aa17dc12c88310f624d9234ac425024a093402780c923de18a4aa2812b08524dec130828b0bf217dc1a88c49239e35ac5c98dd6884b0934064935086c350d461a4125849a072c0a791ef2aa24d440958127024a0d841ce957507a2089c2c7921f069609842fb8f6f24a603a4276842486c3072c8f7835102564b1a126c24d022a03241b043c7878e3eba2fbd37b044e487c4f0436184c20d84aba917f06c255d41268261046a4dec1a88249048640a44a0801d030a32b424e88ac86c309342fb826122fe0d8232fc5a50b523d8a1b0c93f050e0074140865f06960ec48ba81970a6a30542098cb706c227ea32fc24d06a217de90f8ea9085116662ed806687b3149c516424d8b32093413083d92aea35a21ecc261003a019c64a93030c320a24082810d07b224fa2ccc24d003a0a1c03382612b8a176c2b081d706960c9c241828316ee2c620ebc01d050e075c06d91f706a1075eb4782590bee075a2b0cc4923f20d421ecc31f02610a0e11a801d00ce176c141835122fe092c193871d07621d443a2863d0cc90dde62c9349175d0936130824d044e0ddc754859907b21dfc3be878125aa089c5f580dd018e197c2b0459986ee098412682271d522fac1a580dd044e4cdc3cf85990cbf10642ef4377849a0d2c113826106ee57148fc8111052624c42c583d113390dde126834b04c2041432f83770515158611a88e90ac22a0c81a4377844e0ddc49f4599850208d4122859925aa40d4814878d1505197e1268227020a0d2c1ce879f050255d413086a10d52015c0c280ed1c3e3c2c7848a770cbe47c41ef85e7006e3acc7638ec90d2a3d7ca4c46a98f3e08d481482590fee1bac0c2801d01da387c7858f090cbe580c57280372bc51a8614080c3018e03240828261046a09142cc92d520521e3461287f72c9e4fbc27b8c6086ef0ddc3cf82c7126224aa2ccc78905024b52126c4830b3204340828261018e030c12680710bf2105ca8284fa849b098400e835118924ea4656824c8b331664149469fa2fe098232fce1f1e163c24b018b012db116662cc826106a20934624865e8d0b526c94183a516dd197e00e87528b33098432f8599051a575c00e868506a20c9c21384832a6e13f43a38f328cbf09841a88c490cbe09322ccc28d2bae5714130801d044634fc1d78edd16e203642c587910b3216bc413832722321dda346c58b1edd1a1624185f28cd713f44ea8ffd0d09197e00e88ac8c770074033461f8e5e265c860461ba1721cb485d46178a1a4f8a11fc29700be08fa309cabd27c509062f482408b67186cb26459996e24bc22cac7810f121d7a2c9c5d125ce310a2c6cb8f1c21162e06c858c8ab7026496b436186c219bc7a8434f869e43bc7f482ed1eb513ee11a8071006112fe2f98776895f326491e437786ee1e7a254cb1d1f5d129e033828c840308040ff8b992da911d62ea891688db392c71782ef1cc911167138e4505de396a209cfdf22ca0bbc87343d5a1b63f1c1779158861b04246ab830c873f40a4aeb43718502575a1b0cfe11ea60bb48744195a05204420b5c19502d6) (q (ReplayFast.packedGroup 6 0x588a2a2cec91e723d6433380470a8917f62f3886b0f72223420085fd0a3611e23a7c5cb0cda46fc44a454188c227542a046ed9db21eec3a786ed08323ce2376c039115e200c3dc85cb0bd236dc93385250dd91d3e2f48059007222bc40087b500ea3cfc3a795c703d51eee01c8f4b1db217a407c8f008f1f0b84003478b81ee245a036c23d1a8e51a4034806d13a91b9e00b80a70ffd187e3738b5a8c3731a430f861a8ec32a8c350c34723550dae1a99268840f081c694836b1b1e1eec5868de51b6d0dae1b581cb0f761e2c3c987850f1e0eec143894886d71eec3508207016a1ff41b546a1840e363c2658b36840f1efc3dd804f0d42081c1df878f07760d546ca80c312f64e32350c7bf0d421eec3c58785077e0f041dd8a051af21f040e681cb1ada356c3b0872f16d237ca3e0c6a107820eec3df8a050f2608242e39307136a36e455d47bfa8761efc3e082070f1e318420d85108f83081c3c784e718451efe9af8d468d430eec3df86a11a8e08f412f47bf8f76507c00e83bf07820eec6ca8a0d16c22d8a3ddc87d0f76363c59b84cb0972013ca2494271bb91eee25a84f1166d1e6ea4f827e8f2f23041f58796866b4a8c19a80c72bad16962d785a501020074323474f9c361d4c79f474785da3a0a3a2c461084103fe10e83c510ae1f7c07f80d318be31642aa8c568d5b063c356837c8e871d0c7108fa91f3e44047b04743993a36dc727954f2009025e09380968db30a1c2bb4673818209922bbc3d724960baa1f1c261292203021ebc08f05fb0994b14420d8ce608343ad82910ae2023c31e864505fa120c1eb842704ca46421ebc571041a19cc17e875b05221d0c3a787c115da10641f142fd811e10ac08a84df28d6099476042eb811e1a9a106c6730eb6083404782f72a4e109a106c6732cb619cc3ad874f07ae15dc25a8bab041a549c5f98b05072a2dd2106c75b0e9e19cc1eb8bab041a106427c82fd1b16515c17542fd8c8a18f427c875b0e9e1d0c464964705f908363ad8673003a2e042058b7d04190f5e11383d68ce7023c32dd5750d4d123601f93e4880b548c17b4389a6d22412160d58d072a0e2458d41dfa2c2142a03fc1770df6181a03dd5430dea50da004d3e70f7650ca003cf9b0012400c03f90e521da17a40038e4d0072077a003c0070e5a43ba003cf9b058200fc74e80431e22011c86c800100f6008c004900321da17a42e5807f21ca3624336860111a21ed48d08007052a106c86e9541080a437c22680a70b8e0a0c32d81bf0fc10b06004900321da17a47cd807f03be439203dc08f00f5077e82e80f99ba6534203dc0ed0012400c87685e91f36172c6c48e4d0072016403d87c70f9a468446c89b7091a0c3c86480c106a501fe82e8f9b00fe43bc2e880f9100223448e890d908321d1c87640f981f2437c0ef807f21de002480191b52342540c86e9465206e560c87641df9f3601fc87785d103be3a746218809100a1f5446f82c121be26144b742c19f3601fc87780092006077c74e8c4310021ed414b903728ca18dc65a90dc83bf00248018297206e03e486f8281140503e603f90ef21da19bc00490030bd23e6c2e880f921b252547cd94132b9103e62e886d923a101fe7cd8009200603e486c90ed00fe17a48e888030f7220048d085d72a7a5034aa740f98012400c7cd841f21da393420c85cb0bd200e402c90dd2a9e077c15c86b480ff1cb47264009a0ba43b4004866f00fd0026004807fa1de1e4403f400980fe03b47cd905d21da0b0433990dd0d6a39343a290e501f253c474e804300123c4486f92350b8e072c8bb474585823e6c876867321ba1ad4ae44673858201fc82e841921ca03ec20d8e4c858354d47cd407f9f3654d47cd905d21da36243cd87450f7e393413294132c0647c40608809100a200c86e80570f9620b43dc85f9083201fc87281730ce63c4416086050a3e0a5452682592542473a3dfc7450f3643b482e808f083e096c87290c90ce61bec52c47458f36417487687bf1c9a023c20f874514151efe7cd905d21da504cb01880521ba20b420c8c2721ca0a5433982c08f3700743cd8e4d0f5b107c217479b803a3e6c876960321ba1064217479181da020235ac5cb0d6a504a3afc5cb0d6a4f023a9c5cb00b60b3a3a8c11501011d1e33794cf21b91d1633990e48e5b023c04045ff98862254401859d0bfd1c76916894b1ee102169f1872d018a032c04283af05221c749ab93ef26824e04291472d810a1d1238ec5770a451c0604c95ab11ca4d1217ec2fd05d70bacb5e8f1a875b109c22a842a874f03245f641c985224c640e44199ac5a46a2045d1a92c5102161d780810192066450382230116021448441998102023c04080c9075e0e9c3aa8198874f1c7404083af0192449432186f100ce3b7438083ad297a09941d38b7f17562b8c4dc471d810203241d7813b852204ea378c3af0de20204064871d2a4e4124231841f2b891c76378808101920ebc58f8bb7287a5b0a378c71d0bba1d1437884e5075e1cb4a2c96cd26ae308a3a2c3af0525197632e96c48e5b21f438ec3af0e3a0a4a390d2b304fd1c761d78765039a3a9437b920f0522318498c850f15c624fa38dc595297d1c268a583508307023cb61416b81fe060c0b54703a7de0b4492746f78efe5ba2378c0cb07f90f1ea2383c68ddb) (ReplayFast.packedGroup 6 0x31cc636849927122f840ae8c092b9e0e7498a86372a190ad615a8825015e2084417c3a90c89209605782b5019220865338b33167a55d459f86b9029e1b3c0a0807e856b0ad440bc19f029e0adc367903900fd0ade0cf813f27862b3215ad575015f2e3405782b706c2149cb5a8b2e815f2e3400e82b5003a210429380ae856b2a3415a89e4902b007404094089023081ca3b480f85a24f8a406c54d0a691ff63448b968ff71344269807e8fc3489caa547c79b32473c95347bb8252247a31ecf270c7a1eec791463d9d6e18f470794130c7a0e0c7948e0f1d6e19b440187b929ae1efe2ce94da8e9f1d3c9a38c428f770e0c79487bf0c7a383c75b87bb1e3a106435a8f1e8c7b1eec78e841f0c791efe3378eee8c7b1eec78e841b1e460e0c7948f1f29b20e0c794866d1d6e174446a88df0c7a476c76f463d91a21ed42f38eb707063ca477780f902ee18f48d9471b8b9e205c41746e1a36a4684ac1463d889a18dc790405980b248e22d2c7bf1e4e169431e8f231dde0e0c7948eb70dc200e42ce80f88b4b023c70743838e5a1efc2d28f231c1e3c9c1c180808b4b1efc23780810e36176c148801d049e0dec047820d09be04549bd85a528a62f64064857c8e370a44792871b0f7e176c040801d011e4dec08a93c526fe07742d2847d161614d238dc71b0f7f3c743ddcab71d6d1c6e0408f270c7b107c707838388323c7c07696031d6d0bd609f863c85bf0bcc16f82f51d650abe13882af055609143c496d126460e0a382c6430e3515762ae870510a223e493647939d8e3ac43378ec487130b1c2a1437d84e20df40ff83888f0b081c02888368d0f58b43f582928c7b0d0c78945158ba2172c85e43c18d9215da1ddc6592ba1084634981210a021eea103c2071a8e08f410883bb083e0984a0f43bb8a2a351c11e87930f0a0f041dd96290c7a09840478ba48423351c11e86e8817b084457080bc8a2b33e469542078a2a081c67c8d58877b1bd42464207877a007403387bf040d0ef63df8081040f14546ba8d8f19c2081c2e483bd07820eec693828d05264744a4d88051aca237c3f045158f7e1454047808107821e4c3c283bb0d0e2e9228ad1371a8e08f413087930f0a0f041dd8a0501021a1a103c515040e35443df8cf307820ef4a4d8dcd1b460eec69d8db10d5e067c16047bf816a1efa103c20704ce14545258cd6840f14546b8820704ce0a3c10383c107761f1c34a8ba48fc31abca1295aa8f8f023c89b47c18d2a514a28acd8f0f821f1c6858de70a2a34ea3e3cd3b1bde1f0468a82ef1b0d1f0669d8d1d0f8237bca4182ed1b0d1f0669d83051a391efe1038cd68f7751fca1847ad858e2f223d2d62f093d1e76272963e8f2313c4367475d875a18da3a8d5b5028d1d2622a921a8e7b05a4244466b838e029c29d9461096257942db866a8e73165444944c9899244ea390c1731c7105de2e2817687df17241f746c187be1b02388c60d168d163e3d2817f12d50db600e82d506da5444096858e8ddb474c26f83fd002e0064a5d46d78252014c0a84697839a4bf448f465da5fa45ba2dfd62d019916ce35184e10da503062e880c0841b1d54106458b840e162a11bc2370cb9082610485b285a3006416845b18b7e16c21d0c3a1102108861f6822081c7038c7a6420183ea0802034c069176516663208598849f0074127468b837e081c49143bf828223ca190c3bf0641187e754826485a7012416942a9a95a0aa2101c387040516c62d8861e8ac7158c3d281810e0a1a5c33887388c8b0074149824f051118f634a868a8c334a343d591230e221c822bbc823003a008c3d5875d0d8e23fa224c05309ce4ae2221c449172a110a108c20f0422084c4f144bf86a231241ab424f811e093c1429629226e19ca14fc5990c8d093e04782fd050a575c89b81150bb2186411b806713de5a5c3a4824f08323222127cb790965077637681dd049e0204aba8356849f0204047824f050e15dc1488b7904c1093e040864300ce023c322863d0dae045489b95d70eae1d2420c8291049d077632186ed00ce0204047864507fa4dfc14f826126361b5c89b84830eae1cf43a4837b03ba12fa32dc7550cb51bb61eb80808db3037481a45fdaaa226622d5c66d29b5164e2c987a70f3a320a2c9cc330f3230da2a2c293272e0a3203fcf5900fe3ce4aaa8ec88963518429d85b72bca12c4ac987f680ff3d6403f8e1b1d92172c20d841f011e3cfc7a580811eb605dc7a185451dd2183ca6545458bce18dc780844d29a253c4126c8d10f6a46ca0bbc66d089e53a42fe88dc8183026462189650c1a1abc2ae859280ff3c047ac85ab1ce609347ad866f00fe03ec7a584191e7e1ad4764407f9eb216ac739824d1eb619bc2a2807f1d92504c40187b914a6181203fcf590b5639cc1268f5b0cde171403a85451a4601fc7a584191e7e179ca67921511a205dc3da8f1b286603045c8407f9eb216ac7398075049a3d6c33785451a4601fc78d80c11709093603a85451a46176c3c887ad1e7e10647a5807f1e36020436c824d0c8e5a547648c270dd916ae7ac85ab1eb603d405a875108323cfc3d6d6031d911d4603a87508b5716ac79f866f01ea02d403a85450832045451d45459d922adc79c86950a8a386c3338f590d121ad420c8f3e8a8b00743dd8f3f0f5a15123ddc01d0102)))) (q (q (ReplayFast.packedGroup 6 0x1b74ace8ca72822079c0f68857109e08f43b9870d110e210c4d983631462099c8d38451238a2e5a123c01d048d0abe0bf838f02ba09d415682c5015e0a5407682af10ae213c7408887108607b41b1920306ce099c8d387710ee64b0c18c823d238a0acc15d85628567316c5cb8450855f0e3c0ae8275055e329c56b42af82ba2ae2156c2c502ba20ec41c8845109e0d9c3b483c9157109d6162838f02fe083c09f815906763a04156883b04ea2114078877506cd0ab6ace831b186a1dacb3b4275858a0e3c0bf883f10761fcc4198845035655e41838ac106c5091e162838f02fe02bc55c8ad504260ce4b348853109e20f4421836306ce099c3b895cd047a0c620c4c15d190a30dc109835907620e3cb1480af0f460d141e48853107a06245f3824315b2205c09f851f0c7a1a04638418986b20c3c16287c915650576b1480af27164cdc0c495751566091c0ae82b319090576aba8275156605741c48c0c82bb05745f293b5144d0576293815d17c109d65898b3d1636057459f4247856a0626123818907560ea405793372c524e2c1568216848f06241d580af2c524cdc9c58ab2831302bcb149337271606245698aa115562b5c559924d14ce0e3c0bf8521159a020416291d904ea08f4a08828b1076099c4228362831302bc99b96290312091c9c58217055a0abc51d8c0b17c632044ac8b3a855f4cf405742adac5202bc9c582ad0a4e2f92156c527181a321459e936d144d091eb1480af27164d349268c0b17c632040ae8c82831358a405793372716062463e8be11812085c0ae924d18fd06263338189048e02bc4d984892c524cdc9c591d90a464f8c293808117ca30341628275190a325c1c892af219a1dfc16882d484eb104c8a28594848f199cb1480af2716062405e8337266e476411e8245048e28a42938be5181a0b1418b8081107e0a2c149962d11860a9413a92470aa2148c9f182ad252649cc3b242ad840e0894065900a854f03748ec82ae839303748ec932b04860cb4139961916ce36120c1c0bd015e03740c140bd817a44d405e9237015e4cdcb14938b1566072410bcbe114722ce463e895918110726b1480af017a4e2c99b9237156606040c4c52727650606293929282f3020414540bd86f202bc0e482ad0f12198c197835f031209c41d180bd104a04fc10b82a7144a2f5c61482fd076e05642c480d300ea05e43f687e702f606044408385185e1c5c8fd842c854f085c0e481890746209405e832f06be0e1c1bc9629057659a441b88530fd2240c03a935f1715085e0e48189074a164c1d18825065e0d7c1bc8c3317c60bf4b3b815900ea4bcc4294189865e07241c383790dd208f40c48c3317c61a64640418986f21fbc10b80af055a1ba4153823d065e0d7c33181c9070e0a5415d8bd717f630a41db8159105e0b142c480d3104a0c5c042883f107628fc44381f3108a1c5c0c491a705950df657282bb0c550cbe50480ae855b58a40578f9103920e1c1bc80af06be0ab41978085147e147451d8a251432287c10c837d2cd114761978085147e0ab41af81c9070e0de40578295042e147415d8bd717f60b14374823d062e20fc41d8887108a0b2c9018267234e4b0c2b1c717185114760578c3317c6302ca0e837d858a214c427883d10860c5c37182ca865f0ab41af81c9070e0de4412813f065e0df415d8be3181605640bf82c501e23a043b7967686fb2f5c5fd895918690cbe41280bd06be07241c383791476289441b8a19143e2bacb3442ad839202bc13883a325fe038415682fc85eb0b0c8ba42ad8fd620c20e4c379015e0724412813f055a0bd4a838dab05810bd631e96fb087d0ab617e9629015e1e34156824326560cbca8d837d04e205840258404855b02bc33183790392209409f87ef05fa01d410b835f055a30a45eb858901a60edc0ac87ed02fe06045fd9599185d0ab61af83790392209409f87ef015e0aec1ca8be305ea36340ac96fb01e25b4460541c986f207243f782bb18f6149c64041c9855a021417e8379015e0724025851d0042271c327451dac5202bc3c6878914c22fec1be8bd7275624ea1bec243265609cc9df41c9855a1fbc17e83790c7a05042b18379015e30c4b7985590a3a43cc6168489083a0724134890e855b021451f85932c5202bc8ec839701fa30cc138933306fa09ec53092c326561ab458f91fb0f0e1bfc3c48c2906be2f5c06582ad0c9a4d0411e86e518591fbe3f78378906f58a4057815902b6286416e8a3490630204146482f86f204fcb1480af25864cac614835f2cd62f5a412cb3b155a27da410c3fb00a9193e2ac864e86bf2a9454f894306bd1e966048b39265e31fa327c6cf187d168e01385a28ac7319c4c38a32890b2a148f943ff98fe2f840ae8c0887b32aac1c4c5271811035e00e8081256502be0578b87256a02be05780d7003a02043d240d7965e035c15cd173175d035e06b82b92c4228f206bc0af01ae0ad6064882e81af035c10acb3d14ce149c59c40d7ac5202bc15a8a8d2aea2b6456b86bb15aa193c0cf822715a608549ed93e32b9e4e4456595fb274e035cb788aab15a20ffc1ce8388856b02bcaba82b5044e083c2428bb1190a320409f839b18fa158c63b8c7d190a067c9f184992b9e0f6462e8c97110a10b62169314890b0ad40579575044e149c63f84850a3e) (ReplayFast.packedGroup 6 0x31621d3c5890b0e4c421c9c5e70b12161c02f823b2ac610221c8c0891af5094e96a831b04a50e26241808086fb160c6184379895a12aa1b6c21d17e10d9e033829286c70e9438a87830ec50d7e56f813f16890d2657c82b716650aee0c4871305750d1646f94e886830bb40034207840e1a5a19fc20709610ce6103866a865f081c97e432d840e0db2193c2072c290c7610385408637081c3394319840e0e9a18bc207120d076610381d883bf081c0ef410f840e043a0ebc20703ad0c2e1038326860f081c3cf40e7840e039a17ac2070cc906de10381b685bb081c4ea42c3840e2e62160c20726cd0aee10394c4856b081c7a442b3840e24c2037c20700dd0abe10388c8855b081c45d42ab840e2222153c207110509ee103935284eb081c4134247840e204a10bc2070ff1083e10387f683db081c3e841c9840e1f0a0d5c2070d1d063610387948313081c3bb4183811e4aea0bdc0f30932300a0afc207003a008c8f387c324e5057617082f91e0d056e17d807e820f3ac47798efd1c121454a4b40eb840e52bc07584da81af176c3e040af840e1972044c08902ba30d4044815d25590226057962901ae090c13080af011258a406b8243102a041c0af40d782b6035c05786d50efe0bf40afd629015e476405e91a881af02bc06b808882b705741a8415787fe31f205ec80f0a450226057962902ba02f40c18351048602bc083962902ba02f40c1808906fa59e48d48c48820f005c2d140f18b960e4a070c2710515022610391d901ba5b0c9358089031a17bc1a88107152e400205ec15b02ae062405e801d02ba03842c980af01e2057c1da81ab041e05fc0bd8bd717ce2f949ec8bdf0e0e58942c386db10ae213c0f9941b10864e720bdc15b02ba02f400e80e10312055c078815f0356083c2c99629015e0a6c12196190c9205ec4218845109e07b461a83c9066e23140e441ed876a07b461b8c29185a1c1c2c486db11e907b61a48ca682f702f4057962904865734133815f02ba0074070818902ae056c07881ab265e05ea0d5c5932c5202bc59d8b27167e2c4c59e8b3504320a6c1a48ca70b0e1b6c59893e9109d057e078815b017a58a4057815f048657341388c0d0a3e301a0afc0f102b6055c5f2851f17bd03c60ad8157017a0574b1480af042e03c40af82710355057e0af9629015e2c6c5fd8c0d17a257fc12193a310a60b0c41a813f138903c610b815d02b6057c0ab8189017a007407085932c5202bc0788b2704320f24589884f04864e8c42197052b9903c610b815d02b6057c0ab80bd03da03c210bc0e102f503c60ad815702ba03c45eb41edac5202bcaff884f10864cbc13381abab9a090c0d5415fac5202bc19b82dd0681056e0ab80bd003a057407085932c5202bc5338ad515722a8456c83b30536090c56595cd15ae1624326826704e22aac383932f1086211442788f52bfe1b6c19b82dd159d055e0c480bd003a05740708593015e056c5338ab915b207b419c9677048e214c42b8aab106a20f43f98271260257343c6823d02be2b3c10b8ad70dba157418e8ad102ae03ca10bc2b7159a1b0c40d830b05ea2b420adc15d117e06240ad41e7856e053c2d24189817a0574b1480af070e0a9c160415b867e086405e801d02ba03842c980af0792213c421815b2b9a099c13881890a4e1e920c4cb3d190a4cbc606415b867e02bc05e80dd02b200740ae80e10b2608641e48853107a4b043f4962923b208f41228699062e057c59e82c318de205c13a8903181a01d41688271260240a43c495c5070903860708214817b05740c48825017a0386391815a817b05740c480bd06a205740c480bd2c5202bc0fc82431892079c155828d01c21faa0f3c27304e21fac89f4189ac5202bc8ec818903ce154410b829b04864cf46ae8661238a264c0ff820501c209ec3208823101909ee2a891b7236203a429a4217885e11bc0c480af267a53345598527042d079e217846f031202bc0f3933d2999079e217846f02ba06241609629015e47645c693e30a46020440a92b305a21b548d4826504c2312419b823d24162b4c34c8be0831310bc0ae9629015e09c48e282430cb20d4497f8205102a0bf473d93e282f72cfc0adc0af02f606240ad83a51b5609ecb688659019a02f4028806714a1056e0c4817b02ba056c0578bfb143e0aec99e8c0a831305ec0ad9629015e06241ec8c0c82f705740ad9629015e541c6078c8504e2079c51f95cd02f6090c5f341e7815e09c40ae8c372c52471411e824317ce1a6456c417b815e09c40ae8c370672084c00e93012b9a320c2c98ad90f1208f4b34813f02b2214c3f4883d12060c5c03a82c3070a05ecae280b50b7106261d282a682b706240f382af02b606ae5f2852717c1056e1ac9629015e090c3469485231103c6b1480af048604fc107815d0ab2476414a8c3501e2289415e95cd2c3220ac13382730f1a200c156838f02fe0d8c4238849106a1fcc185830703561af4ad740f1ac5202bc14d8c290b12090c09f838f06b203c40ab815b185a1bbcb2b42af82ba2ae40ae81ed0ab20e3c0bf9629015e47645508ad70486329c4278843267a0de4ae6961904ce09cc3c68363055b0b0c19a80892545079e0ae830f04ea07b40f38339153d07b61098ab883cf057413a8247058a0e3c0bf80af052a0ab41578ab9147a)) (q (ReplayFast.packedGroup 6 0x4e42558cf507220ed467b85cd08321bd467493e723720e9a197c13909560ed41c8858900a20cbc25884b5083e0ff420c85c329e653ecade848b09aa348468b8cfd1a1e0cfc11685e700b6344435b8710896304e4258832f09560e446b984c10832343a260c139095610641c883051ae634c2258c32f095604e468f84191b8610d420f8cd0886b161c2c1817327720e9a197c1390956107c1978391086a122e24584bb09b510d609c83b7883212aa197c4ab0272107c1db87b508320cbc44d8cd0865f04e425583b70f6a10d4273805107fa16a493e8abd08320e441d38dc302564eec1978d30886b12ac09c841f0b0e33346f09433083236fa1dbc1390956107c40083b7199a3784a098d36876f2344255813900a20e44273812b07fa16a493e8abd065e12ac09c805109ce0ff42e18419072234f469886f527cd0cbe180955b17ba0bbc6bf413987220cbc09c8dc70b2a04e61db8139065e0e4421a803b098213742c584d7096214b41da83912e5a072c1808da489af0cbc21a83b70076130409c84dd0b160ed41c884d71bd514b61c885d307ea218c45a885d10d20ed42c285830962159c6e8872f26ee36941408d5489bb0cbc21a83b700760e4426e852c8b170ed41c88d3909623502296c3b50722346c2588d20886b04e41978077076a0e442c2858319ce36d46d7872b1a0636a421a88b10ad6067cb96858a886b0e441da8db5065e36bc6818da900ee339c09c84352e5a072c448443587221ed425583b51b6a0cbc6d78d031b520edc2c48583074e369c22a84fd190d0ede09c8023065e01dc1da8391076e339c6da8daf198a1cac21a8d031b5217c4296858b8b463432296c5850b06067c0d981bf0ad607b44588869112e029ca3192311b5910d61db832f0bed0ede1c884d1076d0ffe03180610d150ede21a8139065e0ed41c883b71bd6333c1ff8d1b1a72011c26bc52d1b965cb40e583011b410ffe19784ab0722011420e8dc107fe37a21dbc3b507220edc6a080470b710ede1c885d3076d10d61c885d3065e01dc1da8cf719e2135c1dbd3d7116a10d209cc139076e162c25543b780ee023c65d413982720cbc255807700ea0edc6738d0d021a041402796c3035517de6e38390876f0edc2fb44b18ba612c21dbc39109a200ec1c88c45076e218c45a93d71bd117de01d83b5072237ac26b85b9876e37b22c5c10b01123302260c3910ba601dc1da8cf719e212c626093d6827304e419784ab0b12160c4cd84fd0906321a228cda90c1a10ea053c0a7014a12c2197c451065e16e4686858b095516e619783910b470c14697442d997a344400183a6865f0cbc22884ab0b1610b42aec03b008a32f2216c39109a20edcad18863114a16e465e839109a201141db8cd0867316242c385830a56227c45287b510c610b2197c4ab08a2012419c81cd065e053219cc33907221344255841d1a1e35cc68f43398722134425584510216008c02483b50272011494a83b71bda37842968dcf067217c2228c07708a2339a26ec4dd0b0e160ca478c448a5b351443a83f688a301dc66e80770722011c26883b719e90d962c18c6480ef01dc1c883b513820d946288a690aba26ac26693d7116a238418094df05de2554558893717ed0d9603b8391076a27041b28d3509a2114467643658aba26ac37689bd14d216241b2887f0fae15744d5803f060a51742968d128abb157469a940118a2168c2768d13060a29a22d1d40118a229a418283011a2657744aa455d80824f1a2a0cc650b0a161c2c18c6d093231ca296c19f089114762c485872c0d01de1da80770a5a36d402083b5072214746f6452d876a0e4420c841f1b8a37b466986f503d6350203bc3910b12161c2c185410832107c03b84db0a5a1bd4294889f11461ed443488b327760d949eb85f68a5b16242c38dc319a2016c201887310de21b440588b510f20d949eb855c89b716242c3852d10de168c26d8dc28b47161c2c186f5277614a4a7f8dbe8a5b161c2c187bd114a518c29486f51bc101de25d80771b7e33346f086f503d634da03bc589099a14b4320807706ca21e4451452d8b12331c6688ccf27761bb44369487199101de26684d50b9a16242c38583006a19041b28d811f9a21dc35c886b0a5a01dc2018d0f00a6168a320c5890b0e157440087b5262217de6dd86ed1b81168e25a858906ca21a43e79549257115762ae8de9282634e22aec6ed1b9e504c6994541872217342c485850b0e160c2d18db3008215042ae924307e6370c42e88611b9e1ed446f84010b3a244c6f4853b18e5168e1c885a3008214722d1c3910b9a168c662841d1b4e4eec37a970a8b470e442d185efa82634ba2d1c5890b0e160c40088090f6a21a445393bb06ca369c6d486f50a52135425d84cd1a1a36b42d18dae8b73161c2c18d1f2b7a33522d2c4191b65168e22a9597298651c22b1cd331a721bb469b455d8a820e442e983f300820ed42c485850b2a568c2b188631bda373c45a93d708aa15746f4459589a20e422b1c39100820eda2aec53b18ad15061c88041252a378428ec4d1076d136e201805b19a112c66a693771b5112b60448d60895702246a744518b0e160c37a85292a3a599a216d56508050ede2c38583076d104e2fb8080876b02241da808087ff568c1ecd1e127750ede4b495a2876b353c2c485830906) (q (ReplayFast.packedGroup 6 0x16242c388990f7a21ac43184010806165cab2408b802201dc5fb87bb18a10096006859b23aa100a009c4d30996346a008c5850b0631cc008801307da01dc01284e106ca160c56985830a4a31f2012c5870b0631b42c48c5908162b4c2858c7d0f1a14940718c650b0e160c636858918b2102c5de808b084d004601280110b06022459c8079034a35ba03cc089028a3402012d581028a12ac00983ed07ca1de42c281e503e21dbc2c3858300f2076cac5838718e631b40448191064e075451c822506fa0f2c42b88550fbe23b4240840b18f6009433d4079ab0212ac1c485850b0631ccac084ab090215440cf8013002201dc35987790eea161c2c18575034631b40448c7b18fe102c03c8dd10cee17241f940798022004c02085890b0e173c92183f310ba1afc03c8dba834715d42b99581095612042a8819f028a004400980410b12161c22a853b0346173c921885d0f6a1afc00584031a1e0fc46df41a3828a004c1f680770d660f943bc87750ede160c6908dc5098e0f6464f8ca10cea23ac399414580ee068c36793170346051423d41a3a62e051403b85870b0613bc27485470a921e1c0fe80f318d905162918145095601dc2c2858309d21784ac084550a1614343c381fd0a9631ca0a2c07709de148a09cc0770b0a161c2c184ef09d250148e78ca480f3002c9de40138022004c09c8d0d036e17840a281a3033e00f42c2858318e615cc63284bd1b5a01e429d8da88347004c2f09581081606dc0088139028a34342c18daf2b1614342678540828b34342c4858318b201dc35983e50eea07940f8876f0b06120c2058da71472022459c81a5034636bc6cd87590afe31fc25a8737086a4732009c1b70272004c0a284190aa2562c03b85dd0bc21e742864145827206dc00980770bba161c2c1814509d6508c20c801b065e1bc46368cfb03bd0cbe03b9423003213ac5d385750879051600980771a364a9421e8ddf083e4cb466740799aa64724a2e401380ee107c20c801300f212d427584e5028a32f46638ccd1be2039a0a2c145086a07ee9968dbe828b01dc2ee85850b0e160c6878d1f1a36345c1d394fd10de1a4445a95250ad501e620c841f1bea07ec20c801100f2051419783b505fe36721dac3a7027b21cc3e6813c865f106469883b5074d051620c80770bba160c0a28d31086a06842678d371a721d64a2d41458832051443983a71b8605cc2e595171ac5051620c87cd25a2370c09ec05b253502de267843480f3106420f8cd1197e331c9dd954710e5004e008841900ee107c0a284eb1bea07ec0d1801319861d642bf4013834601dc2a8932d002636fc4e58d9c802705cc99683df086a0e9c02d813d10e621b43e6887900f202dc6a98013045a158a0a2c419083e00440fd81a5199e37040a2843483f732f46878d1f19fa172ca4b41b7827234d468981b703f6004462881a500ee17742c485850b0e160c5a0896d169e2d2c2058a6d065e01340b98cca865f11041fe41fb80ee177468994230032006c0268ccb265a26ac35186ed24ee07ecac041b79a2601dc2c28583036e31441978ccb265a26ac376843d187631ca197d45f00ed06de0cf832f199633b421d88b1036d10ee3da93bb0836268a197cd13099e01dc2c18173265a26ac2728ade827301dc197801102721064256413980ee04e443e8da6865f21f469a41b780ee16142c185690ada12dc391843d135504e609c81b7011e0cbc0408db4865f36cc9dd887310161714ad78d2e836f109c09cc87d00ed039e9dd83a719a1004603b813919b2004443e8ce68023125c1978ce90916039c67781b707da04e466c89d100ee16242c2858719ba338c42e8869112e3424247849119ca168400895332b7210eca0291cf19d611546454497865e33a40738cef036e04e466c89d100ee161420e8cf51976243442e88971a12339411c918f029e4494a5791cf0285122e66e813919b201dcb1c84ef01ce33bc0db85890b0a161c2eb804707ea217443488971a12123c2488ce50b420044a99843b0d9e053c38a93d52aee33aa073c0770272336427481b7065e33a42c285830be650a40a78033033e33742eb83f510ba218c43488b501ce33c42b5845d8e461b3a0dbc32f19d204e466c89d100ee16242c184b5099612e46788cef296214240a7845d036d0cbe09c8cd900ee122c4368879092e12d426584b919e233bc351947119d63514197449789161ed442e8ce319b9122e9dd8cf481cf04e466c89d100ee52c435193730a0e51c429e8ceb1a8a4ddc67b8cdf0bb21d5407386832815117622e8c5887231a6c0918496827333d41c884b509ae218c452848b19e204e467389d10b0e160c1ec8935096233a226bc13919ce01141c884b509ad122e09c8ce7008a0e4425a848b00ed135e67a84c18b920fd2245c4e119ea33bc2e48d19271d04e61c884b502710e461c88cf113a2161c2c184cf0916339c0228cf50b920fd41ec886319d2229429584b182e6107465d448b872233c42678138872327441c88ce7083e106465d916b19ea33a49dd83b582e655621c8c4d30272339c1c88cbb076a33a467a83d987b24ada1dac41d13a10e4609c8ce700ee161c2c1932d02e633bc29586a3114a218c64785cf065f50fc67b413993a2107c20c8cbb086a33a203bc13900ee0cbc2558391083e32ea1c8c077065e) (ReplayFast.packedGroup 6 0x946128815b1c190946710958f1c0d062619b8b9b0ab1057e39f874b031103ae908842b08520fe445040cb8c8652fcb4e857681170074217406397061d54981400facfe003a030d46900c60182034c01d019651a40758081083a01a4045815f093e0e7430f83531ca258720afc41d0832120407580cb003a01a41408081104651a412894bf0caa5a2cb0e815f0eb205a42ef857b0c4a07cc2d8415fa97e1954411940902be148a142d383099e3bc2128c0cb00d20a040758419083a09440f9819684a30a04045835704c226841d8917503f714d4079c0892bcd022e00e80812cbe12fa034c419003a03ac04080cb0116120420e828b2c52098403480f31aba597c1a840f384c24a9c145962d28121f1c30f89a10a1203cc30c9355084a485c47840f381e61b3c49f40f3949212d407985352a0e2e22065c01d01d6020406580c5083a0fac0458481004609441309409010a4a9c27d934105a204d41a881fb0d9e071449f425186aa498c5c086ef271903ae20e82fc8117120420c841d003a008c02780eb15ea4aa49538251260e285c045808128122472128d2a701420294962826504a103ae2408419083a0a140df81b300de0aac06281bf009e00740118a1701d64cf436742ab837e013c00e8169224a0fac25f80ea850b0074b7d42398c6e0a2a103c0391591080e56280fb15e1018603082c082b70be40ad41fb8486032c06280230492400491382aa83e745fc25941f18346492c1a881a324960c7c0dbc08f096505f601382cd04fd0556191832b04b9054e35283a505b600649fa86a5074a0b6c013875902aa0b5ca9983ab075e1d343ab8741047206dc073830b098a0cac0a987230a8a26cc60c817c836f1a941d282db004e46c43ac81552a660ebc8b48089036d054e35282db025a4e940a982b503cb023c21541b7958e0d220bec08902fa156477690611d0a41bc832813f0e01068e35283a505ae46c4963417d8ab2299c3e98eec82a70e9435280852dc5051655b8f86827b416c7c382ed1dfd000e001935a8273000c3f8412b8006233208ec00303e5045e001877a8217000c46540e78e9a1d040c440e391da5d1c7dd817c816f09948c38260815f11bc3fe40a7814e477c7bc40a7808e010c7784091822e080c1588eb080fb0abc21340799332136203bc2a50f3500960c2831f131900460e78644800b179c7f84003802234f400280790006134c01281731b6e32fa002c0110009009603c800309a601142c385832a3e1302008c0791d9a000e03c8003002201dc0128da71346014420f93f5198e13940fd4025876e34d403c801100ee16242c2841d0b4a331401b8173004a169c2ec8db51a5e504c400880910d21f2c03e874900161142012c3b700f234d420e8cc5265a36b40b985a50022161c2c18091004a36a422a922f0a7636bc267852b1152202c2f7409180ee01e49968dad0d4605cc2c3858310f6229429584b50da1009600893771a9a35141428db480270734057400594d2000c20e8d308007161c00280250006039c3da885d002633346f0929d1219004e00180e70f6a2174012801100ee004c6768ccb014e243468984cb0256247c6284013814e024405b80130006009468f85c901c5029e001802509a610d41ec8cd08027000c012855d01ce1ed442e80a70b92004c1fa40a78006029a05bc003004a157407387b510ba01dc25a84e107ea1724053cd1f19a202dc6f4409180ee04e40084003800a004403b85890b0e012404880031bc233b468f810b09d204ac01180a70806015c0a98030814f004400180911a7a347c0028de1004a1ed442e8ce3161a132c6f440038122001403b8003135650ac6894003804a4eec3da885d0122001400880770006345c69b8ce3099651246ef4003804a4eec3da885d012201dc00184b509d2338c67e40038122000c0088049284e33f2001c0770d4600949dd87b510ba024467184cb1116346c08e943f000600449f58dea8123009426983d91a7a009426983d90bae338c19c885d02ea1ed46cb851d246a352a012c025000a00446d68d351b664eec4368879014e02445868d0d027a33146de8d9b05fe34ba09ec025002236cc9dd80051b5a0244586813d1a1902460128077000a36b40088daf0122331405b8d0d0273013ca144091804a34d46d993bb10da21e400880a7000a36b408580230fd6024468683ff2461024601280051b5a36cc9dd886f114a00444368879014e02446a48d2f0b96010c1c940919a6a004408580490b0e160c04580651a1a133c29581750122096c6c8411d8022344419f8d1a81c7004419f8b0d0859022e0958767260d000e2c485870b9e3514001886908062174afb40258022014403b8005004a107c49389aa804b01dc2ee8005002221f48b884b509ca345c21a8ccc800b0014008807701c612d425b84bd004a04e41c8808b10fa081c6d740e3800a038c44c886b023a038c44c886b028a107c073414581c6226443593bb19d904e644c886b000a01dc43e811da77636ca071c0050b1216142c3938f07221244247800d023a167c348840910e621bc3e288a500ee161c2c1852901c604e46868d131a0a347c20f86fb197a341cb6a925f061e505c67f413980ee13c46c1918f027254ca071c0110946009600880772ac23432002c5890b0a161c25c80e30922123c002802481c7))))) (q (q (q (ReplayFast.packedGroup 6 0x26629f873c80bb013c1be839d08de019c008828d04ce02240258053013100ce0278067029e004414684e309de0df4044804b00a600ccae284830c6e038c2bc8c470a9e01743be95d481c71c8c1d585590d4e41bc83095b720c900460408413003a004204cc26506ca2f6a033c6850096014c215814f009e0dec03384e900324edc14680890096014c00b80152bce0264a328ba31046151c1e085348133579c1bd828d06fa5714241946501d214d41d583a50e821b1c364874d0ab208dc03e8dc901ce46f420b4067a7c6053c027837d0112014c00d80190822102c279849909360a2414693cb04ce112c10a8067045e05a404c83ab074a5b7482885570a6630c463d937118110266044805309e612640714067829e014c044804b009e0264033822e851347fc1444067829e014c279849b09320224027801902d2019c9e580e38a6a5b7204cc4f309322c841be838707560e940ee91b1051a112c62b8ad1185e31cc828822f062202fc94092d3013205a442a93f90b02038c63a422f845e058462a8f8886fb191421f437b810200741444365918e0d1c52f435589061f1c2134349acda3cdc26a9150807700ec6be8e25006a39e219fcbc71cf200f475c4339811238da196c4b527ea2d4218dc08504290c569c48350860f38bc6db8e588607021460b85dd10fa548404840dd865a0374183414982fe4eb20a1c08f02860524278863d06061cb420f841b0b1a02bc7da91330ebe44aa0a4c1430e5a0c54047831b2c5258b4983814923510c6e3968292862b0c0c396808f083e1a245cb893c86070a440268143083e106c1fc93e32abe47b424e846a8603022483d42f78112054a131c5d10bfd077e4a288dc826f2ff423386a30d4a04da0a1c41b02860b1c6304143809a106c14881df111652bc892814f12e2050a0efc41b052224fc2ee93750f3a077c63042538c1e08fa100c63d29120be41718f8c834f068ca904153ac52000e00181a71efe080413190af12e617740018ef702a60bb482941538d4a054c369420184a608041304253840210a40018ef704c642bc4b985dd046a17e417b8f7f05da414c0d386a513420c7c9d282530b810bde132820180063bdc4b9808f0836008c1008f7f04b60be4833420184c642bc4b984e5214e424c28080031dee048427590a9096a17747fa8b430b5a3f54352886f061e1ef4248852f0a6242749418443040252cca2681a324dd098e0018ef7060a3dfa001d0ab04c6000c37a83028007000c131831520a621f409491eb1441000e131830110fa42bca9390a90c4e0bdc7bf90ab0b96359c0018f7f1d1a00fc45790aa8007201c40188e70f72246430286030e521c94001431584c63dfc177830286030c0418a90ab060242bc37a90ad04c60bdc7bf85cb0636139c27690a721521a4c36288f70f724f9c8498339083638f219cd0ab060242bc37a82f7215a098c18d84ed2152139c85386930d8a23ec40594131efd0c6e36b8262860321f4131c26305ef3dfc18090852c36132c25c90a9214e0bdc180961b210a12e485384cb1a5a42a2181c87d215d0c0618090af099a12ec85490a70dda42747bf90ab0b962c342248e8d033e1aba180c4b500a64fd217bd539213a42b430693730a5e56a442e8869087202645868e8c8007178c2f28002854f2eb448640cf896a1fd494380ce853f1b3c361807e851301cc209427d80d2109a12ad0291551094ea90944d0e1e068c13e41e195722b544f281e115950946023838a808b011402195de841b022485541fd863e25020fcc3031d8d064e17f830100fd058617d878e81af02245ed407380e602040ee80d7281e093c14480c9018e2ad206bc1dd26064954040808f00e60c6c5c380b381122572039c08103ba0a7c981808f00e6446492a82a707c643f45c04073810201cc11380670832093c008837b07f602cc14480c9020a06ac27b87ad127d02ce0ee940e80e707740fc406382c20e7a008c081002201cc031820d029d018e040806300e600442bf84e32a4e52e425a8483011e03b4213826517861d0c3148f4f16c901ce03180110102120c127808f00e602cc06b87550afa15fca8684b509d61384047842701da09945e187430c7e29ec0ba838281af02cc03182f681670044143875b1aee4c0ca5c80b3094a035cb3040b38eb600442be857f03fa02040478287104235dc19c848300c601cc12780ed2c9e153c81d84e1016600c402b8253070a47ec0c9825102aa5082128c98d04a229e457e88cf027e11d403f42538102023c008875b0906018c03983b083fb185438f9697192a0952039d57507d2089c1ed857d18260a1c19c877d23ee53dcb2784c3233d018e0088081049e023c2cc80670832549c031820d09d60fec26f857d182652e4a298c9b0ffe2f6406d81fd00e60ce4485825286730a1cae240638cb615fa008c085281e020406480110102023c03191351dba09945d5898d058229e40b9825080c7020404780670192018c1f1867f0c890cbe24985288657014406680812c5906a69e881a8834b1f543f181a50ea10c8e33491da8617174435742db8afa208c261405981ea016208bc829022d0b5e306888f10f2237c23c84330aaa18b2166c611047d0b060448eec856318442d542afae16144a155c0fb28e50a6614c88ee80831c74a2680908077010401d80471bed) (ReplayFast.packedGroup 6 0x3244f292e301e2043c98480cc821f02d4077801b15b200bc56a80c901e22794569873126c60332078c9e5017a2b4c00d8ad9005e2b540448acb03c24dac398919c81df02f410d8ab9005e2b5404480ef15964e44326810f179903be05a8ad3005e2b549618a8d132203244f240bd82de089c077813b042a2b4c00d8ad9017a57ec1ce8aaa81df2b4c017846f07aa4e1a05ec01b15b204ec10a839b15a64f6c0b7894f01120fa4922907901de1dfc047857d01e202f408e83e306965b54733413b82de006c1d480c9226a023c09d861282df05bc56989e5043e00bc971801b15b22b544a68951266e0e7454687dd24b24fec923821515a2157c38f8acd2b2a4f8a0b7c02f25c62b4c00d8ad9155657ec10a816f02f2047489a417980362b64569802f25c657ec10a83a914360daa0b7c02f25c60224095c48902a5047600d834b1565043e00d839715b103369618a8c8037006c53d40a5842a053c052401b821e279400d80cd010a08540178ad515721e9c044839525b6215c4618ad70ab22b4c9718521248e58040ee8acd27c61544568938906c6192c55093af1555043e00d855901da033404481dd011e41bc71b96ab1ee90336017894f15a6043c9719391011e2b5c1f18521159a146c36386c9019a2b3a087c31b15a6006c55c83370112481442b88c3005e2b543d3960115a2559c566831527c5006e017808915ae55d41d594e703ee2b4c971851b0a42054c0ee8acf159a1224205920d177a09a4286935700361bda066c40b019903be0f38214805f03bc01783ab005e03bc32192e901de4d2c0fa802f269a0854087838f155649bc1339337151a5c3c4778ad3253200744f28089016a538c98e96d51596195c14c410f81de4d340178723003a199c044864320fa18cc471886525d21a1c7bb96fb065638e401c863d20e64f0c1fb402f805e29ea078c35327124f8a017c0ef01e24d3456c82150736022456993db20f215f400e929901021ebc4f2822b0696127cb2f8acb1566194c9cd950d04ee02d401740f195a62b64077801d13ca0ea41ce8215155657ec239826b159503be2ac8ad315720224902885711861ea400e89e5043a4f8c29180ef01e210dc2378a4f22fa102c039842081e3154428293890932501455940ef8a464f8c5698ab9129e022407789110aa24d5432a9331021e01cc4b940ef803a11bc52786572c7503a604480e302a502660748099083601cc071868901121ba40778065009a008c0a98b9727664f44169895d29c6177443e93f509ca1bc418181c5037218d4a90894104e903be0748099083601cc07186890112054c07792e3068e4eca077cf7520de41b474295b320c503a60478099811203a404c40e3883e022407180e990fa25741328b8681c7107c04c40cf8b26086c0448ad515a62b644f28ab9151a0e5c01583ca819b46649f640a5856e0b0204cc089139e099453d407381321a5403940a18112027e37e81db042902662ed808902a61a5404c808103ba326c23e899516f9026634a85db0112020498d824f011e0ff4209937b03ba03241438c132972191c23e821526862c2c218857d197241e204ac7d90eda4b92001c00300bf023c2f84003ac52000c047805f01122adc845405f8fd6107c20d80a5041a019c12d805e80cf0224836405f8112027a001c08900be58a4001825b17b5000e047962900be019c04487eb0102000c20e80a50b9608b40bc81bd014e08ec40091b50f6a468455b90831fde42346af9023210222747788a89103e495c9f286c10b5a0c1436e829d0df20b24385869d0255019e044808f0fd6029402f85cb02f202040de80a7156e08ec841908d068a201202fc08f00be025431387eb0142106c20f868908ce2e5c20d87eb014a172cb14806704b60cac0019013037a526446888d92342202c11d93c100023b8ca898ed280cf106c03340958836023c02f85cb0102025488385e7083e41bc88a80f929aa113c12640958fd6029404980810b9658a412d832b037a107c04a8eff215a3fec84c8b9d2781025604c9157202a3cf42f480948133179c04c82cd208e02547734099a0363b5c04ac04301f1017eb1480950836023c3f58081014a4554886904504b60cac8519019037a017c14b8f41008603c204ac41b00920254052808f0199025604796290fd6024c04a841f2216410c8a9825b0c1e000c11f9016812b1fac04986270b9658a4336809504b60a2c0de809927821d7c400901121221b8482040999dc23cec76882531de902565e994cb2209019e044906702ee418a019c4d30581006e2708ba6802f00740394011809e0df400880170752014c044804b04ca2eac5ed4017809e0dec19b804f06fa00440e081cf036a0e8c1d480850036005c00a8a170096014c1c3808900320a340198beb012a1b3c0334095926e452c16a406780a60224594804f0036005c00a8a170096067c5908c2b159a28cc1d98219078a4a0405f831101de215c35f816f012a0472019c28d04ce0e8c1d48085070e18841b9949b0b6e33ec2a680cf185630145668c630432367c1e240118096014c215804f00ce0044146804b00a61d740448053009e019c0a7801109c60df402580330e460eac2ac8a2300bb41bc71b906120ca1834b914033809e019c0a784e306fa311c0198053029e019c277804b0132017203ed25300f9)) (q (ReplayFast.packedGroup 6 0x3c4073815f064a09241498071005e0ad4052813309ea4dd2088c08f07ae015c05bc0b706ad01e602b83d706ae0d443c680f10492092c11a805d003e023c00e807924e618742538a9d005a40a203cc0d700f20172078c3d700ae06da06bc3d700ae0d5c1a8805d03e2023c06b40bd817a244457340d7a3b25c1c121806325dd029606180c700ba0f5c0f88017011e039c1488063066a0ad41248947294d01e600e848312fd017602b85590906005c02e8637051601e41c383af074a029402b846f003a006c0788214814b0ebc02e80d700f2015c00b85512ada4a4415d877d06ae154400d80a5022205ec9f141118a4e272202ec057011e1a9c02e40f181122444619858f17f501763918017003e023c044805c81af023c1f1801f01ad01e60a08057010a005c00e8089003630c463d821502de0f341ca82c110ae554431487f302221d9494883a5181203c45f0801100f1050602b82ea80c7059403141118aa2006c10a80a5027e06b42b88c72817b05041af4055803e023c008805480af005c02b8293011e0e7405e91352e1211bc1328b6c817b089c0478057022203648fc801708de55d41d4839d16da18ec1f14057811e11bc0828057003602f4aba96c3073a2db41a5818102ad02f602b801b0112075c04789ce80af041411383d300ae013c05e40578112089c1e98291020a005c00f808f01da07b416196c3032a015c0f78ed507c60d2cb6a41ef9dfe382491c8ef083db02240484055818e0152074c4cf099a01fa00fd629003e023c23783e301d107a657493f1195505be00d813f0429038e06180d923ee158200fc4190bba21f407181e907f613ac272808902de023c9f1850d0dd607b400f95d682df05bc30b41d584465b0c06481ff03a905be04795d701860814b6181f7002e041c0f685b5200205bc93f809082df023c23783512aea0e7429a816f130229720f6d1cf12e208d4130835283d3177420c808f22e2575c4908c6083cf446c835866f2239079671b91c720c1078e2e291bf0c5d073627681cd0afd01c614890290c890196032807108510786400860f03dd0776040828c83b700444cc4199810206620ecc7fb1d7213547e241bf954e38120dace7d1cfe19bc73a41b386b63eaa0d5c2f905c23c3a0c8c4f90a45062e02791ee82830504b46417fa0963ac20bcc011035505be551813f16a505ae00580ba82cf57ccaf884770ec101160228eb882b30204145412b891204aa058c483016103c60bf834304260e540ac82c51d020f243b4876b2a3203c20b1c13509ed052e391829e829309f4215413ba7060a14844412b972e0bda07cc3ab0e09036e11181ff01b2036c50b81d48103005c04040319fd203e4018911e81f3056c02580f922a236dc25a942715dd03e6018911f083e457c86082f900fe0bcc09581428063023c011814901f2407412d803081f3106c20f915b22ce044c8af80f900fe4304a6a88d10f6a4a8409d40f9a2ce106c8ad85e7083e457c02180f8829345440a483491b6d05268a88db7096a222c57740f981f2430209dc5ad22c504ae2378161155e1a242f683a92b95044e2e88b9e80e7007453c813f15f9005e00b807303c9013622689b12a5100c69428313009a0194018404fac52072c0df81cd009e4d6414881b3022607b42074113809e18e4130404f809e509c0898708823b0214367411398c2072c0278a871239043e013867c82170a2c0e5828c81e30e3c0a440298ba2476a00fc029003d020e110833e80c3020c03040ef808e081a075c5dd0f3900b601682d081bf1724a8440cf81120dda00fc01f0dcd033618e921a817b089c354402f809e0762015c629002217f200dc08915a6006c01593db017a2ae456c82150732253c0178ad525922794966846f270e4f8c058c08f01be4b7c0b1816704a900ae00d8ad9017a2ae41cb802b017a2ae4569802f15aa022498592cd13ca4e1c11180df019203c2015c0cd04ce02f455c83b315a600bc56a801b15b21e6404485510a0a157c566802b089a1934238863725d6554c97086ff09322aac567838d25a6215c42788871086042c1b4850303d2114a015c01b15b22b4c28280cd04ce02f455c802f01122b2c075873125a6213c421802b019e566c55582cb058a2a8414d8a7a805700ac05a801b15b200bc56a80eb0e4e1cc45658ad30abe2b3428281910aa2033413380bd1572253c0448223064e118c0c5837107460ab4555827303c62a32015c01b15b203ac39587270e622b2c569855f159a14140c88551019a253c044802b04460c9c064846303aa062c1b8814b1d2e0ab4a1480b12aa500ae04480bd15722b4c969884f1086215c3ef80cd04ce006c56c802f15aa2794971816b005607a40878a8c81d703bc0178acb01d64b8c4f2801b15b22b4c05e8ab915aa1e6404492d31e2e214442a877311f223b439a948b0cf1043e1b4959b155503ae569801b15b2157c5668505032215444a7808f090603aa077c01b15b202f41cb8ab8819b00bc04480cd272204ac01780cd2722006c56c80ef017a2ae4569894f0112023cb6181ff01b2036c1cb92cd0aa2157c8198a17159903360778089019a088c06f80f10906054a078c46f0225033600d8ad9017a2ae41cb802f13ca006c56c8ad5017a2ae4569808925a600ac06640ef817a2ae40178ad500362b643cc80b501de) (q (ReplayFast.packedGroup 6 0x4fe0448133042a2a6c55b8eb1027e006a0d8c0a7035e2a6c55b9229123506be0a2908c835b096c3ed40a3885202042408427034e028c08882db0045007600e8380835700743814017802e16fa0d3c0170611059e00b816680d7005c035410f803a043a09bc01d026d068600b832a8337005c5ae4197803a103a057c017015d065600b8686831f00743f04189802e0eea0c0c01d084501b600b806c82f7005c141416b802e06f20b2c0170361057e00b81c282af00741694147802e1faa0a0c017064104ce00b96fa826300745ec412b802e1b7a090c017172d046600b8bba822b005c3154113803a1052088c0170b8d043600b9468820b005c4ee40fd803a4fba07dc01729c502c600b93b2811f005c114405d802e293202bc01713e100be00b8a3a8047005c244401f802e04aa00ec023002f00bc00b808f07ae007400f83e300ae10aa017c3d7011e00741f1801f2ac2017200ec01d005e2df44bb80b1170103e604c8bda81ef2a440d581b281e3038c31e81430102449c7668fbc80af21f42ee84e500ad03b6176863c81cf00e407b816b0f15038e0448e3881b7020497440bd81b603e405e40dbac520204a5f8655102a0724042801d29c61eac95980cb00461d64939857b01020074343962d05160984132827f29ba150a05ec0e32c520204a5f962f003a1eac0d780af2566021406585510e0a039c12f8261066e05a4b7d80db017a3ac2073c01d28d202044118553003a538c8f7802481c7021400e962928d20204411808b0f564acc0659459083e03e413082650aa60c9411487848197032c29140dd814e03741f789a91fe103762de96d51535036e0e880028053201446f880910ca19b49218029204503667c28f5d1f0e3de406bc66d2c79004e00980811f79004e9ae83010b8a035c20c8fb10026036c06c917081b70c042e281431c46036c43e84e7134a0abc7db40db896a3ee418081431c4618f401b817301b63efc2728fb70242140428981a110e621bc3f287bd028e155c24840db8602050c7118ba10c79004e18085e70286388ca2c8fbf002612d427684df0c7a08447db4013a8b2269418081431c46004c31e803702e649d206bc3010c4e3ed433680d728b2036c27681cd0e72328a06dc9a50602050c711863d02e6181c7bb40d78286388c06d80dd06023ed43368fb901ae164423f888d11ba036c2ee92bd1f661834a278f7681bb13c402a863c81b73ee43138fbf134a1d943958c8481b30fe429140d78286388c7da80fb1eed03260b9863c8187101403e4021818e02141f5801d00ea022c237841d0312022400d93e3171a148c5de80210186321451e8bb5135d030e04487970a4e030c51c40218cb20084b14808d21c5031e040940681873db462c40b78ff636da052c5dd034d028617289ed0c02235c46c886510160fd44578f7880fb080416f82c105fe0ba47c540798baa044a039c30d051a09dca70406584e20e8c0c793330d5a2852031c4c90c79017604780170855015e00b808f26f6046406180c70852098427d80650bf2121c0fe86d904b101560b9801a805f005c17b401f811e045400bc08f05fa005c02b808f016d005e0178017011e017402a80632d863b7406c807300f216cc047805d2bae018c76e850f003e0d540508b8080e700bc02b801d0f6201cc04780632d86067c02e8057002e007c104807d01422eac044907120ca41848378e850b9a1ac2050c0732cb501f6047805d2bae01cc03e833100c63b7402b8017003e03b46cc84af154e02240f2407d811e018cb61807301b20174ae295d7048e088c0ed81d316e203748d88333011e3b7400f835480e7023c02b86a7011e018cb6180d900ba5714aeb8247064e3b7402a80172d5a00bc02b801d00f21ec403940798b4e5ac2039c08f1dba00bc00f801d1022285c2b984e1084e2dc4287807d082d018e031805500ba00bc00b801f011e03b42bf84b500e6022410a801b153204fc7348eff07ba3bd2039c05d002e120c081406380aa01740178057002e00ac03184830c6e065c14740638112004402a814f096a15bc02e802f00ae005c00f80ed2a0e311c839907d1d0e0f7483a405580ba00bc00b801f01da0154044807300c600440a7814d096a524c29a909f211242e41ee8e9080c70854017801b0112018c97080a080e7005cb56808f0191015603c808f00aa5b0c06c80d680ab01e402a801f01ae554427e852280ab01e402e802f00ae005c047801d0c8a0a349f080e307620dcc941805504c21ec405291fc80ab017400b828d2506015c0178645076250141ab8017005e015c9f0801f003a01545d58b852852079c16086cb00e612d470240d78906111a052c45705e901e602e801f003a0f5c03c8623094d01e62d385af002e5ab404795c5005e015c4ad8089014a1ecc07e807901935b0c06d852280f30ec403c4063805e015c0478062814b005c04785b7005e015c084953100c7075403140a18a6a506203cc53520f101c6975853680c70ec4050405d80ba0a0402b802f01920ec4082810d02f2007c04780710afa15fc0cb819b2e3e0ad40318925026101c602e828100ae00bc06483b100e214d400f80f280e3023c0cd971f22ea0ad4031864a80bb032401780572a0e0414064810d02f2023c31e80890e42006a017c057002e007c02e83d706a20d5c06b80790222) (ReplayFast.packedGroup 6 0xb400280210265001600e8089096a00b404580ab0cce031c034841f014e001401680bd016a02ac0108e0502fe05d437d8afb15e62b74538939b00ad0016050825b000900760448035013200b401a80030342007c045802d006a01a41fc802d0116205400196cd0a224d3419b8051017a02d4237808104c20314145826723ca04540f480950c361e8421e9521048a007200fc02d0006016c9a681c70376007a02dc08b005a02f403480a2806b0524016c02d00de584c010808d018e00d4016933d0cb203bc040828d090a18dc517964f03f500d604c802d006a31240378350806b107c045402d81560204333802d011200d402d8e41013e426435a8f8680b701c401a8089011602ac02d85e7235e02ac2f38667013e42444b38f7a813f1064045405b815617140388035011200b404586670c02106446888d70f6a1f2c04f85c50c02236440588d70f96234443487b518863df47bd8e1d0ab6016c20385130a5e4a6c27f8f811d62139c1bc409f9bf23a2c289805b1d1e4a6c9508e68800b17a40024035806a01c60638081020500d606e80350d6605a429140358cce00b404480c7084e020406e80ef0156033c065809f2182390474a908d217200d4b1e80711ff626843e384e90279033e01680dd084e031c291816909c2034a04fc0890196033c1c3809f005a03742918169018e109c27480d38f8e0982067c02d084e187c045846f0cce00b404480c7010202ac90080dd066e2e3410d83c5109e489406983e71222099c06740d38436022c2378b8d018e03bc333807101a614d41b7854681a70f14427922510ae1f7c00d819f25d6059406b80d3020200d419180cf0a4e14e2038c07108b50376132802d81ba04340458089083a107c29193e3096a4ea40df825b00590376045841d24b61e0407785fb0caa095c045841d083e02243c080ef0bf600b640a80ab0cce148c9f184b502d200b428584e901b90256068933b012a0db2069c0d301a22ed40c38527151d02ae04485f5011603f420c841f015602040638e93217a199c0ee86372142183444a8f8481fb022413280210036022c40a841d20da4f8c0ba850b14de3bf2055c003084e014404088152c5a03f49f1406b815601aa092c09901124182090c66d03be53a208fc3050581044e25a814a821f020409240198032043a088c04f02650436040849e81ff02047cc40fb80623992077c0811045035e07f8164815f52dc11c403d807a069204dc081015d008e090802302a5024e73a8f851ef22a047bd401180220542037c0812cbd01167a380451df900fe7c48e972182310c01f8ab710022024401908f0f6a1f2c3dc8419083e426c0048e4280c304a40c5404da8264d1c0f14045a806054a01bc00301020652014c25101de0112012c2e71e0d007e06280288007022400183a9003e022c0348458803f002c00181b903a2013c0e2852309ea007c213842b00de008c38c820f032d007e00f8003010a002c2918025009e074427a8037083a0ea422c4037889a0b94053813b0102054c210846508d2102c4d6895315364a5c09e83f501ae19b44308ff305ae3fda012c003009e074427e84f5038a01341d68025041e00dc3a2404da966486a01bc4a12bca083a012c0610225002e00181d1009e014419680850016018420f841b02a6022c090815703360fe401281630309009609b94b30d9a30f4909400b8006013c0dc81c50016098415983a9032e0094ab084e503fa0d42012c00307520d44001804f00160094130402984c202043448481097e05041a8400b8cfe000e044962902660a0407d810d0102002c08881a7012600a40018261036e04f408680fb050204ccb1480890222069c0498029000609840db80510102026c09c813f1ed638747be8f73046200dc1f08173023e0bc43db8f8900b65164ab084e51ef60cb47c18f81009a1f1a09fc515278104e60888281100a237c09c851502da38cc813902d027e53a404e4139900a237c40487cb1f0a38747be929b29d2016c09c416d834e024c40091b504de0d6440288df0a2a05b4214861f07621c8c39d416d883204fc1768e34827f010c40487cb02e604fca5a9096827f010c40187b910121f2c40087b500120bb4827409b8222020419b8eb11db63bd477e809b1c12145415888011012200c01c81530f6a1f2c3dc841900123bca001c111066e000c12d841b083e2c9204dceb11dfa000ca098e088053020414a81ad0052026c7588e091db63bf40f094128137026c7b58f851c3a3df4ad385c5006e207440c91b510e21f2c3dc88db001253a409ccf7b013b10640a9409b8a2a010c11d88011012201440191b50f6a1f2c46f87b92b4e38cc813902d29d200248124029a05e3bfc7c390a30a2a010caec400b811258a4099828101f6020409f8295258606b413081b3027a0a5414092c32c5209840d980890266029c05a8081001600a47b58eb11ee61c6c7be921b0b4e16dc0d887230d9a46b2014c0b5050204cc0448ab700170b940538d5f1ef2408c71d8ef1211608ec3078801236a09b4005809d013647c4167817102da00a409c41b3826602240539629050203ec0d9925f125a53742db9289243616f46db8f6b0e363df209fc089026658a407d810d066e04fc0db8261000605bc75841b7a2f60d320d9c0fb01020cdc8468f871b6e000c10594dd04c1)))) (q (q (ReplayFast.packedGroup 6 0x107c17b808301020034188874f013729fc85f4083810204a420f841b23d60bdc084828d006b06a404d400b806a000c018800b014a107c0448081001a4a5c0a9874f0e8e39a201fc3050681002e01a80310006022420f8081001a4e4c005803f02a500d604c80318106012c0638021006236dc25a95dd067900c604080350106031c06e8021095e48d40188003019e403406f82ef1d4e453cad7866f20bd037e00386f521a900c67558030819f033c1778ea7229e123480740dd8042036655b9280818f2adc041816b006a01d402d82e101060584a1580c701020372063d04d0ca24152041c0c700060204063803516ae0364041823b10061ee455b8b571842146433780a12bb6096c59540d9806a035e55b8a9a818f00d455b80d8806b022403a803500964de425a8db7018e423c17d805b246a04447f789ed077a3a22063c03500964de425a8db702520204006953328820d6481180c723d63a22063c5d12b5e4904a224035956e035c0018081001a1744053823b1012219406f80d703463a243678081001a1744845823b0e9e054c20e908110121f5440091a10f6a48d401a8fef018e067ca96830b28962c1a06bcab701ad037e05385bd161e0fd206ec12505c2435c74c90d50df619bc13140d982ba049206bc12505f23bc2069c0870bda04a40cb40cfa1aa3a642468ffe8197049417982e1219501ae179806a819304441be40c7a102540c7f740c18f360772012c02505fe12a2012c0250c7902f606480e281734cdc15c40af810254c4030810881570bec89440a3a2ce525c8ad404f809e44d2045d135011501b60c9952a80d70be431e406388c201aa02fc9150326018a02dc01d0671001602d83ab0752001202dc4b5003a0264040800d02a610844f6866d0df601c4205812a800b0e740028e9f0dd2009e1218094800b00740028089003a02040a9800d083e107402f8b57004e028c25a805b00d9028e367814f00ad016e4f685e70df6016a013c027028d017e12f8087011a16ec02b863504b20624509405995ae02bc19d819d162d015e4c6801d010202e435580570f2605d456b405780ae107402c80bd01721aac00e80810a4613e427e80a31d723b147638ebb2596179c75e837500be020a02bc059017a02e4355801d01023f4c02b81751d723b140558ec680b302e4355801d0102107c7e9805702ea016475f40bd81721aac04081d914b6107c20d80e9017a135475f8ec51d863b1c75d81770dda3af205ecfe91fce3f5c7f181210dda3f3a05cc15b003b049400e8db7024a02e400e80c1083a3e847d485e7017a037a060cfa3024a02e400e8f750ce202ac7d440bd8cde3dd205cc01d024a02046db8faa803b0494268801d01723eb200ec01d024a12e4a158fa501732adc09240b583024f8a058c981068e2a8a045c08b06860462057c6a115e502ae318859d01bd028e0ba805680bf14eca30805f28d6188ca514005800a059a050c0051709027e0028366813b00146564095800a057a045c005272101c60028ae480df00140824069800a0d8202ec0052be1016600280b080af001457b403b800a017201ac03b0102003401084eb006e085420f8bc502a632c43a78034807712d4010802f82de05fa010c11100ae053c2788021246a10ac2788021246a00ec034952f01022d5c27484ef096a0224006884b13da336c02c8f811ef23dcc260812310ba125444b8f7d005e50b202ccdb70476200444b9087209a0304a169083005f13fc499402180d2020427884b500ae00bc20e803b00b202240408b57047620048d08db704c227b471d80211fdd01660028261170a02040da806f00b20c1c7e18fe506ba3d9a02cc66f1f823d9402c8e2c80df09844f68e1d1eba3de4a8a82a6805f0014044800d13da336c0a982150cda1d3c01780b901b101a627484f1096a015c03492350bda0224040800d00da532462583f71b6e5282036d0c71ef501a6278842680b727b466d86030a2e23648d28f7880af0474274804f021e288a028c04f052500d60028e91083e3a4c0a98591006a31ea019c0330131002e182800a807f1d3c7344035810219b400640338006044438e400b9f120dfc85f871d131a3e240408ba9001a002c74b802d8e9e054c01f90be80471dfc0d593e2803f0014011400d805a39040a2908d001a106c84c400d805a39040a2908d217a00cc86086f5003e179c29184b509da139c85c90b30d2600342c8841f02a50036280832f0a520034af0889e805b00b474a8f870a2a42f40d7803321821bd4a0981eb101242643ea80e7013900ce0d7887d003d00b60d7801f0222026200fc01f21790086a8a9416803f00b40108e411dfe3e1c00f9412805b3bfc7c3830505fe04f486080a520f9008609e802108360b1c9f140219dfe42342698db71f0d007e4048865211a4804647401d80660492002d629003a00140108264800b00b40458005017a15fc22d801d05b203ca00ec01d005a000c00280bd011601a400f845b0342028c079401f811600b403481110006001440a801f2d9a1444630401f805a0074130806d0006031c00f82dd06320a940ac401f805a000c9a691c3003b00b40018005017a03bc06380af003e53ac00e812f033100760458005102a007200fc02d0006022c01b800502222054b66801d9cf63182002c02d000a00740888264803b) (ReplayFast.packedGroup 6 0x7407c802900ce099400a405f852a030202dc29500c500060008092802700040094053852a05f2027c0010f25013614a80ac80930a540bd4047852a187a022c2950129010e33082b8807f4e2c15c403d81ca0ae201dc0011f0900e60008f9680630a9415c402d80023de2014c0011f5500960008eb0802f000470e401180023e22007c0011ef5002e0008f6701fe3f2c2f58fda801300047b28f971fb217ac7e44007800207e47f44001ac52000413280090042001c044800b01350026003800b01124a5a003c081000e00240088081005a0a4c02781a08013001c040800f0012008400183c30b96002c0008d7d002e22bc21388050c3e20b414a82bf057a19bc74d80f508d900260018001001e00a44578805105a202443280070786172c040800b0012109c30f8295057e0af43378c21008a323c738400f800e000487b8261001e000c1e78053012e0acc040810f073a0a340bc955100ed003e00383d1007e557400180070bba03ac0008261010237d445788011012225c012800f01b6010a012c00b00024f8c27f8025007a38d2012c2ed1df23bec25b942c8023027c088800b00020244abd8025006200a401d80391b6e19bc25a845d0099001e0088111000e00b201dc2e701d900e600590d105fe3c3a016c00b03d900461be80078022001c0108089002f002c06c4011800e0224004c00b01ad001e00180112542014c010800104c2172c040800b000e0bbc0048e4308be2c4407d8e612a8619bc0918801100a200c14680170236237c3dc91dd1cba526c1ac8233061e3664a6784448013004400382ef2542014c010800104c2020400b8009005a000413085cb0102028c6cc91cf013900b6a0988030f72201446f85cb0cde56fa004c5cb001600340168310800f02040088021000e014c0008261002e0022003c00b000e000405f845f00f6392a00bc081051a0a942b28217011e0632004c08100220084004800b000e1bd40344009a826200c3dc88090f9620043da80390016172c00683110e9e002415082f68023000c0008081051a275c0008df5115e200c3dc880511be200408d8267007e03ac13085cb01020044176803b008a3824023866f23ba1a6c0918e1529360d64119830f1b32533c00b403b800237d445788030f7200fc075805b0092000413080811b3210648e78f47040601bc034851f007501262e594970102012479e405b8102000400681071cd210643a7815280230ae41dc80011bea22bc40288df10121f54130823d0016016c0228e351bf6513c00894370c12182c15186f90de6045a02dd55d000237d445788030f722024005803d00b605cc037405b80163c3c024c66f0f7e526201ece831dd6415c0b984cf007900fe0408003000237d4457880511be002c01f834f030a01fc33782ef1cd6098c35d8632808f002c0008e1705da391a022c00b00023862021c27b0d9900c6005800101c60bfc1738e0a802f002c0008e1305da3912005d6290062002c000826504c243dc0408017008e01140308042808f0df4018800104ca43dc130804587a20f3c1ce82a8806300c4b144043801601e4019800b0002064c07183010c7a02f415583050ea624f420c912e8063000434f8264802f02042ee834b27625484a2684eb0741004606880d50175002eb14801701020044005800118920384a264017802e020400580310252062c04f4031895e00040148193078e08ec071863d13a6202200ac66f01410046b1480170016004400a800104c1005625a892d063e197c9d8805f02524de400a81b68023005c040800b002204a40c582928023000401480170102002c1308b57134208ec4018db70f72004417f8ef11e5a3cdcb648f3480230c04a1791272d924482005c043001600449d5803103960192021c017002202040018072802358a40058031039e010c0108129015e2b6c0084043801600c40e0800102aa020412e94210652076c18b810a806300ac005d6290016005c352800104c2555c1ce81f2802f58a400082648017002c00b892d0321005e00082612c51002e05b815b023e5ae2000c00b0002005c0188021156e032c09282f3028500c600b80830002002c0889176802f000400581ec8003002c03a80310002012c9bc8021010212d4278805b1b6e0bcc839912705260c0433780d301410006005800102860bfc00b80891df9005e00080310016050c17f8081083e01141be94590142026412d85cb011200347658efb2bb64c844af40018016000418082ff156e3cd2000c08b001601ac03a805b0102010c00b866f0002011c8e88db710061ee408981e28003022c0188081001601ac03a805b0086005c33780a1033204d4096825b01062d5c7678f312bb6234446c88d50f6a468440588df0b5a08ec7968001083a090417b830f29d251347978279019a56e429140178062020c024800b01023cdc6db84b5023a005a021cb57001601d402182ff2782202440188650f7203c433780a12bb6096c80384d30981022e55b800b1de20bfc8394031801601d4018804b02524de404084b51b6e022c0a182f30526044402d408b8062020c0c5800b024a27d405540838102002c14940318016064c0a183c7180236da005c03107da0204005841f08360bdc0418021024a55341d1810b0352022a041c0310016020c03a816100b6000c04480310016)) (q (ReplayFast.packedGroup 4 0x16c0094001a46a008420e800300320002004c0070096010c05a40018012000402a800a8003004437a8000802b00340038081003e107c20d8111032a0a341ce803505ed003617e9629001a0982009c57d081a04c2006c01f069600340648006801b001c04095510c52007c1ce83cf02f2044402f8028800f005c00f80072c520234043825f246e004c02b80810c6a52ccb07800d00a60a2a006c007002e007cb14825f010e004c91b80570c6a583c367801d00360d1c040839d000a3a7c20f80450019004e003801700ae007400f8081017258a401f944d002a03dc02e804f0cde0b8c01c4007803e004c00380850d9e02241d4871c80270224003801b077e0092003c01f002658a4003808d005e4fdc0628022805f001c01b8012800f58a400f834b0026001c21380470172000c04480408027001c00f810f096a022401740078102007c1fd803100060684145962d27ee0214112877f0f0206ac003818f2a9652cc026803c800f004c019800700da015633780708063007c087808900a900360068b570076009401680a72c52099426984c110be1ee48b693e70061005600a947d0049005e044801680a701f48a380530185007e2ac8089003e03e202ac16f0049007e1a88a1b003d00c60a9841d001d005e00b8055004900a6018828c802b) (q (ReplayFast.packedGroup 2 0x6400580270011002e01d802d001e1bec054400981620162001c001003e001c0068183246e097c025814d2a8a053c00e822f156a02cc1ce800508de107402c8019004d00060068081032a001c0408021001a012c0a6814f002a31e42ef802b2aa229bc09384b5003e48d41d583cf02f2002402480010842) (ReplayFast.packedGroup 1 0xf8001226a007c003800101020ea40284001801a02040ca8007029e000c000801f001a060c91b87910096053412f84b5003a0e74002846f083a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33840 : (runProg 6 (evenMask 217) (s33840,get4 s33840 0) p33840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7325,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R Z4766 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z5662,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6721,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3680,(R Z7522 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1110 86),(R (R Z4934 u20 20) u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u100 Z2062 100),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2888,(R Z6916 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z378,Z3860,(R Z7649 u116 116),Z378⟩,⟨(R u26 Z1306 26),(R Z5062 u20 20),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u44 Z2191 44),(R Z6115 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3125 63),(R Z7094 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4434 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R (R (R Z5279 u20 20) u38 38) u102 102),Z1496,Z1496⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7400 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z4845 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5702 u112 112),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6752 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R (R Z7543 u88 88) u116 116),(R u65 Z221 65)⟩,⟨Z1154,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1154,Z1154⟩,⟨Z2116,(R Z5849 u112 112),Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6981,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3943,Z7688,(R u1 Z415 1)⟩,⟨Z1370,Z5135,Z1370,Z1370⟩,⟨(R u44 Z2254 44),Z6163,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3175,Z7120,Z3175,Z3175⟩⟩,⟨⟨Z680,(R Z4538 u112 112),Z680,Z680⟩,⟨Z1530,Z5453,Z1530,Z1530⟩,⟨(R u49 Z2518 49),Z6519,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7229 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,Z7453,(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4876,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1917,Z5737,Z1917,Z1917⟩,⟨(R u86 Z2792 86),(R Z6804 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3761,(R Z7566 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5007 u76 76),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2142,(R Z5975 u88 88),Z2142,Z2142⟩,⟨(R u26 Z2983 26),(R Z7047 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4042 u124 124),(R Z7731 u116 116),(R u26 Z475 26)⟩,⟨Z1404,(R Z5168 u112 112),Z1404,Z1404⟩,⟨Z2330,(R Z6227 u82 82),Z2330,Z2330⟩,⟨Z3210,Z7150,Z3210,Z3210⟩⟩,⟨⟨Z709,Z4638,Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5497 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6587,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R (R Z7254 u82 82) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z7502 u88 88),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4906 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2016,(R (R Z5796 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6873,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3814,Z7614,(R u79 Z340 79)⟩,⟨(R u26 Z1290 26),(R Z5039 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2168,(R Z6046 u88 88),Z2168,Z2168⟩,⟨(R u63 Z3031 63),Z7074,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4142,Z7839,(R u79 Z550 79)⟩,⟨Z1467,(R (R Z5220 u20 20) u124 124),Z1467,Z1467⟩,⟨Z2361,(R Z6363 u88 88),Z2361,Z2361⟩,⟨Z3226,(R Z7176 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),(R Z4739 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6663 u116 116),Z2594,Z2594⟩,⟨Z3399,(R Z7288 u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7349,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4775 u20 20) u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1791,Z1791⟩,⟨(R u49 Z2701 49),(R Z6734 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z179,Z3688,(R Z7527 u88 88),Z179⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4954 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5820,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6949 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z390,Z3873,Z7659,Z390⟩,⟨(R u26 Z1310 26),(R (R Z5071 u20 20) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2230,Z6126,Z2230,Z2230⟩,⟨(R u63 Z3136 63),Z7098,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6446,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R Z7404 u88 88),(R u65 Z29 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4853,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z5717 u38 38) u102 102),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2755,(R Z6757 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3732,(R Z7548 u88 88),(R u65 Z232 65)⟩,⟨Z1174,(R Z4991 u76 76),Z1174,Z1174⟩,⟨Z2128,(R (R Z5858 u112 112) u124 124),Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z7018,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3982 u20 20),Z7696,(R u65 Z440 65)⟩,⟨Z1381,Z5141,Z1381,Z1381⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6186 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3189,Z7126,Z3189,Z3189⟩⟩,⟨⟨Z691,(R (R Z4598 u38 38) u102 102),Z691,Z691⟩,⟨(R u86 Z1540 86),(R Z5462 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2527 113),Z6539,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7489 u88 88),(R u65 Z62 65)⟩,⟨Z951,Z4886,Z951,Z951⟩,⟨(R Z1922 u102 102),(R Z5743 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z6814,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z287 86),Z3765,Z7577,(R u86 Z287 86)⟩,⟨Z1248,(R Z5011 u76 76),Z1248,Z1248⟩,⟨Z2146,Z5999,Z2146,Z2146⟩,⟨Z3008,(R Z7052 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z492,(R Z4074 u76 76),Z7758,Z492⟩,⟨Z1413,Z5177,Z1413,Z1413⟩,⟨Z2343,Z6255,Z2343,Z2343⟩,⟨Z3214,Z7156,Z3214,Z3214⟩⟩,⟨⟨Z713,(R Z4686 u124 124),Z713,Z713⟩,⟨Z1629,(R Z5505 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z6603,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R Z7262 u82 82) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z7506 u88 88),(R u65 Z126 65)⟩,⟨Z1037,(R Z4915 u76 76),Z1037,Z1037⟩,⟨Z2027,(R (R (R Z5800 u38 38) u102 102) u124 124),Z2027,Z2027⟩,⟨Z2860,(R Z6887 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z346 79),Z3826,Z7628,(R u79 Z346 79)⟩,⟨(R u26 Z1294 26),(R Z5046 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2172,Z6067,Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z7081,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R Z5246 u20 20),Z1471,Z1471⟩,⟨(R Z2370 u38 38),(R Z6374 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3232 63),(R Z7187 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4744 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5628 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6691 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R Z7292 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7362,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4806,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R Z5683 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),Z6738,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3692,(R Z7531 u88 88),(R Z188 u76 76)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4959 u76 76),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2105,(R (R Z5833 u112 112) u124 124),Z2105,Z2105⟩,⟨Z2912,(R Z6955 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),Z3880,Z7667,(R Z400 u88 88)⟩,⟨Z1355,Z5101,Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z6139,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z7106,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R (R Z5307 u20 20) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u44 Z2465 44),Z6455,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3260 127),(R Z7218 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7410 u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4868 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,(R (R (R Z5721 u38 38) u102 102) u112 112),Z1886,Z1886⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6763 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R Z7553 u88 88),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R Z4997 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2134,(R Z5863 u112 112),Z2134,Z2134⟩,⟨Z2961,(R (R Z7039 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4014 u38 38) u102 102),Z7714,(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5157 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2300,(R Z6199 u82 82),Z2300,Z2300⟩,⟨Z3197,Z7131,Z3197,Z3197⟩⟩,⟨⟨Z697,(R (R Z4610 u38 38) u102 102),Z697,Z697⟩,⟨(R Z1549 u90 90),(R (R (R Z5479 u38 38) u102 102) u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6558 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7239 u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R Z7493 u88 88),(R u65 Z68 65)⟩,⟨Z964,(R Z4894 u112 112),Z964,Z964⟩,⟨Z2001,(R Z5750 u124 124),Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6822,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7586,(R u15 Z308 15)⟩,⟨Z1277,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1277,Z1277⟩,⟨(R u44 Z2150 44),(R Z6019 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3015 u90 90) u124 124),Z7060,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4087 u38 38) u76 76) u102 102),Z7768,(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5187 u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2348,(R Z6338 u116 116),Z2348,Z2348⟩,⟨Z3218,(R Z7167 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z717,(R Z4710 u112 112),Z717,Z717⟩,⟨Z1645,(R (R Z5589 u38 38) u102 102),Z1645,Z1645⟩,⟨(R u49 Z2548 49),Z6623,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3373,(R Z7274 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R Z7511 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),(R (R Z4919 u76 76) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2038,(R (R Z5806 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2875,Z6899,Z2875,Z2875⟩⟩,⟨⟨Z356,Z3831,Z7633,Z356⟩,⟨(R u26 Z1298 26),(R (R Z5051 u76 76) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2182,Z6087,Z2182,Z2182⟩,⟨(R Z3068 u124 124),(R Z7085 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z576,Z4186,Z576,Z576⟩,⟨Z1481,(R Z5257 u20 20),Z1481,Z1481⟩,⟨Z2380,(R (R Z6390 u88 88) u116 116),Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R Z7201 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4749 u76 76) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5643 u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6707 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,(R Z7311 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7375,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R Z4829 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1845 100),(R Z5694 u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2733 113),Z6746,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3699,(R Z7537 u88 88),(R u1 Z201 1)⟩,⟨Z1135,(R (R Z4964 u76 76) u124 124),Z1135,Z1135⟩,⟨Z2110,(R Z5839 u112 112),Z2110,Z2110⟩,⟨(R u49 Z2927 49),Z6961,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3885,Z7677,(R Z404 u88 88)⟩,⟨Z1363,Z5127,Z1363,Z1363⟩,⟨(R u44 Z2246 44),Z6154,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3163 127),Z7116,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4518 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R Z5439 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6490,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z7225 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7426,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5730 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,(R Z6795 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z258,Z3756,(R Z7562 u88 88),Z258⟩,⟨Z1192,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1192,Z1192⟩,⟨(R u44 Z2138 44),(R Z5872 u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2977,(R Z7043 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z459,Z4030,Z7719,Z459⟩,⟨(R u26 Z1395 26),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2319,(R Z6219 u82 82),Z2319,Z2319⟩,⟨Z3201,Z7136,Z3201,Z3201⟩⟩,⟨⟨Z705,(R (R (R Z4616 u38 38) u102 102) u124 124),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5491,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6567,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7244 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7498 u88 88) u116 116),(R u1 Z91 1)⟩,⟨Z969,(R Z4901 u124 124),Z969,Z969⟩,⟨Z2007,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2007,Z2007⟩,⟨(R u127 Z2841 127),Z6846,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,Z7596,(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z7067,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4106 u76 76) u112 112),Z7793,(R u15 Z518 15)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨Z2354,(R Z6354 u88 88),Z2354,Z2354⟩,⟨Z3222,(R Z7171 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z721,(R Z4733 u76 76),Z721,Z721⟩,⟨(R Z1656 u88 88),Z5601,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6643 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R Z7280 u82 82) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3665,(R Z7518 u88 88),(R Z163 u36 36)⟩,⟨(R u86 Z1058 86),(R (R Z4926 u20 20) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5810 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2882,(R Z6907 u82 82),Z2882,Z2882⟩⟩,⟨⟨Z369,Z3847,Z7642,Z369⟩,⟨(R u26 Z1302 26),(R Z5055 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2186 u108 108),Z6098,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3088 44),(R Z7089 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z586,(R (R Z4238 u20 20) u112 112),Z586,Z586⟩,⟨Z1491,(R (R Z5266 u20 20) u124 124),Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6398 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3244 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4760,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1752 100),(R Z5652 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2636 113),(R Z6717 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R (R Z7317 u88 88) u116 116),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7331,(R u1 Z4 1)⟩,⟨(R u79 Z750 79),Z4767,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R (R Z5672 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6727,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z173,Z3682,(R Z7523 u88 88),Z173⟩,⟨(R u86 Z1111 86),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u100 Z2063 100),(R (R Z5815 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2899,(R Z6946 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z380,Z3861,Z7651,Z380⟩,⟨(R u26 Z1307 26),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 Z2197 44),Z6118,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3126 63),Z7095,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4438,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,(R (R (R (R Z5281 u20 20) u38 38) u102 102) u112 112),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6411,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,(R Z7401 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4847 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5704 u112 112),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6753 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3727,(R Z7544 u88 88),(R u65 Z225 65)⟩,⟨Z1155,(R (R Z4987 u76 76) u112 112),Z1155,Z1155⟩,⟨Z2119,(R Z5850 u124 124),Z2119,Z2119⟩,⟨(R u113 Z2946 113),Z6985,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3959 u112 112),Z7691,(R u1 Z426 1)⟩,⟨Z1371,(R Z5136 u124 124),Z1371,Z1371⟩,⟨(R u44 Z2255 44),Z6166,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3177,Z7121,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4542,Z688,Z688⟩,⟨(R u86 Z1534 86),Z5457,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2524 49),(R Z6522 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z7231 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7461,(R u1 Z43 1)⟩,⟨Z948,(R Z4881 u124 124),Z948,Z948⟩,⟨(R Z1918 u102 102),(R Z5739 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2794 86),(R Z6805 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3762,Z7567,(R u86 Z276 86)⟩,⟨Z1235,(R (R Z5008 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2143,Z5987,Z2143,Z2143⟩,⟨(R u26 Z2984 26),(R Z7049 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z476 26),Z4046,Z7753,(R u26 Z476 26)⟩,⟨(R u26 Z1406 26),Z5169,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2338,(R Z6230 u82 82),Z2338,Z2338⟩,⟨Z3211,Z7151,Z3211,Z3211⟩⟩,⟨⟨Z710,Z4646,Z710,Z710⟩,⟨Z1606,(R Z5499 u112 112),Z1606,Z1606⟩,⟨Z2541,(R Z6591 u116 116),Z2541,Z2541⟩,⟨Z3327,(R Z7255 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7503 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4909 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2019,(R (R Z5797 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6880,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3816,(R Z7615 u116 116),(R u79 Z341 79)⟩,⟨(R u26 Z1291 26),(R (R Z5043 u76 76) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2169,Z6050,Z2169,Z2169⟩,⟨(R u63 Z3036 63),Z7075,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4146,Z7842,(R u79 Z551 79)⟩,⟨Z1468,(R Z5236 u20 20),Z1468,Z1468⟩,⟨Z2364,(R Z6367 u88 88),Z2364,Z2364⟩,⟨Z3227,(R Z7177 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z728 15),(R Z4740 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5622 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z6667,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z7289 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7352,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z4781 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R (R Z5677 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2705 49),Z6735,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3689,(R (R Z7528 u88 88) u116 116),(R u100 Z180 100)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4955 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨(R Z2909 u88 88),(R Z6950 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z392,Z3874,Z7660,Z392⟩,⟨(R u26 Z1311 26),(R Z5072 u20 20),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2236 u108 108),Z6130,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3137 63),Z7100,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4462 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5294 u20 20) u112 112),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6450,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7215 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R Z7407 u88 88),(R u65 Z30 65)⟩,⟨Z811,(R Z4855 u112 112),Z811,Z811⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z5718 u38 38) u102 102),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2764,(R Z6760 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R Z7549 u88 88) u116 116),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2130,(R Z5859 u112 112),Z2130,Z2130⟩,⟨(R u113 Z2955 113),Z7036,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3998,Z7698,(R u65 Z441 65)⟩,⟨Z1382,(R Z5144 u112 112),Z1382,Z1382⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6190 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3194,Z7127,Z3194,Z3194⟩⟩,⟨⟨Z692,(R (R Z4602 u38 38) u102 102),Z692,Z692⟩,⟨(R u86 Z1541 86),Z5463,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2528 113),Z6543,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7236 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R Z7490 u88 88),(R u65 Z63 65)⟩,⟨Z952,(R Z4890 u112 112),Z952,Z952⟩,⟨Z1923,(R Z5747 u112 112),Z1923,Z1923⟩,⟨(R u63 Z2811 63),Z6816,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3769,Z7578,(R u86 Z290 86)⟩,⟨Z1261,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1261,Z1261⟩,⟨(R u44 Z2147 44),Z6003,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3012 u124 124),(R Z7054 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z503,(R Z4078 u76 76),Z7765,Z503⟩,⟨Z1425,(R Z5179 u112 112),Z1425,Z1425⟩,⟨Z2344,(R Z6283 u116 116),Z2344,Z2344⟩,⟨Z3215,Z7157,Z3215,Z3215⟩⟩,⟨⟨Z714,(R Z4688 u124 124),Z714,Z714⟩,⟨Z1630,(R Z5506 u124 124),Z1630,Z1630⟩,⟨(R u49 Z2545 49),Z6615,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7263 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7508 u88 88),(R u65 Z127 65)⟩,⟨Z1038,(R Z4916 u76 76),Z1038,Z1038⟩,⟨Z2028,(R (R Z5801 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2863,Z6888,Z2863,Z2863⟩⟩,⟨⟨Z349,Z3827,Z7629,Z349⟩,⟨(R u26 Z1295 26),(R (R Z5047 u76 76) u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2179,Z6071,Z2179,Z2179⟩,⟨(R u127 Z3061 127),(R Z7082 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4170,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,(R Z5247 u20 20),Z1478,Z1478⟩,⟨Z2371,(R Z6375 u88 88),Z2371,Z2371⟩,⟨(R u63 Z3233 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4745 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5634 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6695,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3436,Z7297,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7363,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4807,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R Z5689 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),Z6739,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3694,(R Z7532 u88 88),Z194⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4960 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2107,(R Z5834 u112 112),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z401,Z3881,Z7669,Z401⟩,⟨Z1356,(R (R Z5118 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2241,Z6143,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7107,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4498 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R (R (R Z5308 u20 20) u112 112) u124 124),Z1510,Z1510⟩,⟨(R u44 Z2472 44),Z6466,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨(R u127 Z3261 127),(R Z7220 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z7412,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4869 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5722 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6779 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3745,(R Z7555 u88 88),Z244⟩,⟨Z1181,(R (R Z4998 u76 76) u112 112),Z1181,Z1181⟩,⟨Z2135,(R (R Z5869 u112 112) u124 124),Z2135,Z2135⟩,⟨Z2965,(R Z7040 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z4018,(R Z7715 u116 116),(R u65 Z450 65)⟩,⟨Z1392,(R (R Z5158 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2303,(R Z6203 u82 82),Z2303,Z2303⟩,⟨Z3198,Z7133,Z3198,Z3198⟩⟩,⟨⟨Z702,(R (R (R Z4613 u38 38) u102 102) u124 124),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5484 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6559 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7240 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7494 u88 88),(R u65 Z70 65)⟩,⟨Z965,(R Z4898 u112 112),Z965,Z965⟩,⟨Z2002,Z5751,Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z6828,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7587,(R u15 Z309 15)⟩,⟨Z1280,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1280,Z1280⟩,⟨(R u44 Z2151 44),Z6023,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3016 u90 90),Z7061,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7769,(R Z510 u90 90)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5188 u112 112) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2349,(R Z6339 u116 116),Z2349,Z2349⟩,⟨Z3219,Z7168,Z3219,Z3219⟩⟩,⟨⟨Z718,(R (R Z4714 u112 112) u124 124),Z718,Z718⟩,⟨(R Z1653 u88 88),(R Z5594 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2549 49),Z6626,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R (R Z7275 u82 82) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R Z7512 u88 88),Z139⟩,⟨(R u86 Z1052 86),(R Z4920 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2039,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2039,Z2039⟩,⟨Z2878,Z6900,Z2878,Z2878⟩⟩,⟨⟨Z359,Z3832,Z7636,Z359⟩,⟨(R u26 Z1299 26),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2183 u108 108),(R Z6090 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3079 44),(R Z7086 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4194 u20 20),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1482,(R (R (R Z5259 u20 20) u38 38) u102 102),Z1482,Z1482⟩,⟨Z2381,(R (R Z6391 u88 88) u116 116),Z2381,Z2381⟩,⟨(R u63 Z3238 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4750 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5648 u112 112) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6710,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7312 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7381,(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z4834 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1848 100),(R Z5696 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2738 113),Z6747,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3701,(R Z7538 u88 88),(R u1 Z206 1)⟩,⟨Z1141,(R Z4965 u76 76),Z1141,Z1141⟩,⟨Z2112,(R Z5841 u124 124),Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z6969,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3886,(R Z7682 u116 116),(R Z405 u88 88)⟩,⟨Z1364,(R (R Z5129 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u44 Z2248 44),Z6155,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),Z7117,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4520 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R Z5441 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2511 49),Z6495,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z7226 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,Z7443,(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4873 u38 38) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1897,(R Z5734 u112 112),Z1897,Z1897⟩,⟨(R u86 Z2783 86),(R Z6796 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3758,(R Z7563 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1202,(R Z5004 u76 76),Z1202,Z1202⟩,⟨(R u44 Z2139 44),Z5955,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u26 Z2978 26),(R Z7044 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4034 u112 112),Z7722,(R u26 Z465 26)⟩,⟨(R u26 Z1397 26),(R (R Z5162 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2326,(R (R Z6222 u82 82) u116 116),Z2326,Z2326⟩,⟨Z3203,Z7137,Z3203,Z3203⟩⟩,⟨⟨Z706,(R (R Z4618 u38 38) u102 102),Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5492 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z6571,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R (R Z7245 u82 82) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z7499 u88 88),(R u1 Z92 1)⟩,⟨Z1004,Z4902,Z1004,Z1004⟩,⟨Z2009,(R (R Z5793 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z6855,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3810,Z7601,(R u79 Z331 79)⟩,⟨(R Z1286 u90 90),(R (R Z5032 u76 76) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2155,(R Z6034 u82 82),Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z7068 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4110 u76 76),Z7796,(R u15 Z519 15)⟩,⟨Z1452,(R Z5192 u124 124),Z1452,Z1452⟩,⟨Z2355,(R Z6358 u88 88),Z2355,Z2355⟩,⟨Z3223,Z7172,Z3223,Z3223⟩⟩,⟨⟨Z722,(R (R Z4734 u20 20) u76 76),Z722,Z722⟩,⟨(R Z1657 u88 88),Z5605,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),Z6647,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R Z7281 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3666,(R (R Z7519 u88 88) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1063,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u102 102),Z1063,Z1063⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2883,(R Z6910 u82 82),Z2883,Z2883⟩⟩,⟨⟨Z372,Z3849,Z7645,Z372⟩,⟨(R u26 Z1303 26),(R (R Z5056 u76 76) u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2187,(R Z6102 u82 82),Z2187,Z2187⟩,⟨(R u44 Z3091 44),(R Z7091 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z618,(R (R Z4246 u20 20) u124 124),Z618,Z618⟩,⟨Z1492,(R Z5267 u20 20),Z1492,Z1492⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6399 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4761,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1753 100),(R (R Z5654 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2645 u116 116),Z6718,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3464,(R Z7318 u88 88),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,Z7333,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4769 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R (R Z5673 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6730,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z174 100),Z3684,(R Z7524 u88 88),(R u100 Z174 100)⟩,⟨(R u86 Z1112 86),(R (R Z4936 u20 20) u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2066,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2066,Z2066⟩,⟨(R Z2906 u116 116),(R Z6947 u88 88),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z383,Z3866,Z7652,Z383⟩,⟨(R u26 Z1308 26),(R (R Z5069 u20 20) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 Z2198 44),Z6119,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3127 63),Z7096,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4446,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1499,(R (R (R Z5282 u20 20) u38 38) u102 102),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6423,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R Z7402 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R (R Z4850 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5705 u124 124),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2750,(R Z6754 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R Z7545 u88 88),(R u65 Z226 65)⟩,⟨Z1167,(R Z4988 u76 76),Z1167,Z1167⟩,⟨Z2121,(R Z5853 u112 112),Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6991,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3974 u76 76),Z7693,(R u65 Z434 65)⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨(R u44 Z2258 44),(R Z6174 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3183,Z7124,Z3183,Z3183⟩⟩,⟨⟨Z689,Z4550,Z689,Z689⟩,⟨(R u86 Z1535 86),Z5458,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),Z6527,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7232 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7466,(R u1 Z44 1)⟩,⟨Z949,Z4882,Z949,Z949⟩,⟨(R Z1919 u102 102),Z5740,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2797 86),Z6809,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3763,Z7571,(R u86 Z281 86)⟩,⟨(R u26 Z1236 26),(R Z5009 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2144,Z5991,Z2144,Z2144⟩,⟨Z2986,(R (R Z7050 u82 82) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u26 Z478 26),(R Z4050 u76 76),Z7755,(R u26 Z478 26)⟩,⟨(R u26 Z1407 26),(R Z5174 u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2339,(R Z6231 u82 82),Z2339,Z2339⟩,⟨Z3212,Z7154,Z3212,Z3212⟩⟩,⟨⟨Z711,(R Z4658 u112 112),Z711,Z711⟩,⟨Z1627,(R Z5503 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2542 49),Z6595,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7256 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z7504 u88 88),(R u65 Z117 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4910 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2024,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2024,Z2024⟩,⟨Z2855,Z6883,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z3817,Z7617,(R u79 Z343 79)⟩,⟨(R u26 Z1292 26),(R Z5044 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2170,Z6051,Z2170,Z2170⟩,⟨(R u63 Z3037 63),Z7078,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4154 u38 38) u102 102),(R Z7850 u116 116),(R u79 Z555 79)⟩,⟨Z1469,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1469,Z1469⟩,⟨Z2367,(R Z6370 u88 88),Z2367,Z2367⟩,⟨Z3228,(R (R Z7185 u82 82) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z6670,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R (R Z7290 u82 82) u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7359 u116 116),(R u1 Z9 1)⟩,⟨Z758,(R (R Z4782 u20 20) u124 124),Z758,Z758⟩,⟨(R u100 Z1797 100),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2706 49),Z6736,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3690,(R Z7529 u88 88),(R u100 Z183 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2099,(R Z5824 u112 112),Z2099,Z2099⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6952 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z394,Z3875,Z7665,Z394⟩,⟨(R u26 Z1314 26),(R Z5098 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2237 u108 108),Z6131,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7104 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R (R Z5296 u20 20) u124 124),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6451,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7216 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z7408 u88 88) u116 116),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4857 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R (R Z5719 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R (R Z6761 u82 82) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R Z7550 u88 88),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z4994 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2131,(R Z5860 u124 124),Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R Z7037 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4002,Z7701,(R u65 Z446 65)⟩,⟨Z1388,(R Z5146 u124 124),Z1388,Z1388⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6194 u82 82),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3195,Z7128,Z3195,Z3195⟩⟩,⟨⟨Z694,(R (R (R Z4606 u38 38) u102 102) u112 112),Z694,Z694⟩,⟨Z1542,(R (R Z5473 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7237 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7491 u88 88),(R u65 Z65 65)⟩,⟨Z960,Z4891,Z960,Z960⟩,⟨Z1977,(R (R Z5748 u112 112) u124 124),Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6817,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3773,Z7581,(R Z295 u102 102)⟩,⟨Z1273,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1273,Z1273⟩,⟨(R u44 Z2148 44),Z6007,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7057,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7766 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5181 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2345,Z6311,Z2345,Z2345⟩,⟨Z3216,Z7159,Z3216,Z3216⟩⟩,⟨⟨Z715,(R Z4694 u112 112),Z715,Z715⟩,⟨Z1631,Z5507,Z1631,Z1631⟩,⟨(R u49 Z2546 49),(R Z6618 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7264 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R (R Z7509 u88 88) u116 116),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R (R Z4917 u76 76) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2029,Z2029⟩,⟨Z2871,Z6891,Z2871,Z2871⟩⟩,⟨⟨Z353,Z3829,(R Z7631 u116 116),Z353⟩,⟨(R u26 Z1296 26),(R (R Z5049 u76 76) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2180,Z6075,Z2180,Z2180⟩,⟨(R u127 Z3062 127),(R Z7083 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z567,(R Z4174 u112 112),Z567,Z567⟩,⟨Z1479,(R (R (R Z5249 u20 20) u38 38) u102 102),Z1479,Z1479⟩,⟨(R Z2372 u38 38),(R Z6386 u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3234 63),(R Z7189 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4747 u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5636 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2609 49),(R Z6703 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,(R Z7309 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7368,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4809 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R Z5691 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6740,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3696,(R Z7535 u88 88),(R u1 Z199 1)⟩,⟨Z1129,(R (R Z4962 u76 76) u112 112),Z1129,Z1129⟩,⟨Z2108,(R Z5835 u124 124),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6957 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3882,Z7671,(R Z402 u88 88)⟩,⟨Z1361,(R Z5123 u112 112),Z1361,Z1361⟩,⟨(R u44 Z2243 44),Z6146,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3154 127),Z7111,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),(R (R Z5310 u20 20) u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2478,(R Z6482 u116 116),Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R Z7223 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7416,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4870 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R (R (R Z5723 u38 38) u102 102) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6793 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3746,(R Z7556 u88 88),Z247⟩,⟨Z1190,(R Z4999 u76 76),Z1190,Z1190⟩,⟨Z2136,(R Z5870 u112 112),Z2136,Z2136⟩,⟨(R u26 Z2972 26),(R Z7041 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4022,Z7716,(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5159 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2304,(R Z6207 u82 82),Z2304,Z2304⟩,⟨Z3199,(R Z7134 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z703,(R (R (R Z4614 u38 38) u102 102) u124 124),Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5486 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6563,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7241 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3617,(R Z7495 u88 88),(R Z87 u82 82)⟩,⟨Z966,(R (R Z4899 u112 112) u124 124),Z966,Z966⟩,⟨Z2004,(R Z5752 u124 124),Z2004,Z2004⟩,⟨(R u127 Z2837 127),Z6832,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3795,(R Z7594 u116 116),(R u15 Z314 15)⟩,⟨(R Z1282 u90 90),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2152 44),Z6027,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3017 u90 90) u124 124),Z7064,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4098 u76 76),Z7774,(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5189 u112 112),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2351,Z6343,Z2351,Z2351⟩,⟨Z3220,Z7169,Z3220,Z3220⟩⟩,⟨⟨Z719,(R Z4718 u112 112),Z719,Z719⟩,⟨(R Z1654 u88 88),(R Z5596 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2550 49),Z6631,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7276 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3661,(R Z7514 u88 88),Z141⟩,⟨(R u86 Z1053 86),(R (R Z4922 u20 20) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2040,(R (R Z5808 u38 38) u102 102),Z2040,Z2040⟩,⟨Z2880,(R (R Z6903 u82 82) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z365,Z3837,Z7639,Z365⟩,⟨(R u26 Z1300 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2184 u108 108),(R Z6091 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3085 44),(R Z7087 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4210 u20 20),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1483,(R (R Z5264 u20 20) u112 112),Z1483,Z1483⟩,⟨Z2384,(R Z6394 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4757,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),(R Z5649 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),Z6713,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7313 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7397,(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4836 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1851 100),(R Z5698 u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2739 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3703,(R Z7539 u88 88),(R u1 Z211 1)⟩,⟨Z1142,(R Z4979 u76 76),Z1142,Z1142⟩,⟨Z2113,(R Z5843 u112 112),Z2113,Z2113⟩,⟨Z2935,Z6970,Z2935,Z2935⟩⟩,⟨⟨Z406,(R Z3907 u20 20),Z7683,Z406⟩,⟨Z1366,Z5131,Z1366,Z1366⟩,⟨(R u44 Z2249 44),(R Z6158 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),Z7118,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,Z4522,Z669,Z669⟩,⟨(R u86 Z1528 86),(R Z5450 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2514 49),Z6499,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z7227 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z7444,(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z4874 u38 38) u102 102) u124 124),Z917,Z917⟩,⟨Z1911,Z5735,Z1911,Z1911⟩,⟨(R u86 Z2788 86),(R Z6799 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3759,(R (R Z7564 u88 88) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5005 u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u44 Z2140 44),Z5959,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u26 Z2980 26),(R Z7045 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z466,(R Z4036 u112 112),Z7729,Z466⟩,⟨(R u26 Z1398 26),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2327,(R (R Z6223 u82 82) u116 116),Z2327,Z2327⟩,⟨Z3208,Z7143,Z3208,Z3208⟩⟩,⟨⟨Z707,Z4630,Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z6575,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7246 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7500 u88 88),(R u1 Z102 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4903 u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2010,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2010,Z2010⟩,⟨(R u127 Z2847 127),Z6862,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3811,Z7604,(R u79 Z334 79)⟩,⟨Z1287,(R (R Z5034 u76 76) u124 124),Z1287,Z1287⟩,⟨Z2156,(R Z6035 u82 82),Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z7069,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4114 u76 76) u124 124),Z7829,(R u15 Z524 15)⟩,⟨Z1464,(R Z5211 u20 20),Z1464,Z1464⟩,⟨Z2358,(R Z6359 u88 88),Z2358,Z2358⟩,⟨Z3224,(R (R Z7174 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z723,(R Z4736 u76 76),Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5606 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6658,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7282 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3668,(R Z7520 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,(R (R Z4930 u20 20) u76 76),Z1064,Z1064⟩,⟨(R Z2055 u36 36),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2884,(R (R Z6914 u82 82) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z375,Z3854,Z7646,Z375⟩,⟨(R u26 Z1304 26),(R Z5058 u20 20),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2188 u108 108),(R Z6103 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3093,(R (R Z7092 u88 88) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4334 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1494,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1494,Z1494⟩,⟨(R (R Z2398 u102 102) u112 112),Z6406,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4764 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),Z5656,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2668 u36 36),Z6719,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3465,Z7321,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,Z7343,(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R Z4773 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R (R Z5674 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6731 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z177 100),Z3686,(R Z7525 u88 88),(R u100 Z177 100)⟩,⟨(R u86 Z1122 86),(R Z4953 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u100 Z2075 100),(R Z5819 u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6948 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z386,Z3868,Z7658,Z386⟩,⟨(R u26 Z1309 26),(R Z5070 u20 20),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2229,Z6123,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z7097,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4454 u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1500,(R (R (R (R Z5283 u20 20) u38 38) u102 102) u124 124),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6438 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R Z7403 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4852,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5707 u124 124),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2753,(R Z6755 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3730,(R Z7546 u88 88),(R u65 Z227 65)⟩,⟨Z1168,(R (R Z4989 u76 76) u124 124),Z1168,Z1168⟩,⟨Z2125,(R Z5857 u112 112),Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z7000,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3978,Z7695,(R u65 Z437 65)⟩,⟨Z1376,(R (R Z5139 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u44 Z2261 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3185,(R Z7125 u116 116),Z3185,Z3185⟩⟩,⟨⟨Z690,(R (R Z4590 u38 38) u102 102),Z690,Z690⟩,⟨Z1536,(R Z5460 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7234 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z7472,(R u1 Z45 1)⟩,⟨Z950,(R Z4885 u112 112),Z950,Z950⟩,⟨(R Z1920 u102 102),(R Z5741 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),Z6812,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u86 Z285 86),Z3764,Z7576,(R u86 Z285 86)⟩,⟨(R u26 Z1241 26),(R (R Z5010 u76 76) u124 124),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2145,Z5995,Z2145,Z2145⟩,⟨Z2997,(R Z7051 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z481,(R Z4070 u76 76),Z7757,Z481⟩,⟨(R u26 Z1410 26),(R Z5176 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2342,Z6246,Z2342,Z2342⟩,⟨Z3213,(R Z7155 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z712,(R Z4678 u112 112),Z712,Z712⟩,⟨Z1628,(R (R Z5504 u112 112) u124 124),Z1628,Z1628⟩,⟨(R u49 Z2543 49),Z6599,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7261 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7505 u88 88),(R u65 Z118 65)⟩,⟨Z1023,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1023,Z1023⟩,⟨Z2025,(R (R Z5799 u38 38) u102 102),Z2025,Z2025⟩,⟨Z2859,(R Z6884 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7627 u116 116),(R u79 Z344 79)⟩,⟨(R u26 Z1293 26),(R (R Z5045 u76 76) u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2171,Z6063,Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z7080,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4158,(R Z7852 u116 116),(R u79 Z556 79)⟩,⟨Z1470,(R (R Z5245 u20 20) u124 124),Z1470,Z1470⟩,⟨(R Z2369 u38 38),(R Z6373 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3229,(R Z7186 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z731 15),(R Z4743 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5624 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6690 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R (R Z7291 u82 82) u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3500,Z7361,(R u1 Z10 1)⟩,⟨(R u15 Z759 15),(R (R Z4804 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R (R Z5679 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),Z6737,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3691,(R Z7530 u88 88),(R u100 Z186 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4958 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2104,(R Z5828 u112 112),Z2104,Z2104⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6953 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z397,Z3879,Z7666,Z397⟩,⟨Z1341,(R Z5100 u124 124),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6135,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z7105,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4478 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),(R (R Z5299 u20 20) u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6454,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7217 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z7409 u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4858,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1885,(R (R Z5720 u38 38) u102 102),Z1885,Z1885⟩,⟨(R Z2775 u22 22),(R Z6762 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R Z7551 u88 88),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R Z4996 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2133,(R Z5862 u124 124),Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R Z7038 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,Z7704,(R u65 Z447 65)⟩,⟨Z1389,Z5147,Z1389,Z1389⟩,⟨Z2295,(R Z6195 u82 82),Z2295,Z2295⟩,⟨Z3196,Z7129,Z3196,Z3196⟩⟩,⟨⟨Z695,(R (R (R Z4608 u38 38) u102 102) u112 112),Z695,Z695⟩,⟨(R u86 Z1546 86),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2530 113),Z6555,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7238 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z7492 u88 88),(R u65 Z66 65)⟩,⟨Z961,(R Z4892 u124 124),Z961,Z961⟩,⟨Z1978,(R Z5749 u112 112),Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6819,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3774,Z7584,Z300⟩,⟨Z1274,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1274,Z1274⟩,⟨(R u44 Z2149 44),Z6015,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3014 u90 90) u124 124),Z7058,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7767 u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5183 u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2347,Z6323,Z2347,Z2347⟩,⟨Z3217,Z7162,Z3217,Z3217⟩⟩,⟨⟨Z716,Z4706,Z716,Z716⟩,⟨Z1644,(R Z5508 u124 124),Z1644,Z1644⟩,⟨(R u49 Z2547 49),(R Z6619 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z7271 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R Z7510 u88 88),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R Z4918 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2030,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2030,Z2030⟩,⟨Z2872,Z6894,Z2872,Z2872⟩⟩,⟨⟨Z354,Z3830,Z7632,Z354⟩,⟨(R u26 Z1297 26),(R Z5050 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2181,Z6079,Z2181,Z2181⟩,⟨(R u127 Z3063 127),(R Z7084 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4182 u124 124),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1480,(R (R Z5256 u20 20) u124 124),Z1480,Z1480⟩,⟨(R Z2373 u38 38),(R Z6387 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3235 63),(R Z7191 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4748 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5639 u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6706 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7310 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7370,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4811 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z5692,Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6742,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,(R (R Z7536 u88 88) u116 116),(R u1 Z200 1)⟩,⟨Z1130,(R Z4963 u76 76),Z1130,Z1130⟩,⟨Z2109,Z5836,Z2109,Z2109⟩,⟨(R u49 Z2926 49),(R Z6958 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3883,Z7672,(R Z403 u88 88)⟩,⟨Z1362,(R Z5125 u124 124),Z1362,Z1362⟩,⟨(R u44 Z2245 44),Z6147,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3162 127),(R Z7115 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4506 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),(R (R Z5312 u20 20) u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2509 49),(R Z6483 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,Z7422,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4871 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z5724 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6794 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3749,(R (R Z7561 u88 88) u116 116),Z249⟩,⟨Z1191,(R (R Z5000 u76 76) u124 124),Z1191,Z1191⟩,⟨(R u44 Z2137 44),(R (R Z5871 u112 112) u124 124),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u26 Z2975 26),(R Z7042 u82 82),(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨Z455,Z4026,Z7717,Z455⟩,⟨Z1394,(R (R Z5160 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2318,(R Z6211 u82 82),Z2318,Z2318⟩,⟨Z3200,Z7135,Z3200,Z3200⟩⟩,⟨⟨Z704,(R (R (R Z4615 u38 38) u102 102) u124 124),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5490 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6566,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z7242 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7497 u88 88),Z88⟩,⟨Z967,(R Z4900 u112 112),Z967,Z967⟩,⟨Z2006,(R (R Z5791 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u127 Z2840 127),Z6835,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,Z7595,(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2153,Z6030,Z2153,Z2153⟩,⟨Z3018,Z7066,Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4100 u76 76),Z7780,Z512⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5190 u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2352,Z6346,Z2352,Z2352⟩,⟨Z3221,(R Z7170 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z720,(R Z4722 u124 124),Z720,Z720⟩,⟨Z1655,(R (R Z5599 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2551 49),Z6639,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R Z7277 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3663,(R Z7515 u88 88),Z146⟩,⟨(R u86 Z1057 86),(R (R Z4925 u20 20) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2050,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2050,Z2050⟩,⟨Z2881,(R Z6904 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z366,Z3843,(R Z7640 u116 116),Z366⟩,⟨(R u26 Z1301 26),(R (R Z5054 u76 76) u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2185 u108 108),Z6095,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7088 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4218 u20 20) u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1490,(R Z5265 u20 20),Z1490,Z1490⟩,⟨Z2393,(R Z6395 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3242 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4759 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z5650 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6714 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z7316 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R Z7399 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R Z4840 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1857 100),(R Z5700 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2743 113),(R Z6751 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3725,(R Z7542 u88 88),(R u1 Z213 1)⟩,⟨Z1153,(R Z4980 u76 76),Z1153,Z1153⟩,⟨Z2115,(R Z5847 u112 112),Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6975,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3931,Z7687,(R u1 Z414 1)⟩,⟨Z1369,(R Z5134 u112 112),Z1369,Z1369⟩,⟨(R u44 Z2252 44),(R Z6159 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3166 127),Z7119,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨Z1529,(R Z5452 u124 124),Z1529,Z1529⟩,⟨(R u49 Z2515 49),Z6507,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7228 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z7445,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z4875 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1912,(R Z5736 u124 124),Z1912,Z1912⟩,⟨Z2790,(R Z6802 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3760,(R (R Z7565 u88 88) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5006 u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2141,(R Z5963 u82 82),Z2141,Z2141⟩,⟨(R u26 Z2981 26),(R Z7046 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z471 26),Z4038,(R Z7730 u116 116),(R u26 Z471 26)⟩,⟨Z1400,(R (R Z5164 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2328,(R Z6226 u82 82),Z2328,Z2328⟩,⟨Z3209,Z7144,Z3209,Z3209⟩⟩,⟨⟨Z708,(R Z4634 u112 112),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5496,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z6579,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z7247 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z7501 u88 88),(R u1 Z104 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4904 u20 20) u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2015,(R (R Z5795 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6865,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3813,Z7611,(R u79 Z335 79)⟩,⟨(R u26 Z1289 26),(R (R Z5038 u76 76) u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2167,Z6043,Z2167,Z2167⟩,⟨(R u63 Z3030 63),Z7071,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4138,Z7832,(R u15 Z531 15)⟩,⟨Z1465,(R Z5219 u20 20),Z1465,Z1465⟩,⟨Z2360,(R Z6361 u88 88),Z2360,Z2360⟩,⟨Z3225,(R Z7175 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z726 15),(R Z4738 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5619 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6659,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3397,(R (R Z7287 u82 82) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3670,(R Z7521 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1075,(R (R (R Z4933 u20 20) u76 76) u112 112),Z1075,Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5813 u38 38) u102 102) u112 112),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2885,(R Z6915 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z377,Z3858,Z7648,Z377⟩,⟨(R u26 Z1305 26),(R Z5061 u20 20),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2189,Z6107,Z2189,Z2189⟩,⟨Z3124,(R Z7093 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),(R Z4356 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R (R (R Z5278 u20 20) u38 38) u102 102),Z1495,Z1495⟩,⟨(R (R Z2400 u102 102) u112 112),Z6407,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4765,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z5661 u124 124),Z1765,Z1765⟩,⟨(R Z2669 u20 20),Z6720,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3467,Z7322,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33840 ok33840)
