import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 115462680232016) (lf 57349)) (node (lf 999887088542466190) (lf 1008919572671741976) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1712265) (lf 666607518017028104) (lf 1712265) (lf 1712265)) (node (lf 15906726091) (lf 9002947933666353479692) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342585993) (lf 107212047581200) (lf 11342585993) (lf 11342585993)) (node (lf 3020251173) (lf 9150359772062875484200) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395921) (lf 1004413778987139114) (lf 53331750395921) (lf 53331750395921)) (node (lf 136355885498580) (lf 846770192460890148) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 88520417976457) (lf 1335408) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 14227767348) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 16375513183) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 7748542329347709157414) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550643867) (lf 123154966773776) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450858) (lf 14630649946) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778331) (lf 8707800026287440527368) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 114361557975096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 774704902915325980) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 909804095509356556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104127639725) (lf 1098959680723779604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624369291) (lf 107212048302096) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 92366493548584) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 1099000916571226162) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 909828284765110308) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1008922875703066708) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 116555749425204) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 7231790284410349322248) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 129753781469226) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 954842293356625936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021037) (lf 963886874261880908) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942032) (lf 828739301008506892) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227941) (lf 8117450201319434911804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 119857237147676) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140365) (lf 909808494965243924) (lf 51132727140365) (lf 51132727140365)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771))) (node (node (lf 95118293082253) (lf 11543085091) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040419471) (lf 94565516607532) (lf 16040419471) (lf 16040419471)) (node (lf 51132995625029) (lf 14966882372) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 1062957271447273508) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 8043483056850111528976) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 12482871354) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398229021) (lf 8117315064743311228936) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 8707746006181656166450) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682637) (lf 1008892084880637976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 136347495825484) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 7453286323483111211020) (lf 1925315) (lf 1925315)) (node (lf 3506485) (lf 7674755369545411149892) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 12416524455) (lf 8043735265026314502172) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 122609103093796) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 8117504222524730900500) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171595) (lf 13087752250) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 94565516804140) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319253) (lf 1099000918181838922) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329366109) (lf 15838576676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 774698308261478416) (lf 14429905047) (lf 14429905047)) (node (lf 16644513974) (lf 116562057658446) (lf 16644513974) (lf 16644513974)) (node (lf 123709890977949) (lf 7231970428395444469768) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 9002857885863061717048) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 100063074762776) (lf 221207) (lf 221207)) (node (lf 14430101703) (lf 1135020364117442638) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 8707709956493916209164) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 9003002007648207601732) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 8707854109065387671632) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 1117009263874179096) (lf 2214797329) (lf 2214797329)) (node (lf 58829979607051) (lf 14966390792) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 134149814779916) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 102265856147496) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206735) (lf 14966669354) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 11408850980) (lf 8121147495) (lf 8121147495))) (node (node (lf 720655664502898824) (lf 16913031292) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524332597) (lf 917556) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 630578717038575624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527037) (lf 6936804527508742930474) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 927820693310636048) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 134149546344456) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 115461069619256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 10469408796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162635) (lf 9396019212) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554371817644) (lf 6936777493816350752788) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 42332338626571) (lf 10939662360) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915460059277) (lf 8265123222106065813544) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410819158163) (lf 1004418177973239864) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259515448) (lf 1062950674377408548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 123156241973344) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 12214435894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 801715503818375176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 101167015591986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 9298122862643030704144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198956) (lf 1135023662652096588) (lf 138551150198956) (lf 138551150198956)) (node (lf 1153045214564843680) (lf 936825693676011532) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162407) (lf 111063291478076) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 138548935098396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 1004418175557320724) (lf 59928551661581) (lf 59928551661581)) (node (lf 7718199347) (lf 7453367392674450538516) (lf 7718199347) (lf 7718199347))) (node (node (lf 774698310208405636) (lf 94568939356204) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15973302414) (lf 11543347244) (lf 15973302414) (lf 15973302414)) (node (lf 46734814781461) (lf 1004418178912763974) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 945866977925742628) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558702747794) (lf 92368640737296) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772813337) (lf 138550948364346) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555767837) (lf 7231925392399170682888) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 9002947954557074407474) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730837) (lf 11274616856) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940561512599404548) (lf 8265096221399022469198) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1089999768120737954) (lf 7231952416195958210572) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3506487) (lf 9002920942854914785348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 9298113862040845713436) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 778276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 8117513229723985657876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1695887) (lf 102265521045562) (lf 1695887) (lf 1695887)) (node (lf 837769598262853778) (lf 8265123224305089069100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 990906273606893648) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658288700) (lf 1099008059235991588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31338296188937) (lf 79169937899536) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 13825343566) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 7453367386077380771848) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211529) (lf 107764488110136) (lf 3211529) (lf 3211529))) (node (node (lf 778263) (lf 14227767320) (lf 778263) (lf 778263)) (node (lf 14430036103) (lf 8265123247394833252438) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 8117450174931155845132) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 114362497499206) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 129756465823826) (lf 1335429)) (node (lf 15100813469) (lf 756690502795198492) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233316286277107722) (lf 76972189581324) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 801722100888141844) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 9664225296) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 117659019165736) (lf 59927477723179) (lf 59927477723179)) (node (lf 123159329751184) (lf 1004406082942500914) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130803) (lf 846774590507466788) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 119857706909772) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538661720085) (lf 116553870311476) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 7453115184498247565320) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 101166478721066) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 1116971880478769168) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 138555109113976) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695248) (lf 7231790286609372577804) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522845) (lf 129754720993336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546759) (lf 85769423585308) (lf 30239321546759) (lf 30239321546759)) (node (lf 42336231399437) (lf 1099000914021089292) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 9002812830075578630164) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 927831143905607708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103365704237196) (lf 837764092583641132) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605092909203) (lf 936852082962071612) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 12616957988) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 774698303697911824) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 12214730806) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 936823494652755976) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 7674692309255023198258) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 9150593946049359642640) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 1135024762163740748) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1098955282677268492) (lf 876647) (lf 876647)) (node (lf 3195179) (lf 8117504244514963456060) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 981870486714155036) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1062930883168428052) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 8117450179329202356244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 13087146036) (lf 1171471) (lf 1171471)) (node (lf 7583670313) (lf 119858310889516) (lf 7583670313) (lf 7583670313)) (node (lf 64327672045589) (lf 936859779543466058) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 1098989367538040868) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 8264898028930557345808) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 13825065036) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556749) (lf 9002812823478508863496) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050849) (lf 9003001997752602951730) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414157133615939732) (lf 11543085080) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561454579844) (lf 963883577471844430) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 9002947964452679057476) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098951421958) (lf 3506557) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15772000427) (lf 9298140883638609985564) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 134155384815652) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 134150351650836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957193) (lf 1597516) (lf 1140957193) (lf 1140957193)) (node (lf 33538930286643) (lf 100063074762804) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098995421161226388) (lf 990907373118521426) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067245789) (lf 7674692302657953431590) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345582600) (lf 79172353818640) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550665754) (lf 123159530176596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520916) (lf 8707745983091911983112) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3244301) (lf 7674737348549831868472) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 917528) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 9298167937122211463254) (lf 1630405) (lf 1630405)) (node (lf 2039977) (lf 7748542315054057996300) (lf 2039977) (lf 2039977)) (node (lf 3162443) (lf 114362765934666) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 134155183489116) (lf 1335431)) (node (lf 319523) (lf 8264898035527627112476) (lf 319523) (lf 319523)) (node (lf 129207314768011) (lf 828739303625916428) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722466349) (lf 909808493555646484) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 927848735286345744) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 136350717116456) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222141603906) (lf 1004417078058942514) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 990889780730806308) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 1008919577168183374) (lf 5570207763) (lf 5570207763)) (node (lf 93089501971846011145191444) (lf 138546787221556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003542139091) (lf 666607514057605128) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872510601273245884) (lf 8707709972986590625834) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 33537050976269) (lf 927820695592353808) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 1008919572671742028) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450596896) (lf 8117234002149041668108) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490079) (lf 9003074058645175894072) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 12282306727) (lf 10469605404) (lf 12282306727) (lf 12282306727)) (node (lf 51132727140421) (lf 882786897200971796) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958095) (lf 7748461254658811691028) (lf 1958095) (lf 1958095))) (node (node (lf 95117487743115) (lf 774711505823563816) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 954857684640104492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 909834883244310596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303956283577) (lf 909834881834975268) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46732801155093) (lf 702640710196887568) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 1116992771199696950) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294605) (lf 1098953083654012936) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023663) (lf 7453367409167124955186) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 756690501989793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 1135026961187029068) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 7674611223571009454092) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 129754989428796) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 3825541157) (lf 1134992876326453276) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300615) (lf 122608163455012) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 7674755343157132083220) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 927841589735833654) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 14966931530) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 1098992666072973348) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 774698305845559312) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 15033172044) (lf 66524279021593) (lf 66524279021593)) (node (lf 105181121531399715726983244) (lf 7674674271766769500168) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3187075) (lf 7748479288848530505784) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 5100699672) (lf 270363) (lf 270363)) (node (lf 56630687883271) (lf 1008919573745631310) (lf 56630687883271) (lf 56630687883271)) (node (lf 1958119) (lf 7231970430594467725324) (lf 1958119) (lf 1958119)) (node (lf 3547567) (lf 120959433146436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342520455) (lf 3408255) (lf 11342520455) (lf 11342520455)) (node (lf 15772115115) (lf 6715389554328785485864) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192783) (lf 1004413778718703654) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664576213) (lf 936839987327189028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907356971112272592904) (lf 14362894422) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834789) (lf 981886979388424244) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 14764728412) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067049149) (lf 107763280150566) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 113259361976336) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 119861129461846) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763703452) (lf 8117477194329896861704) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 8117477220718175928376) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 116553870311448) (lf 1826971) (lf 1826971)) (node (lf 1630345) (lf 9150593986731289870426) (lf 1630345) (lf 1630345)) (node (lf 7315742763) (lf 9002920912068589207564) (lf 7315742763) (lf 7315742763)) (node (lf 3375437) (lf 120959835799626) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 120960238452816) (lf 90117)) (node (lf 2214830105) (lf 113257214492696) (lf 2214830105) (lf 2214830105)) (node (lf 114362498449544) (lf 936823495659749384) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906726059) (lf 115458116829196) (lf 15906726059) (lf 15906726059))) (node (node (lf 756683911430455428) (lf 89619861766160) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094009387) (lf 11274715176) (lf 4094009387) (lf 4094009387)) (node (lf 62127843418129) (lf 936842187357421610) (lf 62127843418129) (lf 62127843418129)) (node (lf 138554908754132) (lf 882798990016725028) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 114908697043081) (lf 1597552) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 14362001460) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 16376389748) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 114360350015526) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 9664593936) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450842) (lf 136354072559706) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778327) (lf 115457848393736) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 8117504242315940200504) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 7822194192156302082076) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 909804096918732812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913375466) (lf 7231871355800711905300) (lf 16913375466) (lf 16913375466))) (node (node (lf 13624500363) (lf 1116999919636250640) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 8265069178910537269288) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605092925651) (lf 1004406083345154104) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 936849882931986468) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 1008923975214694486) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 1008923970718318644) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 81372987424776) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007711) (lf 6936804531906789441586) (lf 1007711) (lf 1007711))) (node (node (lf 85837127537679366701088780) (lf 8265105194513416765456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 981901273039798348) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976714698912) (lf 846753699786424332) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260709) (lf 8707746011679214305340) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 123155772080156) (lf 12282290311) (lf 12282290311)) (node (lf 59928820162573) (lf 1004413777510744084) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 7674692292762348781588) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293049477) (lf 11544059948) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040386703) (lf 100067101294636) (lf 16040386703) (lf 16040386703)) (node (lf 64327672045651) (lf 990899676537126980) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615731) (lf 1098986069003108388) (lf 8389615731) (lf 8389615731))) (node (node (lf 117108525670533) (lf 8264843985735028801552) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986125593821334) (lf 116560715481146) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 9002758780282980319240) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 9002893911361545863218) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719763613) (lf 85769423388696) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 138546787516492) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 97865930522636) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 111063828348996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 8265096193911231774748) (lf 11342766217) (lf 11342766217)) (node (lf 131405532717199) (lf 114355585286180) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 8707800032884510294036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 102265520750650) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 8265069181109560524844) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 945870277333106768) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366077) (lf 16375513124) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 963870385950048390) (lf 9150359758868735950864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 117661569302606) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 7674692286165279014920) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 7453367412465659838520) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 12482723864) (lf 221199) (lf 221199)) (node (lf 15503843527) (lf 8265105231896812109908) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 7453367388276404027404) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 9003074065242245660740) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 9003002014245277368400) (lf 1106053)) (node (lf 6509830169) (lf 1008923970718318616) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385855918146) (lf 990866691188293640) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 8707854071681992327180) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 837759150552727568) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 11274911784) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448465) (lf 1062972119015325738) (lf 14027448465) (lf 14027448465)) (node (lf 8121147479) (lf 1062942977795899428) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674566190327676371080) (lf 113260637044812) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339638464533) (lf 16643981364) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 6567671468958578475016) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 7231952432688632627242) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111115) (lf 963849490866470928) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 138553498501216) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 9003001974662858768392) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 8117513249515194957880) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3244381) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 85767007666204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921869) (lf 14966423564) (lf 44535388921869) (lf 44535388921869)) (node (lf 16913375404) (lf 7231925398996240449556) (lf 16913375404) (lf 16913375404))) (node (node (lf 42333143965709) (lf 13087146008) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884139) (lf 1008898683024703528) (lf 130304812884139) (lf 130304812884139)) (node (lf 133604958691475) (lf 14966784056) (lf 133604958691475) (lf 133604958691475)) (node (lf 1693419988264583224) (lf 1098979471933243428) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14161240211) (lf 136352529055856) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 113261912113206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 828737101985251336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 8117396152626348228658) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 8265123208911926280208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198940) (lf 981902372551442508) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 9395535884) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 8117477222917199183932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882786900221427845) (lf 3457393) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1384489) (lf 927827290380402716) (lf 1384489) (lf 1384489)) (node (lf 59929625468941) (lf 9932890132) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577896691) (lf 7674728321559367811092) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 981879287706239020) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15973269646) (lf 113261241024556) (lf 15973269646) (lf 15973269646)) (node (lf 64327135158293) (lf 13288333382) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 13556596772) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558232961156) (lf 756683907336044560) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136309) (lf 927843783054819386) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 7674647250169005228040) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034785) (lf 120958225186866) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730829) (lf 954855485616750616) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 954876378217087054) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 7305739392490930634764) (lf 7852630117) (lf 7852630117)) (node (lf 3522871) (lf 114362363281476) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736873683535806474) (lf 8043744272225569259548) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 1826852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329300565) (lf 9002956945263654748180) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1187857) (lf 622627) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322978) (lf 1008900882047959084) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364932) (lf 1062963868517261392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672121417788) (lf 7674674288259443916838) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84626873552489231146975240) (lf 927820693310439440) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 136353267253326) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890928797) (lf 7674728314962298044424) (lf 123709890928797) (lf 123709890928797)) (node (lf 3293449) (lf 8117450199120411656248) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 14362001432) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040039) (lf 8707745985290935238668) (lf 2040039) (lf 2040039)) (node (lf 3227975) (lf 115462009143366) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 134154512400466) (lf 1597573)) (node (lf 15100813457) (lf 92369446043676) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 122604942032908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 828743699055018004) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 119858042454056) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 1004410480989077554) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 882803388063301668) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 13087146060) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 119852807847988) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 76974940848136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 8117396148228301717546) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944730714125) (lf 7822347307946563190800) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 954876376337989708) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600452128) (lf 7453151215494289850380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359007) (lf 134152767569976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 1134992876326256668) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625469003) (lf 122605478903828) (lf 59929625469003) (lf 59929625469003)) (node (lf 1958123) (lf 6936804515414115024916) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017453136398098442) (lf 954852741669879836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129754989961386) (lf 11543150636) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605361344659) (lf 1004418178241675324) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554745) (lf 990895278289027108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 29139004497941) (lf 79168327057424) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 9127100424) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 103366038880306) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 9298167898639304491024) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 1008926169741606988) (lf 516151) (lf 516151)) (node (lf 942183) (lf 7231871351402665394188) (lf 942183) (lf 942183)) (node (lf 3260715) (lf 8707800054874742849596) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 3825541159) (lf 1008892084881031196) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 1099000914557960212) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 8707745989688981749780) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 12215148598) (lf 5301739535) (lf 5301739535)) (node (lf 7583670289) (lf 123156845821996) (lf 7583670289) (lf 7583670289)) (node (lf 64327135043605) (lf 945866978798223434) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 13959299108) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 756683909751963664) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 14227767372) (lf 31339638497305) (lf 31339638497305)) (node (lf 51132995575837) (lf 6936804508817045258248) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018081) (lf 7231970454783723536440) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615939724) (lf 927836086473162776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8117396131735627300876) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 115461874925636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421956) (lf 3539325) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102815948431499) (lf 1008892085954936860) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412365) (lf 1004396186532397094) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434676543674628493180980) (lf 9003001981259928535060) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44531361882121) (lf 13825761358) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 12482723892) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 1062964968028889170) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245757) (lf 9002857875967457067046) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269787) (lf 100065222246416) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 14227996756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008927827197329564) (lf 9002893888271801679880) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293453) (lf 108863999754296) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 16643981336) (lf 1826977) (lf 1826977)) (node (lf 13356277897) (lf 1117010363386036310) (lf 13356277897) (lf 13356277897)) (node (lf 16644882600) (lf 111060070252556) (lf 16644882600) (lf 16644882600)) (node (lf 3244363) (lf 8117504252211544850506) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 134156257230956) (lf 1597575)) (node (lf 352291) (lf 756690506821730332) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 1004406080392364044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68726792233005) (lf 936830091722522644) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 954852740864573456) (lf 11476787339) (lf 11476787339)) (node (lf 4094009357) (lf 138549740404776) (lf 4094009357) (lf 4094009357)) (node (lf 102157552558725185994768402) (lf 1004418177570586674) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 1098976173398310948) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 1008919579315667022) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025198314593337364) (lf 1008919572671742004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 6124985639985762959368) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 7748542331546732412970) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 9150512881256066826256) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 113257214492748) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474257) (lf 8707529812508821061644) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522847) (lf 7453367414664683094076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 113260167282716) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162629) (lf 1004410478975811604) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211053) (lf 101165002326036) (lf 7584211053) (lf 7584211053))) (node (node (lf 95118293049483) (lf 878296496611885096) (lf 95118293049483) (lf 95118293049483)) (node (lf 129754989961356) (lf 963864884029063212) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929206032956583854226) (lf 936856481008582724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114361) (lf 936856480001851428) (lf 16712114361) (lf 16712114361))) (node (node (lf 46732801187861) (lf 85771570872336) (lf 46732801187861) (lf 46732801187861)) (node (lf 828762948696850582) (lf 8265069186607118663734) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605909) (lf 6567788562548890320904) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 7674728338052042227762) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 774704900767711256) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 123152819290188) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 8707628891700623392780) (lf 1990887) (lf 1990887)) (node (lf 3309875) (lf 134153036005436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 2751766537) (lf 7896134290838605381660) (lf 2751766537) (lf 2751766537)) (node (lf 131405666967755) (lf 122608700391460) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 111060607123476) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 954863187500105782) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 927836086473424940) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785941) (lf 990902975072010314) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846119099) (lf 14093533220) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 7600833256674315042832) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297257) (lf 917580) (lf 136901614297257) (lf 136901614297257)) (node (lf 105181121517887267174711324) (lf 101164197019656) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3219847) (lf 103366441533496) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 123151745187864) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 9150593980134220103758) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023655) (lf 7453331359479384997900) (lf 2023655) (lf 2023655)) (node (lf 3178821) (lf 129755526299716) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (node (lf 15771984011) (lf 94569274638376) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412305) (lf 1004418176765280294) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028053) (lf 11140382756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 14631329882) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661834773) (lf 1008908577555300404) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 14967079004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719085) (lf 8707745999584586399782) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590957988797898440714) (lf 116557896908816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232471708) (lf 8707773004689676255240) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3277077) (lf 8707773031077955321912) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 119852807847960) (lf 1237135) (lf 1237135)) (node (lf 1712325) (lf 9298167939321234718810) (lf 1712325) (lf 1712325)) (node (lf 7181262891) (lf 114358605185036) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 129755928952906) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 129756331606096) (lf 155653)) (node (lf 2214830097) (lf 1008922871206674456) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 945830694914506760) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 120955675049996) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 107212047810576) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 954855485616848936) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192721) (lf 1004418177033715754) (lf 62128917192721) (lf 62128917192721)) (node (lf 138555110105300) (lf 909820588183601188) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 114909770817677) (lf 16644333688) (lf 114909770817677) (lf 114909770817677)) (node (lf 33538930286629) (lf 14630469684) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 1062970465587028060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224522429) (lf 8707800042780114944038) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 136349106503696) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486385306) (lf 138553095848026) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778319) (lf 120955406614536) (lf 778319) (lf 778319)) (node (lf 3244315) (lf 8707800052675719594040) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 8264916049926136627228) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 1004413776973873164) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554371817644) (lf 91269397528596) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7453250302387237781643) (lf 1335320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 927833889731887144) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211795902611) (lf 882806688410271800) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 12348489764) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 123152819290164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 9002677715489687502856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 7231952437086679138354) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 963849492611383312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 1008922871206674508) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564941984) (lf 882782497342259212) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309861) (lf 9002893916859104002108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 10469900316) (lf 15503515783) (lf 15503515783)) (node (lf 59929625468997) (lf 936830092729516052) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 103364025614356) (lf 7852679219) (lf 7852679219))) (node (node (lf 6346382602072256233604) (lf 11543273516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11409866894) (lf 7600878308063751618604) (lf 11409866894) (lf 11409866894)) (node (lf 51132995624981) (lf 1062957271447494724) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 13288128548) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 9297861653864642740240) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 123157785346106) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 9002776794681489833992) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 8707773027779420438578) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386137229) (lf 1116978477548142616) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1135043453861691468) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 8707664920497642422284) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 8117477227315245695044) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 954848890426392604) (lf 12416524425) (lf 12416524425)) (node (lf 131405532684431) (lf 115455096930340) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 9002947938064399990804) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171591) (lf 927843788759089210) (lf 1171591) (lf 1171591)) (node (lf 133602945163411) (lf 927836088755142700) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 13959422032) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329235005) (lf 1062970465587003428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759301641) (lf 819734300642934800) (lf 31337759301641) (lf 31337759301641)) (node (lf 136351858475176) (lf 119860592590926) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 103363220307976) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326211) (lf 7674728341350577111096) (lf 3326211) (lf 3326211))) (node (node (lf 778267) (lf 622616) (lf 778267) (lf 778267)) (node (lf 13893165191) (lf 963886876006727764) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 7674728317161321299980) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 7748542346939895201862) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 9003074071839315427408) (lf 1138821)) (node (lf 6509830161) (lf 123152819290136) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 1062924286098661384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 9663963152) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 113260972589096) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573265) (lf 828760194346844210) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147447) (lf 1098971775351734308) (lf 8121147447) (lf 8121147447))) (node (node (lf 936828446616682632) (lf 116559171977292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 16912449588) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 6789032397843495747592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 7453313361573549899818) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698373275) (lf 1008885487811264528) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 16643981424) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 9003074032256896827400) (lf 1827023) (lf 1827023)) (node (lf 3473693) (lf 9002956965054864048184) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 954848888547082268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458688581) (lf 1062926485121916940) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 7674647256766074994708) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 13087506460) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 1134999473396514856) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361377491) (lf 1004411581171810364) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623416) (lf 882808885621522468) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161436819) (lf 702640708586242064) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 846751500763168776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 8707691962986127622194) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 9298140877041540218896) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135011022429847708) (lf 1008923970718318668) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876645) (lf 990868890009763852) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 8707773033276978577468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 2751782949) (lf 954848888547278876) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 14966489108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907278172292) (lf 1597492) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130853293572238) (lf 116559775957036) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327672045637) (lf 14966898758) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 990902974870536228) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 7600815242275805528080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 8265069188806141919290) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555702301) (lf 97865662087176) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969249) (lf 129754318340146) (lf 8657969249) (lf 8657969249))) (node (node (lf 6936696433977169445004) (lf 92366493253656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943859833552900) (lf 8043744299713359953998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 7453313345080875483148) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 8117504248913009967172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550774955) (lf 8265105201110486532124) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125265038) (lf 120952655151140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 120956211920916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973581) (lf 1335372) (lf 1140973581) (lf 1140973581)) (node (lf 1089971177395601554) (lf 12214255668) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 14093639762) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792886373586534460) (lf 101166210285606) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345598996) (lf 954842291477315600) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94902964506261946789871642) (lf 138552290541646) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218653) (lf 107761266884616) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326217) (lf 8707746009480191049784) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 14630469656) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1008923971792142422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999657) (lf 9002893890470824935436) (lf 16711999657) (lf 16711999657)) (node (lf 3260743) (lf 120959567364166) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 9003002015344788996178) (lf 1138823)) (node (lf 123156108116112) (lf 7822176177757792567324) (lf 123156108116112) (lf 123156108116112)) (node (lf 129207314800843) (lf 1004396184787566604) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 846758097832935444) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 89619861962768) (lf 10403029131) (lf 10403029131)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (node (lf 50033618231379) (lf 1004411580500721714) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 936846584397053988) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 954876381639639118) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299797) (lf 123151745384500) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 8707493781512778776584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 7674692304856976687146) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143888187405) (lf 7896134284241535614992) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 963883575726948428) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 7674512144379207122956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408159) (lf 8707854095871248138296) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 819740899189112860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132458688525) (lf 1004400583371014164) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 7231952420594004721684) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 963859940924637212) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129753983303820) (lf 94563100688428) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056162730178) (lf 14966816828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130745) (lf 1062952873400696868) (lf 16712130745) (lf 16712130745))) (node (node (lf 46731190542357) (lf 9663873040) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 981884780365316150) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 990866690986508296) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 8117414167024857743410) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 1116971880479064080) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 119854284357708) (lf 565315) (lf 565315)) (node (lf 942187) (lf 6789167508031340363788) (lf 942187) (lf 942187)) (node (lf 3326251) (lf 9002947960054632546364) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 2751782921) (lf 85769423781916) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929465358) (lf 122606955348004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 13087719478) (lf 5301723147) (lf 5301723147)) (node (lf 7583637521) (lf 11543642156) (lf 7583637521) (lf 7583637521)) (node (lf 12544308438262509764628) (lf 1004418179181199434) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315707) (lf 990906273405468708) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 6715389541134645952528) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 14362001484) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 7231952413996934955016) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304157634784) (lf 7453331383668640809016) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 8117414155484147122316) (lf 954857684640038936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 9298122896727891165262) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 8707691942095406694412) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 8117513256112264724548) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167038635) (lf 9298167905236374257692) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434573) (lf 1004400584578973734) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028083) (lf 9003074038853966594068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957261) (lf 13826023502) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 102259682132020) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 1062972121699680338) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067180253) (lf 7453367402570055188518) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 102264245534736) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 136353669906516) (lf 103916399648939) (lf 103916399648939)) (node (lf 9298167940976811344028) (lf 7674755336560062316552) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3326221) (lf 7674755362948341383224) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 16912449560) (lf 1269911) (lf 1269911)) (node (lf 1712327) (lf 1135024762163953750) (lf 1712327) (lf 1712327)) (node (lf 1925227) (lf 8117477196528920117260) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 8707800062571324244042) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 774704901304713244) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 882782499154460684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016382146554406048989228) (lf 9932406804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 7315365933) (lf 927833887450169384) (lf 7315365933) (lf 7315365933)) (node (lf 102158438002440724053245970) (lf 14966734898) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 846777889042399268) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 113260637323342) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 113257214492724) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138003542139083) (lf 6567707497755597504520) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 114360618450986) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 9298086833846011674640) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 1117005965339246668) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890896033) (lf 765688905285795852) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 7674728343549600366652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 116558702215196) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 891794096455729172) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194641) (lf 8117396136133673811988) (lf 7584194641) (lf 7584194641))) (node (node (lf 86321394720901) (lf 11275624488) (lf 86321394720901) (lf 86321394720901)) (node (lf 11476983951) (lf 981879282806980652) (lf 11476983951) (lf 11476983951)) (node (lf 8929206034056095482002) (lf 945863680263340100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 13153894436) (lf 17249018041) (lf 17249018041))) (node (node (lf 83418980840614172431630340) (lf 7822122127965194256400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675685277862) (lf 8265105215404137693238) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398294557) (lf 7231871349203642138632) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 107764085456946) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 10469212184) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 1117015860944044108) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 6789203536828359393292) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 9003002003250161090620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 8265069172313467502620) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 122608834625572) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 8707773011286746021908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187983) (lf 100066497790006) (lf 1187983) (lf 1187983)) (node (lf 92487031301390908245950482) (lf 981879282807177260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 1062960569982378058) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 1062964968028782628) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 7822194185559232315408) (lf 12282159239) (lf 12282159239)) (node (lf 12416630952) (lf 16643981388) (lf 12416630952) (lf 12416630952)) (node (lf 123709890978005) (lf 8707691939896383438856) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227907) (lf 8117414170323392626744) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 7516618776) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 9298167932724164952142) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892551) (lf 7674692288364302270476) (lf 1892551) (lf 1892551)) (node (lf 3195205) (lf 134153572876356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 7600833269868454576168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 14966636582) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863572) (lf 990883183660941348) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114908697059469) (lf 15033720928) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299827) (lf 622644) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 15838576735) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719069) (lf 9002893904764476096550) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 117657408552976) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 14362214486) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 114358336749576) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 9002920936257845018680) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 123151745384472) (lf 1826967) (lf 1826967)) (node (lf 14027366537) (lf 1117015860944175200) (lf 14027366537) (lf 14027366537)) (node (lf 16040960235) (lf 8117504218126684389388) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 8707854105766852788298) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3539279) (lf 134154378182736) (lf 90119)) (node (lf 6509830173) (lf 116555749425176) (lf 6509830173) (lf 6509830173)) (node (lf 50033081294923) (lf 9127583752) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 129751768203276) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 819744752043212816) (lf 1006739467) (lf 1006739467)) (node (lf 7315234859) (lf 100066832859176) (lf 7315234859) (lf 7315234859)) (node (lf 12396716465226540220432) (lf 11409285162) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 936842186350477348) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817673) (lf 16644595832) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286613) (lf 15033172020) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 5460866824533992112136) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527069) (lf 9002947947960004640806) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 138548129792016) (lf 14698111123) (lf 14698111123)) (node (lf 1126002723126591642) (lf 15033303136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843423) (lf 129751499767816) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 9002947957855609290808) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 819740897712701468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140427) (lf 1004418175020449804) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906717868) (lf 6789203541226405904404) (lf 15906717868) (lf 15906717868))) (node (node (lf 1155085) (lf 1597464) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 954855487496159272) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361361107) (lf 909828286174543928) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515448) (lf 990893079265738788) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 117658683834454) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1135030259721961524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 765686706262540296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 7674674294856513683506) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 9150548910053085855760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332482716) (lf 1117009263874179148) (lf 103916332482716) (lf 103916332482716)) (node (lf 9445746397716005126304) (lf 909804095509135372) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326245) (lf 7674755365147364638780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 136349911810076) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458639373) (lf 945837291984273428) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332403) (lf 9002857866071852417044) (lf 8255332403) (lf 8255332403))) (node (node (lf 702640716170477700) (lf 13087637548) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15973302438) (lf 102266124582956) (lf 15973302438) (lf 15973302438)) (node (lf 64327135158341) (lf 1099000917779185732) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 936859778536783908) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 756683905725431824) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 12483166266) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 6789203534629336137736) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 114361155321906) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 774711497837576216) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868503918561476612) (lf 7896161339924160348238) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990819) (lf 6936804511016068513804) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 8707773037675025088580) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 101166412513416) (lf 9150539909450900865052) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297862) (lf 122609640030244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306044981) (lf 115458653700116) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892706439) (lf 963872585778118714) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 9150512896649229615148) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 14966980688) (lf 134705007206549) (lf 134705007206549)) (node (lf 68726792364093) (lf 1098999263142838308) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 9664102416) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513960) (lf 123159127523406) (lf 16644513960) (lf 16644513960)) (node (lf 139103053766813) (lf 9002857859474782650376) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 7748515317645549535288) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 13825064984) (lf 188431) (lf 188431)) (node (lf 15503909063) (lf 8265123246295321624660) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 107761535320076) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 111063962566726) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 120960372670546) (lf 1204357)) (node (lf 10805813393) (lf 136347495825432) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 1004384090159480844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 747678904554389524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033385995) (lf 10939924496) (lf 5033385995) (lf 5033385995)) (node (lf 33538124898317) (lf 116559507521576) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206673) (lf 1004403883919212594) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 828760191729549348) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233932) (lf 117658683621452) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864341) (lf 113254932774964) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 7674674290458467172394) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8043618171440365453450) (lf 79172354015248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 16912449648) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 666609713080860684) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 120958627840056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1008892084880834588) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1062972117002059788) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 97866467393556) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 89620667269148) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 819749693805723692) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410953375891) (lf 1004413780195098684) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756607032) (lf 936852081955274788) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 7748434236364146507923) (lf 756683904919994384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 882780298319003656) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 9002839868166017318962) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 1008885488885170192) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150084252) (lf 1117010363385823308) (lf 138551150084252) (lf 138551150084252)) (node (lf 942181) (lf 1062926485121433612) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 114361826410556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 963856087936237596) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114897932) (lf 990873288258060308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662547) (lf 107762072190996) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907479523460) (lf 10939662388) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3020234769) (lf 117659287601196) (lf 3020234769) (lf 3020234769)) (node (lf 51132995510293) (lf 1062958370959122502) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 1062960569982205988) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747780) (lf 7822176171160722800656) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136297) (lf 8265105217603160948794) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 8707664918298619166728) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050873) (lf 134152364916786) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 94561490010136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295801989) (lf 8265105228598277226574) (lf 14295801989) (lf 14295801989)) (node (lf 7315693605) (lf 7674674273965792755724) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 8707800059272789360708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 3473789) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611234443) (lf 8265123215508996046876) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 129757338239012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 129752305074196) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140973577) (lf 622659) (lf 1140973577) (lf 1140973577)) (node (lf 1089973376418857106) (lf 100060658843700) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364884) (lf 14966997074) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067245805) (lf 7231970444888118886438) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598984) (lf 1008885487811067920) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665770) (lf 117661971955796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053717661) (lf 8117450172732132589576) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 15033171992) (lf 1319063) (lf 1319063)) (node (lf 14027382981) (lf 9150593984532266614870) (lf 14027382981) (lf 14027382981)) (node (lf 1892521) (lf 7674755338759085572108) (lf 1892521) (lf 1892521)) (node (lf 3293511) (lf 129755660517446) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 129757136912476) (lf 1204359)) (node (lf 303139) (lf 8043537106642709839900) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 1004400582834143244) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 882786895388770324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 927831143100301328) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 11275206696) (lf 3020201997) (lf 3020201997)) (node (lf 63227757764691) (lf 1004413779524010034) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130743) (lf 11945787428) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 963883580894396494) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 7516815412) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 9002641686692668473352) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 103365502009386) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129505521685) (lf 8265069165716397735952) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 981897974504865868) (lf 33538661785629) (lf 33538661785629)) (node (lf 106390194929471084095471648) (lf 81373255860236) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440927) (lf 9003002001051137835064) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 102265050841116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 828743701672427540) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958119) (lf 7674674278363839266836) (lf 1958119) (lf 1958119))) (node (node (lf 86321394720907) (lf 1008892084880695324) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 927836086473228332) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8043744303020015894674) (lf 990895278490615868) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018101) (lf 1098981670956531748) (lf 17249018101) (lf 17249018101))) (node (node (lf 29138736029701) (lf 954842291477086224) (lf 29138736029701) (lf 29138736029701)) (node (lf 135801968418983) (lf 1008906378532192310) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 1062924286098178056) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 9002857882564526833714) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730843) (lf 1134986279256981520) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 1117012562409111628) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 6936741460621285212172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211569) (lf 120958896275516) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 1116978477548535836) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 122607492284452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 108861583835156) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 100066497495094) (lf 5301723143) (lf 5301723143)) (node (lf 167128720539664) (lf 136350985551916) (lf 167128720539664) (lf 167128720539664)) (node (lf 121510330785989) (lf 13556768842) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250203) (lf 1062963868517138468) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 94567664025616) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119897) (lf 14630469708) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718491165) (lf 7453313342881852227592) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 7674692312553558081592) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 426008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834057990151) (lf 8265123242996786741326) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 9002839847275296391180) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 9002956971651933814852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907719) (lf 3383707) (lf 9731907719) (lf 9731907719)) (node (lf 12550758539) (lf 774711498374479912) (lf 12550758539) (lf 12550758539)) (node (lf 44535523155985) (lf 1004411579695415334) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641320661) (lf 882796790993436708) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957257) (lf 14228676692) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864371) (lf 927843783054671924) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 1099000918718709842) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 7674728331454972461094) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 9664299024) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 138552693194836) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 111059801817096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457297) (lf 111063023042616) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 113254932774936) (lf 1269903) (lf 1269903)) (node (lf 14027382921) (lf 9298276023513268551766) (lf 14027382921) (lf 14027382921)) (node (lf 7315742795) (lf 8707773006888699510796) (lf 7315742795) (lf 7315742795)) (node (lf 3342667) (lf 115462277578826) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 94568469331996) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 1004411577950584844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016824868412175078228012) (lf 1062930883167944724) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476885643) (lf 89619862257680) (lf 11476885643) (lf 11476885643)) (node (lf 7315234829) (lf 1008898681950797864) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020455122562727954) (lf 1062972119552196658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 882806686598234148) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 113262784806990) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 1008922871206674484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733373595) (lf 6789068426640514777096) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 8707800044979138199594) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 7896161305839299887120) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399599773) (lf 1135020364117164108) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474209) (lf 801717702841630732) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195173) (lf 107764756545596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 117658213859356) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625501773) (lf 1004411578487455764) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323242064) (lf 8707691946493453205524) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 95117487743109) (lf 13087604776) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419495) (lf 1008900880973856812) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 13154115652) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 990899676335603748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980840616371454885892) (lf 7895909104260166680592) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986675685277846) (lf 1116992771199991862) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605901) (lf 91268592222216) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058960071049438) (lf 8117450195821876772914) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 103914654638221) (lf 85767007469592) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 1135030259721961548) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 7231925394598193938444) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 108864805060676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 3825541129) (lf 927827292662120476) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717255) (lf 111057050353700) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 114359142055956) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 107214598438966) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 1008900880974053420) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 117112149942421) (lf 1062972121162809418) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926889558125) (lf 14764703780) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 8264916043329066860560) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 16912449612) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218715) (lf 9002839845076273135624) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260675) (lf 8707709980683172020280) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 12214255640) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 1117005965339525198) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892519) (lf 103363488743436) (lf 1892519) (lf 1892519)) (node (lf 3227973) (lf 8707854102468317904964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1004400584847409194) (lf 62128917192781) (lf 62128917192781)) (node (lf 138555110105330) (lf 828755793682972708) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 114908697059465) (lf 15033983072) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 13825065012) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 15839518828) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 7674755353052736733222) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 119856431841296) (lf 10537361547) (lf 10537361547)) (node (lf 846779546229620890) (lf 123159932829786) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794719) (lf 8117504215927661133832) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 7748569360841078079544) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 7516815384) (lf 1826959) (lf 1826959)) (node (lf 1613961) (lf 1135030259722092640) (lf 1613961) (lf 1613961)) (node (lf 16846266603) (lf 8707800028486463782924) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 9003074068540780544074) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p31617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c1645165824605328b1c2c501ca0374041516180760f2a8afc5f30b7619fa40ec83b10391f1e42f87c6a2bb09b41bf515b8ce20f2c42ac7e310a9456608b9130a2af1df442a51558316053a8a9c73f058608028a8c0630bd20fb28a7c0e501c2009a8a6d0b722750f2e1da83caa29715a42d250bb88fe42ea8a4c2cf05a2260a8a3d1470996131c72751479cce134c7e951458d9e159c38944b9878612e28a1cef909a638927eac4cb1fa94506103883d034a1e463ec8790a27f05e436484950a2516662bf8598a27b20d442ec85f10b944ee2bf82070a92165289cd13913920d44543513986b20d3c4ef51378bbe17ca89ac0590082020a6fcc42f089237e280ace731fc2132480a51338e5a1ccc3875131876a00ec09e90eb079512e632d84b896672ccc4f9512f82fe02ec0e6512d8b161a741f3850a897304b425c512b878218342e4484380b2020a3dac5f9011216dc13588430fae1ed2599ca99069a2cca894c1230975449e2f39122a24b005c041512380b20922890c5890b1612d22f3c5e70bc61cfa88fc26d07010b7610e82dca23b13246b6511b8786048c25c51198da20e0a88bcd85098a360a88ac3c309711dae417876aa2271b441c251118302074a887c60d014609f2886c7430cca1ba2885c20f0182043a884c2c7220f18dc31985c8878f0ed41e35105a20a441c6f4842f1c15441e8829107085a37aa883c433220b37dc6fa84451bc5440e220843d08563f12880c7af0edd43fe07a80f71a1943ee81d90fb15da43f61a88b0aa1f740ec4eb50f98e8a1ba287bc64d0ca20e1a87ac43508623f7a879c64d0ca20e02878c5cd07991f8e41787e28efb20bc3be50ef86b219c2876c7090cfd43ae3f2877f8fae1dfa820c5e9208143a609d81a4a1cf177c85942458e6a091416650e5a02e10bc21b8fd9203a3812235c587091a037c23550e381ba043a870c57f0e9a12142cb4719818202ec38c805b004d437e1da843b0b9a0f2286ec7af0f39436e859874f0e7d43661df858d0b160fb286bc213019d435635a86bd0e7d1ee643187b8a1a7434c2e985cf1fc5434e76085cb1d8539de12d82551ced43468688fcf0ba24032868c5cb0b9a3f42867c5c90cea188a866c12d09790ca61d98328a1971da43ee50c980620f22863c3bf00ba03a41f650c59f96111480150c3804e4114172833ea1833f2c2248dfaa17f026420e50bd830605fc20e50bb890a11e44c450b98afe165c0d190b7906642d64358788a1671b3436585c895bb14dc56e40cf81ba0442065c0cb001a033a855c099083d410610f90409b0336047e790ab1f8136066c08431085e37fa6c0cff5089237ba6bac609083e106c00f86d30b9135ae6b58d81085e35d2858c6bb0be542be36785670e2942b60bb8514a15710dc2178de4a0971634074904aa153026421050a78da6129c29450a58ace0e9438b50a3a1463f3c2238dfea14711142258de4a14337f480484491f99427e3008626821b03740864839907620e284ec045209a009a84dc6c902f20dc284cc5870ad6169284bc5890db61cfa84ac67b0e25424e32d812d05d9075e32585c90d261a020eac1d503da075a848c30309a6045c09f43df8bae014c1ef508f84a24236114908b80da42263cf876990ca1da2843c045028942160909080a107123c2d45081808a07140a2507f84fe0332015c02b088603cc058507d8e1a18aa83dc09104d541e610b8035054a08b283bc21706260a2411650758bf20a4c30e5073818a06b40dc8200a0e3187c837c7df108b215c422506da09e3dda835c6a102c20cfa3f8c7f110c61f6a834c5c507a1419e2658119027d41962e983170459418e35081610a1141863d1877b908e1dea3cac1eb104221ac3ca505f8d621adc39f505d82aa1a2c0b786ad20b71e0c41d8860a0b307c40f782cb0e720d0282bc3b302a61a3419586ad0f8621dc42c414f8d9e14a20a4c14f001e052282ac097018916a62c385a8a09f0f0482750538bbe0984198805f049141468268144a09f1834051841ea09b047c08e8200a09718e4235501f8b1a18e42374719835a06e405d8201023a407a38bc7170e561c6280fc21f018e009c0d681b9203d40ce1119032a093163423547ef905e1fba3f3c8630fe11d663ac87e690231e343fec84d0ff91fa61de90488f5f218c3d747618ec220423adc75b0fd11eae43287aaa09313a41e847b18f5621943d847a990c61ea23bbc84d0eed411e0ad815f004d41160ae8159004d410e36781830a514106031824890cf1f3443b8866a07f0484176407580ea01ec013503d84de0b2281dd03b06ae0d2c4ef503b96660d244f9503985320a5c1408dbaa06f3b8414f8daaa06b3da42608f88a067048432882eca06307bc0fa81d2a05f40bc7b584311ef140be21a84471ec540b60bf8183084140ae8158f7b08923d8a815c43708623db2814c4491f35409e0f881f703a5409619683608453085c1144f2f9e5e409c8125023a04640a417883051d2940a679882f31d5d409e8138eb705e63cda797cf2f06120bc41828e9aa04f0bdc1868e90a04b4094797cf2f05fa0c4c7474f2f9d560be479750259d3a3c8c1808f60a0473c9c75182f91ead4086398805b203f017c100501d808e0f426c7c0450299341e80e8d07005600bc6c74d07a03a346401a8d06a03b00b401980391a11) (ReplayFast.packedGroup 6 0x201a90ac72b0e5e14ac909c1f720914846396872f240d483e3c787d290e705d43638873034d48363c886e8a417011406247898a9e1e22904c1f70a55481611c82c7058a1ce4902520784720b2c902c1fb0681480e25090628f1b03a43c6520183aa409c0e9810b008201dc8f150958082425401351ff9f7639142698f9ea3fb425404150a1a14245ba8fdc1f70221420e1098751210547e6090814aa3ef16fc34051eb84e647aa8fac821106547ce8d883caa30b1d448c251f183e216a28f7c7352329205640a88310b3147b612191eb85c2009a32ac6550d4547a6425863ea2971d448a551e782fa05fc03a51e584da444a8dcc1752371478e0be817f004d47860c28200a3730e548dc51df904220028eec1812225476e0be814103a105c62cc916902e1476639687330e29475e3a886d10e29475634c873ea3a7195439f51d18e5e0b2a8dfc181237d473e36c8384a39b1b3c2af8714a397192c34051c984720b1a8e3c26d232a47160fb9112a3870ab406551c18a9e1d1c20751bf84da46548dec735070946ee0ba91b98d8e0dca8dbc59922d205ba8dac2c5059618cc13e51b382ea069c85a88330b2546c63d387e4a35f1b242038514a35b09c430751ab80f602fc08651a9a08a0d028d3c0810219469623885a0a3471b6c29651a1855e04328cfc0bf0172009a89cc62f2271467602280c6a3331b548cc519b81b604428ccc18505ce0e1a8cbc0dd232b09b41645193829204d473748718c2a1d142ab81770d8a101c37588710a2946463c5878102d921ce37587918f2221ca8c7c2a51b7146360bc86c906e5462e0bc8514a3130374885518787c61722851d0a3081d4616108856d0b4d460e10885a8a303060c295517f8c5e11528bec1f7021521c63eb8870a2f71c2427a5179831a1b6c2955177826a06928bac7390a1545ce103840ea2cf162c2509042a2b70374164514b8ada432289fd0b7034d44e60698454a24f1b3c29550fd8eae1f6a87ac2130b4943c624790e7842616a2864c2110b491e3631c82c88eef1ddc3c650b98ec21f82856c4311d75428e37590a190a620ca84ac05500ae0802848c5dd0be5423e00a8082a0f717448ad507787c2142a839c7d510794196096865b05dd172e37485cb0dd51c660228718a0af011483947b584361ed26bac21f22cd2cce10f912690ff081c85c487d805e423a2cac74b0b2921ee1a8905690f3428c85048778b0e452a43ac581227d21ae21b90f490d30d2487e4865a2722cca431c21f21cd217e1da90f090af0ed4864484d8bf641ea41dc581215920be01c9064904f174c83b47d9878235d22cbc03b2121104e3a79094844f085c113426b843609aa1dcc3b90825103e2bf859686570ecc1954237843208da11ac21904690dbe1dc840e864f0ecc193432587660c9216fc3b106dd08ae10b822a845b085c116421d843a0b7a1e4c3b507910f361da83cc893b0eec24e43db876e0f6a1eec3b707b912661dd849889370eec24d45158b02145222ac58508a91e4e3ec87928fab1f643ea47cb8fb21f2a0f5c83b03d5204e41d88128f1f20ec3c74805907620123ebc83b104d1e0e41d878280131f5c00447a78fae1e9a3bac7d70ee91db63eb876c8ec720bc3b14773905e1dca425c84d1095200e42688028f7f217c3df481990be2062429c86b10d1208643588208ff721ac3fd47cf90d61f3a3dec86b0f791e6643b87988ecb21dc3b2481f90ee207a40ac87710291ffe43b87fe8f9b21dc3e647c390ee1f0a423c84710a520b6423882c82f7215c0bd482b90ae20aa3f9c8570fe51dc642b87709013219440447b790ca1eda3cbc8630f2d1d5e43187569017218c405472990fe1ca2420c8790e5120fe43e87288f3721ec394479990ea1ca22dbc8410b6d1e5e41f85b683d71e640f547938f3607aa3c2c79703d51d963c981ea82f71e140bd40098eca00223b1c76300111d7e3af80088ebb1d7400447578eae00223c4c2070afe165c419886b0f1205d40d288690d8e1ba441888770f9a0c0c1b85171809213941e8436d87620db21b8c3b106e10dce1d883728a27160428944fb8b0613ea27ec58309f9115e2c28456881b0ee4206441187721042205c3b90815127e1dd849ea2df15fc2ca45918afe16422c9c57f0b2545562c49154829f16240a75123843e448a80ec3bd203944ae110912aa2530f0c89450e1841a4382122c0e5048942f61e090bca17f0f0485f50cd8cb64332854c3c1215141e62e79078a133084484c509b8762426a855c3c121550f7e1db83dea0d3011c83450a78b12429a821c567208511be2c6846ea2db0f0480e45258b1214921e8c3bd07a1108e1e08422883b0f0420e441b8782106a81fc223207d11a62c6846888cf1634233446d8b1a11b225ac3c30969092610f824884fb088413e42e984460ba2176c22305d912f61e184bc896f0f0c25b450d8b161432285c58b0a1514262c5850885d7088c17542ef84460bba1f6c3bf07d9107e1e0841e88430f0421044bb878612ea282c58b0a09141e2c585068b4b161c2d2452d8b1214b2294c5890a51149e2c485268a571624295502d878240b22d1c5870b4516862c385a08b4f161c2d35151877e4542890c3c32241443e110910ea0c7162c83150938446424a829c21f20a51fa602487e8a2d705b48b4c8350f03217c3c051678492)) (q (ReplayFast.packedGroup 6 0x15c441152af8e161a0a52bca570a6e2ef2403c80708a91f0695787c0a6bb0a5c635535b8b16163463e915119994cde2c58589266d4d661808c9ca6af01241e853558b0e162429e854917650236288808ca6a71944999c12105dd08b62ea822ca60f194498351bb8b12163485f479b90ba1e6a8abc5870b121c1c2bb482390a2161c0f981f90b121fa499945718e1615c23eac0530bae0f723afc64322ae419a338c7610ebd191e105874b22de44f435640098c8a1dfc2e883b50606165c08b86730ce2080c0bb8647043a0b742a18513072a054c41188290f8e1f543c99265001246ea9a8d2bf096d4d3e58a8a2b0a6e2c4a99ac5870b124cd29a6c3cd236208b29a5c5890b1a028c3068422a6931c2c2ba53478ca20bba501c5870b1227fe36e857693ef11cc23c89fe81af27dc23f8a0281ab035406b8756a68b0dd41d453438b161624866534186ea0e9a99fc53713f54cf622383cca2af455c339533b867e43ea4c5c5870b16163499d89a3131611cc4ca533b8b16163499d847b09022e5299dc5870b1616345e7847717594ce68448072a66f048c25e41138b1616240898119022e309c60b865b09794cd63838570a663162c2c49330a243193c8905333839a15ca998c123096d4cbe6138c17219b0f0c866532d8b121634995c60108354ca636d818d07094c9e15780ca8c3b17dc2e6861c8c8f191c363821ca64b15fc2a386630b2a44f4354517d83da45f2991c05304694c862ef93048823022c21a8410a63f0a94417531d8f5e09aa98dc7cf06e1347668e83010606346268ecd1d062e34a22dac5b5093d4c663678524a62f14445d153158c06189a989c5bb04914c46300841ea61f18342104087810e07aa986c3a505754c2e045843701614c260c1852ca60f0dd41775303811617dc9815305865a0922981c43706dd4c0619682eca5ff11241e4525f8d42497a116c03d04594bf600e80cca5f742e41e652f9849a08a297bc51722514bd61ca8672a5e7007406452f18ba6191411582dd0f721e72046c11b0c92127a028c7070d05002610c808d00a20022977c7a904694bb600a80c8a0df003c00e80c68c3b0f34837861c8c531c3431452eb845e099a208c51108214ba6274814aa5cf08ac8d883c8a5cb00c41e590cb00d94b8e1a88ac2a5c316e431452df8b72188a40dc80310354b7633e92db8b7e188a96cc15524b64b5e82d816ca5ab180485552d38e0e19f28acc4d322b149fe01c816704ba49fa968c5bf0cfd4b3e327812309c24452966c00b002e052a965d1f304554b26027816700dd4b1e0e582b2a58b022405852c38bf60dba960c00b07a14afe00783d0a57b144452852bb8ec21fb295cc5d3060208aa844d08904511d8e3b187a4a56f180485452b5802a031a959c51721514ac63e492af8f0605b2877c64f0cf92146271901c8f771804311477d844e1dc4058434f8c8a045c1a782dd0f761ee43be8851027b43bc09e434f869a0d3c09e91570ce14ab632882ea8f4300740a547718ee21e82955c5f106c14aa60e38d8ea54f1c341d55061807204f4830822aa54b1384951c12302954a8611686710f47211c3d1529f80860f4294ec6450ce14a6e3279128a5330ec43638798a52f46c411452958442087c1635293896214328e9c65923a50c9e34682db06960c9a948c6c70dd54a3e71b8f87062e3a8a81ec027229e40f2946c679220d4a2e16482cb04e208f42e452898c06188a943c1f50a594a16824846d082a461a941c4491c9d4a06345815509f948a610680d32452166293fc06f211208aa93ec18d0db614a293dc7530d7d49e606c80db004d49de2b592758ea64322939c1750d8e0dc2938c3a1222549be299840708e63fca810c72f20420b2a936c68f02ae0caa935c1550d1613ea934c55710e5483e2ea83ca907b05d41ca883c90e70e54439483da41e46ea392c835106e217442586ad0e4a18fa3e5c59924ca1f2c41e5267a08e142a84ec0970442427289fc20702ee14dc89f916ea4b30d4492c526586a2054c346832aa4c70a7c14c8da0a4c3375414b8ea883b71a2c92d8861107220742cc81db09f540de81b8299052e381a92fc1610a194976105816ea4b71a2c354525982a649427e2d10510d63f142248ffc824f04ac0938200a4af3fec70384311fb529c62a5854d0a6629c292ac4a10a09494e25084f094d3152c2a6854514d149463a591b7841646da927c00b002a033229dc6c50a7643e2926c2110ad6168a925c181040149262b085a6a48f06041c2524584720b32921c63901d211b2920c8550cdd48fe0dd904ca3bb488c7974bc1874647724d8c6c9231526465e089b1136a11fc4c84bfd830244625e0cbfd090212145e04bfd97fa120c5de523d89d21a0291dc6510d01483e90781a6a3cb06048f2478581ca090c16540ef89421422076c1750762081407781a101da03c40b5c7850f0205aa077c78b0f0e1e043b280ef02d548b6916818705d108de0268236a43718e490d5239858a48de0fd8342a45b424c91682eaa46b182c13e52338266080c0d252318d8a1baa8c8d191035548be90781a4a45b1964294522b82b20cea914c455244f200c41b522585b6426a911c12105d148860b0850a8e531f2c39450a38e8e428a90fd14f059548761e183c10a4d486e07482caa433412c887878ca42f005c0a248078f26) (ReplayFast.packedGroup 6 0x517e01a8d25258902ce01a80b31a4b1dc41144d1d9a3a349417f8d50a8bb1cbc2d241d98c2a3ee20d5d1e9081d06a60d481d90355516e23885a8a8b31cf4822924b040246d40be8243004d515e0f081a49b8b0c046e250b78a9e470485b81aaa7f74ffc9fd8ad48f131d1c3c45455a2a2431c162545380020f224b2c9e105a625945784b3f85a625ea578c2d31309283e0c2807492cb24d41a8835712c927864f08b0b15e20d444ee49e1941e0d5c1a589e0941f2cfc1a48a0ea8a32a3423c8a94a85f2a1c4e4834915052a96552942f1555513e54b835913e1266602f8248853f0a7c4cc544d81320322a25cec11b5e10c476753ffa7fe45241698948a8932d6c5c3847316d151060c68386816b02d47678ec1085a3b92a17c4731541432e8658072a83f1cd439e872f0e72414c8a95415a85e34ca744cee1050e3a224d7c04d27f1266674582851b5d1f06064878381c2507a14fc29f050e36723aecd1d1a7107ae0b7817b933226bc239898e82df2da423d8b86826f1cd43979414822b510409c87c0813f2e1c5b48b8d041a034c23d874b08ae489c2cc408f83ee027c16240698cca1d0c069858504121aa443088590f0620140f592990f3205b40b78455022a023c3628133026e01a40bd875ca88f0ddc177544384161a340a9874b28854ffe9ff914912a5511630c80af080e37daa21c599106a1e043e3885d065205b418186a8891b123486b5441827219a418f543f8e861994354543da4420d8aa1dc05900ae0d0aa1cc375068550de3a5943584161662a19c23906c150c61a98a7aa85f095473d542d885e215aa08c87702911fbe02294108f631ec411a47ad8f5a1fbc1ef542b8f8e49b2880d101258950a61a68a7aa84f03dc9725425891e435a1bdc02d1a5d027e1bd809f2369508e1ac8a7aa84307240a4541f812e0b128b5d16b0b3150762cc813922d5506e3d7884ca83307140a4541783f60422a0ac5690e1d504e31c8490a82307140a2801d018946461019190a81f072c065540d8a7e3ff62038ffca81708e41a0540995ae501e559835713a1288e09c8a22a80b116c827540381ba0422a00c68d0d5902d605a8ebf08663ae205ac42f088a3b32059c0b5000602ca9fcc03127f14ffe1678a96a7fb11ec57253fb92ae0b5453d53f980da432c42b53f7a27a1662424c63f0d5a217442453f581ba0b128f4d1e9106d4fce5c68b0906ae27c29f8cb8f171a199458453ef958e0e3c56c4ddb9bb610bc6ec53ed81ba083c08853eba7d63ae421b8da4a7d711242178da6a7d310c46f053e7812e03229f2c1ed03ee04227ffcfe31ffe10c470653e3807e03229f0c20f03994f7e22d90aaa7bb05548db53db841e04229ecc11727091c6610f87188ebf132c3af434f861e0d3a81ed29520794a2e883928a82e3082c0b851ed844647b23dac2930f69430e2e290c2a7971a649e5480f8982203a9c4c53127114bc618092f0a64b1d0c992461d885e1872914c47b245149fe185927e8f130e3c3c453b38bb24eca9a6c5d526994c7e10b931ea67b00dc99e502181ca40828dfc39f237d46be0bc91ae8b2b15fc2ca53d78e9621ea9eac5d527a94f3e14993cea75f05749d753558aa64d52949c699252549ce1ca9272a3cb0e848f25249842249228e0c207238121de3a88876909b086c426529b89c24a6a821c58920854f5601e83c8a7a707b40fb810ea7a30a541408f14a79f02242fc826aa79b145c21053cb8b8e1714823802707d2142a900c20f240148863509220a79317642ed873ea78315949e043298d1a0ca29e3c39f278b09b499453c3812e024c16453c189424ef29dfc01d001e04140e080c6a77b060c29453bb8422168a9dcc30b061e34e29dbc1f503de073a9dac60508454ece2fe85c8a763017410053af847e0d029d6d3ad01ee03d468953ad9afa03c46fd53aba75638bc17c8e1ca7570c4417d8e96a753083c06d8200a74f4e9c17f83171e914e9e73283011c594e968e982eea747163406f8200901f10b4288808d0ab620ac4074a678afe160c5f749c5938a04e453353a18a9239b29cfd39f27422c0409989e8a74304ec09a89d6a73f26f4514813914794e766998d4d05f235929cdd39b0a6e291423c8a3aa7372d9423c8b80a7330b6c18d53978c1a028c2b38420a72b398476a831720154e4e31885c8a723034c23e862f08ad4d3601e934ca71f025c13e538d8e5e1cd4387538b8a6643829c4c87523ea164a9c3c74b24b54d462c5858919f6135c9a853858c8a0b7240ac74b041620549355383862e0c0c62b53818b1616242a68537175529ae2c3858b0b12293c535853314d94dfe15680c8a6fb42fc66c537b8c9e12f29bcc60305914dde2c3858d092144fe328867e982b0a3460a50dda1d604fa2dac74b227d104628885b5082120be10b882f21ba21329bac26d24e14b2601692c8a417071490553738f4608aa9b8c1c70ae54b2e3d48766994700f49654c8f991e0bcc1828c90991f328c17c8c8ea62f13042169316a6631384998536f865a0baa9b6c2ed070d4dae26c9120a6d300740a65367803a051243ec04d10f9322e152828b19154d960908144a6c708f416547d588a61f5297ac38d25e915d60c886dd0ae94d86020912502954d260e485870b12139c9a4535f8c0609f2411c4db2661014632884e700a115c62c3858909c6))) (q (q (ReplayFast.packedGroup 6 0x441a444c74b11ea229c46a847914fd22164408a1d220e08e4a6e890704ce18e41a289030e9623d445388f908f2082ca4148818e36538444791071132221444082d311be0d44455488191120d4444048858e3618e4442489992560b4c4514885910a237c45088ab123e5334468488585a6222444c888129c62212447c90105a6223aa71c4792885538639c9239220e537e48182d3112522fe48182d1117d48e6110821f044648e2a6ec73902c2537492f83bf220e087c1118342a9bb18cc31b8739078650a4883821f0685536e10f8266a21b4ca42b94ad184b634fa55bcab7080e2af23c8cacb1592101c56841a5834a1e4488654d98b0a054c076549b82a61a34a4d54d783de1422a6ac563214d530e3a381332985534e0fd8110a99f07ec08754c78e6a1ce417194c7068544f61059499227a533aa68c38d01d9533e3a594008947128c28454cd88f6510a374c5550dd1532e0a48e3a8e3f1d0c103871ea1d305d41c690e8a993052472254c783ea0e1aa62c7350e5e15bc33c870ea64b082c99254c38a9e515aa60c5fd0c4952fe10f8223067952f689e86aaa9631cd439794b08e3f0e6c38f54bb868652e68329062a8af080c8b7883510661e0485a945702d91c7e2a786650e3e45ba917d273072a05d491754b1a9421c429c9c63527251c6e38d8ad48d531d0c33186a888af218442c88050f86115c3d6832aa7d30584a58925e938f3eb49f48fa291830e6c50f471b8e3617c438d89c7296a2302a5bc4a7277904de9468136a96b123c04090d6918323044e854079f223da42248dd0918b101c7fd48c191822b5c567868b02aa255c1048749138e18cc39794071566230c5669099143e189c09992d90cbe199409b8ad8918704e4334949a918318e44608acb08fa255a460c9c70e3618cc31b86390c5a1ce456588c329662b5c561868d02a60ecc9718957118a23041b08ab300d22b64564914b143e032c0558dd0a96708e40b090632963196c1a149c7938e2b4aa57c23906864fd4171938ea95708e4a4b49c7938e2742461c8c3118e17224e3c71b0be2271aa54c3c3077e1412971d2e315ad271e31c94a915ae2b0c1a8820b0e9a2b5c5658ac308f2271ca3e54a98e3608e439c94a928da52aaa56c08104cd52ae56b9407295552a61a294a9295718e456b8acb08f2082ca3e883510ba1d34a528acea9531c6c11c86330c6e1ce4a4bc1610686418ca14c2230786196c2e454238472416238dd3fb291e1c6c56a541d862a3b8a45cc6370be51c6ea0e93fb143a18e439c89d128462b0ca1488b9118e2b4c56591070e9a11e453f8ad70cee082c0a9871b22d62b3c09894a309462a061f884f094ff082c53ed499138f525c41a48b98c721cbc39c8a7f14fa22e423c89c70cee0d7435f49c7938e2a02a11c9d1283a4fec50e86390e5e1ce453d88c715a62b2c883820b0e9a11e4a4f8acf02aa51f441a885d28462b5c33b86bf15660d148db916b00ce096ca0a8ee3065a529e1818e96a847508ca525483a93220d442e94a4a83b507456a471b82a6082c38d541d8c7227445698acb159a082c3a6847928fa20c43ff94831586054ca0e8ab2a907082c3168ab3283a079c0aa845729062b3aa18c3ed00c20d0aa0ed431283929e60aa881524b6132c8b549c7938e508c53c944314ed144e36481790a25506ea0d87daa5070fec200928309e12876110821f27e927561059499106a20643c0868b02aa13f4928816d07ae00b403649bb943a273c4ea813b13754a0e849875c9c33385c70c842f1c3d22ee16c865c8e3722ec2cc46af9cde4a0c6cb46ab8d5e1c6c355542b8e161a1245dd1b7106a0954a1548b9917222ec88354a58d161ab2a51c4a30a0952863198626a93f128c83141db8e9619941cc949f0a5e151c2a785350a962d5c51c8b5327824ef45aa849303b5527e332874b0b221c7e41a883310ba214c354871f2219521628594850a092f165e2866916313c8629681f50a19285609c8a149d133c8474446e98dd24a463c881a4a14319b458542df8d8e0b7a81cd0a125213c8614082991e411bb63a186630dd90a7e81c829ea93b159c8c0549ba5ae1aa2590c13316414e9e1ab874b274d52663a58598a16f05841a14b21873642da532c15709f528c63c191b4944729945118a3094cb04cc09a8b20944704e45324a1da932288c50e5499826604d455c549790ba50029d3c397274d52562488d1ca74f082c2cc8833216a04cc8b5817103c203c40d05141a282103a73fc48508f2256a68ed3a71db2386c1818e948ebb34743ae4db59cfe36841408db49cff0a5c1428e7e8f5b1eb4991472987661a3c394926ca92704cc4e2549183da14a214dc295053636aaa47c72f21e152362b484f4a91711e4a44c20b23d1521e8a5862aa90b056c25d548387a64882a40c153065151fe2958525030e44523e5c74b04161f2aa3ec74d0b3121263a48848a8f7157c2955479807a0f32a3bc68d06a21ab28f4c74d23d21662376c5510dd94ce60179338a8eb04a4100502ba05637546e4842f1b99355e2178d0d2156355a68ad4751af610c468a5475885e35daa39c42f10bd51c69918ef8a8df06340c284baa8db05841a0546b8e9221eaa34c03d04554bbe977879ca8cf0e8c38a5461807a5182991c5d7264551961c48382a88f04a4a235463824e12eaa30d29727a9) (ReplayFast.packedGroup 6 0x512442e8b6708ea2d6242ec47908fe2d422dacb050b6a28a242dc5570a862eca408c5cd27f11fe639a87390b8a197425580268fdf0e1c1d547998c0a107a376c09501260802062c04701891aa64e0813b13b5186e0f691fa89fb13b427a864f0cfd127e1e183bd09d5115e0918144881350a4278431f91fe23c423988f4834b0d5c5414137a7a23abc1418e86822b11cc2c940d583de533a056c6790cb9027e362854302ee0692016c09f13e2027c016871b05a20b4c4e489ef296a24d204fc09f291e0c7a04fc0d5171a027c0168b870e36223ca6f81370e36223ca6f910709fa18cc31c898316e60824a508b5b015a10245be815508ae0a7414c81151611115e22b80cb1c0d115e5ad8b690ada4e3432790431702106c24f440993061c6c5ad80ad2942223ca6f910727f61ce48a594b3148a032c59881350aa6381c0a9829d2321027e18f84090e36035418f94c108ae027a27ec3571611115e5c7872f213229140658b5b073a02bc30d83af1bc1027e31c80d516d2260c0698b8f0e36223ca6f910722924fec5c68b7316b611dc22b809f16f9115e4c182090e862c240aa868b06ae230a04fc63916d218b439c84f72966027c598868d02a6115c354431f81aa00b45c340d581aa102406a8a1d063e1c6c016863911fe2d9c88394a109fa4a34a6294b1271a290c1c4852f0ac6080c5bf8b5902ee101c30c8475015e069c408844c89fb528406a8a1d0e3600b447f8b890c722d9c1688a9501ba0c7c319873516b2186404084fd041e042405b90ab017a5274a2c8b7f165e101c1a883611ef513f65b891931485035618f871b05a600b4a6f888f1302035409bd4a1026d035638d82d315e2223ca6f9107005a260431c8979063e18cc4bd80d5127615b4a50938d0c9e410c4bf89770836186424fc5391ff9035638d82d312f6223ca6f91070e9218e44bc93fb0c661cd43978739040604d4a5080d50e224e342af940f12ee25fc20d944481ab035432f865129364b644b9897d047242da1ebd2d70d590c7e24f831f0e3600b416883d709fa1cbc24f831f0e3600b416883d70c7218cca608617041e037424794b5021e49245468a8b21562a4c23a84071fe90f5e1078a1d01ba18e439a8b8911fe2a545b38b8b0e92441c30b83d716b211d41ea8b7f0d8a14fc20386ed01020422376c63916ce161447f820f143a037431680a7017a02dca2c8b2f07661a343cc87f908990f5e31c8b670b0a2e243a488ff041e287406e87350c5a2dc40408109017a02dc5ac9459165e1a341a881530d52216442d87c32532214c1948b450dda0b640c09464863f127c38d82d3005a1cbc4c090990e360b4c4c383d7063e25da1ebc39912cd0c7ea60871b05a6261c30b8af112f63ee4376886d0f7e198c4b3868506ae04e41eb831e893f1c6c168802d0e5e127c50e90f10fdd21262a18b568fdf530439c8b89148623fc54a8b8b0e920e7488386171486080c5c58b89160e0ebc1ab81330cca4b647af8b7b29660d8227ed4b51535127ea60871b05a61ce457893fb29be223c4c3893b0e92441c30b839d1276080c4c38967075e0d5c09986651ebe4b641b094b312f91026a5a88b887af1c6c14c82971cea1fbc70641eb826a2a120b8c20702ea51f4839836c813f0d44598402d813e27c404f8b8d013e00b4440858f0c7207ac0338081289e51240b8431da4c649820b8c74b24b205c48db8b09166204e40aa8b73293e2df20f5c09f005a2204319873911720c7423881eb06c2099c11793d716610c7618e89e1227a2cc218ec20b293220d442e874b0c6618dc39c94ab16122df41ab94a4813f027c4f9871b013e18b431c8b6b16ba1864a4541db8a9a21fa04fc09f21f61c6c01680dd013e0c7431c89e708f20b444e4808103b6277c319873506c20f5c4de820f022204249ef94a113ca527430c89ed080e3dea1ebc74d040e29f20edc9f50e6a076c4eb431d813e1d3438d82d1005a0374440858f0c72082c18e847108f25144595808106a25004088886103da083c41c8a3b22de44ec297939b214e2d8218ec09f21f61c6c04f862d06390f562b294b6863b44f459486192911027e38d82d1005a18cc31b86390c5a1ce404f89e7139211e411c8081295627ac34589e50c3221241a28266813f1c6c01688810c6618dc316873911720204a5581eb08e2522430c8afd06ae027a0f5c0dd022204340f794ae813f082c3a6862d2932522441a861910ba1ab43458b54805b00b45c6802d13e2027c016858f0c722cc41a881eb2279027e016888113e21c6c9ff823916120d5c04f402d8e362bc438d82d3126a00b438d82d30c7225e44b9847902df0d4489e402d8e360b4c49a871b05a60b4444086390c5a1ce49ff8239005a03561ab8966813f2c244c1820b0e96163c31c871b0c5a1ce404f816f07a652649d38835148a21749f48b7d14f2496c5b993f129425312016c74b0c820b4c49a888d12f2259c448820b08f2526441a883110321efc42e87ff01aa25f43458155102a275453c802c81ab527c0b0897b068619a409c82d906360a5418e402d89fa496c928916b02321d9c1ea83d70cce00b440580d50f2e1d5c24f840908a9220645c8881143a0204883888511322224453835111a9222645c8881113202044428a1d220e18e444488df1156247c89e8473122522664408a1d120e)) (q (ReplayFast.packedGroup 6 0x192602783da85bb192416e52f98baa4be2a96c74d081d43b696d90ecaa5719d49c955298d2e1cfa987c0a3261d4bce00792f29c57004400f80c89c2f385c18b83011c5548d634e850a9d270df491a4e179c2e0c0c749551baa360b1aa93d1d305d54a862e992a081cb039412450a18cc64282a92c2a90195194e32b86530e7d548e34c873f0cae14325d3cba9162219945d35521855e503aa8fd311209e547607082c8aa37038413e55198bbe0922a8bc64d0c961cfaa8ac6d1070d544e0a08143229d32ae65582008d271a4c34885c8aa2318842e4550f9f123e4c2638f68aa1b15a42d0550b8d2a54261f0907703f611b2a83c5eb216554163a7870eaa071224a80c3e124854f8610793e10e1a073aa7fcf291f260c0475240738d2a142a038c4b30a590006039800100e153f6415855aa9f71d4c24485a0a9f3179439f4a7f8b7e29faa7bc7530b4929fe3668a7ea9eb4a54013914f00b20b2a9bdc21f05992cfe27a937b09d92bc65668b3f16e52b5e56b8af1171953ce58482d312cd53c6304841aa97315bc38b5061a97241aa427c7530b5120162ea84c9023241823b1c5b90bfe43542f946c5842e09440268763044d078e203862f0e8a185429f86c50c7e213c3eb88050a2a078c22a4fc7877e3f1aa77c4d323e552de0e394b6a9531d44a5454998c225262251c699094527163a489c4a8f71b3ca3d54a38d32528aa76c75321e10f5636983d4a93b1b3ca4e546d8d4251b29efc60527bd4a4e0ad929297fb0e8c5fe48078b0a201a7e3c5e10b9136066c08fc70876110c2148de2a9d72a2c5ae835913c9539ea7394e9a9d210ec2218dc8a9d3373c2248f64a9cf3e147b6843d1ba936de31c83c11b6e1e62a72c4291ec53c7e7ec8e0508623fe2743c4311ed1378622384391b9d368e6ce8de085173a1c78f8dff05163b5a56dcadb15be11e45704d9d9b3a368aa68c60508353f1ea68842b087a3f1aa68cdeb084a37da6dbc01f220d36761538291054636726d1d4d11b460a346db54d1854a5342a71cfcb29c3111c6fd54df9bf63fc42188fcaa9bb07d4294482b90561f7a6f7c42d1bdd51462a0854d17cd4b9e2ea803d25cd463e6d484251b4d2a96a288aa49e3f3a1c78f41ab8e9a06aa743ce87051a463a743cda905263a1aa69c2d116b5534614982a71d01533e22184291be54b0e04892c2a20346c4116484da2022132a66d15526213a36768884d1d1947ce11685d5007a47ca489c25b122538e671a8e41098e38e2898c119099244c26bdc22d23624f523d9c8470f6535ae6b58425087635eaa62ced7085e3b1a7c6d4c509a613247c654c59ede132c7b354a584a25292a60c6450ce552de02284db22c94bf600792fca967190c33954b19ab63a941288eeca95f35f476982511e0552ae31890a913b552a62b485a6a94b0134115508b9c3a059c752422b805e422c11550cb90ae00c4865507b8076134c83d51938cb6464a3bec08905161df2a4dc0391a413eae2e98faaa93317348695493a7ca14b2a47c739295214142569106a9130a7c38d52e3a5c627428d9c2072365520e29b8ba292030d44a4d4881920222026f0cde11e320a2c75a54619bfe3ecc1478f1e9cd3049c25b4e519cd2131c728545f8baa51829d0c13527413eae145945e821707bc0fd810a9f433e8421c84271f353e867d584251f41520613780b90569519609684f0a8b309b40c0839f0709515e13683a105654a4694886eaa89f048c32e5073a38241cc8dc497f830e25faa24c4a70af551162188f74a7ef357c0788dd6a70f1d2c9fb9386a82f38ec75282ff1e514416302845b0835078619481e106e13f162b1870e90d744147e2886b0896111c7e353f9871e2d029f8d39f1c754fa66e780f11ab101a61ab868b02aa01a28bbc55522ed4c6e099815306a20b6c0ba94d129021c8c98d87c4a7af07bc2d253d18ad21c4a9d7c38d071e29229d3c56123014e6e01f80c6813f0e6c04f484990922d7a96cc47717b14b5e0e590c8a56b0c4473252678ad21c52931c3611c7549863428e70a4b7080c0998e74a4a317f43114e339c663c8c17f8e9c8eef0e3c5a340f98eee03e2924c63d10e547ee8379086a36f0f849105193825a12ea8c8c55f0e1d45be4b3898506ae24d2844c48509022d6a037d08900dd45267e59005085e3fc289ec12309d544ee832935309d94236008801f018d40e61f28064918735f44618f809ffb002c95a4f5fa0de0bba790c7350e723c8273ac2db245d39662a7903896fb1cf40929474941f06245074b2f8a6e2d5a595cf4905f23b62546ceaf1e620c047da4a859bbe3ea42188f9e864b054c1924a7f8d021c3a53ec13328ad29e62f083ec941310c4729497f92fe14b24fac54d1145278632882ec93b7037c23449d596122d1c1c68a44938b1d2c5c34899913227124e0c47514b925fe29584a90af5036e06d8064815b1cd439c84ab015925f6027892b805e423248fc5cf24fd244e017908b044d1c7e1ab871e9203081c10589bc91bf3f741808f3c91a304cc45148c382ce397a455c20f01820422451c74d28ad22860f794168033006400a800b047e41140324899a92604ec50448919cb2398c2178e4a911f4ebc861488da952499a444c1ef29a5221601e861c910327bc1018a4288131944204487f84420ad2436cff11f96400498b900290bb) (q (ReplayFast.packedGroup 6 0xfcc4918be30952129c9c9846708da105c291851703e2425427a43e98786042c65e85830afe11c41f083e312462f8c25385c9082a412a0f4c10b197a160c2bf8471077a07a41f4840b07c20f944918be30952129c1e780272726105c071904888170ef42c1857f07e6248c5f184a9094e0f3c26b9393241211b420b954a87e712b425089212ad10fa60f48d010b0a160c1ff83f1180e33b495d8cca87bf199459141e983d2340465e810b029a0ef423883f108ce276c234873907be07ec83b85830afe55845f643df8b0615fc44e89a307c212b4ab441e99a0232f4085814d08e2051c8b89212829b12fc1e8804918da33e428b81479896132c676410b997a16142c1857f08e22f3c48c891b028e05341ef81e9203a042a0f4c14d07e216142bf8cbd0b062f3c48c891b028e07a42c086d707d212b42e485f51996301c66b804f07b61fac3f9840b077210a4643860319f90fa629681f507e2141a0f4c14d0b0a15fc48d89190b062f3c65e81e917920f7e1e783f124a90f5e0c3802683d3053425f916d028e16142bf891b1232160c5e78cbd1a0211c41eb810b258207a2085c5830afe16145e7912d0bde042c5008aa3132e01ac60343d7829a0fc425f916d028e16142bf8583179e11c4283810b132e301c0798c2883d312bc25685170b921064013804918da33e20a6c1470afe161465e8d0108e2100c2ee81e917920534112ccbf098e1334676851719f105362c2857f1a0232f40a38471080617740f48bc907d234040a685850afe32f40a38471080617742c18bcf03d22f246368cf907ae12bcab8414d8b0a15fc0a38471080617742c18bcf197a0f5c2578d0103d2089400683df17ba52740a643df8b0a15fc1ef8bc8844b16142bf814708e2100c2ee8cbd1a0207a45e4822507d32f741efc66d163508962c1857f0b0a2f3c65e83d7095e246448d814708e2100c1f48027008a177425685c9092634040f48bc9293a29745cc85531b0218846088b1b15c608943348aa30be22f6a1ebc5850afe340465e814708e2100c2ee8583179e07a45e4891912361b5c29681f50a121a54ab641e98afe161448c891b0dae160c5e781df2406128427584f127822cec2978563026229745ee81e923462d3491782db163507a62c2857f0ac62f7448c891b0dae160c5e793c114ba04c42979203167612840ef904f0a3e07a420f85bf07ae003c58d82ed070e39d45a643d78b0a15fc48d89190b062f3c82385090d2a2c6c3328bda83d315fc2c2891912361b5c2c18bcf2782057e0069366828f16142bf891b1232160c5e78cbd07e6051c25084f100820fe492a41479a0232f41f985850afe246c48c8583179e15f45e483f902be051c2838505188e07d40f7815b2aa214b420c9094828f160c2bf8585179e32f42578bc91a020fcc48c857d24422cec0af814700fa01fc020803f132e28045518c6d069a33e428b9571291e2f74331866b17b643545ec8ca7194a30642419534828f340465e85850afe2f241f9815f0b062f3c9108b3b095a246c48c956f03ea411c500814707ae14ac20c85c90bd62f6c1a881e882bf16142bf891b12321b3c36b8bdd0bd655aa0a3c5830afe16145e7891b12322f24ab7904702be07ec0fa8d01197a0fcc2389221095a12bc28b957117ba198c3358bdb0bd617c42e489990106051c05b8b991b02180c05241478b0a15fc5008bc91a02160c52e81472aba04d48a18c39188230f400183deaae332f468085850afe159caae8b98aadf34042c1857f0b0a2f3c039956d97b619a458d43f38b0a15fc48d89190b062f3c1f9804324aa0f42ab5c66317b5495625094a324aa141c399869d03ea411c2e484190a5955a69c9846708da10540fd92350b914a1e9438508aa7754ec65f556783ee1184296555f8a0e14140fd873908d9535e427869529ad32f665e95498b0616045bc550d8ea2543265ec471197a55242c283e10b022d92aa4c5850b0255242d4872d0e5e557c28555498b0a16040f781f10a161ce4aa4555f83f655262368b64997b15fc2c0858517ae11c4aa49242988f557c65e84d3188d557e263955eaacb119c23487392ac707ec286556189062eb2aafc4cb1871482623384690e6a4822909c5250a4e1cd490951a3831a468aaaec57f0b0a297425f8a01184604d465c8c390856051c0228c1caab7267caacc48317c93c865d78bb10cc62e82669c4291989308e21c84c7087a10942698cdb18463104a5b8cd28e4f3c8423346d78da61b5c2e443d789a6134466141e98e4e077c0f4871d07ad555e06f846ca577013caa092bb07b542e62e890b8aaab26a433189a6aaa71ce422f850ca6d300349b455518bb61a642e44b9d973e198c5ce554f8cc62f72aa6c0470132031a001c5850b02000aaa5c0e7004d54e63a985a098db13446254c658c021722608cc1118ca31b4215953918bd54d601b95350fe20f221dcc5850b0202442fd83b8aa9316142c085830afe2fa41f08bd6aa8f16e431355458ea21682206c4431851000e3f587590fe61f6c2068003079154d62c285812a69550e2668cf8a5ef136c97b553d8b0215fca9e50b9898e0f2c85c95418b02160c3218498aa7f0264013553d8dc21562a9dc43b19f954e630093ccaa6f16142c085f7081554d6045840caa6700ec26483c7217254c62c085830232126aa97c123004d) (ReplayFast.packedGroup 6 0x14b485592dd07ae2d420a3c1e90b0a23cc23885830b0a042c0f483e9093e0f0c22f81ed0aaa1b5c2e481470aba12841ef840b172915563a8855f0b41051e23885830b0a042c0f483e9093e15f433e87530b42145c5a881470bfa1cfc34a8b62893f117c0f6849f0a1a157433e94d716c51436294872b0b41127e2af814e88bf16a42d1884f0dfa157433e43d788be19ac662418b83160f5a232c03f2a7d118e2bf858516cd11862df868288bf110c21d8c1c881b103467e43e98b0a15fc0f48b6687bf1b5c0a6852a83d307a41ef847107d10f7e2c184610afe248c492845f07be07a43978471175a2fb424189a301be4a12230c58308c22d5422f81e90ea21cac085847108c6157490a85a3082a07b4311852909ba102a231c1e90ea21d4c3f9446182160f7c0f487510ea611c422f872d083219f222fc1e90b02160c2bf847108be0fa45f4445f82160f7c0f4875108be1a9433f445f83d211840f4845f0e5e16042bf84712a162fe2230c5810ea62e0a22fc5810b0615fc5f4875317d50fae10985a287bf0facaa481e90216193c397872d08e20f841ef43eb8216193c0f4872f0e5611c422f83eb24fa14a49de81ed03ea11842aa846303d21cac085864f07d614a40fa872d0b0615fc2848bac88c707a4238872b0216193c1f5852903da168a230c4710b46042c33c85830afe128c5f88bad14da2c8c2ab839b075632da1f5c1e9021616fc2bf83eb0aba139c271856508c2294c4fe8b150266312a230c10b0dfa188ca9d445f88ce559c82443eb83d2042c37e872f0e5615f482f868487bf558c23641e9821611c423281e90c9e0f7c1f0956487bf042c0f4864f08ca15f4238951708be557a112c133163d07a6238846503d20f7c3f5857d0afe23f411243df87860f041df8726844b4e4c1ef95690dae172420a90490a1a1cfa0f4c22508ca1fac0f4810b0b0215fc2388be709b20f84aaf42258fd608942c0857f16fd089623287eb03d2042c2bf8471044a484c904864f094213fc49083eb093e41221f5c6311f8d089623287eb03d2042c2be857f044a07dc23184612a2e127c399852909422484331422588ca11c41f5873504490fae2be810b08ca254423883eb082a0f042e487eb03d215fc49f892092a3193c29481f52aa6545a49fc465021615f4250852903ea554ca8b846508e20fac20a83c10fd615fc47e85c892371b5c2e484150a55119623287eba34a1fac48d855d2a91246e3f581e90b062e845f2848321e2267a45dc64d0c9e4ef23f9c685021511ae0c686db07050fce67984c9198907a60f483f308cb160c2bf8b7a83d30fcc2c0858308e216848c190e716f20fcc2c1855f03d227ac1f9810b0e4607940ef871d0b0628fc32f846b07362c0a1f9c47107e607c40fd84650fe616a42c0857f17f21a5483b47f387e607ec25f810b0d4a472c83b47eb87e607c4a2d466b887a30b2232c3f308ca127c34a857d0216545c25f86810215198e1e084712ad1155667c8439088232fc8b68c288a1b1ccc27f9566893f07ec2be84710e7e0f84286852108cd11961f981fb0e721194285440b8816127a28cc95109062aaa24fccc308763412235c555241a45da205c439087e33121f5c63507d611b21f9c63908e208961f0846c829b0f046324147893e33742128cc48217051c08595030299051e0858cbd08e2102c2d0855d21ce1614331810b08e2102c2d481ef197a16842af90e7029a34042c2857d044a1a5403994d70a321cfc92883f1028e16145a841479a0232f40858471081616840a383f2844b11ac5ce84830cd5051e28b822522e2051a331cbcb1326120c5c9440b88e232f4085814d0e5a1064205858516c21614085875108162db42c28d0102161d4c205866316d519ae5f0866317bd127e214843b197111ae4ce8663133510662ae80ef03de168a205c471029a0fa6397872d2a110f7e2dd85bd07d655a20a6c10b0b0a160c1ef814d0e5e1d4c3a88bd317ee2fcc5d784830c2a10644d3414d88e2042c2c2858321ce127c0858cbd08e216842ae90e70b0605344cf95591741053608584710b5207c465e8d01029a0fa21f9cc2319a632e20a6c14d07e211a20f4c583135207a45d843df821632f468085850b0611c41f9840b0cc60f7c2d085a90abe07c45ea866b20910f7e680840b0cc60fcc0858cbd0b0a160c3a88bd517620f7c235866b829a0892205c471021632f42c2858308162f1c2ae85a30426127e5e8899509062e52205c3f3021632f42c1847108161574a86849f0b424eec2d1921503da07c410984150f76429c236866b121e461a335c5830cd6120c49391868cd7160c4d489a5127e18542ab8d04883311ac3dd8cfc8817160c5b743f38d4a042c65e8d010b0611c439785a121ce157c2ae8f212ab60f7e35286632aaa07a62418bf4821732f46808471021607a41ef83e9844a412a1efc1e9021632f468085830afe11c41f483f3077e0f841f283e312462f8c36b84eb09e2559c29785630aca04c45f88bad14da102c20a841708be172420c865d0d260f7c5f744198afe160c4918a0b02621c8c2be81e503be1c7416c8121245e009c5a7804505c62c8c59e866507360d24533929121aa53a2205c5830afe248c0ef91a320922d3c39c9393117648ba1f9c4712486042a1f4c1e9021632f42be85830afe11c41e183e90806))))) (q (q (q (ReplayFast.packedGroup 6 0x45fc8ef883a877f09b415843bd9206224c16988c7241a23d4317847d11e20efc47f8491041a1d341de8873121218542a581aa90e7483447a83c32086479447d88e10a6607721dec893041a23c4317847d00420ef400983c1115a031c2a68d810c2206aa1dfc8f1112623d4481802100260f041e1922f10e6452c45680c7077e23ec367855f0a490efe44980ab0c5e11f406983bf07820f0c20381771842201c453815102aa141c47c487391e223d44818909102e1d1430a88c511e2224c010801307820f0c45680c70aae02ac4398df711c2101c90948c59206185447a83c123ea231447d51f58ac247d2917c209114d4876012801b0042004c90ac40711d9483631c920ca427468c47d520d877e0f04074846ea41307d40f781d0a407403c7ec84c7203147d60c1921ca03f03a480f4e9786263a5a8f0d34720ca04a40a751d58cae12d28e5d3eb289546967c38ed9060a3ed28c3d0650a113a6e74d831317613a6e74d8e2105fa384274dc2fb062a3a6a669c26d19a545b638086f50e7d454622c9310a287194c25d51119f96401c2698e5e94c314cc2a6854514c1428e2a78207214544068808da7006e3ae2880c035007a378a860cecb086236aa85bc213109d2ab65ce8aac950f0d2454350ad8bfa17fc39f4c1d983a538c2208de6a0ef054c1a8925c997b175465e494d890611d44a6506ba7f600b45f843e787ce4046350949695572aac5844fc793920b5449a4f439ce238741808e2e9557259c16a8a82954f0c341828fba94370af48f0935e93bb441c9bc85c89387288c4e1813b13b927365558aa7139a4e8450d4f37a3c6083c100810f016e4112790c5fd0c06456a6efceb1052e377a76dd04b0fd53b1e2418475132d39d60e393ba9c7325849fe8aea9c6338c476084251d9d38c621d84291d7137ae90d87991bd530e64bb8c39151509ee13d863322b538a62178f7494f318e453c4deba09e0b1a6ddc7532305345e13882b29a172cc44f883491611342675e8edb09923872669c3ab0575331633a85c8997b00f465e4cc3964a12044b84cbda52e0f2a5c6cea305323e124c2ca99171a0b544c24cb9a436413a65bc2d5151d329e1cd8b48994b1cd41634ca39cde134c80d4c8784fe0322636c43d006e0f22632c6a506cd311e28b84f092ff25fc2bb408b811602c25f1c5bf17c530f60fd82ca98730b545ad4c2d9f0210ec7c84c2381be036420f44b1877e0f9c0ad850909621722608d3c301992fe66088bf8983b10e4a704c198576025c1594c11884a10c46fd4bf99fe210f46f9409ba6be026c1654bf7a5ce4f5416891008edf4f0ca7a45ad8baa328a135c037011202c43b787750f5e1f9413585ad07912fd638387ba97e71c1c3114bf181ba0b2a5f7c62f2915078e23a81e297db180c156938e97d7115440d84fa97cf185457e4be58d4242da5f1c27122111fae3f5915097a313645e8451d8c1214742104bdda61e1e3420e445d813a117420e4bd98a3a53c25eac24900b60b225e9c4491e7a110c1fd8f4697a3193c5e3c51709752f161808313062e38a25d8cbb105fe0c4479b4bb19c8e0be47184baf84720b2a5d3c175072a069a5d0c2651f012e7654d82d5130d2dee271942a96f328a49d78a3696df145c94d482585b63c8a401c58b23a914562a990e883bb101c3648179235e145441281dd100611525b6c1610d4241ac1a18b6584720d9a506c4c114192d8e10781d0846f013c12a85d700da4b2c11b4a0d8baa4cf24fbc0412a5d035e06b8a0d13fa11d450040d793ee035a28ac40f23ea14525a7c5bb0d0507861c781e0969b03a43299462967b1cd439e872f279242c259dcf8d1c712c8e5d390a1178923b647888ed004d0b76220843f1bd5046e08d82dc9547046c9784a6794ce42b47634a67885610f475c4a0b8c0210824f5c9e516520d2457e49a98bda17224d3c9a71b92373c2128dcc934f269c7b2842b1ec5269e21e9444934b36bc1448dba8cd710ec33548c984420a7c46449a391e621fa4cfce171e860bfc72a499d9246188a4a8cf691f12132471d493fa182110c21d8de6924b2494a678ff1086e37ea492d0051c0e10ac7fd49238b7217ca490c5bd0be523ce2e18622902f170431147f384424dea3f5d06320811ec60ac94750e4f1a5c19f466b878a21e421e84391c15198e7378fdb0992404230fc5f90c3d16c65268ba90a9e2e922cfc47f15c514362e993732965127e23f952c88bf3e4c7c484c709963da48b88e3a8833011c063440d881a16b42d587b104d51036114834b0f3a16c498e434ba5de08a20f0c34b05b61a3436381e110b250fa0f0c7c30f9a0782205cbfd030244440e8804523f10fa634a850487bf208440b43d78cee17220f4c6370e7d051e6858d1706023422085c3e9021611c40a38cbd03d215542d185a103da1d4c286864f09ba19f20f4c1e90b0a160c5b1810b028e0fa465e855d07a200340f4847107ae16a422f872d0e5616fc327841f250d0f5e0a3810b07d232f42ae83d10022003442883bd03d216142be81ed03de167c89683d7081a2d421ebc6d7262214b432792d30b921a542fe873e828f07a42c2858116ca11c41f4810b028e16ec22f81ef225a07a42c2858316c5051e0f485850b06051c5b1810b0c960fa423884190216192c327864d0b7e11c41f4855503d21614a6b850903ea) (ReplayFast.packedGroup 6 0x227a035c06b117a4a5439c923911a61e5494a873924724aac10f826700ce229492c85f112091fce068891c8f2b014c47e4793aa2a0e9a035c0d1143a1e4c0358495113e11ec48e406b84464a5439a8221043e0b140fb83870e7248e450e824b0022458c03582d51116221c44182db11263a52035c223113e23a446e88a900d6233a3c9ca1d00a624a416a889c80d70b6c0358d4a892b014c0688793092a22723c9c05301a2121423e89188d933a5475182f51c35125623c889687bf1b1c29f84072315034607486390fe5014e50e92950e5e014c06890c90ada23cc715828590fe2322068c21f003e37ac94a821f04420b140f8872f01a216920abc3df10e9034650e9295043e486c11082c501a207c439c923900a60a140fb873503f61cbc297822304420e1c2d4890b115e238c44a88d70b0a05d41028157121e10361fa850a82af088c110838711c60ec448685c7004613dc0ab91150f2614b4414887512210a1639785a5211a15a447989a31191014e110821f058a4a540f8872f143a3ef484685a500a615a41424053943a087c11092950e5e0b140f88fbd0b4a4234029855f050b23cc79a405380220f4450e821f04424a5439782c503e2171c6db8fbd0b4a4234011857909760a1414f887f1b02014c46542858b860884313870d0561014e2c0801107a2287410f921b04424a543978735058a07dc0f885c71b6e088c1c38fbd0b4a14bc8468739247207ec068862d0b7a11c428490c70d92201c24a8053080e236444b88e511620ecc0ab820502ea1e5443a4053843e08848808df11e363b247808fe5050a022412680530819201e84688b31136236c48a80ab040a055c40346c991ce22d449389170d92101c4394fbd8e5e4324110856d11e638ac79ac29f13461c6a715c221258e38aa759cfbd1d660c0479a4d6784a2359a568c18d15a13f1e31982cc9f1712fc1e889509e7b04d409c8a2a9e3f32e49fa4f1985c20e1a6fcc6390f3137de2ef826322450d3e01d85d1069d37ce00995069acb071c04c919c9a77133c2648f8a92b3121423f8958996f1fa44354c2186024a825e2c39516192ebe6ee8fb10336390a568c22304421b6c1c34a658a5a149c367857a92132dcc65b897a920f3f1c4f849038ba20f2a47fd19503ee457246ac2a91d251a3e34788d491f7152487448f98e6a1c4a47bc69706811d963b2878703410d4634683508b231d2c2c848f5a05e374a478c7330e2523b67ff8df91f9210dc6f6435186a24c92470c21321c5235624a8a6483bb14cc23981dc919b082c8b54595a2d21652463c20f0182500a45fc35306b22c2a456c0dd175d201e0bb84071842201a453c6970d7d224e12d824d1a7521c634b927a811b00f42ea842d25f6023240bc6bb0cfd1f5e12c82531cf51f1e2ea94688c531a5c19e461988a631b43f89302835306041bf40f98352081407c461786260c4473845c5985a3da21c9d25707263f0c21b8de687833c7c1e08fc3086a379a2e0cf6905e63cf22c9cf2906023e4a24fc6bb227d0f0e2648e5a872710bc1c9434b805e175c1a543c1885a111c6f943bd9d62096c6b24393889237ca193c4f10e1613b218fc5cd2859078ea0a824d15a107662ea8228804b1ccc39586be8043451c7ee8e710992404a00dc7330e21004e46681e3063e0f0c1e081d9234623ec45689090736483447a802500360084009890310e223b20ecc1e3063e22b4484839b07560c7c48488f1102e0764481431f92060c7c47d889311e20f041e1856311ee14bc8d188e103c622b41c988ff040e127c41990b50a2a233218fc1e3115a0e4c47f8537040e0c9c308920d11ea0c7c481862f03550e4e84183bc864f0ef484181e3115a483447a83bd01ba008400983c107860c9c46388f1019a02bc48186191bee101c45f88fb11f20204a494327804a006c010801311da23fc0f188ad0a9a081ca2b88e1241a23d42398593106642d4418881f235e23ec449856311ee43a446641e3877a083c0f180c1280610048c441e3877a0c9c48481e3118e483447a80dd0042170448186250c2e171411c93f517e246d439c87c706ea0cf41ad802c864f1704313920d077a23d447881e3118e037401089030c320e4c1d188bf047246d20f1c327118e483447a85c11206078c47886270c320e4e1e0949d11f6231c47884071f5a0f0414a8ece83c7240c19385c11212189490688f5118e185c1e083c30c520e4c47091a311f6078c4784629877a483447a80210b820f041e18fad0fae09f48ad8735261218a23ebd20d11ea009400d802100260f041e191a3242a23ea3e3c8c7004217041e083c30f8e3ad47d682810fae3c623e3c3c107860a541c98ecf0f8e23823ebc27d0f8f468c314d21d11f5171645f88c6864f231c45f88d5004217041e083c3064e09f48d183a311f623341de8909118e483447a820f01ba170448186250c2e17140e58109114e0d24132831c8b8b0f04a0688f0864f0ef446385c5004a456c39a8629064e06049b646298b82072c314829e864f0ef447083c10786456c39a930911f60374162822f0e5e0e2446a920d11ea23341d492250fa21f4c3e387d7064e241c5e2867b11ee23c429c91ae978b1704313870e97632f145d848c583e223128efc739058d45fe2178ff291f300842e087350da2231613e82c891270f041e1931890e7)) (q (ReplayFast.packedGroup 6 0x314a209c52f213a2cbc5db81970e6e1cc4389865f0e2a16242c6932b0b0e07cc0fc8413141a14440e88c8114d62e8c52a8c3514ad28362c585890b1a2eac5cb8b13176a11e450641978b1242740cb8b2e976f2cbc84e858913f62cbc046909d0b120e940cb4b2fa13a3122506c65f0cf630d45db49fb965e28e2407d33f137d156e5ae89e506ae2bf2288d33119b21444677453183fe07f40f981f919550a360f981f9203a4d5c0e7408da13a161c5ac808d213a1624597408da13a0234624909d0b12065e5af853516ad023636e89fb032e4274297858b0b12163429884bf18e20234967867b18d63304677803d0baa0f343f0882d0ab6144466c932d2696106c67f828d19110236297909d032e27ec2988c71028212fc36e87370e6216242c6870f0e264cac51081c507462bf499b82ef011a319c62b8c5b101e3182046ca0d060233dc663808d19c1283660b8c9b192e324c506851129f931c60a087370e621fa438787131a0631ac51083a315fa0bbc9ac4531a13a31242c48b530a622d5a629cc6b19823274677808d19b131262c38b589887055446649fba13a28e20cbd09d0a5e07cc0fc8197039e27ec51c4c3584160d5c9c349fb8a5e07e40f98197039e162484e8c350a6e31344fd8ba2986b313429781f903e6065c0e7909d0b0e294c5d1813313f930ce5dc8a590a6a29420cbcc4d213a065c6198c34977314dc2a78bb898674d0c67f8c6b1866327461dc2ff18d530d661a85890b1a4df261accef213a16242888b5693f704cc4fd4c3385322ad25d1d09d0b0e16249a741978b12163485f909d0b16065c57e8c33219a32bc80e8c3518762e8c670831718c130ee67b831718cd2e8e28884c5174530d62c48c4318924c5c61d4c3398e2314c6198301186931c69c18ca105fe31c2657c52f032e13ba52ac47914aa14dc5da4cada13a162484a8c3f987e1524a414c3f94a214c45264a218b7e189a0cbc62b0c221624297858b03e607e4384862703a216e42df860325fa493c25e90d90a5e07cc0fc81d10b12163485f909d1442065c61f8cad1992067495e41978a5e07cc0fc81d11902114c0cb4c81a13a161c2c4858d172e2e6429b8a4a832f313429781f303f207440cb909d0b0e16245d98a530a220674659419799de42742c4858d0a222ed45288b970c5e065c8f44a2183f214bc0f981d1213a310c6578c81033a0a0c510509da186427466c50c3885a33041fd90c2a13b4cb484e50c3884e339a859c00b25d942762c4858d217e33fc2258c2aa12b161c2c4909514c6294c29c8a6ea12b161c2c4935510ea2e92535d38114d52d3631c858d1699423e006908ea11b00fc8fe4ba1974235f224ec119099212722dec5bd02b6141a713c3171c4d411e34a86bea08b2f941b0503d8942141a030c061276140e62f585c89fff1d348b94fe5831a1b6c93e84b907053f1633c84a709d53ef66b581ce96c706041d18b629e6f4adc21086090e293a4675b83031d21039e07380269e6b37cc2094699818602ec485461f812e4dfa2dec50524421a64176428d851a173c3ef88450c3e1b7496840658b7a177c2ee8065004d187630e8eca9e371b3c3884f198e8a18549184f018aba16940f780ee9deb0e940ea49dd8092048c26f814a8d1f177c10f86b720be545c30585c88bc31784a7c415782ae1a3a009c01313b93b260098f36998b004c6624e9b8026544272cc013243d2f8e0098be293ef004c4fb49a9802626a21ebc01307ad119600984649237004c48d46d780261b5a715c0132aa1062e009818a9be3004ca7a4db78026544a6b5c01323c51a4e00986929a97004c8d44ceb802654aa674c01323d5283e0098a0e99cb004c8f3401980260062671c0132725334600992009977004c9d94cb180264a32641c0132079318e0099278988b004c9454c2180264272601c013220d2c8600991ec9253004c84a49278026467a48ec0132211245e00990e48e33004c38c48638026218a48ac01321b5244600990ce83af004c0eb490f802642ca486c0132089242e009904680eb004c03a40278026009a2e4c0130b9124168278bdd29a25472442ccff19ce330466c82990c7a221247ed3d301491dbe009807d0ede043a47dc01320be182c1eb477b857e0ad4a44413d861e211c3bd813c91d3191461048e7886e112477a48e5876a31b401b90fc8e8f053c1d54207840e1d1a471c20711f50236260808c8c33173430c48dd8742471a46dc3891d3519ae238866a91b310c4a9a48d78d9e3f1246ac03d25f1223e2e3888e822b082c08a48838b8e220a469c1851e31076601e81d880e3061c03848cf812e2352085c10b1889232e0858cba9193042c60148bd821633a245ac10b190522ce0858c629163042c67548af82163342454c10b19c522960858ce4913f004c029914e80131604004489d840e450244dc38d26351d1e3a38e588ff3171c3fc44098b76102244bc3c51ad51df601a877c912b52acaab4893840645da447c69b111d04562a2811491170e6ca61488784062c82394c5830e51220e34d90c290eb154ca28487381ce40e2414c78d28a9205e1ab9442900f171c40b47f381be41223cac75123991b160f78342892b1b0438a4257805e1b12068c10b1961014e10f822127ea014a035c2571cf5014e03580d100a61242035c79500d6287424a87f308f6) (q (ReplayFast.packedGroup 6 0x95c0cb85870b1210ec42f934d0fc20a8c4238c1b269207244ff8c308013085c0cb8087099200249a5932d237615c4635934d1916305461740098012340c0438119042e132401d8257032e023467d80890876109466f91570776064486e920e8113336410b8087099200ec1e387db0f721d6404883f904ae11c41e2819703fe33343ea8c7d043e37dc2ef8321023632743288013110a31aa043c3d90013095c10b8089010e10ec212857100121cc2044c2170ba200ec26983cb0fc2211c3f2877f0cbe08aa043c087042e174401d84d307961f6c3f387590b1a02441fc82890496095c0cb85890112002429a8c9526561cc40c987d5016231d411086030bbe1724320907b0d4a44da004c2170ba200ec26983cb0fc2211c3f2877f0fb61ee4144809100ce065c2c3858b0b1219145898117069e4e142cb821d20f619cc1d992f504061d0c004905d040e2fa2044c7590b1a02441fc828904ae162c2c482d9219a14d4664932b0e621f5463d8059172e32a412c8c66810f085c2e8803b09a60f2c3ed87e701220fe42c58589010e0224089821b0bf204f40c991bb265d064e12b84710b16162439892c303f2114c506413d842e174401d84d307961f8442387db0f720a241da81970c8a2c4c08b938520f619cc3cb8743046621ea089c087042e174401d84d307961f8442387e50efe1f6c3dc8197011a044c3228b13022e165c10e8673040620f2089c089042e174401d84d307961f8442387db0fce1d6404883f904ae065c058934b0e6217dc08986730b663334229836f000e0f72089c089010e085c2698197011a33ec3718bb50a6206440e58113101d022610b85d10076134c1e587e1108e1f943bf87db10160a240488067032e04643219067296644c409e849d20f6080c36f905c810f085c2e8803b09a60f2c3f287a7263e0224167808704321b7c0ca81928433085c2e8803b09a60f2c3f08847032e104c339419381220fe412b821718aa4d2c398861918b9021e10c82170ba200ec26983cb0fc2211c3f2877f0fb61ee41448257032e15f43228b13022e4e142cb8323043a19cc10183b30462064c8dc88e5010e1f4a0cac2170ba200ec26983cb0fca1dfc3ed880b0fc20a240488067032e046432190672262127483d813d032a4172167c089042e174401d84d307961f8442387e50efe1f6c3dc865f01220fe412b81970456333430c82cf1bee0c849ec8731269602c65018c848113085c2e8803b09a60f2c3ef88450fca1dd4144808920ea0a4c16a80b08ae3085c12b843d08764cb48dd8c2e87b3023467d8d0326d633ba1ddc257042e109421d85890b1a31bc9958c60859f31e49a58c72851331ac0cb82170f8e1e943f185d50076095c86f8c6d25ce0a2461784252376337a144c58d0b12023467d932b032e085c12b85ad25ce12fc2698425266a338212bc0910802339a115c21709a600ec09883c5032e023467d85870b12124c83394b309e215d210bccc107fe02420f9cbf7059e121a048c1ff03e608ac088822b182e33046738c0918d600bc0cb85890b1a024410b8c2b01e6095c66c934b265a107414f8cff010a02c43b8907884af03cc0488197011a33ec2c685711312340c22985d3294a4d6a10bc22b182e330410b83f11999085e1158c17198246ec66c8c6b1812339c048858d08a603dc4c44091805e085c0cb808d19f6262c2b893511a0633bc2e983bb0c8630d461580472376407466c84e50852313467f81192a42187c65a8c890bf6024441382890f3a095c3cb875707b24d6a61ac5890b1a110c2158cff2656336260bcce7181231ac0cb83c50baa100c1e9935b04a2529497380f3182e30aa115d37704560fec660422b81d6302463581970baa52949ad804f04b608aa60bc5890b1a10949be4bb7a122100a5daccb326863242589c5d1162527fe4ff94b2974716ec3404a03a68631fa298c08d140633ea0fec4e52841065e2988c9d176a31340908ba3011a33ec0e48bb7181231ac0fe9421165e421c25f84e519822e5c63e8251032d2ede5d18531011a33ec5da8c9d189a04840e48944976b2ed4681831718d50a96152844928bd065e0cb8cbc976b2e8c0468cfb0e1607f4298849f19392e8e6358ba3011a33ec5da84e7196a0c446264bb583fa1aec298923b19392e8e6818ba319692eae02c8b9697470c4c6354b9784c24c8252ac6bb06cd14c652a82f918d507f60fe853094ab30ec65a8a5518992cbe005921694ab023467d934918d60c04681473b84f20e120fec1fd165d0bc6020936483fb2e5c6358305068a1cec0fe82f1067e023467d8a550e1632d252ac651011a33ec34184e718990bc61788a54972f0c2c63542f1868a023467d90332692323c62b82f118b12cbe681830d18d52c4e181915888231f9c405841094d70954a134a578bba0fb252acc6b06163132506d0cd19912516020814492834f0c013480f807604fc87583c68e6f174c18094c08827190c322841318cd1cc62c58589192e433466a45358b16162464f90cd19e91446a3c91b10f8d104e9a18c56851b25144a08535128507e664b8c9908a632520cbd35d185502362c4909d165e0a34407808d032e1cdc5db87310a5e1c5439e81ff03e607e40e982ad05910a362c4858d0e6e2edc398852f032e1c54995871303e607e42098cad2242102c14681d126a6) (ReplayFast.packedGroup 6 0x2b5c4b28c1712e5312638281129413282472e4c3b9b22366c2178d92986b30d426784d11edd30d67b584d31f2d30ce2668e3c9863134c2688fd8985f1a7c34d85c8904b20941634c1fa176307a615c74f00a61acc0f48cc4984f18240894c258cea0eba610c1391cde0a6470e4c1f890205ea60dc299167e2bc425b8662982f49943e18859138a50025dacbb5170d30567c882991d49304e3a985a6981f0bfc7964c0999463f6a35cc6b30d72044a04dc09b058d2cc630185c892e725cc1698b3097ef1c341d74bb585a626024b6c21d037606bc4b64bb181d212425b2c6f70e06044a599c1f123a12c4e6c38a0d1f2129c68278d8094cb25dc1698b5a9437413c1c94a0d82ce39ba4ffc93505a627c24c5c22b066e121c2e44989a9a62a2a49cca650ae521167d089391f39210e7898f0b085a3c3241ec74f0e2120261248d6b121a02c2339c0171be1127698a82e7a9420b1a14ec1f7053707c40e84295838206d40584137852a3ac414d813700a609fc51086270c06247214dc295101104de4c48295101204dc143c27f03ff3c843134137826e0a544048eb0826f09fc14d80cb026e014c31594a114424fec9e1823d019201140ff82bd00250a0e0108af083ff1e34164849103ee07c42b681d0826f0a6c13f8137008e03249e1802d0be24fea09bc27f0536032c09b82e7052a0a1c141829d1dae3a2c69b8ec1012e0af407b81ff1c3e25dc21284391d9e3b9430690a9279a159476e84c915e10a1e13f829b019604dc14a8eaf1d6a0a1c21d8eac850f0a541738d2d04fe0a6c09b8eb5050e3a0415e81ff1c2a3abc07b8ead0b9a19cc74e826127fd04de494827f053652849e18137019209fc14d94a1059207c40fb878d25aa0a549e188e5107a0b9c0228eb105063a14693842501ee032c315898f217607442b6898c85cf262414e8283053600fc14a827f05ce040c4ff884485cf0a6c01f805304fe12743c1884301ba01dc5188027030a0b9a421c29b093a1e0c4c542e780a628c4165873507060b9c601449d93120a7414d829504fe28340408843093a3b82506c29b007e09fc9f3884294071b9c70d48438f1a210c09b49ff820600fc31580cb27ce452c4ccc78d0921262e01f8c8690870a6c01f85df04c617cc42194ed10b9262614a8eb0901f2d941b0429585320a544078fb883ff025c0ff81b900be085a4b6c163016124e67d0893892830484398493d85ce172239fc73f1f6924e67d8842d1f4d127604b8bed057e0374029803f02021dbc0c2849d121a04944cc911925c124de9218aa492671a4c0c9492d8e9e1afa407c80f1253180c13f8626922b1bec14448fb88de1242472c0470191221614485c8908b4f9c745483d9d5a0a0c741480f852a203a412c03f27cd208e1878eb6901f0a0478b480b859e0322404c29d1dc10a6e14d8dde8fbf048401347dd8fba1f7c499813b12591f7e09a813912711f7649b896d026624f23eac90f0e1d1f1e0c585288f73223c87d47b18dae14923cbc12502c51b9e185830f1db10a5e37386e5201903d638d82ca81170a5c07a80351a4a022a3bfc1250161022e01a808a8ef30f5c04647719d4a09347764763a14e108a3abced3200e0c047a3474b9d460934775425384a6096473c473f862e390a39ec3171f751cc611582ec88231824211413f8dae14aa019c119033600cc2088779027d1c667a183170ddb0bfc7a746df8dbe0c2c1798e2c8dbf38dc17f8f268d1f0bfc1858f28831306240c280268ce7059c12f90ca846308c49274219841e0862329cbb11d223852322c3491049190e715888c84ef09dc0c491bd059118c61ba90648bf7017c02d80b08bef07dc85e902d0c6211b22cfc4750b3d179e2e891608bc3139c95445b38082046a2d6c5ad0b6639ac2668e4c8b6713042618e548b5b394473945978e9651dc82d90768b1b0c5ca77458b883e107430485288b13218c3114587816235ac08d4061a11634ca004c00900c115f600491fc8aeb0024846457180121a3a29ac0090bc114c600488fa8a230024a93449d8012286a243c0092159104e004914287b300248b643c980123b220f4c00903d10eee00487b086df0024734434f8012548a191c00927490b3e00486ec8547002432942898012545a12bc0090ec508ce0049528846300249d4422d80124f22115c00923a50876004923e84330024925421780123082093c009024d081e0048928840300248a941ff8012415a0fcc0090bcd07ce0048b32832f002438c4195801243520c9c009122904f6004905e82370024828411780124132089c0090e7d02c60048200812335e46b484471a21023634986be811300240d69050810f29c4619400998d6002410b8257087a00dc0cb85d507921f943d38297045900260438c2b097e00240468cfb0b0e16249b88c4c810f021c04883f9011a33ec63580891046085c01e803f032e1cf42d6920f0fb61ee40588cc9049a31dc10f80591bee0c8408d8113192902c68dd80b119b1044e09089408163095c10b842518d600f490784530fba20240cb91f304fe022439e81ff059202440468cfb038e00fc12b8217032e41540758bf7090d02260048c4c810f304c12b82170122065c2c4858d0baa021c617932b184a0fe42128c1f0a224d34a3c84530fba20240f94087842e00f42ea808d19f600246078823184e)))) (q (q (ReplayFast.packedGroup 6 0xbf474c4d2d93de2c1c1a98a9497172e2c5ac855116e1349e12d8d7c9a4b35fc12d8ed49a232d7c2a78a389a170cfca5f890c8b2f165c10f833a9753009c63188fc94c3109c7f98dfd08623f32213c42714c1222e5d289f9149a222c5d44c5d898a31747eb4d039ab2096c7514cff856a0dd415d4cfba09e0ad267bcea3197a3d9267acf7d0856375a677c65b28de4192673c57b0aee146c2784ce1a97e352a09fc52d09ae04fa193c3a120ca0c9a65ac35716e917162e2887a8883209465a84411b91337e151850899b33a9465e8f6899ab37447b48f81087a21ea666ce9d04b6354a664c42f1ef124f6029893d07090a4e1498f04998f2d743328b5e998335542248d5c996b20947b54cb394862c1c1c68b44995f06144934ca794320e0264ac435012131de7d48fb9085e3e7a639d3ab1c8a3ac417f8f32983b30747029003087a3f62636c7171e3615ca49ec275127a0e0a5e2cbc515e530fe9d78ca69843242c2844a6984162792401d01510063f542d645478b1e29a42a34c1b89da049c59f45b1824e104a2a3c5b10a8e152452c4c178562413c1e04c158a9615345244a6194c2440c64a4917922e3fe243dcf6928be3a92083d2eb10f503fe08380ff01611a7634e811297ef527457448c191822b625becb7d05d12ed67788eaf04a2358a3a5c64f025d07ce10f8733185e07ca1bcc37905d50286050841c84a7094c3a54b139b0a096c76f47638ec6172257dc0b7017a009a44bc8971ad9287650e8d41049a34d23ebc7d70ee108661d7821907512be66ad825b1d492bde1ca8ac695eb0a243404aa98e6a1c52533c65106851e4e3c983ae94cb1c6455c424f84ba093c69f4a619f9a440c6f44a1985c60d7250bc2e71451280e299854d142d0e461c88a2893ff12e401049f395f22bd457d926f15ed27164868027016204a41a149a5804e4c440384983803a4c424bcca6712f23692213c441084e10e46f1453d917e2ecc5d2853d14a522fe5308c3e8cfb2aa42a08a1886b30a2433e434f869e48d42e44355917e0d641aa89f286b30d6458544a582b612921acc35913ad25e6533918e904b37847c1843d1ba512ce259814e8543045c09384f0851f368c4d2828f05423a2a153c90b121a2092149cef7085e3bfa148c293054e0a446dc42939bba0a4c78a496580a6009a494c60b0225233e6ed843720511b9e3738b78904b176c35146e7873a0e445a442e7872e0e64524428783962fda140c6a106c104de0808cae805b0a1c01693fe816b280c373830d1cc900b613f80b5005a098c41282e6805b09fc2f8802d050e04dc4ff882505920b1c0708261047225946da920b0501209649480b48b2f30bc19f42819e220a04030427983f6414c16540b584fe02d414393fa816b17c481b827f026e0a1c01693c3241609e4412859704c20b2c90d82c703e207ec09b88cf050e09fc4bc83f514ca413c97980cb281e4e9c864872d0a160fec143827f183602d24bcc287026e09fca0785a28b2f0a1c58989fe84f340dc13f8287005a3054130921b15ae2ed44ff89c50b2e04dc13f828700a6098416382cb03f609e41d381cb075253cc070920b1d2609941a28c2115e2239427a865f0dfe1aac63b8861080620e4238943684f309e41ba8973985e0d0a2cbc28712e651dc2cb8861107250dc07b897908f2260a412c2631049305681b827f005a0a1c60a882504cd3056143822f0472305a143c27f03fe0a1c81b44a5894a141a50ec25b04aa39f2143c27f03fe09fc09b8c15050e32cc6398a1d06ce1aec35a8cb50e6a300c9c683a718da0d74171865d296e1c6265ad15b119e0652659ca1d01ba083c05b81b3017a30960588c0f921a0d72258d3cb09624a4a5c6d4490aed28c636c86d52071262611690b085a301dc8cd4299921a0d8a143c0dd182a09fc0298137050e083c05b81cb038a06cc05e80b119662434165921b14623c7c9fa906b294226241ba94ed18da0b4442e8c0f171a0a641fd80b485a3342c168942e850f0a1c06e8c1504fe493c744827f026e233c65a8053059641ac39c872f1806309435f4cb58bbe0afc12485f318e20eba659c5df0bf62022356c7490d5932be07d811700e932b62e885d529323ba262bc3870daa315a655c2890cfd32a61ba90930b16183a651c4870c4d30561438c149943048c843480582ce201260ac5f104fe00b45f8823904c243ec60a4c9f885a3fea589c06105322c4a64ec2bf04cd326e5f88c998e721cbc35f4c978daa0e1a019ce371efe373c7ba80331f0532562128df4992724341b046db8db65102312d2d10c49288e16780cc813f04cc04f4a07854644524e1ca231386281a648c2e118c5323e64282cf031d322e10781ce99131ccc1bc8342990f18ac7444c498df23122642c10501fa02c2640cc2f022531fe16382c900b6319a339c0150ce531f67558e8f0606384a63dd099092131e690d849098ef044c3508c54981f3aa46078e3e98eb0afc11981f298e704dc13f83ae98e31d3c1194c6fa5fa421a636ca8305a22c22635c2bd0685319e0fc824898c30ccc08945bda12616f262ec4cf0b59200e2d684d3202919ce00586728d3b200c34e85c898b7153c51547199e861c64a538ee298b3134c7044935841624d262bc6d90b91315629a90c6941b28346c34c53827219b47384c4d824e445260bc9ff04fe) (ReplayFast.packedGroup 6 0xd4c1a389de80fb0ffc03e429f8c0a18240ca892284a700b424e40d5a11e2a6420f407d87f201f406a8b1d1dd503561fc807d053e035203ec07d034a0354300834500a617ac129449d84b2517a129ca9d0c4501f603e83f901aa094c58e829fa486254a129c07d07f23bac61c407d81aa180414f802d04a617f47c080d50eae427c3008c232216188c36e80530d261a9414f86bb207201f432089db093a3aec6d48ed90ba200dc337885512051276352802d053e12746f28fd1006a4a8447483171e764d94725449d8e9e1b74352802d0baa32f46ee824d0fc2211c3378e011e0e111c24e900a93b712fc0a491108eaf423c54c93108bfb0a7c7c0829f005a0354300825315fa035461c86bb06ba0a7c78f832d0ead094e1b385f3226e22e47b28ea30bb6094ca2f882507b2188a14fc3ff0bfa0fe414f89db163b3b9476e49db8bfa276c14fc0d5053e17f458e86010c4606943a780530d2640e433a86be963b1104a7387bb213e1c341588a99209d2c5e64c88b8961f194434145fd953217f2552c053207117f62fe8c3895430d4c4f24a9d8d262444496429f95320d9c14f90b710b9263e62384f4853f0d9c1ae869701aa423c14f87530b422a64755429fa11e263c06a829f15330fe492149db87f23baa14fd04f26220a7c15a8ec6931b1814613447b88f626324c7c367187253b44c2c3f9248621724b8c02712d70b941a147d98f321f624a9ccfb1be9104620893b50465252e968862291c3379421a8fc088f742ec4c7847b1735220e441848308ea25aa441c97108ee2c7228cc519090211fc4a94619953a2a8423e894a88f32c3c58b8479162917f6470885c893b1bd438683d918ea0ac438d446185fa0c4c74a4355964a11cc58e428588c2188a0d2c3551392069454c40d5893a23841ff80d483e70afc087c23318cd036613683aa81ab03646c08285093a035455283f927a637d44f29189056a0aec13683ab021e05245a98f3d1cae365c72d8e6f1cbe1864727410fa9020aec33d810f0bfa37cc0f945fd9bee0d7464d41f38d2e31c43bd8342821f26145d5832681b3036424e83f913b62a9403b807d0bd617f45f840d980a600b4552849d00b23c846fb85df03e603742e4810f00fa083c66a87350e360afc06c82b11752220c172807123321aec32e83ab0ff2048c3868719078214f472c4cd5893a177c7908053154a24cc31145fd8e5e1cd42fe92512942014c9fa9189180609bc1558911134a009c3898573130a02b25fcc05303252eae0208e7926c90e761ce8b0c954b0ffc24e83f913b644dc5d58aa529bd2eae89b802d06ce53ac66a49858242519224ec3ff07f2381c24e8f1500a630e46c08985109e17ac0f781f100e6004c2df8623122254342aa8b8d921212dc010449d893a3cb24a2cb8d09e112765d58f1b0bd6014c24e894517c624424a2c3f91e362eac2f58e071ef201049b0894501063c3464c8df0954b2a945fc8d789ef312740298aab17c640e434986230e9e1afc1ae92210e3227fc20489089e874c5448e4bab97563cb66c08c38975737dc78d85eb00a62aac5d586b71e0a24425d5d04b226a1c645d5885d01693c6e61c8985930a241c555836706ae269a78cccff05dd3c5e31884f09e2b381c9b0924d12893c4e1a989e89e1b1ad435d86bd06ba50ec782862328523c2e2b784ea9e0b1a5c2434969962e25a42428b14869f45d41a74efb9bf63fc421a90029d8f38e44ac8ec69b6740bc6e448e79df6239c6d94eff8af6494c2bb4ef78e9e1c4a778cfb11bfa06647304edd8e363b748ad4eeba7f63b9615a8edda48629c2766c74f01193b2639c8df08fb31f640894ebf8ea6124275ac71b22b515e62bc90cd09e13aae3cc851d02253a663c6910f203d3a4605882bd11ed3a3e2478c389d13490c8274bbb85aa26024c6c98d173211f45dd4ae195c2256456f415b8a1614140ad8bd09d0b16ec2f94e818982404a73ec4a70f6139e610782069ce7407c2484e6b980637c68478e071be139a694482b09cbb095c3134e599fb235ec76f4e519f9635ec7694e4d99c611b271fcc0305952a7e550894b090a2a7a714c6fb1945387e6178ce09c0f003c8924e0589ea13c42ae84bc8bd317a44144df5805a2b224ffc4bf13fd36b68f990c09b4f369c6d68ebf086a36926d6c42d086236b26d3cda71d72111c7664a6b9d4236842188e9e922707bc0e6408b8856022a47ec04d14d5036606c88fc8027014c00948c1805a244a213c471084d0b9e17388c083e71cb40f945898bfe16225dcc54d1771378e29f8f189bc3158c7e24ddfa52a3962204c5bf081131160298c44923b014c48e42d7805a0b5a1bcc65906f109de07082769bbb00f49074ddb88fa44e246ac02d11a901c636980709b9f01fc03c89648e4b1d24392440b8746102a1f3c3e72441095e2fe825699d3088c6744cd180a6334238dc02d0e35368e0e08da29b733da47bb84251f01368e0da85749b373e046e8842b1eed364e01f92ed010524fe49f8fdb1c0e10f48024d919b2210ec7144d919ef610947c2493d830a24f23b8cfd91fba1344727443f9fb63f2c21f8fd88b8b0d9443287710b8933563b88cd49af33af41268ef89ac713c427a8565097902d605a928e9a973ed47ce84d31c8535067b28e3709a63e1a3a5c6510e95027e101809e9a7f05d49194d358626)) (q (ReplayFast.packedGroup 6 0x3f4a4b4d4df1ca1194e40189688c87194c32148039006330a329c6531db20c5470d4d7b8372202a55fcb0b157e2abc0b789ce9af31b5c2964429887610a47cd4d519eca131c7bf4d3992be02ac5124d31a0de363a694cd5301e2371a66fc90f0e21247e027891e864704841914a07801e281a66acf871bae10f47b740f5805a03d2669c02d281133267ce8fa7085e3eca64dcd2309a6362262ccc591b2d30d66b680f11bcd30ce61a8e35186639024aac93112c6257c0b78954925324a49c7443f887e10e421d901697132c1c4f783571711112e2258c9b088e11247ca4c9b9baa11146e94c4d993631342228cc8801305040d68009004d326e7b68f95085a3dea254c4a92779325e7b292e71d4531d6386917a98cf19e42e44c5d818602ec6704c4d9ed610cc7b14c47859e031a225cf6d1ed6112c6e446298c520d1a47bc8f7068d30ee89685c91c56337a613cd5f062e347a611c2a30969230607b88c09837306c18682f71a51306e6a882f31a7130467928e9f06023dba12fcc9705520e0a12cc25904be34c25eac6db0aed2f1e0a08c82868f0d1ca174bab9b223db4a728f6497531c1c31544ff894213fc4234b9b8e1a168254fccbd1ea517f62fe8f2691c3238443c4531844214c228cc519153d14c6298896e971b0a2491e492195f2248412f8af896373a946bd8f68954f43fc9f44a99845a1722035c06b296121964328a7b985e0d02166c639059929962178ff8859b03a41664a618bbe2f52511cc2f0679277e81c89db8c0e182c09e49cd86263d5a4dfc3051c89093e016824e93270bcc1868f4e8bfb3e1c1808ea2849f093c53d434d8e36064a127c02d049d0d1e1a389d7069a2bb2127c5fd15f101ae127806a92df1adc358819305121a0a2a1c5431355248612c8d3280d701ac699491382520e12470caa71d620c2477148799d4a3d6c1898f92904b19bc17745fd956617f453d4441888220947b248758e7248da401c48308fe25ba3ebcce308cd1dbe9fc8b5e8e7f3d2c73682ff1dbd19ae7278e67098239b224ed27d0939194e18992b48c871cfc7574605a0ca035216ec8790cd60b72213c48325b10b7616e8fdf088637a203bc42714c201dc47045c588ea120c4c945b392ee11f45a8457d890e188a2bac8df1d7910ae7f183011e810f267068dc51b5d0eee43a8a628737062c050436388fe11d458d428f9b3a0a3a13dcfe106023cfa080c9d5196611fc0d540fb827604e44df40cd819a2bf206ac8db0ca503365af839b147102567cd8f9d0856376203ec6fb0dde320203bc4471bdd015e0fa891280ab014c04a807d00aa015c08080fb022e033202bc05500fa00fc54c808280ab035403e809508020ffc02a810101f60304066812700ae17ac35d94ed077637dc71f85bf0cee19d4488857b0fae2a3c54a89cd1516198c23f90c480af01f401f80950ede015408080fb00ee035413f840107fe3a142f991370d0218142ed89c50b89015606a805500fa00fc041805900ae1aec47b8aab1cd6241c33b864f13b63e2c484405580fa00fc04180551c0e035404a876f08020fe41ff89231d0a190c726827b0cfe1a047fe81c1083e527459f427b80fa3a1401f808300aa0ffc2be86811ffa06d40c18c1a81ab01f401f827b0202020c401807d007e09ec08080831c0e0fe41b181ef00e610041ff85b31212008488a84b70cae16fc7fe8101038203548c0427b812a01f41ff857504f6033408b866f024e0a84490427b80fa00fc0418a9907f20d8c03e803f0106015c039857d1c0e0ffc13d8ffd03062e3213dc07d007e020c1ff827a86c701f401f83630202020c1e4880383723ff21e4c07d06c604047038e8507fe0f244ef91151005277e03e803f020202543b783f91d9222321b1c07d012a1dbc01f857506c6045c0668a99004d0d8e1e4807d0aea02541ff8363019a19bc093892180421c64580436380fa0f242ba8e8507f20ffc1b18c4d100700844844363a4420d8c4ef476f8172423a1e4c07d007e0f240808083153201f401f810101060ffc2d9c4f503823ff21e4c07d012a0ffc01f857505420334041857d079206b47fe43c980fa00fc04a83ff0aea0a84066808304f713d46d18ffc819b01dc493409580a601f449083c900fa15d404a86bb100603341dd8df716490336200871b0edd025603e880300ee16cc2ba8401079202541ff803f019a4bf45118b2520a632643b740cd95f619bc0938021005a299204ac07d1242014c03e83c9012a17ac1eb8d9300ee15d401f8b9b04f603325cdc0b710122c9204ac80307922c941ff807d080200fc10f80590aea020c15080270ede0254a0f8c98924304046c943c9879241aa2bac1f701f615d21e4c07d0802248401f80591bee020c06e83c90e363042592c71b17e116ce07d81010b652c760df81b301612b96337922a8b67045c2d9805315f52a862398ae4953b38a43154a999ffa00fc0d681b90af9200e6c9807c8b5b200c2d684d118b92a1e3a987510d092826368822c91eb40bc47a8db3085a373203ec40100f9277e4838aab034a242409c8e3a93b70d4c54349659876282421b84491c91254e66982b490ab2a8457e4847931a106a3f0c11702951dfe9e685bf178d1d5e4f0866f82521dfa302c60509da049c4b24609931a1082302cbf30e0e4b422fec35313a112769de83aa868f) (q (ReplayFast.packedGroup 6 0x220431683f50d761a9423886dd0c2214bc3868d7f1c5a25a406d88bf1e3e0d0c13782e5004e00a41288df092d30afc15845f7a26e22e45f8407780ba231c03b42fba27a13d203bc07704c2017414dc2ad27e901de130805d00ee0aac9fa407780ba22842f785f104c2014c74d807717e21ce43d18a6706c101de13085ef00a63a6c02e810d07ea17c4125862100ed07ce640836080ef0ac465c80531142036c9f280eb04fe2fc4137873906c20c841a182e52852009c6bc80290ae612fc03b8cbd1df23efc11b8d6c80ef39ec76282371a65017602e91e500ed06d623685f70535017602e8077074a014c31083670d761af435a8df30bd640e477b81f3055a02ec06181c1036a080445f81b08403414c10041f380ee0e94029805d06ce37cc35d8ef70d7a45142f586b505620bec20181f3080601dc1d2856f0c42486c0bd847b80a60d748088a570016005c61f84b70c862df20f9c06303e50bee03b83a500a601741b38df30d763bdc1589397020312441fa901e80bb01dc08080c30176188402985ef1d3639442f882610806014c1b08c2f121a0d0c83282e50ca2410c0138a0b00ba0f9414a817b09d621b20d8c403096220a2080c62100ee014c2f78e9b1ca217c41308403074a0ac465c805304fe486c0bd8361185e404471a90c714f205741a186510f4606c4321896880ef01dc08082fb00a6188481c847b07420efa23dc6d107420ab465342fb86ce040603b83a104c209b48e282c480ef2a1431083670d7617ac03b82ad055e26642018ffd20de421c555878d08f605ec17d8b9720220ba203bca8506ce390c20180530c4240e46f986bb0c220404155870d18721e3423d8077130612b49954101880609fc77b82b10a5e330c638862d110230e431c82bf020205ec7168bb499874104555921b02f6330a721c49100a62a141b38df31c8618e46384e43950a0d72720c6ef0df608b46334cc38c86488c0de4a8584c22a1415782ab2556330c13080530bde3a6ca4f88bf1ca9330e0a4804b17892a1602985ef1d3618845428cc323f63904633840901a939069558a85198647ec15685ef0be209847208e431c9648ec5f28e559052100a725c7a3058d390e13088be9c831c1c45f86431a971e340bd4cc3a5562a142f780530c42330c6338d4b1c86390406a4d4ba556014c2f78a85198618846338e4b165e014c2f78e9b293e1884617826107b231e453c84029987014c2f78e9b04c205240258e431ca2352c0a48053145a190c1dd864f198539461308c789c8709843838c790c86352e90d817a950b17c4130827f0c220d1495588810ca62c2c54282ad23f6352c25f8e0d13aa32cc392947c9a9722040298621185e09845158d4b0ca622fc8014d4b8ca6184438383d9117e18b45808d4b1aff27540d58cb2950b22040298621185e17bc74d82b11afe2bf45428de1261e0f02542c6110a5e158c1ec930f0c5a04045424d7f8562194c10a8a2b0292012c6bf8c79145935fe0298621185e1c1c2b983d900a609bc160890d0162146c5bec02116010b0e28882c316f912ae48e84ab060528b67308d7f0fb928ae5158a2c8607227c16242fb85f6390c7da83031e61392e27590651b25392611d8026896b12d40104d638542358a720d06509e535fe6fe80f11afd38d686382ca91bf32f446f4e2d897e05248ff4e0d9d6247cc7cf4e078426500a700ce1d197a393a1b2c78d261e407a03ec07d06c937c65428a8a9bdb3f2421a8dec978f050c5e34def817636c606180269b5f421c688d1fb023a047c64248bf8f1a4fd424843bb917e36bc1dd4c15982a344260fcb0116860e3451e45e981e236c223dc5e91bdd0bf636587a3134a15ca17dc2fb1c5a0c547a442fb85f60bf4732417b88f6307c0bd4def923a16ec4144de99d36243c32e4de78ade3bd26f2d2d11bbb25cc1b04dd983ee37560f881cc978b477c5e24dc5a27e424c2784d67858e247416287390e6a227c090944e9ac3227c1644c3f8f42052c486812106852f1648e82c503f625ae4b5889e96f32f1461f8b78976b2ed46e24bc5978a2de25ffd033212613b24cbc0e308dd109e32d84ea82f7109c4cb847502f514364d9848317fd039e372850c81c7038c0734b2b865a1972546cafd14720e345a0425184a23ab41888eb684a32a341888eef04a23582546cd671de5280e65e8fca91f311fc4ea47a38e5e23e239bc7a30e6d19f6501867c91e31cb44784983a99a4caa4bcc4b5222a260ca3f490383f23a6a230ccbd16560c4648185d1248106f62308a8c836306f40d880b0812b25e404a8cbd06220c4c72a47a1801a1e8204ac979197a0252595cb2b1b61374e11685f29b9b014c48787129b93488c81f8659248d37167ce8cbd1d5d36ce48683428a732c8c29c4cc38d9e45540a78525121a062c4399310963f1b3c8ea45399d6e517c7d241578a72055a29ec53d2405218e4318ef6945b2c7c516854d162114f629e84cd198514f67408fdc877722fc1dd853c8caf4ca48c98656945736cc2a28549145536ce51785531629195e1c0837f0cae51ba6d7c53d0a72154c5374da98306149a69acd351d65368e39585a49b3b1884658807c965710c4768425784ae188a230c461165534d669a8ee705f23d426c9cd931b3a0bf474b4d9d9e9e0be47714d939f763ccc1808eb09b2319bc1764cc38986) (ReplayFast.packedGroup 6 0x188402990fb034a30bc1a0d205047209bc133834100fe2432120c2410681268671b8f871d4616347b246178cde0ba20a3c1470c2e507470e485b9b2e38242658e02833b216c0ce48db91b6120c23b8be091b72f0c23e8b9e90c716cc5ad4849909228e2426c863109a292231ac3e30c6a119a39ec17f0149190e19784868533491c88641479c8a1cf475840ad828e0a64321814700ba1c34056852587f654e2056c6430556352c292805d028e0fec321870d07420aac05689a109de419446d49a187a200343c693108a4b01741fd8525132f412c0bd452580ba051c31083fb0c861bdc38683a5055e02b429284ef0bd650a446dc5f111b514961e88043145a0eec51591270a4a33bc68e464380ba265c311860324a2190c05682b1008e266e9e182c9053a031a4cbc643028e18843a78dcd0b762a924b5c46702f5190e0a3896b0c46190c3a98f050be20d724b5c96900ba051c05680530c421a4c3218569230a407494f8d0705620f641f885f106ba0afc19082368c8701740a38969015a0fc42f88aab248605ec321496987f6017247dc62325be4b6c5f180e5002523a6171891c91b73474555447581c6338c824408b8ba6022a0a3c14706cd0d7e1af848308ee2f7a1afc9b508ea266a188c31116a5051e1308053028e17bc0298e9b0c4201741fd83f104c20ffc05688db079e54341b08c2f178a0d7c1568de704290d7e5e2826f121a25ac1af48db80ba0fec1f8826107fe02b41a2901d06c20c84683924311b6452c11bd3ad0fba389469182371cad236e0bd93ad17423fa411b8f0290c715042ab8b84909b14fc52047f98ea2243c9e8407780ee2eba100cb9d171d07ce73690190996403a056c05300ba45c405681f304020d9c1ae86970d7a15f41d28f348cab014c1f78251932e1242100c05d015a01248b8825107f61af435a9539042a0d740a29365023a047c1a1858904010946056836683e74d5c02e40ad80ba01241e885f10bde0984029865504a21c0c1d28e9b03e605149b280ac8cab094402489dd22e2014c3d186550c811ebe11d8c828e7f0fbc47d46c58282065a32ac1211bbd19064788de88c33168459985a28bcb400c80384c3200117163d1925080bb01742c3c26500a9143602992db0f761f5c0bd44b186ee0eaa059c447016503e605580f888f751c47df446d8a1a11fc24089b688c3038c236418b831635e221ac07f1b9e0f9e137830282c305842c343c78bca19521a7ca031da507ce31086f703e50bf6029906f08c90206040805485cb1d4487a427ba32e09b48de409589d60bec25e407d89b243ba02ec2e500ba452c03e4091987e0d8203ec05d0ea243c431080950122014c35d8b3d00f902460488ffd20de0abc156805d012a014c3a8862105fa37cc77b93d10abe24242f5827b06060b1402281f103f600842d484b707ea0d3a13dd3051c5a2aac95488da8123017404a80530ea2188436e827f05fa1a9435d90390c820f1c155870d06ba1694a7d81ed03e20b14196827b07ce12fca4682fb29aa051499580291872299c048896884f71d4438685a10b4a07b432086dd07ce12fca4682fb29aa051499580291d1e2aac6d3846104f610d41808dec886b36fc21a8f3887cf052438c8aaa878f0bf435a805d0ea202540298df30d764f4415881131dee157c31085eb0c720afc1e3840308f6078c30c894d152d0f1e17e86b500ba1d440298df30562044c15f81e300ba025402982fd1be61aec77b859d05621ad43a893d102260b04137855f0c4240e4547814900960084258836e85fb0d9c04ac05d0ea243c42f780531d3617c4130805d0ea2025438386510c960bf41b04095812a0abc2f78053121e01743a8871304fe188483793d12552157c2f8826104960f1c1b043118b8a0c444d043c787ce12dc0108381a73e3802188c477179502562f780531d3617c4130805d0ea218841b08c2f012a1c1c32882fda7ae0d0a04ac0530ea20bf45cd805305fa54340a487510c4230bc125827f056232e4188809486bf00644e2431187ce16a44ff86c4812b05245a9809516010bf63a886210bde243c6408c2f07ea0bf4155870d058a07c42d242fd8ea20ac438993d104de0b042ce81490032012c4e2400983720022172c29906ce0984128419d977e15045fd405d833a017412b42a18d7643b214cc6bd0d6a15f2128c053028d0676029826100ba051e5f1862280ef06740cf8d9480bb01744638251028e0abc156807700ba0a6435d87a310c60b1a14cc053017e02e489b85f3053217742ed80db0806041407e89c506bd094638086f5028e0abc029805d055a01dc1288381045a286474d42518e021bd43838053017e02e4156862101ba456c3c693f5045a004c39c9053036204141288de10542323a128c2af00a60bf4121835c828f01749f2937500ba4f9403b80eb0c4209fc2fb86bb0d7a1ad42f58bf900a640e41ae82511b9a0aac9fa832d0486051c006801d028a13d4172871914550b96589873f1505051e32086a50dba37e48938a79077612fc3fc802905ca02449a7814706223a0c6d2884d1d710c4612d8d4911d235ca0a3c311078e1f6c3d78e8d04b6051c1358d448123299c0488c95085a343a53ccb1305c9299e12d8da692d3362c1888d6e85cb0f04545425180ba01dc2fb8621021a17ac35a8bf900a640e432088a106ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x522599c6210bde319a589c0530a1a29d431086ef0df62c4c598ccc50d2607a2589ca750a1a1bec3778dd295c301140a54237892205ec570402994ea143402e87e90dde1884615870700a62c4c1b083211b3a08e480e83d107f60fc40ea8029008608da589c6ef0c4230ac1b34ae19f063d942608f7e9577373c1334a758a1a0a1453a80530a1a19dc60186230bfe04f253ac94b0a1928ae80e82b0928b1004133407980f207549048d6b017604bc6e7486f9cbe0d3c7e584c920011ff68319430833b28ac5834087833a021c5298a750a7e29ba375c9450af5151e2a38b8a889f113c37587fd10dd2ae62a58557145d20be5918f608a1b0324029882f0a1a18843a780ad154914362f585f125b6188c92889f30bfe02b455d85f115c217ac96d89f324a220bc55c83f10a1a17c405689b515552ae6158805d157201146b0814120dd2b8631185ff0bd64b6c4f992510be20fec02e8101157749ec3a9869718fd04063dd8100905f02b4029882f0c423b32417cabb105e17c401285eb25b64d5c3dd89f3056234c48c091290a7a2422417c053105e49ec2f8869711f52af652b8402905f20bc55dc5f115730c1c555482f905e15ea558c62112652a962f5877887c70f8c726409d813a3932299ca430a66290254fc70705092a1627192d294f33e3c6e884471ed1282e9b49165029e282a481c6790dde1bec4814a67860e4ccc7974231846242ca36ad1dd060d0bf67fe82fc833b2ee40ce425f8daa097a259c0531c7d0e661cc93ee830f061c25944a98aca12a2524c4e7285528960298be28fbf088c3ef49f384422cc21bbc3771951202610f8808934b171c4d2413f8dae04fa044c1ed0111271604c8f36931717bc2e44959860e4d9479749139c72210e73f895f08fa2b8a411c2cb013607dc88c43979ad6074a1c5c397071628da32ad40b03f649121ccc38b07322d222b6c1430282009a281c2ed12260baa03bc0771de114060e8817d030612f2240c54114490e4638d809a85e3140c05841bd8e360b1a0cbc48115c103260cb93fb0192065c4cd40c9832e03240de82f1144209847a142f1944218ac7979333207e0bc498a839122261cb40fa940a88eb0bb4175812922250e46a5086272a8e014c4c5864304cd0dae5798391156506f60cb8161828e266a0abc02d02ad03260cb862b0ada208c0dc804525e6052c43b8a210c3e2f04999944d038e1e8c02980c90caa11d40bd81bd133503262b68823008a065c30f944d144218ac4e281b9008a4bcc0a588770ca62f0499980c9012652740e387a32166014c4ac816109d60d8487d8afd1086202c280846f092227cc793836b1ead2566a4e92f312b127162b68823008a065c510862b0c3e51345e093331e5e06e402292f302960324049949d2166014c1b0816112b312f478548238ada065c41180d51335208e9798a210c56208c1774481938a25642408960938b257c2418aea933700b4559456d832e15b44cd802d1b262aca4cdca210c564ccc411d3151781055e5588abb156a2ae455e8157155d15b641183611046065c31581d50ada0c1c3298197005a2afa411c82306ce065c6ec889f847203d2411c19727f6065c98a92048f0b227c60182c88e6f33dc6a88f868dcb1e14121873919c1065e05689c525b61cdc41181970dca20bc73482ad008a02ec0d6878d2622266c9d38da90e564264951499b842216943979021178e4d5c894853d16011b960cb8309138a194c4cd8b0d1cd20ab43c684911f0e3d5c3728f8293371cdc41189c5105f071c73441979046271496d87371e5e4ccc090903f04da0ac492381970e663172411c9c525b64b7c39b83070612208c108882f055a030c5868a4928ba266a524c56b1602280e8508f92905f37640094823860e194c41782ad1cd10c260298a2c860f0c54501830710463852183c309060e38824e2c0ad14921cdc8f2805314ce2aac1a09223138a0ab40e380451ace065c11e81230c81271639b91e51492014c5338aab0682488c516827f056229e48b8935709be409c4e2864094f33a946e88f9315fa3da48f984cd08623e3c9cb8f7694cf2924029873723ca3cbc8ee933306823a12524c737149215b43d18ef5055a030c4cd4a4980a61cdc51688e10ca620bc15681d51bce37643808aab188a2c047c0845f092218e41514a2d834a0d0487d4a2b841a259a4dac9b5234a0c241868eae944f0fd423749cda26e3a1448e406ba26e01aa4dad1a5139a3a8a39bc737015a238455547f9953e3a7239bc053015a1cdc1a0c341240a484439987390c06320239bc7f9042a02b439b8f2f136a28643c680e904da185a50cc49102f602d24dad1fb077e477239bc7f90ca62c2c87d80ad0e6e20bc156826d1c763d6c6e889d7196606640b78a26905f09fc158878d25aa12447ba8e371d463c3c4178f868e6f43ec4da84bf049602b48fd82b104da488c73486dd1f2637447948ea5006a1cdc95c4a0386160c141868e46936b43ec05689b690f309bc7244539819a14e23fcc8790ff2267219dc33d067623fe39693d690f321e405687f90c46180c90248798ff243ec05692db00a6188c65d8603056241bc17688ff16f23d6a3fcc9b510f21fe24e2c5bb18890c567c98f5b062a38ea43cc0ad10f11fe655589b5015a014c4db88770ff207c431b9362936f05249f849b5815a) (ReplayFast.packedGroup 6 0xea457480531921269e563810d07f6012c13088a107ea036c2f889a700ba25c61b080dd17e212cca40873912e12ba638c899a938f271c27a4ac7958e2b6e1308b24958f098415493f491a70aa40608361075632241c388d30446249a55cc4331f8523465ad88d113c92a861aa9002839b083c8be81cc935f26bc9738ef9294a35b24d7cebd1cf626bc6994a7989ae0f4253ac20b13ad29ce1968d908f2f0d043cb4a6b8a9a1202519c4f5052a242c6b148ed817203041b0890d19ce32121c5c38b11da0daa516c0871f6d27ee57b8ad8931f263c98748a393f6228c51c89e502662bf250bc20f2805280e9e28b78939b26845f849c78e363122451ca3916b6228c4f249c19d0a1a024d3c05d10fd268639787350e21265e1ba861693231b443a88710930f1bc409e498198061ae21afd1cb04b60d7a473c8e7239621f41af4979a98a3aea1afcd1506bd20f6368883c928f32b48694063843e018c01349359ed634ec71e46df80a6243c77b42e7938229ca166c2e705990d8e36f8ab906c51b7e58c8c5b16291b262228c9e859b0b34559451f8dbe1b22050c51f014123b6563838d143d236e02e82b4919f37cc41e48238fae23b418991ca90071cb439991d909ce1c423ebc8cf138d0e2e1c5836a8e8f49f43a347b18ba624aa23ccd4f1a6e0c046c6436394661534593435588f20d8c1aa4441a5be1eec220448195d2120456f459f924e22822c7cadb0b3e2a8457545338b1e27ec2a685328efb249c084452b8a5608244c046b383f604bc071469f84ea0aca2dec1c523f514ae10689ee85230a44a3044bd9cee34bc1268d3c833337fc73181991f6511063d8808686bf35c46b484371a1d0d0691085bc86231c1c1884101888209940804333913e0d82080c4410be2110403c833304c217bc0808341247641121a0c62500a619e465d89f3058d040603c833306be1104080833300a601e4312867908061bec377826119760d021cec23924350cce18480c90e06014c22085ef121e098403c836100a61c6c6408603058d0b361ce8a16820301e41848101059a0d7c37786fb00f21acc25e42cd8612040403c867b059a21dc1b08627262a07c41998fc6859b0c2408080790e360b343838709088201e45ff8261104512f638d811286670ccc7144101888217c408084bd06c1040618480c90dee040418880790a56122451089790a7a2bc2080c309062201e4080848910ee0d8451081ed042213d40af931128f6025425ec3f524410406184831101920d8427582fb061201e424891b70e062884a508627262a12f4300949d02020e9a295c44106c208e463c420d841a24d228cd2f315c111b606580451af5110603c8e5c887b06bc0a2435f94421a021a0cc5505950c4638680c8859b124498a8e2906660b320f4c69f03d10c2603c862a82031b6c197909680f304042f88029008601e4381870d0556014c18483fb0b421e340bd8a2d1f010c2613f8029055e040412580430e1a01e41848a7910f5010e08085f11296010a045c4c51ecd010e014810111f61eec12582af00860c246e88ea51eee022c7c94043868200a408088fb0622010c12582af05563e048038ed3061a10f21a0c02911f60c441f887bb00860abc02983410882220c1af830919ea199446d8986888323ec02183091f0110f66fd8f1d1da61df41ff93ac862323ec184831104fe23ec080824b10f50c4647d804300520abc1558519087a0c2422089a719aa0c443c6855d120910f623688031322199421e4519a5b623ec0218101049600a4157827f0612268439b844125ee269a21ece09087a3f72188c5190f1a0c4228cd0a1161a19a45c84341a5b61eec3eb4043929600a44cb804306820fec15780530f420524a1081af139a122486492db26221cac29591290a7a28b447a8b52868327342448997008600a496d810107f62514029823b068240fc28c83ab21321cbc5e34519805212fc15586db265609fc014810104960abc0298a2d128e146443d49cd80520aac4cc4043808601724cbc8fb1296265c4e68053145a3e4c75283171c7527360298b01161a28b45014997805223ec1fd894b055613d44cc84890aba4cac25f810100a6251c38c83411b89251e01482af04fe014c57e8dad145a3da247dc62325a202b2427cbd5075514665358cbd1ede0c04792450d9b1235341808d3284b338246e183011b5506c62bf85830b0a2f3a080c0290556014c0d881010e121884381808d1399040602a802904b226741558101109e07c43a982c50c4649447828a6084b300a415781b1020209644ce85190c4649442ff813d275a401c7698f81061a251a12cc101036208dc3dd8996846f0964681410180a6267408087530c463c1447d41d78d76457a0d8c02900f2494431185ff06ce1ae405640798e1202b2021c7e9015900a6029850d14ea188437786fb00522cc45898b330d02245403c8a2b07a20afc021826680f3014c014850d14ea188437786fb16622c4c5168b330d02245431c864f04961c1c13f80790292452c248817b046e33da03cc0530052143453a86210dde1bec5988b13145a2ccc3408651223e193c125870704fe06c403f80791f162d220d8c0530052143453a86210dde1bec5988b13145a2ccc34085bb122a18e40eb8267057e0ac44db914b0176030c24881b09693307c3fc4b3da296)) (q (ReplayFast.packedGroup 6 0x104a237caf313622c12160c6cd23590946532901683a727a465a8b00833b014c34c8056830f01e404088c700f1019615e82b280530e9401480652972061c504819d074a00a40328717030e071c06094b92296051c3299111160106761d2802900ca1c5c0c381c70176030c060801b214a52e4029847107f60fd4446814722962c044ff8bfd03390736029874f0bda337a0c5ca27209101960328187874a00a415d4065874a014c03285f10052030c05d81cd23b2061c0e9818b1b660d82103d4bd286d062e1d28029039a47640c38c5d00ca17c4125827f031616fc33c88bb141242a487d8c4d10f5062e0c3805300ca17bc05d85f10b92062c8fb81411575062e1d28029039a47640c38c5d03a6014c03285ef121e1c543a080c10be2452c87d865f18e62c2c329818b0d56218441c8599160d074e0c3805300ca17bc3288a250b91061e1d2805300ca17bc01482b3030e194413885c8830f019413080bb074a00a40e691d90186342c15980530bde171406085f10496452c1388879057a1724633818714124c3c53490fb209231340bd9023192d0736032856f0be247dc1d28029056601942b380bb018603042f88053229629d431c8a69058205ec14a890d21f60d847c04029805206d604088c680530e940144065874a074c060802903a602ec06180c1039a0e94029914b145a01940e381b9035a17140da89230be617742378207095213848218bb721520942254c3a503a6019451681c70b8a06d44e0446f82822702032ca2d00a6019433a8c03036b014c6f9813c80cb0e940e681d30182030c51680bb00a6452c4918e85117217cc89b8a750bb6177490481b508021244032887303a2009c0f8846f21521b3c25489c0836b03041d2914b036a18d40bd86ea836b06d485546eb81860e9402980bb111a527455085010dd52a860f882ca80371cb400d4a2d945a0e941594a2d83a60e9438b81c7214a52e406081cd22964c3c5168a6989220fd41b24a2d9212412c0bd911087b301e415d41d3874a0aec51685f30bb622e41d2802907b202040e94a2d80a64c343108693039a01743a786bf0e9e014c377822d122106765838af3033a2c149c48b028ebf3e4c7b48f890ebe38ea0e6c3a5229629a4516856f039a030405d83fb00520fc4a5c85c509ba19ec8218923034a10842338a9982f63e020e6c56f074a379c27483ff0e2e073403c4a758dfa1bc41448a98839b0fec6689171039929a61d2805306ce1d3c35d83ff14d228249ab83fb1be60734014871094d30e94029856f1e6928b61fd83ff074a2824516807926ae0732516d30d1413030c1e844b5a90a12d24e6cea1085e3aa2032c1f702fa01924e3c053001e005c9798fbc935f1b44a3349a78b7247dc3ea401986c200641b3482b8e1e1b3436589a8879b20ac1e649718e721e8c71485c48ebf00ec2e8875e86b31c1c1ac4917a12649f491648fd9eaa3d647ae93171ea523b610f819291cf101c6ed48df8d2e481a469c5f1049d228e8d3886d80aa0432088c05502211656105859502d9022607e8089190921368a5941080470044011814a90930ff402e45c3a97e0cf432885c888472154545401f8b86007c21146298c520692401ca6916b11fbe02989328f27174c2ea8f6e84e70ad460c827307551bae276886c88673f3c7e084331f991a7e222917e8c8737447b494ff1eee10c47b48ea516364b9c13f824b049d190681a8f8e8b8b1cbc55445b5a18a40122a3c143039e011c276450d824e2f42272c55d09423c042d2873329211106089832f0a2100d601a822880df00bc03743638b9228249c7425f909a21220d1c2050156068a118d21b0c72318210cca2b00b902462f8809083a7083c9f281d2831729d458340918122098408683fb03160174a508bf08317024450b8261164a08640a4815f012204341fd8261068a062c15d8389056a09fc25f8947049603ac5f88deb04da1cbc1d588d70462472c65e88e68463228c5ac418b9c0e024610c804506c6014c13084e50c3622240c5825f18de08c431580b7038e15b4478809084bf014c02280c100ba4d948b889dd07e217bc2e283eb2aae19042208d351541062e27282190a1a1394130821906c617bc02280c1210e048c0298b2f26ca0acc65c818b0292222430d83610686097c396873310062de4873897f145914369f68c6e89cb014c10c804501fa04146d78089016202dc6494363843207146d781c518de0aa4157827f210e047408f8149097e2cbc8428389014e092c1b0836304c2234c1a1872d2266235c2728947069e151c286857511be23f473d4547961616d458343638426439ca54872b0fdd08662f88261164a08641b1853992d2043210cc3630432098415d8b2486c70d8c130829b16490d8e56d821904c2273410c94b50a720acc1308cb906c2222434f82b30182098412583630dd6190a1b1c94701d613d40a389af06c6245a29cc2190566122c82794b50d3e02fc060827f00a6092c47684f50a72151c48b469f84c20fec1f8888901b6222405f805312e1097e15980530d3e33a412f85c888d7446423585768c872fc413687390e6a26841a1897f05dd0866563810d0be20fd41fd89a704324f941b089c70c4e1c0c9f093150c861e4a4e3c36124422ba419789ff206e271c5664219934e2b1c08683fb009617c445083610432) (q (ReplayFast.packedGroup 6 0xaa424a83728a2730e46fa802914722d740408afd12b22d040ba8a8d13ca2d6c54580530a2648cc85a8833165628742ef871322b615c415182a90e2d1c4e39a86330e26331415787a292b3014c8cb826d07421b4431b863324e2447c13b8cc527ca2c4c05f835d12b1144e57e8c3913ca37d40148a3916b603745ae8053151a2d040ba92330f0e42d43e6881f10662c445ab92252136144c59482d90926463434b826905922cac31b863313f233146f44b2b8102228c70384711ffe2d624fccc391bea00a451c8afd16222d5c84d82d901ba2d7402989f905920acc39c87350c661c2c32e903896232d6c2af856316b22d4c3a688e293f328e44f28afd026609a4154918d1c8a2d5c2b1814893b306440a480fb1646498207dc191162227e407d89d8962304cc09a8b10964f0a8c8e14b218e0e2fcc92885ff027a252a34fc69f1fea10b48044b1b899a39c2589c0dd04da0b145908239017e01549f24af784da0b24162823b0e6a0efc657838495d70e844c8487996a62ddc30a8b7286ff09b41bf81f710f10c0e11d830295bb09b4159492992520afc8da4adb89ba04ba47cc38d12e911a647c8cb281c7038c2344ac789d21a1211ac04f0bae095411a4abb8382026428b92b314ea11742df8a32955303dc4b044d183e61344262901294bf1dc461884cf2031020e04080828953145c88284a8934b0a6c31544878b92243c243871492671944957477f89ae0f44006800f0efd17860e38d110bc124566888d8e91c3166c37e857a90770124974429b8e0e0a6a34fc43b0d3d1b662dd8e7c8a731d4429c452b86b60152106c20d0a55187e151861e850f0abc14343778db20dda3cdd13f1bc901ae125806a801301140044023804630fa369c6d313491e160298784872f014c1cb476f80a6337a021c62b091e010a390c76f15f91c4e66295048d4f19eca8245f784261574a7b458985760a8c15845398d9e4642239c561073e3f920d1c0d302ee101c0d187870ffe207c22a872110750b3615d82cc88371e6c353409d8842027420d42e785ce11fc2398a5e85474c5404082a304260ab4a01419f9eb600b47c78dd1033e287a155c09106b90a8e04082a30c06189c156810c8547180c31193150a720a8c04082bf055622e40488944855725a464c42a3810214e498a82ad11c200a4155809127ca099c2c485df13e6122c1fd81870bee413c1518701182d0a8e38982a312712386301822111c217ac49948e180aa23841b3806a91c30d9c98a82ab0a7223845414539810214e4301822125121bbc37d9315045a3a6c6628e85193a245229cd315055a14e2552c0dd0965240e1358df48bef07fc135c62100f20204135805d07f617dc80e810c8bef061c35d867900a6262c1b3426b8bee17c41258079010209fc2ad826b055e240a135c0790bee17c42ad8081049609fc13582ad120704341fd887a84d701e42fb85f10ab6188404094db131600a413580bf0172099c481814907a22a941838afc954b1c1c48a90f30c9e37e4546931911f9240e03c8903030d09ae04080eb04fe04349f283fb24e22a3413545f780f217dc310874f00a617ac34989110d7d2a8e06e8c449543057c3ef4a7996b61d145af4a75a566145c2df845d09764efc0934a6ba49a0f42532c07912c128b60ca824e944f092c02a4a23807e51322a7c6010a2e4f34882801d08261c043dd4481943e12045358adc81cb07ec19f80e48a87153c2a14a15838e1c5a160c6330581248e89b89231445284680e810094131aec1b049b1a2962fda49ecdb3068602fc450489586b62aaa25cc3410971044606e811090cb0e7c49e465b830237241bf443d81020fec25f802d12423362178c2f10225047e08f843c8c87357c1808d46870702041aac09106cd061e14d81ff030e0abc15687a322b5061e0ff80810a7207fc0c3829b01020d5432187a310ca1cac08693e509160fec275889529aa196c995838311ea26c244ac0531d36177c5f848658536190c3d1805303fe18846e687130b761b3c040810d11420fec61d80948c870d540ff8187053602041d0810d09160fec63a84eb02be4194988864286ab07fc0c38621053602041aa87030742043445083fb18ea0bec275814520ca00442cb84a3954a43ea1aac1ff0c420a6c04080530946373455285ef11420d52251c29b11e2014c0ff862101021d3c08688a107f613ac1aa85ef28524cea1aad13710c90a6e0ff829b09460d541fd870100a612fc13f8621154a44dc1258a0719b1128e37a870103f2014c1308dd31cba1ad474d805d06ba135c595435583fe1c34380829b0dea07e402985630ad202043108e9b154a44dc8d5810d0c36222415680b92226223c87d86d5094622541aa8f808947128c4144a07a1f608e40d2429b8102281c14d8e5d0102093a14dc6f50e02282414d80530c422a946e9429b810201741fd829a91f323e4546429b85360432504c081140f0244a5643ed8a120fb24ffd347060d26c65468f5a84d7371c784826b1ea507ae0f58a15142107ae09981ea91c74534471488d8942157493e4879a3de447a439ca7909ae281a408c71b1bbd179e26985e6900b1124408477386422a8a3a0c02d04b624aa12ec25d06162012375c7090c491a6601680f7125518d6131805480571dcc01545db8bf654622ccc6c7072a428a254c609003a) (ReplayFast.packedGroup 6 0x50cc03f4329865239c409989e486531b74663432380fe0c6c1368171232a0b1c0fb80e104720e1c84982b5233a41bc0638731260227840238361068a1d4c204802111150c6e47d80ad24a21ae20d0cb5f063606841d08277077e031c03f804700ba515a0d0c1a116810c6e5af81a102e22d0418cc3a10509068619481a105af0c8c59441a193ca2ca401ac171047204cc101855b0496014c0168b5d06d225dc16b93f517e21edc134826f0e721e7c19e838d02ea0db43e887d30f7e1e3c18d83190342199c01a436982e20e745a88585047204cc1c6836901da05440aa8b550d4252ea19ec2d9127a01ec6d943298cc2279416dc2db071a05d40b8824b040604cc0a9886906521f1419e87cf01da1c8c1b8432986522d7219ec2db071a05d43e487c50f1e1ef43e781a127320c647d5836c864705c41ad823920b201d403f428581ba014c57b407581ba014c902823915ca09bc5f880751939062e016818b1591082604090d6831706d403fc07f15f905ae03c82b280ff01fc0c58df480ff01fc4f5817107fe092c016887a80ff05ac39c8df502e248141fb807f193905ae6fa817100a605ac0cec239240e289434d898a82d737d40b5802916be06745948b4103c219845ae416b833a27ac0b5838913ca28e41d5897702662ca45a0815305b6226c0768b5d186e32343a78322833b37d413682c7033a062e0c58976833b098c0b8416b93ca37d40ce8a39026605ac10480cd11ba2a32104ce4523f60f620b5cdf512ee062c0b8873902d608e4902833d28160fdc1368159008227fa0b5c63913ca067451c81331bea25dc0c58067041227ac5a88b290b0a034c1d9815302d605d40bb8b41278a2d5a0cec4fd1bea00a44bb818b13ca05c40ce80410b9619cc2d98373178e0474090828506fe3c8c3938b4105b62ca22e5c1710e721cd4a2c8b4107ee2ca4911864487ef08e4902826f19c1067627e8df512ee062c4f280531c8a04e45a9819d0e5e18dc31c863310c631ec7ab855b061e0f5c7da419d9bea00a453c806713ca014c339861316b242242d993dd1eae2d5424883f7033a40f41b245b382e2156c46f89ea89fb37d40148a7902e2014c3908b5b04da46fc1bf827728b21e34902865b1bb2424c39986c10e6a2d444f58b2901860b1c3178c21045e1ca45aa427b8472099a0c5c17f1472062c8fd84fd071216cc13d8b410742191a2d9c17f031647ec27e838913ca28e4099817104da2d04133823913d62ca4911815305b6323407644fd82fe05c427e826d151a34a42ad89eb0d2e327490344fd80f20ada13dc9e5026605c43c6920516a227aca6c8b28831727940bf8a39026605c41338171047227ac71d417f80522d7c0bf8afd031613f45a9866d04f513f64f2813903162d4a13dc1711ce217c4342418b918e05fc014866104f613f43aa849128261e34074818b07f632ac4c744fd84f600a4330817f0ad613f22ccc3cf009513f61fd84fc84f705c42cc8239118e16cc4bb839f13d62bf40bf8aa7055209ec3c6924d02f516ce33088c702e2166411c89eb047608bc0bf802900a6184c2e586890e4209b45ad89e516ba2ca45ac878d0b661f2a344cd531eae03dc4bb4613842215ac89791db1b6207522e5c9eb15fa1d5424894130f1a09b439085111c651666133817082ff05c40bf8266850b156c2cc417f82e2231c0bf85cb047a08e40148afd050a0714330855b12ee1a1430946618be205c2323c30905690a1632382bd0cb60acc14286d48c8f0b248ca86d50a621a12309cb2327ed172e15f86330052231c311877b0b7a0aca0bfc171047208ec0298db7178e15b40a186c5237e2bf439a8639057e05fc39e89050aca14a49e092a512da1b522ccc685105d0f9e00e83e68afb331c57e45138756188c15d43738f5e377a13dc0b5255a147a0b8c51300aa093c02a83730d4a09ec0b8826d187222e48ad427b918e30e20b8c5cb04d21664238827b0afa144c1b986a500a62d6451c8b5b13ca2d040b8816f05b2248c59445cb8b3211c413d80550afa0dcc35280530f1a124406e88ab22b628e45ac94eb0e5e1cd431b86330b9609ac309852f0a921c3c6338b528c27234457e45cb86e61a94a75857d16b228e413d8b5f092a47045ad88ef13ca2d043928613040e191c8d990730cc21a243da45998b320dcc35294eb04f601542898ccd1515166661c886d00aa15f428982a90f1a2a2c42e823684f701541c48df50b9630e42cc861b04f5172e23880550afa172c308807904d603744558599232e12545ad8b59100618b40d545cb87120154159826d1872166606e88ab151915f661c8213091e0442299c02d15f221ea289cc6506e730e45ae94ed010203746fa88ab147227941018b5b0a66029c1b98b5f14f22d6424a857d16824924289457d93ca465c31c885d110e2bf2299c37316be020406e8df5115628e453c88a31c0e11c44018b59092a2d6c4f28513232e09b439c872f058a15f43bd4513881e20cc42990b510621f345468b410d8e05d43c4859920e649cc5d385cb21f2224c9e787b32539125660a8b5886e72d7461c80811bea00a45458b5b14722794101885515fa04cc4ac8a8d1682144c29783731146381c450847116b21d344718c430a662d4c5aa869501dd0dce0ba80dd0e9e014c05381a10f0e1f341b982c90c6e1c4a1b9c2690546)))) (q (q (ReplayFast.packedGroup 6 0x332a29dcc070062340485c94b719d9144e018803b1801142e0688d0119fa312c66b803b09a6142a263c10b1a02144c26384d319da52dc625451381a233f4452810b0206014c01f8d010a76312c01d90b90a1633b42898cd68a7700fc0e38d110289144e55d82fc8a170f9c3f89472821730a408588a4842315841088da3277913f62c2857f036212845e4410b81a233f41fd8cbf07ea332c01b841b0fb61d6420083f7180d03460688c290216427c68084b3197e174446c8cd689670fec452413f8e0218aa085c0d10216229409f860107de12ca268c2a322b512ce1fe85850afe01e4245848f114224640d88e2b0a1504fe0858d0101a222941fe85850b0215fc03c848b07de123c45093e512322f5c0d8912d1af204fc03984ad1d362f24aa78bda885b228c03c410b914a0344085842c88c710c466b442d8b0a16042bf80790102122c1fa848f114206c45e4903d17ad042e0688d01197e550c61484c7114a12fc01a843119ae153c67640d18216034403c43b98ea6411a068c4b301a21e34113c48f08c5034608580c1055e09fc2598d010afe22d445980d106260204464825b005e089c3ce87e7077222bc96a92b7091a4ca4659410b82164b54259878c8217134408585850afe123c245802d15c5042e31584d1050e22bc08588ca850f061c80e410b9a020a1c26684c709a622f445494b702150a1e25988b507721fd441687610fee1e9c680862b0dba5504454842d117a0a1ca5b80d1021600ec41388b2885b16042bf842d0ab11346259862b0987130c3c692d4898700b406585810afe26c2259c02d055a15fc56982ad290e2c9a08cd531023219c224ac7612a61106e2e692fe87ef16142c1864887cf10bca9b43bf805a096c11443b3891601e2128c6c915723f6a0ebc2511fb101a61a38727034900ae0eb86ff00d1001e18e8371154e0ecc1f880350056001c6ae8d5908863432015cea31b42110c75440079f2200bc2e787410452001c02787a51ee200ac6e543b3a9ce14ca1b9c04f0d310dc61fd94070a650db674f84491d510da60278804867b1c847b04329a58e0ad2192c56b22961a12191c93b11f2259a190c17312110c6e02e82ba844b28141128a62863302049f642e390d600d216fc44900690b6e08986cf108d0b5e3a29268850b1f840208045021105ce0b98285147a05249cf8b5305ae00b456681d316e62c044f4808105b60c64a5a8b4316e20e344fa42db83a62a3c1b38d1f04b6384a16bcb7516021a145bb86651ce10a1601681b5159905ce0b9820b805a2b320b9d4ed05ae11c45b98b710e9a27a41058b010102122c4638b5316c228f49cf854d0c5e54b44198837216a212c0b980a727ca076c5a1937510f218fa0edc38d1a7d05ce44381db16ee05cc14242d796e62dc43a680dd160227a48858a3d273e0204086861b16a6029c23f888703b62ddc142c17526ea2d0a12fc1f90b92300c307420384ce093a0f9c71b059103fe11e80fe83c331f40f086ed1ce107861808e26834332042f182bf18060b8c62b416789a207cc73884c31ccd05960b281670ec9062e040913481df03bc25094dc82ff19ac4a88167222d05e615f857082e308844ef4153899e2c6a09bc30d1ce103fea8d84b281f71b9c4fd8a1e80ff300c8ad407b826e0152034c9890de6075a01ac02d159200d4330818b02a6289401a802916be2d740348b290c4603fa034c03500522bf466389e516be2d743a1834500f607ec0a9921b16a2161451281b512ee23bc4758b5b0c46218c317807f16820ec4363806908362d54343918716d901ee0a9921b16a200d40da897700522d7c47788eb237e2d041d882cb10c6062c31683450cc22d7407d8b2913ca2bf4390857d00d2081c5aa8b5916da01ec24f90651f6a0fd492f40fb96ba03ec5af4153806a05c4130826302fd03fe03f8b4101f7078457e407b82e200d40c586a500f625dc5af873528b22d0436383b10c722d445ad872f0c5a23bc475838915fa15f40f08b290472027c6f589e5274e01a45ab8b5502f242645b68b5305b214ec4338370813f00341f3407f873e2b7203dc05301ba22ac8c4807b19ca21241b080ff2902243201ac0fb05ae03ec594807f063600d404f8a7902e20e7411c8bf10c5a054c3e78b5d07622d7c5a88b550d8e1614345884082a701fc0b8823927ea09a404f831b147246e40a9409f80fe05c404f823927ea09b45a0409f81f62ca201ac9e501f60c6c03f8171034200d45a0826d27ea08e451a8b3915de276438f809f166e223459a4035806a28e20c2c26905bd054e1918b18806b279407d8b29006a2bf207dc9e51472080c18d815306420a1403f817113d62bf409980fb2562061207dcafd16be28e45a083ab05b6496c07d825f0bee125207dc0fb29910616029826d232e4fd439a822f04760c9416c8387141e061449393e4850b01fc0b88389050a2a320d0c1a114710c6e18d8a3880ff28e403f831b8dba06860d08afc80ff01fc0b88261144a0ca457e831b0a260eac837878305d2467450480d4863728e413682c70e6a198418d4329947201fc0b8835b047228944f28afd019a04cc194826d194a0c6a194c513075641bc8438e448647068452c431b83421b74191807f02e20c6c1b0826d0472531c33f431b83421b74136807f06360cf416280e10652467415a433d82e2) (ReplayFast.packedGroup 6 0x55e1b090fb0879018e0a980c103fe018a06ad38f22b5018e031831902a602dc05e80fd00361c5c58e80c1041e0a14029890d0816185c574406380a6006c107840b0632054c07e80b7017a040c06080d5121a02c458e817d1ad625c48ec93471b66342c031824711da006206ac153017a030400d820f08160c6407e80b701aa1d3c33a8157036635ac8ec84870e2a24a412241578cea0c640a980fd041e006c060828502060744379898111a5035605e83d123ee2e8c1b090fb006a313485490ab205a22ec48d401b8632054c07e80b7017a040c060820f229606440e581c70ace15bc14a8053121624341b783fb01aa006c3ab8bfd18e6055a00dc6dd0556006c49690fb062a1d7a06ac2a30dea1c1c14c8a2108ea03540ab419b872600d20add10f05c5054e0408a168233360401a40d1838a2852057cf971d4e0c0479540a98ee2297c0a98e6c80a300b45694043805a2742002c25103ad000e45283f5199601441e98043000600144588403010200fc03c83090c3e130a002c00319fa010c00280a90c56130c2458226815301e41d98226800b0ab498a4003914a100402888a5000632fc2e684c7097e001406880a90a260f2c3ed875907ee301426c8c0a8153034427384e119e1000e0548c07000617341fb87590fb6215c222800519da010c67c8a7519ad02a60288cbe800716142c185cd085e0f9c00187e707b61f6ca29405181a20014021901d09ba33b2002c04301a2124c0028851114a33e43f48c4b07fa131424a8c06800b32fc02180d1000a132426088a51896178467c4005800a1f6c3ac8050800b16042c180a90936126400285af079502a6406875b00a30fdc4528401180d010e06888a500a202bc054859d023233b406888a5015202bc247853b008612cc6148c4b19fa1124a9941198a2e117428640af8086312c61484b305be33f467c80a901a2014430081b1219202bc2598c290b02160c223819b149a29440778a4e815f12cc05784cf19f102be0218c4a815316042bf81e5015229bc2c28bd7114a30a42458559176502a601a8c29015212cc22482b90b0a15fc08c8a01015e33f45fa80d0815f30a405784b30862010c6208135026647cc62f4119985212cc22482b901a2056c6148463096502a60f288a50b0a15fc52e80a90916250a054cc29096615fc0f28a530892161452e88b70b0629b415c8043114a00dc1e283b501a203ac054828f0a760f8428b8c5119e6333c1f98119009e100460642b9805a229415c848b03ca010c2598c290b0a15fc52e8b9914020d642238135189d0ae61ca81e5185215fc17880790b660ae4529439598520b7c2594359808612cc1e285850afe13f42768bc885e334e456f42b9808630a4628819b1a0907961ac81e5114a010c1ac80d103aa1c2415c82f086b303441ac8707096630a42c0857f072a2ecc21887bb19ad0e5606883590aca2a7a1acc0430afe0d642b28395174a27f4625813916290e56259857d18510d662598c290b0215fc2be8bb285e3010c25983c5185216142c0857f17ae0bc45cc844906b2145c2b2856717921eec1f98c5086b322942c2857f0b022f5c0c1804319161242178c57f0b0a12cc614846317310ae62458308851f12cc61480d1086211242238cdd0a76336a021c04300a312cc61484630069010e021805103cb16cc01a40ef89ca1cb407741df8a0a23fc2834051808603440ef84e100a222920efc0d1114a18040d8804303be193c88d929b0a42148c029869d08b61e64a509251001a00a450541df914a010c028c0510766427a0d8c6fb0c45014630089830c45010e45280430912010c06884b3185216042c1857f00a22eb45f4844902b710545f98cfc80a32294021845908b60f340688b6f09ce04c42598c290cbe077c38e857f02b60fa4396835919fa11244fe8b3712022ef2021c13100a203442738b6f008606c482783cd0cbe16140ef871d02b60fa432592d314920a3c15c8ac515ce24044e94043914a06c45ec80a103ca16742cd804308ba441417841e581a212cc61485850afe2e642248bf519f9010e06888a50142413c5ec8387096630a432f87230b0a07940ef871d0ac2157c0218cfd08922e4c5258b4b173e0e5437443cd81a22dbc1e690630363229461485850b02160c5e681b10ac2142a1e6c0d116de229422c925f096630a42c1857f0912122c5d6853b0af9014645284b3185203442c1857f20664d4c1e6856b16de01448fc800d083e1164244925f175a15f62248cfc883f028420f904f1266473a2b5c0d1114a40cc9a983cd23f20034328857d22361a842e5856b01a222948199353079a47e4006857d0b9612e48a885b30b0a15fc5cc45cb81a240cc32888a526a60f342be91b7223516ce2598c290892111c682457d8b02160c2bf927d0afa116424485b2879b03442c285810b0615fc27384e124fa418c1e68be88b67497c5f4457d8b0a16042c19063179915ae20f8a871319156605589aa81df1cac077453b8e0e0c22285c5850b06123c2448a5b172a02ac4ca44b3896632fa24ac3f70fda125467643cd89122f32085c079213d03462598cbf02163404aa180d1021633e2068cc6901a2340401e8cfd0ba20f32263c44500690f3622283cd2a79042e65f810b114a34042638c07006214ec625850b2172179c67687db0a2e1d6485f83f708b2)) (q (ReplayFast.packedGroup 6 0x1fa0e8c651154a037453941258ea2499a06bc2e70266035a035c0ff0ca21c2c384822300d64ab45ff8375040501ae00c812501fe19ec38586ff0e120744113824f074207948f081d721ea06940358a8b0cfa3e3a113c0ff0cf60d9a0e8c0ff0ca21c240e881e51546075a0e8c01926820744197920482cb0cbc19b8266824b1c2c07f87090102075c89d837517fe1944044891d066e050207fc6510d021c2c37f87090de6194411180ff0466050495682ed122e1a4c1ba801d17ba183a07fc71b0ca20e84177800f07a219441d082ef024a1c2c8f082eb288e1bfc38486f3044603fc1198141134e0cdc11e8165190a089c85487f2847b486c48282e281ff19441d082ef003a1c2c8f082eb0e12088c3408ce301fe0b8c113c65105de049400b82eb20ca418ca238165190a020455e420380fe075a0f4cfd928be3b7a0f2c3a126a60c9a0ebc65103ae0bac0f28141066e1bfc37982231902006451283a683cb19441118c0283af075c00783d103ca050432894470e16075c096814f05c200741d0837502ca0064111867b07f654340f484a51c560f841bb41e9878e1a8c2dc842108ce05ec145848120123fcc6fe8437159107961d0871a83af1944176837503ae194448e41d787420cdc0e8c71b0281073e2f8868082cb00640b283a10195059632880191ebd03fe37f86f3046633ac208408980a6300a00cc019005202249fd401b81120154014824f0112006c37d802906ba0d9c78286268113022407f8165039d022607f801b01121c243838029003207ec236829c81ff006c04487070e12409c07f81cf805207ca07fc01b01121c2438381d50dde1bec07f8651206607a44f940ff8112180c00d86ef0df600a40298bfd04fa03fc0898cb10f4103fe30187390c9603fc4f941658036022437d802900a62fb43018bfd0ca20d8a001c00302c9059e001929881db000c0764161800620fa0a0c6ff0de6044a044c01b02c219ec014802d2812006456b899b028202248a5820d0cbe2b4c4ab8ad513a2121440b938715862b3c831889f04722f948b3929b025a0b1c983829c82c3022400d816702c21bfc57a41618052059c00d91f702c205040ea829d03e64e3c91d8bfc82cf050404480290036014c3a78675135e059c36680ff121d059e00d8089027905860b0826102c20504044801b00a617bc4b78681247647dc57a83610c961bfc4b98023008a40c20b0c7a1259a00a400d814101120064029802d15e217bc0b0826707fe27dc4b794090c810586044802d0bde092c11c801b005200640298df712de502428c80068283022400d86f10dfa15bc05ec13d15e9026e8fb90a8811f1f7c685401b80360226014871a803700a405e808f0112006c9038239226623c41d1809a822f1d3c41540bd803617c408b80bd07460224014808f0032452c87d8161038a488c0a083f1063a3a640cb8abf092217f20b0d0fb017a0e8c014808f0032058417482eb003a271c2df88c482c3022401481e1133505062258034822f02f41d1802900361c0c5b2809b0a2208f408b90fb0032452c51086a30282056e2488153a62a1e320a0c0890032452ca80951f02f652747ba85fd005a050208bc5f1003502f6047801b00321c5c2f880c8811f02f408b904b0052023c0448019229605ec4da899a82832adc55a41178ace4e5c3c68904817b159c00c914b14d1023e044801b22960e941d181c903961c3438281c3011e11c44a285f1047243ec161831d03c22afa047c3a3074a486400c914b03920e940448a191335022600c914b0112045c1d283a302b6486404787050df205ec4cd871b08823472047c117074a054c0a080bd0112023c00d415b82a6045c1d28141017a022400d815b011f4e3404781f128660b2a047c1cf2866023a0adc117074a022400c914b0ace15bc38281c309222d341b283ef0505054e08b83a3074a02f400d9433072105060448019022e0e941d181cb0282024c0a9906502b6059c578415b91ca13ca0a9c141022e0e940448019229600b44cd80e9122652520a0c117074a02f4199801a822f0224014816081ab47241b040d1805a065a05ec01b00a600a42f686b50699022604480bd074a034415d40bd8112034400d8019229602f44d080d504c200d4163921b092229c206ac089017a45c438b40bd8112006c0e4938d04c202f402493570282377a05ec01b04c202240e4938d074603440ad82c681130224014931503e5022602980891b6e4d5a044c0190201018e15e8808803700a49fd80198632054c07e80b702060304107806301aa19ec00d81ad022e014c57d80090bf60064101401b80c6035433c867b0112006c18c815301fa02dc05e820f16c620940e8836106ce075c0588b1d02fa014c8ec8afb047e36ca0ebc06301aa19ec0e8836102a602dc05e815683a30c640a9806301aa19e400d867b0182040c12780fd016e02f4081820f29b60fec1fa843d21f613b4910890d163a140206ac08900360c640a980fd016e02f438b8b1d01aa040c155815780a6243206ac1530112006c38b83a3271a03040ab85bf01a9055e0a98319020603041278153016e022405e831901fa083c06880630206536c1fd8a328113018c0c3831902a603045108063003602dc05e8709153a427c33d8053293a0fec0ab82a70111055e10791db01822a740ab86a1167d) (q (ReplayFast.packedGroup 6 0x1964136838528b2058c0c890811c764e7c0fd81ef066a1d5c33782ed21262a04a5140c980be07bc0fd80b30cde0cd482980af03ea098c3ab82ed2126092c3cb83f12a1e17c41fa888901920dbc20480b5005a03dc4ae40c98cde0bb432c82e90eae03244cb81f2819303241c28217000d02ce09d80af03de098c0fd80b320a6042412585f10322001c37586250e0e00640cf4191849601e4003413ba0a653fa059d0530276078408e80b2827704ec829811d282d04ee829821f00be04ec6f79087282d04ee057824b00be414c0fd81ef02762b8441d9081210e085c25f802d03521fe400c83988277414ca0b40b383c2420479740af815e414c75240af86f6177c02f8249066a056482981fb03de087c02a80af016638ec17f80fb1a8e096c0c88def03d626e409d89ca832301546a381091b7a03c44a78139125d02ce2ef805500be09240ac905303f60524570828500321a140bc824f00f20ad2057c5df00aa0dec02f8249066a056482981fb03de3cbc0f086432102508401687e10292096c0578049032230443c98321099a4fdc0598dd686f7177c02f8249066a414ca7f81fb0bbe17cc0bc867706d70224164403b835e06ec0584039807600e41bd41df806a0e1c2b481df09da21dc0f7912d06d60f1c33d875101de540c1f0922109fe00121f0d0fb06c20ece22590bf1899077e43b81ef225a0daca86856907de13740ef4387aa1a15a48a580ef2a060f1c6d7815f006a107465b887703de54342b483c7226610321bbd0fb24c50dae02985690ea20f1c3ea40ef8aba03ba03ad42300e90c0e18b8d4285631d3c46b42af80f2427ca50846680cb202c03280b082c320740b041ff827e07fa11ec019029108b647a8034827f01e409f88f3070d04fe4b4813e836305642cf413f8c4201e4014826b01020ecc038813f055e1bdc3818709114206c41fd84f509d60bec116815f028a0ddc9888011094623d20d8c13f0e1201e4014807102920fec0548172827f01c409f82b100f104fe1fd81b100a6188403c82a300e204fc74d8cc50c9e4fd4503864102e506c60d880530c4201c41fd823c85631e8c268423d9c8213d20d8c05300f200a4151807103620c0c11e82b08607188401481491c8213aa11ec91509c2061a0d8c07905461fa414382b0827f06c4377822c80e304fc11e807107c20a6c0a440a585de01a2038cb21014a04fc1b582a307c20a6c51580710a9e00840b9407187c20dac0528053027e1c0437a82a3053608b474d823d078e15cc24583e700e20ac402987010dea0a8c1168e9b017202fc36983031d362c5c5588e8487c3014c09f838785464b6c03f40a58e1a1eec38683c7047a15dc2bd83e9027e02041b582af0b32268c1f083e7054625fc2968c63014a009c1f983870dca424a1f9c23d254d0fa62ff862287cf25a41b543e1855e4f921b5c13f01022ea41b580911cb90dae09f823d134a052409f823d20fa2ea41fd808111a60a8c1e389a50ae64ca4183836b23fe074c7ad43cf805a26ea11ec13f036a0f8209fc3c700f20c241889315027e08f434b869507ce00641e743e78802234a1e7c0790c4e1804a5083090dea288409f907d0922014c080873f22e221cc28181f712720f3c35943e1803218aa1edc7510e0e16821e3c3c721e201e498a83db0b4a07c40f943db878e43c403c8311079b17c407d43c78ea61d44315830925b62a8c4ce4153892201e40a9431186220c221dbc0470196031c03c8c18876b1b847d843ad805a18f455443a387ea14121cbc07901f50e562218034831f17cc35b818e872310ec01a437d813e37aa1bbd4290b2d0d7e30a803481f74fec02a8eb500a61c6c1bb8a2d0c1603ec518938e81f74fec02a824f06ee1ad438d8a2d164a3ad415e81ff00a6228c9ed83fb06fa0d7c51893fb164a3ad415e805527b607fc07d910f0fae00d21afd3fb1d6a07fc02a871b145a1ad459282bd27b6228c1fd837d005a177c85886d1221e00d4411835f14ed0df638d8e9306fa028c1d68c4905c50dde9fd8055049e2c942ef90b106a90dd66938ed2831f1ac44c68884824716fc09184db094e063c3b182e286df0dbc09b8c2686df34ac9dc8d18844f089c68c824d1a350da6538803486cb418487d436386ae2daa1acd0090dc6402a1a6d001200e132c72f4337841e476c0298afb03aa050c1cb43338e9e19ec6f981870e1d0c8e542870725b50c76691911d1b050c666aa8d5d1982355a0a7c529029e2d3c36b42858292083c1424315924e500a180d3df05c10bf66d9835c85e3289470f42e79c3a134c77142e182261b5c30442df876a0edc7df42c3939a3a7a15cd0a900090ab6222843b1da90a9e00c80ca853b413c159944c853300bca4d428f8186012a146c28d0a8626b429b89b2845708ac78c4137861604da145c69f08650a0e0028034848f3f4c2178ff6848b40dc1228dab1a663af47708ec501e20da2122d45f1ada3f6c61a8fbf0b9e013c3a0423f94460bf465c8328847b01e4651422784b6095470741e58712088c0f289d505aa0c8a111cadd27f5080e136899a83cb2a0c509838d1511074632881d10da2089a0e8c651047a07940e881ed00d6020411183850566080a111c65104461aec4c48681045a0d840b28c670c0e044a11ec74f204a2a92113d36f1549080e38d844083cb194411181d78546) (ReplayFast.packedGroup 6 0xcd41158e850e9e254c0d781bb1d2106a60838045056a09b4085812f0082004400783710c524d1c53d8b171879067e13882b48217042c0974191943600d2097c191025e0d820c8c12f0211062e4c98c1b01e217a417b8d9e825f17c4097417d8baa25f20a1cdeb033504be1ae812b868e004a085c04104f5041e07d85f101f604bc06e814300820124022800d020e08e444f826703e20144080887702fa00d46f583af0fad041e01680fb01ba2b5c085804300820d84083812a825f08f406e8af103162b5c4cd8049008a1a14315866901f6092c097418b831603ec0a4801906b61c6c0168049008a0034028899b24ea1d4c6dd80350c5650842b0894117ba12243eb91cb05f21e446e08bd31e89062e02080d682fb0e2416640e380a6038a0b1c5ed12dd056e21f85b482a726848cb413f85ba00d209dc5310d7d04a60168ad480a304a41a280dd01f600b413085f12436244c028807713362b5c3328207008504a638d8129058e486c06e9315054e124438d82c7006a32e4492412f9dc6406c70482a51fb9037607d871b115a0f341b080dc825b1854506412b805a2b0a094c26101f5049e048801282171d2456a4109a1f6004a03bc02d15b1019e0ea807700cd03fe32880ff0d05033e274823d158d0236035849e80e3014c380870701ba188404680dd0c4201c4040829b0e1a004c02980cf176e262c8d588a301721ee206ec08101af004c4698cd2819f0a8c51540b59376532a057d4090025022e4b2803480cf00b450f40138026356c200803280cb0abc0bd40338026356c01983ff1ed100ce0098d5b00663e440328eed00aa092c75288d50f3a1ea477680131ab64c8c1fc8f7280cb0204131839680670e447c0401380ce00cc490802d00ca004c0458f81078e07fc0a9408b80ca3da40168ea500ce24840ec87a50fc61754019847110ae32f421c8db91f1e18045f992b308bd0196033806480db1c6c4b540139ed23e4466c887b097e30b42178445002601b47bb40338066022c050c13f085900ce6e88f910066501c03385328117019c0508f9106e2022a050c0351ba2427c7bb8d9b07f63a1a045cf8111460eb2036cf8f14ea35944a8406580ca11c46ad83f11ee6013c752802f124203dc1b9806d0b56173c3b38f910eb20f7422884531eee042c96a810c80cb0fec7c0403387f60e547c040138102356c07583f503fe122c1fd8f731f223da4027803100263744a03841b100a1f941258775049e09fc962930b20da3c42009c3fb1ed207fc7c885cd0102356c1fa8f73009e0b7c24580eb006a11142178f8f1eee0284855904f217e32142fa8f110a2e02bc10d8f891dda095411a85d70f5a4b943d584970b6d001e752802d0026005ca8c824b197a3da4003800f006613741e84033801e0f44057800707e2005c1fd9243001e004c6fb821f09c6019409781ed0c3605f41cd85a320de05ec28f803280cb005ca8c85f10bbe087c3288129131644fc956890f00d61cea00ec02d19ed001e00b95190496004c003802d19b1001e00b95190be2092c6fb83f107f6490c016801d021a06440038aa712c20f1c4218954803b005ca8c8df707e20fec2f88013015e00740f08108803b38ec096801d09de27a40308109062e3e4a00ec129248638ec01a801d284a4fb408480d701690076007906f0622072c0e08064802712fc00e808b002604b480e8b3a8027022c00984bf2039004e00e8013011638ec0078f8d186604ac06781c120dd033e61981e1015e02c407482bd019e35044418034819f01c44058329188d022e045801d002612fc00b95190496177c6fb800f045e087c2e480cf0322001c3018db501ba04b41e88b3a81bb07845578b0b158251ac4e740cf802e17c4a8c408b8b7e004c00b9519049637dc0c88627000d007600984bf002e54646fb8e3b003a003c057821f0116064406785bf0e9605f40c4827d1b6a26ea067c017097e073ca8c408b802e546425f81cf002602bc007874b03da05f46234013802e546400e800f015e0374067813b0026022c14a907f019e049c009c5df01ba37dc05793e5021a1d2c0098370824f02bc00b9519019e04ec06e84bf1c76022c14a81270c9e31144dd412782762542045ce3b024e24d469d808a824f0374093864f041e311497e413b897e4afa067cdf70276056c067820f25f9056e6fb813b01ba12fc71d93db079d04ee0da84bf27e1033e06e8127019e0fec59d411d843e2aac31a877c815f177c02f813b049204740ac821f03de07ec31a877d015e2aaa09dc151045e02bc2f8823916162bb4346832b0f8621643568b08823b02bc4cd41099ab63a947b98f81009e2302064c0c9031602bc0fd81ef023a01140848aaa823b047402f90530192177c124833503f607bc0c5824f190618cc397821f0bbe092449187790fc1032608e9053043e092c131802d019201241f883fb111204ec0c88007154e1c6c30883c714ca24c44af846117de256a09dc26301920fec444821f023a017c024802707e2414c0f791710132168c0718a9881930324125811d20a600b457084bf19b103262f8802d04c6092c098905303f607bc0a881090322001c1e380c902b62a9a064c3c714ca24c44b1895f0e9223342ca8f69087221ea059cc99059102be10f81ef00be02bc13181fb016619bc82981f5066a032418a82e905da))))) (q (q (q (ReplayFast.packedGroup 6 0x100413d80a500b20154132815b0be217bc01f80cb20de10d201fd14b249a460c9dd872d0e5600fc04b80bb037900fe0e58685007e373c9f18ce110ca43ec11f8bab0479016601f805904c6020a0adc3c7014b020413d803f02b6187c0c380a50195061e0c3826302b600643118a250c55061e13e815b8c6a061c13d803f080209e404087c1006a0ffc142939b0652056a142c0992291061e142827b0102025c01f84010f8200d41ff805504ca014c6f5818721f62eaa142c5f100a90a0e15a81bc84f701542f88401006a0ffc040827b0622307213dc40104f509f6040839684f700d41ff893e84f310044c242438c66326431b83d6802b1a4432e400b801600541218ce084d718bc3a6922884af00348fc4219993a48120ffd3f308fe2e220f0c48322dd075e1458034836b12fc8b2853c80cb0fc41fd8071078e0192080c0710201067e0dc8034830f481413782f0821f0b1443a82c680e301c402ec10f00ba053e38482a080bb01c4040809104ae017414383fb1145017603880810122017472e410f80e20a8c0a786bb021e09849fa414f80e20204048825700e20204048810f0bd61b7c14d8e5d00e20a8c10c410f86ce01c60a7826b00e2043c13c819f030e06d400c8287054605241c583070cae16b458041b5829e09e484f810f04d601c40cf828703fe2114481419f829e09ac08780710df61bbc0cf89710179067e13580530cf2075a087c1ff114609ac087807103fe053c38481b503c20204151909f050e45e430d95152326067a087c26b029e043a135c62b029f134492884d1010207fc8d082a304f2186c88980b9017e01c4172826b0c4200a4029872f0f46176465d8c6712220f442f9864f111e05240a7837721f6271447e83bb13863e0c23f8cb284f307fc45141e183fe228c38481872831062e01d8b2e82d707840b5830d0315032610280ab0191095666484291f5a10947d141b9835a006409fc13f0372154410041b9864209542a58a95035a09e493b81b884f349dc0d24255955a04fe0d6813f01f506b60d68557142506b654d81ad152a284c2a0855315261b3c5478231034a06e61b38012835b153450941118022176a074c78d16cd02de47b81a480c709844b94045a3f60b72004c0e9001208e40e3804524ea0d82022c009037206b42fd80b700c6014c02281110ada2ec43f04111816e018c04b89988013002405b8c7900c5008e3bb8b088013018c1fd921b038e044402e81b90b4a1cac05b81c5008a0a749d381c703721694396914b24ea044405d8053008a0d840118db300120d04866849f09d504460318045016e51340e380190c56040e1fd8282816f03a40318053035a011405b8c85020602444868a0881d3018c02981ad008a04440748c0f190903a61b38063037206b40e3927509220444029804501d23092073d1f30979018e03181c5038e06e412a858701ce018c73a805304f20024921817a84f3006405d8097190e065a12ac2d1066d039e0e280e706ce0d7435d80fb018201ec44a4111817603ea073c261038a06e40e3806323b60444201883b09be039a088c02d049612fc1f8834e81cf039c03dd0071da60c4c7d740638372011413c807b0d6a01140dc825500a60b3c13d92cd06ba008c03181111422092407d427b8d6a47e42ef82fc84f307ec3f042558be201ee02292a3008a47e473a81c5038e0d9c03d80190d0a364c58086530bc901ee3d0805300f6024400c868481cf52bc7698faf1afa400c80385e5200200bc07342498566071415a423d96460cf211ac0270476377a118c569078e1a9a115c9930b2501fe029807e834711dc0d1421f8cf60ac210dc0790195085e01783be840f01ac89f403d807a0a620f5c621058107562e386d8839f12fc25a41c1808e29aa0dac709030d068e2a081a2835f0d1431441a98b760f8a0cfc5ad09e605ca0c5c2f7061e38420b5ce711e9e0bd40f0414d851205320a1c4892a1904fe02a88c6825f2cbc0068aa082470ffc46140c5812e031208ec3a9021f00641d341078ba6173c80640c98c2a0b5a052d32702d5028618589be811b19dc0b840418be2043a007c58907b100360838049001e0174007812f020e012402282bb056a00340d781c903760b8c65c801186620af4058400d801a041c0228952801b041c02282b5025e01040248011001a1d3c6f98233057e050a020c00f025e041c0208049008a004400680c904720e742f78a2500ba0c6c46d85c904da0234052895301420524633811d024613ac0488c810ad2504a052c107001e012402280c9025e236c11c831b00ba0724052408d820e003c0248045019204bc46d826d0636017411c8a2500221cac397827912e60234318813f07560724171849d261d04fe0838049008a0c6c00c870509d6052208ec6cf0df22f74171411383f631aa085c2cb066202c2064c367001d029665c82e2814304fc1d583690df21c141184033834a004a007c107008a02840838045056a0124097810b019209b415d813f0392254c1b487050df218e4089869b24360ce400780a50065032600580450082041c085800f033e06a40da82b5057a0afc0e081ef1142032408e8907034a0d4c2b8818b129107060228107033e06a409781b5067e1a6c0838045056a09b4085800f014a004a0dac10b020e011415a82bf04da0aec097800f2666) (ReplayFast.packedGroup 6 0x5d42a092330f0e1f3440f918d235e09a4074402b803201c41fd848f029205cc6048b07091e006406e80710102033c1aa874f18da024401582a9018d00ae00c848f00560204067807106aa1d3c63680dd074205cc0a48e71148622045a285150f0e1ffc3c58781170e18ec4f782ab07f611c49fa878d065a2d9c083842f1c2d041e22a81e702d9033e0a48e3b005700ac112405b8486456a026c005012101260268fcb005e033c02d87e900920ed47da40cf8dba0216038830880b73ecc3f48048809b45c47e54049852e0d62017cfcb02d20134017805f00b500be76983ff1afa00bc0248261000a2e5c4ee9519200e3d1c3b9900080933b4c1ff8d7d005e0124067824f2a3244dc13f80590d2e401404785cf010a09bc1148f1d0f3a17e498e40cf9da617c4067802d07fe35f41f88fe9009e401c3d880eb0b7a4eb2026cfcb02d207f4026819f2005013602683ff04cd01361ff800500ba0fc40168ed31e063fa46be8107009a0d2a0bdd539226d05a6513837482b700343ef400382d2000a0accddb244e43820a7c1e127e50536744892482770d8c57f413584da1b6a096cb011e262a3a07bc87f0bbe1dec0c940c781f621fc35a82b504de031c01a80f707f60e4a07bc0fb056a21fc35a826f018e036e4928034818f0df46fc85df032503160049086814b28a44de8357148d01be1fd840107ea001403780c50d6e1ac42f585f1049e01644908245056a0e4ca02813a80df10041fa800500de02940e38053018a1adc35885eb0be249d412780bb01820c0473940a5818a01bc00c8005080217c412780590182004c4908a97173a00d4096890680df0fec20083f5000a004c06286b10bd617c4127827f00b203dc490806f1ada361c65e8253088a10bc25f8d851aee2454052831c80df093c13f80591242004c6d7813504a607640dc87a50ed61f8c06380db063e01bc72b8fe704ba02947f5406f83b21e943b585d5197a004c02792c91cb6014c052806e826b3f6c7df891f1c9d03de0028401018a17c4127805907f63af47708035088a10bc76f8ecb27be026428e813c818b0014062801281b73fb49648e6c818f3fbc9648e6e80df12fc037927f02fe396c47093df01320b82062ca07000a25140d2407d86da3682031c2f31c5d012e0028012808b17b435b80050442276c3bc402b8d5204d409c8a2e804f19d40448192800b00b4022802b0d76161c031800f00fa0014247804b0bde2eda002c02b00ba018c159800f00fa30642c38045004e1aec06283f5091246748378035209e203c002859d06ce17bc02e82b300a6345c13685c9268e193c63980c71602383443b8b78818f078c18e86631a12091c2e782170f3a1e943d487e308f60c7c1e140c58b0e00ac02e8063001e01f420185dd00a61aec407921b1a2e172432786510c961ff41b0407d808a00ac01383fb10a20fac1db40638b0e011401386bb068a010c407806307f601f41f58851021901f61e28a1f0cbe06f456b8619018a1aac29784e3275a21844ae8813026a1352031c0fb0bde1aec4078587008a009c02e804b037a486c06581908097123c841848d21ce0fac109840311121cb403e82d107d90116028802b00a6009c02e800f183229541328261008a011c3f480c7029a0fec1f888890c36036c80e8adb124d01160228a5504c231e4022847114aa0984015800f00ba0acc01386bb068a197c0a68cb91b5e31cc58580350d56094443088390b222c1a022ca5504c20994125805d00560acc13f8053004e1aec022814d0c3632e402584bf069e00d4002825508d611a2025c88923ee3772022ca550bde0994125802b004e012c13f84bf069e017460c800f0566014c02285c904ea4674837934718e6194a022c27f097e0d3c02e80530c9e193432886790ca64e7463980f7165e139c022800d03d21f1c146404b94aa092c13f802b004e1aec91d86810292193c639865310dd00ae02586bb00c61bfc385814f0b4a0d8401581f1113d053e025805080c7012c01383ae80af003408d404b8d760d84103836704c2012c154810e8097017435d802706c2161c1b3826100960ad401a8cb910d60fec492404b90fe081c5bd870b1492012c33f82730c9636ca013c6bb00ba009c1928a5504ca098400c88070cfe44fc342864b09ce015c0e587550b3232ac38d82b506c209bc6d94057804e1aec52a80190d0a139c4038261064a0d843cd875502ba056402b8cab1bde1c6a013c6bb029e006433f864f25a21a14403820706c20d9c03181f503de05740ac8547004e13b49db83fb14d637bc02840278d76053c00c868506ce201c968820706c2018c0f7867f0c9e07d42a3815902ba009c0fd805d113e09bc124414f8d76014c1b3826100321e6c8188009241105360e8849e820300642b940ad82f642ac14540a589b229d2036c49100d9025e27a832080b7016c0c5408384662982032c3a123ad0176032808300ba02b402840838106016498a81f300b218ac3a891f081070fec080407982921f7471d406d82f6075a033c07100f21c6c03385f100e201e4312806500321bec0298b210bde05340658cd30459019e2f8807100f2189459083fb07b61fa4312801904360fc41fd909f0dd601b403340658d76053c080807100f20fec032894b06461c6c37d8019171a086c033405980e201e201fc08107fe)) (q (ReplayFast.packedGroup 6 0x21c2018005031e037c742943d017d021e0c78053000a0fc41fa85dd0196040c3c68829010e0e8409e809701c70c8401080a9a0ca1c6204bd50d064e217468e4087800a00d402a80cb04fe01740d48eff009e0c842ae8905112e021c12d8e3112f1021e54b815d0c2a3f2c44889790b1a4032027c05d1812013c30a8a96808f040c3c6804c802b011c5cb93c30f0a1cd400a913680a7015406f803500a6021c0838097008e0fc41fd80e32006057454b4097808e28741f883fb01c634940bd885c810f00140c7807480a700140c780530196037c074805d020e011c043938d1905021e1d59179010e14941b34053806a06b4027809680030004054402780a6009a0a7c001029d07a6000841883cf014c12141e580a628c2056c001015901e6000807883c7014c11a419d80a606720b1c05302c507860008ebe83bb00041db41db8002086a0ecc0010621075e00081e483a3000411141c780a6097a0d0c0530341045e02981168373014c4c541b580a6121a0d8c05312e50276029809c8313014c0c441a9800208020cfc0531b65065e000820c832b00042de41938002065a0c8c0011431063e00091fa831b014c633418b8002220a0c3c0011775060600088e482ff014c617417380021f720b8c0011ac905b6000919c82bb00044a641538002241a09ec0011555049e02989a8822b014c1eb410d80a61192083c0012a9904160298db682070004a9240fd80a637ca076c00115ad03ae000916e81d300047fe40df800241ba06ec053121d032e00080ca81a3000410a40cf8002259a060c001129102460008956810300044ba406d80a6172202dc00112f501360008490803f01b4000c0dd29da007c040810d0002083c06080d08003033c040804d01be02040f180cf06ba0cb407d805b01be0244000808106fe11a41de405b81f6016c154809100021e3442e40d18002020400f80d081bf024454a8a97000211fc54540dd819e00141c140d19112186c01693a30b1d033e00980cf084617c42ad40cf8122033c00085f11a5a11fc54b80811241033e0ff8000819b365c2218e6e818f344c2218d86817f445400f8e05092102e64f48b2d06922c02000c00101b900be0178e5e8163135c80e40a9878e01640684091803e0822038c26d073e06048df865b1ba901be099838d01d9013e01f802b04b6326c6b64031804212fc25c871880570b9c75e40018102000400f8d7c8003013c00f803500de00040158fcb010201c4075827f080600c44bc8edb0baa21f41494031803e020402784030bba01bc000805b005600c405c827f0a3a37e403f80910102007c1b381a5046e1cda048c06f003e020402784030bba000402d802b006202e428e8df900fe222405f827f032a08dc39b80910fd602da048c01f010222246fc819507ca1f7c034407f827a17ca018c01f0102186c02d80b9018202fc03881d70b16037c02981a91bf2063c0da84eb064100ae02d80c119410006037805b003e00d40278fcb006202e4038802b00020014868911107961f943d382171dae25e4156829f27990006015806f003e013c7e5808100e209fc11b807f21a2000203fc01f0102193c5db817100fd00ae037801f010200ac11b88c3139100064618000805701bc0278005004200aa037c0910496016c00f804f1f96030413f806f197a12fc0a44001803e03ac00093390eda386c76c87e50bcd0246040804d0496007c0278fcb01d609fc46180010ed21e7c0ec8ed2809f09fc037801f00e2401400f816901d6173c495804f07e23fa2037c01f1da5016e040801f0219015e058803b09620d0a015c4f10641007e1fd8071003e066c06e801f00e2122c67d401f81ba03f401582a9003e16fc1b5401f81ba00ac154801f01820eac07e810500ae0fec247808100b615dc2bd884f031a2b4464280c70812364202dc0dd00560aa400f80c1075601bc02d407589ea02a4190406f81ba02040c68ad10db63214063891680b742a4038810280570374060801f00e20fec247802b00de033402d8577057101be01a802b07f601c463b848b2155016e06e80c1003e280a015c0dd00e2345a00fc06f003e00ac06e90fb068a01d40d2402b803e0d143a788a7003e17c41a3401f89160374038802b209e0acc015904f01ba0fec04080910e9e007c155869705b64f7c46d401f81ba0e948278071136e087c00f805a812302041aa80dd074a10f44db402b806a01c404080e906aa0aac067802b00a6233c048852f0a8a0ccc19040918712006403880dd01221d3c0158471020e2c2457f8a2915e61d34317817503ba227458288d7273d041e015801900e20374048874f019e041c5b48b47148a27c40ed8787216a207c41991af022a2e0446b8320820f00ac238807101ba024400c848f11021d3ca9688311066207c85a810713ce26f44f18515235e05cc46b89ec820f11c42478019110200aca968831103e1d341c4807101ba02440408053018e1a5c3a783fb14fa28dc51d91af14821b3c46b950502924e7c4b28c43190a28fc28d83a281d3033c06e807107f602040148035205603a46d78e3b03d60c64161831704b62a0a074cf991ede10bc7be40cf8102049a015c02b0069031e0ae81b0805700ac0094091874220f2015c071005602041aa821f0032037404883a102a502462478cb3160e27bc5a28a4316fe) (q (ReplayFast.packedGroup 6 0xf4c93687c9103a4a044eb405f960e2c2c58480cf13ae0b540b78a8300be2bfa036c493094249ac581406995fa033c5848b0500022bfc47388011042214c034806d161a00b41ef8de315662bcc1c48203056d01b60678b0516122bf457f88e70ffe20c49c58b071002208485a84070002452c5148205015615040bb81a708de01b44cd4069819e2c145848afd15fe239c3ff883127162c1c40088210ff642d420380010906029c0348b0d229628a406582050a8205dc0d3846f00db0e2456e40698c2a14fc22640578d9e015c1188b0a80af000458486cf024a015c0a18afe80bf0e7457640578ac6275c0778b030d1605548a580cf01a611f4317887703da449c3a3840509262faa02ac04700a71d3c07e870e809f002c02380010399011e33d80470002013c2e281630015013e33a86b101120502023c6750112261a020c149009d0026004818e8037006c857403b8382041a01cc0eb00f10006042801900b2032c000803903b200d4313860107810006042801900720164000909f07f6076c01a81d91df500e62f8805901f5009e006814a804b30640ad40238022007e005803280230d9c005c0fb0016017400f80270076011c13780190d6a008c006800905760d74012811f0376055c082801100ad008e00f803b00ea002c02e8027008e010400c81a9004600e40e181b70222002c013805d003e00ec00c81a90082008c01c86b5007e03ec02e804704de0a3c1ae80251e2e067a023c0fb04920ca403a4041804e002c02e80fb073e0742011c13d00460e3c54482d50101009e0058005001603ec020805d056a009c02380d901f5009e00586b5008e007c01380750082017407d8c490c720ad402e80fb027a0e8403a836901c615a402640478082007c005831b01f50106005805d03ae002c0028027003e002c02e8031007347fc19084f1027a07443024027804e002c02e80fb0d6a00e490d878d04de05b4023403980161ad40028055001a007c02081ef01a214240a28149165e0bec52b80388083002c35a8040808f03dc4a94041801a017407d835d26ca046c0898086804f003422b402586ba054c09e80190352017407d832118a6003412b80090492052c089821d0575007e00580fb008e017400f8025064201041fd950c804b011c013800b004a04f40a9852b0d2e017407d84bf02720524113800518a6407407b81a8808f011c00f4027803e009c023c75307f6460a013c0270016017407d804192a600c40ee4027801604f40a9805d068a03ec00c945714262a24060806f02a2055454883f100e5007e01d802707e2007c54b800b004a2a543a68197027a054c02e834501f648845488c4328fa04c409988310e32051c50987cd05b20cb41c4839f0032486c54481a9030a014a01dc0050015009e1f883fb248621740b4402586ba002a00fc471126d005e17482eb002e4c4a005c0fb0016289400f80270e72176401285c3022a0d1c4db402780160b2c0fd80b70025007e00f80258016326416382cb03ee07c40fd8e910255007e00f80190016023458781af0025007e09e800b01f60b1c16281e703f6016419080b702a604e41248e3a801703ec2ef8059004a1adc35881790f1a0ad401d800b01760ca43ec9275008e054c058801e8017177c358802702f2002c1d581e500fe079c04480ff21ee07d49cf80691c7500ee01281790bbe1ac401386b7001603ec02c800d04920eac59781e50312546402086330341009607d805900760ad4012800d00be01b400b80ac80db177c047951902b6020a02fcc992785009601d813d0f1a00940c8405381f60ad400c81bf0652011c029403b81f6177c138806d001603ec15482bd057e09c4137813d0bbe016434887ef24f606a44a98153007605ac629832107aa1024987819107f6412a01dc00d007606ec02f8808801703ec02c813d03a23064159817914ce0c1c79786d50d22003400587de8163217409140838d2e0392012c753004a326404182c6815b32646b0408f858a0b246ba8739011d025e30a863e812704840624087856a00c4159404fa73e307c7224031802a00640e58009037e00c407d82a90f1a04f40278047000a014a023c78d03c2011a029c1a9006a304c42e93950a9604fc0c38b86809f0d9c018c04f002a00c4397872d036606fc0298361021608e408e81fb287206f2029c2a901a9013e35e8030808f43240264031802a00c406182a9006a072c00481bf00ba001413080470b4e1e3451280ad203a12ac277404784c200c415488bf25ae0052018c015039643240284015802a063c0658103006200f413085f1008e043c1b04047800a092c1d0906504fe00841938380807b005408183ab04c217c41b088e9021d00e62ce8402806307a404980150206098416240158206037c0748053000a00c40f480b1012600541624031810e00140298055031e00e409e84030062011c2b483208073040c3c681a9019601740028087006a014c02a818f04fe03a41c480a70806013c026832109e215744828097007a386401c80bf0c2a2a5c30e8005097a3b0c5cb8e17027902fe7748ec11d163b3ca0d85e6807b1a942018471006a00140d4804f0a5e017401e80bf152e32f430a8745089e3f8c36192a1062e394a05fc035000a06a402783210806096c05f92210af21d7409e40bfaa324a0c073409780aa) (ReplayFast.packedGroup 6 0x401d875100421afc254804b12ca156a025c01d0002157c01d914b0196037c5758365096d010601c805b003a006c1fd80010abe167401d875122961ccc39c80bd004216c4209845d01be022a01ec039003600741fd855f00761d440028021007a1ce435a8281184500f600e855f00360fec01c800500b600043a88041007a00d2020c3fb0e221b2c1fa81ce8073006c000805b006a00e41fd804100621aba020c039000200ec002914b1322010201ec031189201944b2403980b600ec71d81d30172011c4384033a29600ec01c801b091200742af803300ae38ec2ad80a500a6068c5c14033a29600ec01c801b091200742af805b1c76156c05280530346000c1ab89ec803b000400e804f00761d4438b871523b22e8c36581b4803b000401e801d101e00f400e8751007629fc1b383610b4a07bc019870f0d9606e2019ca7f00d606c200ec01b07f6012c009803b0ea200cc02383b9022e007409640338096004c01d875100aa00cc00e81d28067004c019946d21f50156009803300d60cec87d403380660154084405b8076452c9cf405791322c2a019c75127ae1d44019833f00d61c3c36686cb24f606e400d84890a720fec01a81a5076500ce34b82390065012e59e803b8ad200ec023804b068a43ec0d2805700d608e419d40578076011c02581a521f60d1443b81ef000215a409291d904820372025c04b007700042b487510e1e1b2c46b801b03be0fec04a401d8e1e2c7c2d6401b80025434aa2801d0076407400d80da807700d4a86803f002a00ec0e9801300ae00c49d6805a80af452c0a48147160100ee00a950d003a452c0a495450aaa00fc000803b1342015c0368013006205241a6885b018e01a4079817280af1dfc49280df20d212ea01dd50d003a1d448a595450aaa000401d877f0826037c492403baa1a452c0a4801500da004c00a83612a1a00743a885a903e2452c0a49545000200ec0a38719065e312201dc149069a062c824803b00d2015c4e1406d829e0d32034c0cd0699015e0a4834d090605cc066401d8ea216a40f8914b0002015c01a893f003a013c0188103016500768a58751000200fca86855500ae00d449f80df0292100c2ee801d18120084888802b232612dc21d899f2a06062a00ec01d0edd015eaa2800100360464aa286f10e16011ca868751229600fc00080cb017a00144e08c9d056500765b980310072074c2418237003901361e2807d058611140b88ea6806f00b40c9401b806e158c0238ba30dfa1c2c00d8069009a1bc43838005017a17cc02b8df9082e028c42e8291056e481497180b480af02646fc4037a61e1c2c38382b3008e01b48fb856f09c6139c25f85f500d2013438587070dba032c0168a1f032637ec7e58199006e112402b406d80d2013437886fd020219e40c68535013901a62af8569008e026c2af804d0dfa1c2c383930f0b5207c415b930f03e50136034806d24360132036c7070e16157c987806c80d31bf437881f900ca0a24385870700d2158c895806d88ba0acc0f940698dfa01940238af480cb116c882855f0099017e13b81e2802f33fc196801680af1734838885e807b011c01e40538276279a01ec00100a500562f8800a800701b4514803d1602000c58385491612017c31780cf08fa08140ac845115fa01340558dfb203a06ac2178fca800700f458080011612015c0018b0d0d0a42845f3901a800700f458080cf00da28a402f845100022c2423e80d315fa01a4055855305a6157c3ca8ab300ca0e2457989d7273e052407c83b102ea36640018015136d015e02f84510002015c58680470a7201a202bc03d00da0004584939f02922f9c737403d807a14bc067806d1452081402f8451161218bc23e8afd00d215742b18b07161a1d3420788371096025a01ec0cf00da28a402f845100022c2423e8afd00d202ac0378057161a0b4c2ab861501922acc8048e0b15e604f407480df278a04d48bc927d04da043401e909302ca4f7c32a406f80da28a40678afd00be11440348001161211f4583804d0a9a00b4804815915661854202813d161a07540f581b880db017c2288001019e2c2423e806f16020064586807500da49dc5838afd009a18542a5900880db017c2288b0b00d201d4039806f1602275c02f8b09019e426439593a7277a1014036881b1bb501d60378b0100be11442b2806880e7033c584805f08fa275c5839437106a2064135840500de2c042288069030601b4293406f819e2c2416a806f1606033c4eb8b0900be11f40398b070e9a50d41358831080a1ffc9c883d300ea5274586802d156601e4585835115da497c25684af278e0bbc5b640798be22a0a03ac05f08a201a2039c05f08a201a42b092750ac2452c58690a1097e1a1480c855115f901be0678b0900de0b4c559406f80e6452c586806f160a13dc25f847315e61b1c1d88b090e8a275c0aa805f0c5e0844249807502c213ea03ac06f160a01cc2b0868b24ea2c2a039c06f160a275c0678b0900be18bc23e8b070e9a09aca1a8405106252743ff8b0d27220b54039849309f2468c0b38af280e72a0c02f8b09019e2c1c4eb847d102a17c4585406f80be1144287806880bf2c24067805f09062bf202fc05f0be204f202fc05f15fe06941ce90fa80bf2c2c57f805f0912540c581813d073a486c9218aed045e)))) (q (q (ReplayFast.packedGroup 4 0x48400b800d1021005e09080c50635001e011800b0002000c01f8267047608e400b903313c202840034017803a1b540908025001a1c6c02f400b8016006491190932066005c0e281c900e213ac29e820a8033008c0058001007e005c00c81c5039208e41338021268a0a0a010c005024200842138026802f04bc005c00b000a008c005865100d6000401f82670cfe1a0c09386b10d6e01144c6920506f2071a005c00b006200ca005c03300ba000c005802d006e092c07d825b002e00fc1268303044d00de01b8cbc801700cc001805d128e0104023804304c2002c89b4047805a00fc61a887c80873bf418b8e22808300fc69083171ae500f6009830505e63cca01dc147000500de62c82a51811003e004800e802f017400b402f800a364a00fc003003e17c401b802f07fe00ec81d8012807708640ce401f806e007a01cc17f033d00de0028003006e00240188146806f0fec1f8802f00020ad4000814d006900be01c8037078a0fec01d800500063b4c803807b062e00ba01dc3ff01ad00e61fd80fb07e200b456a9243003601dc02183ff078a0244565847d0092230c13080f501c206049d64033802604dc001402180ba4ccc0498cfe803b0c1c001401b803600742ce884d007a008402380328043010402d803d1c7600e400e801b07f6) (ReplayFast.packedGroup 3 0x1400885ef04c2000c38c801d09e22894a14402f834a08e481d401da73e0072003c007009900ae003802a804f001c0304025800e3a7a00ec0071c3900660038ea8802f001c774400b800e21e477040078046000c00c80170016092c0018019003a019c0ca801f00260bcc01280071b860a947a64025800e1702005c0190016000a00ec003000e08aa00cc003000e00bc018805d003e001401680030496001c01f8019079211e4078801d02fa00d449f83f51fdd0076003842a8033000c00f8005000e00d400c844904b100660038574802f001c01e400b800e1a3c0318012800f007c00380050046001c00582610076)) (q (ReplayFast.packedGroup 2 0x16400c8025000e00d2005c00300120054013815304ce00bc00940098016003c0058009002a007c0e4800d06ce0d841308021013e289401c4009802a002c006801f00b20d9c130812f02be0d8401c8009056a18340cd400b803a0164008801f000a0e7c00180290056002c05484f0803b001401d4011803e) (q (ReplayFast.packedGroup 1 0x1c0018129000200240288005003601dc2f880ed0cca0d7c00b4009800e00b42f880ae800f00fc00480150006001c011802f04cd001e004800b003e) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31617 : (runProg 6 (evenMask 217) (s31617,get4 s31617 0) p31617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h87 h88 h90 h96 h100 h102 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s31617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R (R Z7818 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z5032 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5959,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2732 113),Z7021,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z3976 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1077 24),Z5206,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2045,Z6320,Z2045,Z2045⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z7191 u82 82),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z390,(R (R (R Z4542 u32 32) u96 96) u120 120),Z390,Z390⟩,⟨Z1297,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1297,Z1297⟩,⟨Z2230,(R (R Z6687 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3217,Z7371,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4855 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u95 95),(R (R (R Z5744 u32 32) u96 96) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6867,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,(R (R Z7668 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5079 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z6069,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2788,(R Z7052 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z238 65),(R Z4040 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,(R (R Z5282 u102 102) u120 120),Z1093,Z1093⟩,⟨Z2110,Z6448,Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R Z7230 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4658,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5569 u90 90) u120 120),Z1341,Z1341⟩,⟨Z2338,Z6738,Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,(R Z4886 u120 120),Z692,Z692⟩,⟨Z1535,(R Z5796 u102 102),Z1535,Z1535⟩,⟨(R Z2501 u108 108),(R Z6905 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3491,Z7693,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,(R (R Z5143 u32 32) u96 96),Z952,Z952⟩,⟨Z1939,Z6139,Z1939,Z1939⟩,⟨Z2912,Z7117,Z2912,Z2912⟩⟩,⟨⟨Z287,(R (R Z4269 u32 32) u96 96),Z287,Z287⟩,⟨(R u87 Z1171 87),(R (R Z5337 u90 90) u120 120),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2141,(R (R Z6552 u44 44) u108 108),Z2141,Z2141⟩,⟨Z3124,(R Z7255 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z492,Z4763,Z492,Z492⟩,⟨(R Z1392 u95 95),(R (R (R Z5654 u32 32) u96 96) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2357,Z6775,Z2357,Z2357⟩,⟨Z3264,Z7595,Z3264,Z3264⟩⟩,⟨⟨Z712,(R Z4917 u76 76),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5814 u102 102) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6963,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3569,Z7741,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1005 116),Z5173,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2016,(R Z6204 u82 82),Z2016,Z2016⟩,⟨Z2966,Z7154,Z2966,Z2966⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4472 u32 32) u96 96),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1273,(R (R Z5387 u102 102) u120 120),Z1273,Z1273⟩,⟨Z2172,Z6628,Z2172,Z2172⟩,⟨Z3194,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),(R Z4796 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5725 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2378,Z6829,Z2378,Z2378⟩,⟨Z3324,Z7642,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4988 u76 76) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1796 100),(R Z5836 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),Z6990,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7765,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7828,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z5040 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1891,(R (R Z6012 u44 44) u108 108),Z1891,Z1891⟩,⟨(R u113 Z2743 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4000,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,(R (R Z5247 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u100 Z2061 100),(R (R Z6332 u44 44) u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z3023 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4552 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1301,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R Z6714 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3221,Z7423,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),(R Z4868 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R Z5748 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6877 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,(R (R Z7673 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z887,(R (R (R Z5104 u32 32) u90 90) u96 96),Z887,Z887⟩,⟨Z1927,(R (R Z6083 u44 44) u108 108),Z1927,Z1927⟩,⟨(R (R Z2804 u102 102) u114 114),Z7096,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z251,(R (R Z4110 u76 76) u120 120),Z251,Z251⟩,⟨Z1110,Z5303,Z1110,Z1110⟩,⟨Z2116,Z6472,Z2116,Z2116⟩,⟨(R Z3094 u44 44),(R Z7236 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4710 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1364,Z1364⟩,⟨Z2344,(R Z6751 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,Z4893,Z696,Z696⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5801 u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2505 u108 108),(R Z6910 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3498,(R (R Z7707 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,(R (R Z5147 u32 32) u96 96),Z967,Z967⟩,⟨Z1943,Z6148,Z1943,Z1943⟩,⟨(R u49 Z2932 49),Z7129,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4278 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R Z5364 u32 32) u96 96) u102 102),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2145,Z6580,Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R Z7266 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4773 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1397,(R (R Z5662 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2361,Z6808,Z2361,Z2361⟩,⟨(R u63 Z3269 63),Z7617,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z716,(R (R (R Z4926 u32 32) u76 76) u96 96),Z716,Z716⟩,⟨(R Z1735 u36 36),Z5819,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6972,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3578,Z7747,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨Z1023,Z5177,Z1023,Z1023⟩,⟨Z2025,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2025,Z2025⟩,⟨Z2981,Z7159,Z2981,Z2981⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4502 u120 120),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1282 u90 90),Z5408,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2182,Z6639,Z2182,Z2182⟩,⟨Z3200,(R Z7292 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z582,(R (R Z4817 u90 90) u102 102),Z582,Z582⟩,⟨Z1447,(R (R (R Z5729 u32 32) u96 96) u120 120),Z1447,Z1447⟩,⟨Z2386,Z6840,Z2386,Z2386⟩,⟨Z3352,(R (R Z7647 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1800 100),Z5853,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),Z6997,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,(R (R Z7777 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R (R Z7835 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R Z5059 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1896,(R Z6035 u82 82),Z1896,Z1896⟩,⟨Z2753,(R Z7040 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4007 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,(R (R Z5262 u32 32) u96 96),Z1085,Z1085⟩,⟨(R (R Z2080 u102 102) u120 120),Z6408,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3045 127),(R Z7216 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4602 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1305,(R (R Z5552 u90 90) u102 102),Z1305,Z1305⟩,⟨Z2300,Z6723,Z2300,Z2300⟩,⟨Z3225,(R (R Z7429 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨Z671,(R Z4874 u102 102),Z671,Z671⟩,⟨Z1508,(R (R Z5752 u32 32) u96 96),Z1508,Z1508⟩,⟨(R Z2475 u44 44),Z6891,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3458,(R (R Z7680 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z925,(R (R Z5112 u90 90) u120 120),Z925,Z925⟩,⟨Z1931,Z6100,Z1931,Z1931⟩,⟨(R u127 Z2846 127),Z7106,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z270,Z4158,Z270,Z270⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5328 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2125,Z6507,Z2125,Z2125⟩,⟨(R u116 Z3099 116),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z459,(R Z4735 u76 76),Z459,Z459⟩,⟨Z1375,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1375,Z1375⟩,⟨Z2349,(R Z6757 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3251 127),Z7581,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,Z4899,Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5806 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6916 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3519,Z7714,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z973,(R Z5160 u102 102),Z973,Z973⟩,⟨Z1977,Z6163,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z7133,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R (R Z4412 u90 90) u120 120),Z300,Z300⟩,⟨(R u24 Z1195 24),(R (R Z5368 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2155,Z6603,Z2155,Z2155⟩,⟨(R u127 Z3154 127),(R Z7271 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,Z4780,Z512,Z512⟩,⟨Z1404,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1404,Z1404⟩,⟨Z2365,Z6817,Z2365,Z2365⟩,⟨(R u127 Z3293 127),Z7629,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z720,(R (R (R Z4941 u32 32) u76 76) u96 96),Z720,Z720⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5825 u120 120),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2549 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3593,Z7753,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3878,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u87 Z1053 87),Z5186,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2030,(R Z6232 u82 82),Z2030,Z2030⟩,⟨Z2989,(R (R Z7166 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1289,(R (R Z5518 u90 90) u120 120),Z1289,Z1289⟩,⟨(R Z2186 u108 108),Z6659,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3209,Z7346,Z3209,Z3209⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4823 u90 90) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1470,(R (R Z5734 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2395 u102 102),Z6846,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3375,Z7653,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5859,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7010,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3661,(R (R Z7798 u44 44) u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R (R Z7845 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5069,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1917,Z6055,Z1917,Z1917⟩,⟨Z2769,(R Z7045 u82 82),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1089 24),(R (R Z5266 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2104,Z6424,Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R Z7223 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4634,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1309,(R (R Z5558 u90 90) u102 102),Z1309,Z1309⟩,⟨Z2327,(R Z6731 u82 82),Z2327,Z2327⟩,⟨Z3229,Z7442,Z3229,Z3229⟩⟩,⟨⟨Z688,(R Z4880 u120 120),Z688,Z688⟩,⟨Z1518,(R Z5792 u102 102),Z1518,Z1518⟩,⟨(R Z2479 u44 44),Z6897,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3465,Z7687,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z948 87),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1935,Z6131,Z1935,Z1935⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7112,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z276,Z4190,Z276,Z276⟩,⟨(R Z1127 u82 82),(R Z5333 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2133,Z6539,Z2133,Z2133⟩,⟨Z3110,(R Z7249 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z475,(R Z4754 u90 90),Z475,Z475⟩,⟨Z1387,(R Z5623 u102 102),Z1387,Z1387⟩,⟨Z2353,(R Z6763 u82 82),Z2353,Z2353⟩,⟨(R u127 Z3257 127),Z7589,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,(R Z4904 u76 76),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5810 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6939,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,(R (R Z7725 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z981 24),(R Z5164 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2004,(R Z6192 u82 82),Z2004,Z2004⟩,⟨(R u113 Z2956 113),Z7145,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4438,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,(R (R Z5372 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2168,(R (R Z6612 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u127 Z3165 127),(R Z7277 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4790 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1414,Z1414⟩,⟨Z2369,Z6822,Z2369,Z2369⟩,⟨Z3318,Z7637,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1785,(R Z5832 u120 120),Z1785,Z1785⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6982,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3620,(R (R Z7759 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3882,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u87 Z1064 87),Z5195,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2038,Z6264,Z2038,Z2038⟩,⟨Z2997,(R Z7181 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z375,(R (R Z4532 u32 32) u96 96),Z375,Z375⟩,⟨Z1293,(R Z5527 u90 90),Z1293,Z1293⟩,⟨Z2203,(R (R Z6675 u44 44) u108 108),Z2203,Z2203⟩,⟨Z3213,(R (R Z7357 u44 44) u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4851 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R (R Z5738 u32 32) u96 96),Z1480,Z1480⟩,⟨(R Z2399 u102 102),Z6859,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3412,Z7663,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5022 u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5864,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2707 49),Z7015,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3671,(R (R Z7808 u44 44) u108 108),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R (R Z7823 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R (R Z5033 u76 76) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6003,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2733 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z188 u76 76),(R Z3994 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1078 24),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2046,Z6323,Z2046,Z2046⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z7192 u82 82),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z392,(R (R (R Z4544 u32 32) u96 96) u120 120),Z392,Z392⟩,⟨Z1298,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1298,Z1298⟩,⟨Z2235,(R (R Z6688 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3218,(R (R Z7378 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u95 95),(R (R Z5745 u32 32) u96 96),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6869 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,Z7669,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5081,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z6071,Z1923,Z1923⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z7058,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,Z5288,Z1094,Z1094⟩,⟨Z2112,Z6452,Z2112,Z2112⟩,⟨Z3068,(R Z7231 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),Z4678,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z5573 u90 90),Z1355,Z1355⟩,⟨Z2339,(R (R Z6743 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3239 63),Z7567,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z693,Z4890,Z693,Z693⟩,⟨Z1536,(R Z5797 u102 102),Z1536,Z1536⟩,⟨(R Z2502 u108 108),(R Z6906 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3493,Z7695,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z960 87),(R (R Z5144 u32 32) u96 96),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1940,Z6140,Z1940,Z1940⟩,⟨(R u49 Z2920 49),Z7121,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z290,(R (R Z4270 u32 32) u96 96),Z290,Z290⟩,⟨(R u87 Z1174 87),(R (R Z5341 u32 32) u96 96),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2142,Z6555,Z2142,Z2142⟩,⟨(R u63 Z3125 63),(R Z7256 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z503,Z4764,Z503,Z503⟩,⟨(R Z1393 u95 95),(R (R Z5656 u32 32) u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,Z6778,Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z7596,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z713,(R (R Z4918 u76 76) u120 120),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5815 u102 102) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3572,(R (R Z7743 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1006 116),Z5174,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2019,(R Z6207 u82 82),Z2019,Z2019⟩,⟨Z2977,Z7156,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),(R Z4478 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z5393,Z1274,Z1274⟩,⟨Z2179,Z6631,Z2179,Z2179⟩,⟨Z3195,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),Z4797,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5726 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2380,Z6832,Z2380,Z2380⟩,⟨Z3325,Z7644,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1797 100),Z5839,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),Z6993,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,Z7768,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,Z7829,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R Z5043 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1892,Z6015,Z1892,Z1892⟩,⟨(R u113 Z2744 113),Z7032,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4002,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,(R (R (R Z5259 u32 32) u96 96) u102 102),Z1082,Z1082⟩,⟨(R u100 Z2063 100),Z6344,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3024 63),(R Z7200 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z401,(R Z4590 u102 102),Z401,Z401⟩,⟨Z1302,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z6718,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,Z7424,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z659 79),(R Z4870 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,(R (R Z5749 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6880,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,Z7674,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z888,(R (R Z5106 u90 90) u102 102),Z888,Z888⟩,⟨Z1928,(R (R Z6084 u44 44) u108 108),Z1928,Z1928⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z7097,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z262,(R (R Z4112 u76 76) u120 120),Z262,Z262⟩,⟨Z1111,(R Z5307 u120 120),Z1111,Z1111⟩,⟨Z2119,(R (R Z6476 u44 44) u108 108),Z2119,Z2119⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7237 u82 82),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4724 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R (R Z5600 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2345,(R Z6752 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7574,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4894,Z697,Z697⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5802 u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3500,Z7708,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3829,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z970,(R Z5157 u102 102),Z970,Z970⟩,⟨Z1944,(R (R Z6151 u44 44) u108 108),Z1944,Z1944⟩,⟨(R u113 Z2940 113),Z7130,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4294,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5365 u32 32) u96 96),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2146,(R (R Z6583 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4775 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1398,(R Z5672 u102 102),Z1398,Z1398⟩,⟨Z2362,Z6811,Z2362,Z2362⟩,⟨(R u63 Z3270 63),(R (R Z7623 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z717,(R Z4930 u76 76),Z717,Z717⟩,⟨(R Z1736 u36 36),(R Z5820 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2546 49),Z6973,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3579,(R (R Z7749 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R Z1046 u23 23),Z5178,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2027,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2027,Z2027⟩,⟨Z2982,Z7162,Z2982,Z2982⟩⟩,⟨⟨Z353,(R (R (R Z4517 u32 32) u96 96) u102 102),Z353,Z353⟩,⟨(R Z1283 u90 90),(R Z5412 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2183 u108 108),Z6647,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3201,Z7336,Z3201,Z3201⟩⟩,⟨⟨Z586,(R Z4818 u90 90),Z586,Z586⟩,⟨Z1452,(R (R Z5730 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2387,Z6841,Z2387,Z2387⟩,⟨Z3357,Z7648,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6999,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3645,(R (R Z7782 u44 44) u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R (R Z7836 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R (R Z5062 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R Z6036 u82 82),Z1897,Z1897⟩,⟨Z2764,(R Z7041 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4008 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R (R Z5263 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7217 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R (R Z4612 u102 102) u120 120),Z406,Z406⟩,⟨Z1306,(R (R Z5554 u90 90) u102 102),Z1306,Z1306⟩,⟨Z2318,(R (R Z6726 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3226,Z7430,Z3226,Z3226⟩⟩,⟨⟨Z676,Z4876,Z676,Z676⟩,⟨Z1509,(R Z5789 u102 102),Z1509,Z1509⟩,⟨(R Z2476 u44 44),Z6893,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3460,(R (R Z7681 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R Z5114 u90 90),Z926,Z926⟩,⟨Z1932,(R Z6104 u82 82),Z1932,Z1932⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7107,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z271,Z4162,Z271,Z271⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5329 u32 32) u90 90) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2128,Z6512,Z2128,Z2128⟩,⟨Z3101,(R Z7244 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z471,(R (R Z4737 u76 76) u90 90),Z471,Z471⟩,⟨Z1376,(R (R Z5606 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2350,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3253 127),(R (R Z7583 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,Z4900,Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6922,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3522,Z7716,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z975 24),(R Z5161 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1978,Z6168,Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z7135,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4426 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),(R (R Z5369 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2156,Z6607,Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4781 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1408,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1408,Z1408⟩,⟨Z2366,Z6818,Z2366,Z2366⟩,⟨(R u127 Z3296 127),Z7633,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z721,(R Z4944 u76 76),Z721,Z721⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R u49 Z2550 49),Z6978,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3595,(R (R Z7754 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3879,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1057,(R Z5187 u120 120),Z1057,Z1057⟩,⟨Z2032,Z6236,Z2032,Z2032⟩,⟨Z2990,Z7169,Z2990,Z2990⟩⟩,⟨⟨Z366,(R (R Z4522 u32 32) u96 96),Z366,Z366⟩,⟨Z1290,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1290,Z1290⟩,⟨Z2187,Z6667,Z2187,Z2187⟩,⟨Z3210,Z7352,Z3210,Z3210⟩⟩,⟨⟨Z618,(R (R Z4827 u32 32) u96 96),Z618,Z618⟩,⟨Z1471,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1471,Z1471⟩,⟨(R Z2396 u102 102),Z6847,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3378,(R (R Z7655 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1848 100),(R Z5860 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R Z7011 u44 44) u108 108),(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,⟨Z3665,Z7799,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R (R Z7848 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5070 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),Z6060,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2773,(R Z7046 u82 82),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z4022,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1090 24),(R (R Z5267 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2105,Z6428,Z2105,Z2105⟩,⟨(R u127 Z3057 127),(R Z7226 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4636,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1311,(R Z5562 u90 90),Z1311,Z1311⟩,⟨Z2328,Z6732,Z2328,Z2328⟩,⟨(R u63 Z3233 63),Z7462,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4881,Z689,Z689⟩,⟨Z1519,(R (R Z5793 u102 102) u120 120),Z1519,Z1519⟩,⟨Z2494,Z6899,Z2494,Z2494⟩,⟨Z3467,Z7689,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z949 87),(R (R Z5140 u32 32) u96 96),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1936,Z6132,Z1936,Z1936⟩,⟨(R u24 Z2863 24),(R (R Z7113 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z281,Z4192,Z281,Z281⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5334 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2134,Z6543,Z2134,Z2134⟩,⟨(R u116 Z3112 116),(R Z7250 u82 82),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z478,(R (R Z4757 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1388 u95 95),Z5628,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2354,Z6766,Z2354,Z2354⟩,⟨(R u127 Z3258 127),Z7590,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,(R Z4905 u76 76),Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5811 u102 102) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6944,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3560,(R (R Z7726 u44 44) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z982 24),Z5166,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2006,(R Z6196 u82 82),Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4442,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,(R Z5382 u102 102),Z1236,Z1236⟩,⟨Z2169,Z6615,Z2169,Z2169⟩,⟨(R u127 Z3166 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4791,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1429,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1429,Z1429⟩,⟨Z2373,(R (R Z6824 u44 44) u108 108),Z2373,Z2373⟩,⟨Z3320,(R (R Z7638 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4975 u76 76) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),Z5833,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6984,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3632,(R (R Z7761 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,⟨(R u87 Z1065 87),(R (R Z5197 u32 32) u96 96),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2039,Z6272,Z2039,Z2039⟩,⟨Z3003,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z380,(R (R Z4536 u32 32) u96 96),Z380,Z380⟩,⟨Z1294,(R Z5528 u90 90),Z1294,Z1294⟩,⟨(R Z2212 u44 44),(R (R Z6676 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3214,Z7360,Z3214,Z3214⟩⟩,⟨⟨Z643,(R (R Z4852 u32 32) u96 96),Z643,Z643⟩,⟨Z1481,(R (R Z5739 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2400 u102 102),Z6861,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3417,Z7665,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5024 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5865,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u49 Z2719 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,(R (R Z7810 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R (R Z7825 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z5038 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6007,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,(R Z3996 u90 90),Z194,Z194⟩,⟨(R u24 Z1079 24),(R Z5228 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2050,Z6328,Z2050,Z2050⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z7194 u82 82),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z394,(R (R Z4546 u32 32) u96 96),Z394,Z394⟩,⟨Z1299,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z6695,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3219,Z7381,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4857 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1497 u95 95),(R (R Z5746 u32 32) u96 96),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6874 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3445,Z7671,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z5084,Z875,Z875⟩,⟨Z1925,Z6072,Z1925,Z1925⟩,⟨(R (R Z2801 u114 114) u120 120),(R (R Z7063 u44 44) u108 108),(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨Z244,(R (R (R Z4078 u32 32) u76 76) u96 96),Z244,Z244⟩,⟨Z1095,(R Z5289 u120 120),Z1095,Z1095⟩,⟨Z2113,Z6455,Z2113,Z2113⟩,⟨Z3071,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5581 u90 90) u120 120),Z1362,Z1362⟩,⟨Z2342,Z6747,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7568,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R Z4891 u120 120),Z694,Z694⟩,⟨Z1546,(R Z5798 u102 102),Z1546,Z1546⟩,⟨(R Z2503 u108 108),(R Z6907 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3495,Z7696,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z962 87),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1941,Z6143,Z1941,Z1941⟩,⟨(R u49 Z2921 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z294,(R (R Z4271 u32 32) u96 96),Z294,Z294⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5344,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2143,Z6563,Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4767,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R (R Z5659 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2359,Z6792,Z2359,Z2359⟩,⟨(R u63 Z3266 63),Z7610,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z714,(R Z4919 u76 76),Z714,Z714⟩,⟨Z1712,(R Z5816 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6969,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3574,Z7744,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R u116 Z1016 116),(R Z5175 u120 120),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2022,(R Z6211 u82 82),Z2022,Z2022⟩,⟨Z2978,Z7157,Z2978,Z2978⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4482,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1277,(R Z5394 u120 120),Z1277,Z1277⟩,⟨Z2180,(R (R Z6635 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3196,(R Z7288 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z573,(R Z4813 u90 90),Z573,Z573⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5727 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2381,(R (R Z6834 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3327,Z7645,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1798 100),(R Z5840 u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),Z6994,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,Z7770,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7832,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R (R Z5051 u76 76) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1893,Z6023,Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4005 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1083,(R (R Z5260 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2065,Z6403,Z2065,Z2065⟩,⟨(R u63 Z3025 63),(R Z7201 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4594 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1303,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1303,Z1303⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,⟨Z3223,Z7426,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z660 79),(R Z4872 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6883,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3455,Z7677,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z889,(R Z5108 u90 90),Z889,Z889⟩,⟨Z1929,Z6095,Z1929,Z1929⟩,⟨Z2806,Z7100,Z2806,Z2806⟩⟩,⟨⟨Z263,(R (R Z4148 u32 32) u96 96),Z263,Z263⟩,⟨Z1112,(R Z5311 u120 120),Z1112,Z1112⟩,⟨Z2121,Z6500,Z2121,Z2121⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7238 u82 82),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4733 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5601 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2347,(R Z6753 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7576,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4897,Z702,Z702⟩,⟨(R Z1550 u96 96),(R Z5803 u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2510 49),(R Z6913 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3505,Z7710,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z971 24),(R Z5158 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1948,(R (R Z6152 u44 44) u108 108),Z1948,Z1948⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R u87 Z1181 87) u95 95),(R (R Z5366 u32 32) u96 96),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2153,(R (R Z6584 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R Z7268 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4776,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1402,Z5683,Z1402,Z1402⟩,⟨Z2363,(R (R Z6813 u44 44) u108 108),Z2363,Z2363⟩,⟨(R u63 Z3272 63),(R (R Z7625 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z718,(R (R Z4934 u76 76) u120 120),Z718,Z718⟩,⟨Z1737,Z5823,Z1737,Z1737⟩,⟨(R u49 Z2547 49),Z6974,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,Z7750,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3876,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u87 Z1051 87),Z5179,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2028,(R Z6219 u82 82),Z2028,Z2028⟩,⟨Z2984,(R (R Z7163 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1285 u90 90),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2184 u108 108),(R (R Z6655 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3203,(R (R Z7338 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z588 u44 44),(R Z4819 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1468,(R (R Z5731 u32 32) u96 96),Z1468,Z1468⟩,⟨Z2390,(R (R Z6843 u44 44) u108 108),Z2390,Z2390⟩,⟨Z3359,Z7650,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z5857 u120 120),Z1817,Z1817⟩,⟨(R u116 Z2682 116),Z7000,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3647,(R (R Z7787 u44 44) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7839,(R u65 Z24 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z5066,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1911,Z6044,Z1911,Z1911⟩,⟨Z2767,(R Z7042 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z225 65),(R Z4014 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1087 24),(R (R Z5264 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2084,Z6416,Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R Z7220 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4622,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,(R (R Z5555 u90 90) u102 102),Z1307,Z1307⟩,⟨Z2319,Z6729,Z2319,Z2319⟩,⟨Z3227,Z7437,Z3227,Z3227⟩⟩,⟨⟨Z682,Z4877,Z682,Z682⟩,⟨Z1510,(R Z5790 u102 102),Z1510,Z1510⟩,⟨(R Z2477 u44 44),Z6894,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3462,Z7683,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u23 23),(R Z5118 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1933,Z6120,Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z7108,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z273,Z4166,Z273,Z273⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5331 u90 90) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2130,(R (R Z6516 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u116 Z3106 116),(R Z7246 u82 82),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z472,(R (R (R Z4740 u32 32) u76 76) u96 96),Z472,Z472⟩,⟨Z1381,(R Z5620 u102 102),Z1381,Z1381⟩,⟨Z2351,(R Z6760 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z7584,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,(R Z4901 u120 120),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5808 u102 102) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6934,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3525,Z7717,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z976 24),(R (R Z5162 u102 102) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2001,(R Z6176 u82 82),Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z7136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4428 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1201 24),(R (R (R Z5370 u32 32) u96 96) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2162 u44 44),Z6608,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7274 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4786,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1409,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1409,Z1409⟩,⟨Z2367,Z6819,Z2367,Z2367⟩,⟨(R (R Z3316 u96 96) u120 120),Z7635,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z722,(R Z4945 u76 76),Z722,Z722⟩,⟨Z1782,Z5827,Z1782,Z1782⟩,⟨(R u49 Z2551 49),Z6980,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3596,Z7755,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,⟨Z1058,Z5189,Z1058,Z1058⟩,⟨Z2033,Z6244,Z2033,Z2033⟩,⟨Z2992,Z7172,Z2992,Z2992⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4524 u32 32) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1291,(R (R Z5523 u90 90) u102 102),Z1291,Z1291⟩,⟨(R Z2188 u108 108),Z6668,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,Z7354,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4838 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R (R Z5736 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2397,Z6856,Z2397,Z2397⟩,⟨Z3380,Z7660,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5861 u120 120),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2700,Z7012,Z2700,Z2700⟩,⟨Z3666,Z7801,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5074 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z6063,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2776,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1091 24),(R Z5277 u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2107,(R (R Z6432 u44 44) u108 108),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R Z7227 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4638 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1312,(R (R Z5563 u90 90) u120 120),Z1312,Z1312⟩,⟨Z2329,Z6735,Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R (R Z7469 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4882,Z690,Z690⟩,⟨Z1520,(R Z5794 u102 102),Z1520,Z1520⟩,⟨Z2495,(R Z6902 u82 82),Z2495,Z2495⟩,⟨Z3488,Z7690,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z950 87),(R (R Z5141 u32 32) u96 96),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1937,Z6135,Z1937,Z1937⟩,⟨(R u24 Z2875 24),Z7114,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z284,(R (R Z4210 u32 32) u96 96),Z284,Z284⟩,⟨(R u87 Z1167 87),(R Z5335 u90 90),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2135,Z6547,Z2135,Z2135⟩,⟨(R u116 Z3115 116),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z483,Z4761,Z483,Z483⟩,⟨(R Z1389 u95 95),Z5639,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2355,Z6769,Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,(R (R (R Z4910 u32 32) u76 76) u96 96),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5812 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6959,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3564,Z7729,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z984,Z5168,Z984,Z984⟩,⟨Z2007,(R Z6200 u82 82),Z2007,Z2007⟩,⟨Z2961,Z7150,Z2961,Z2961⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4458 u120 120),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1259,(R Z5385 u102 102),Z1259,Z1259⟩,⟨Z2170,Z6623,Z2170,Z2170⟩,⟨Z3177,(R Z7281 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4792,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5723 u32 32) u96 96) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2375,Z6827,Z2375,Z2375⟩,⟨Z3321,Z7639,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),Z5834,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6985,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3633,(R (R Z7762 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3885,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1074,Z5200,Z1074,Z1074⟩,⟨Z2040,(R (R Z6276 u44 44) u108 108),Z2040,Z2040⟩,⟨(R Z3012 u114 114),(R Z7184 u82 82),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z383,(R (R Z4538 u32 32) u96 96),Z383,Z383⟩,⟨Z1295,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1295,Z1295⟩,⟨(R Z2214 u44 44),(R (R Z6683 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3215,Z7361,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4853 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1482,Z1482⟩,⟨Z2401,(R (R Z6864 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3418,Z7666,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5025 u76 76) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1857 100),(R Z5869 u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2727 113),Z7018,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3675,Z7813,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R (R Z7826 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z5039 u76 76) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1873,(R (R Z6011 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3998,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1080 24),(R (R Z5236 u32 32) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2053 u36 36),(R (R Z6331 u44 44) u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,(R Z7195 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z397,(R (R Z4548 u32 32) u96 96),Z397,Z397⟩,⟨Z1300,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z6713,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3220,Z7382,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4858 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1499 u95 95),(R (R (R Z5747 u32 32) u96 96) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6876 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3451,Z7672,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R Z5102 u90 90),Z885,Z885⟩,⟨Z1926,Z6080,Z1926,Z1926⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),Z7095,(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z247,(R (R (R Z4080 u32 32) u76 76) u96 96),Z247,Z247⟩,⟨Z1096,(R Z5295 u120 120),Z1096,Z1096⟩,⟨Z2115,Z6463,Z2115,Z2115⟩,⟨(R Z3093 u52 52),(R Z7234 u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4682 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R Z5583 u90 90),Z1363,Z1363⟩,⟨Z2343,(R Z6749 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3242 63),Z7571,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,Z4892,Z695,Z695⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5800 u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2504,(R Z6909 u82 82),Z2504,Z2504⟩,⟨Z3496,Z7705,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z963,(R (R Z5146 u32 32) u96 96),Z963,Z963⟩,⟨Z1942,Z6147,Z1942,Z1942⟩,⟨(R u49 Z2930 49),Z7127,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4272 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z5352 u32 32) u96 96),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2144,Z6568,Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R Z7265 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4770 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1396,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1396,Z1396⟩,⟨Z2360,Z6806,Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R (R Z7613 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R Z4921 u76 76),Z715,Z715⟩,⟨(R Z1734 u36 36),Z5817,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2538 113),Z6971,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,Z7746,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R (R Z1017 u82 82) u88 88),Z5176,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2024,(R Z6212 u82 82),Z2024,Z2024⟩,⟨Z2980,(R (R Z7158 u44 44) u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z344 79),Z4490,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z5395,Z1280,Z1280⟩,⟨Z2181,(R (R Z6636 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3197,(R Z7289 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z579,(R (R (R Z4815 u32 32) u90 90) u96 96),Z579,Z579⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5728 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2384,Z6838,Z2384,Z2384⟩,⟨Z3351,Z7646,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1799 100),Z5843,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R (R Z7771 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R (R Z7833 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R Z5054 u76 76) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1894,Z6032,Z1894,Z1894⟩,⟨Z2750,(R Z7037 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4006 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1084,(R (R Z5261 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u100 Z2074 100),Z6404,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3037 63),(R Z7215 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4598 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1304,(R (R Z5551 u90 90) u102 102),Z1304,Z1304⟩,⟨Z2295,Z6721,Z2295,Z2295⟩,⟨Z3224,Z7427,Z3224,Z3224⟩⟩,⟨⟨Z669,(R (R Z4873 u102 102) u120 120),Z669,Z669⟩,⟨Z1507,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1507,Z1507⟩,⟨Z2454,(R Z6884 u82 82),Z2454,Z2454⟩,⟨Z3456,(R (R Z7678 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5111 u90 90),Z917,Z917⟩,⟨Z1930,Z6096,Z1930,Z1930⟩,⟨(R u63 Z2814 63),(R (R Z7102 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z267,(R Z4154 u102 102),Z267,Z267⟩,⟨Z1122,(R Z5327 u90 90),Z1122,Z1122⟩,⟨Z2122,Z6504,Z2122,Z2122⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7241 u82 82),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z455,(R Z4734 u76 76),Z455,Z455⟩,⟨Z1371,(R (R Z5604 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2348,(R Z6754 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7577,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R Z4898 u120 120),Z703,Z703⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5805 u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2511 49),(R Z6915 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,(R (R Z7713 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,(R Z5159 u102 102),Z972,Z972⟩,⟨Z1950,Z6155,Z1950,Z1950⟩,⟨(R u113 Z2946 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4410 u90 90) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1194 24),(R (R Z5367 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2154,Z6595,Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R Z7270 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4777,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1403,Z5694,Z1403,Z1403⟩,⟨Z2364,Z6816,Z2364,Z2364⟩,⟨(R u127 Z3291 127),(R (R Z7626 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,(R (R Z4938 u76 76) u90 90),Z719,Z719⟩,⟨(R u100 Z1753 100),Z5824,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2548 49),Z6975,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,Z7752,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3877,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u87 Z1052 87),Z5183,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2029,(R Z6228 u82 82),Z2029,Z2029⟩,⟨Z2986,(R (R Z7165 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4519 u32 32) u96 96) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1286 u90 90),(R (R Z5512 u90 90) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2185 u108 108),(R (R Z6656 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3208,Z7343,Z3208,Z3208⟩⟩,⟨⟨(R Z590 u44 44),(R Z4822 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1469,(R (R Z5732 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2393,Z6844,Z2393,Z2393⟩,⟨Z3372,Z7651,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1845 100),Z5858,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7009,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3649,(R (R Z7789 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R (R Z7844 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5068,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6052,Z1912,Z1912⟩,⟨Z2768,(R Z7043 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1088 24),(R (R (R Z5265 u32 32) u96 96) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2086,Z6420,Z2086,Z2086⟩,⟨(R u127 Z3051 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4626,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1308,Z1308⟩,⟨Z2326,Z6730,Z2326,Z2326⟩,⟨Z3228,(R (R Z7439 u44 44) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z684,Z4879,Z684,Z684⟩,⟨Z1517,(R Z5791 u102 102),Z1517,Z1517⟩,⟨Z2478,(R (R Z6896 u44 44) u108 108),Z2478,Z2478⟩,⟨Z3463,Z7684,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R Z5127 u32 32) u96 96),Z941,Z941⟩,⟨Z1934,Z6123,Z1934,Z1934⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7111,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z275,Z4173,Z275,Z275⟩,⟨(R Z1126 u88 88),(R Z5332 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2131,Z6519,Z2131,Z2131⟩,⟨(R u116 Z3108 116),(R Z7247 u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z473,(R Z4744 u76 76),Z473,Z473⟩,⟨Z1382,(R Z5621 u102 102),Z1382,Z1382⟩,⟨Z2352,(R Z6762 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z7587,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z707,(R Z4902 u120 120),Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5809 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6935,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3546,(R (R Z7723 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z978,(R Z5163 u102 102),Z978,Z978⟩,⟨Z2002,(R Z6184 u82 82),Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4434 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R Z5371 u32 32) u96 96),(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2167,(R (R Z6611 u44 44) u108 108),Z2167,Z2167⟩,⟨(R u127 Z3164 127),(R Z7276 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4788 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1410,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1410,Z1410⟩,⟨Z2368,Z6821,Z2368,Z2368⟩,⟨Z3317,Z7636,Z3317,Z3317⟩⟩,⟨⟨Z723,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z723,Z723⟩,⟨Z1783,Z5828,Z1783,Z1783⟩,⟨(R u49 Z2610 49),Z6981,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7758,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3881,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u87 Z1063 87),(R Z5194 u90 90),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2034,Z6260,Z2034,Z2034⟩,⟨Z2994,(R Z7178 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4528 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1292,(R Z5524 u90 90),Z1292,Z1292⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,⟨Z3212,Z7355,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R (R Z5737 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2398 u102 102),(R (R Z6858 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3395,(R (R Z7662 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5021 u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1851 100),Z5862,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2706 49),Z7014,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3670,(R (R Z7803 u44 44) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5077 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z6068,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2778,(R Z7051 u82 82),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),(R Z4038 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1092 24),(R Z5281 u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2108,Z6444,Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R Z7228 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4640 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,(R Z5568 u90 90),Z1314,Z1314⟩,⟨Z2330,Z6736,Z2330,Z2330⟩,⟨(R u63 Z3237 63),Z7472,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4883,Z691,Z691⟩,⟨Z1534,(R Z5795 u102 102),Z1534,Z1534⟩,⟨Z2496,(R Z6904 u82 82),Z2496,Z2496⟩,⟨Z3489,(R (R Z7692 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z951,(R (R Z5142 u32 32) u96 96),Z951,Z951⟩,⟨Z1938,Z6136,Z1938,Z1938⟩,⟨(R Z2880 u52 52),Z7116,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z285,(R (R Z4212 u32 32) u96 96),Z285,Z285⟩,⟨(R u87 Z1168 87),(R Z5336 u90 90),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2136,(R (R Z6551 u44 44) u108 108),Z2136,Z2136⟩,⟨(R Z3120 u108 108),(R Z7253 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z484,Z4762,Z484,Z484⟩,⟨(R Z1390 u95 95),(R Z5650 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2356,(R (R Z6774 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7593,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z711,(R (R Z4912 u76 76) u102 102),Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5813 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6961,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3566,(R (R Z7736 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z987 24),(R Z5169 u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2015,(R Z6203 u82 82),Z2015,Z2015⟩,⟨Z2965,(R (R Z7153 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4460 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1260,(R Z5386 u102 102),Z1260,Z1260⟩,⟨Z2171,Z6624,Z2171,Z2171⟩,⟨Z3188,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4795,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5724 u32 32) u96 96) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2377,Z6828,Z2377,Z2377⟩,⟨Z3323,Z7641,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R Z5835 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6987 u44 44) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3635,Z7764,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3886,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1076,Z5204,Z1076,Z1076⟩,⟨Z2044,Z6300,Z2044,Z2044⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7190 u82 82),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z386,(R (R Z4540 u32 32) u96 96),Z386,Z386⟩,⟨Z1296,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1296,Z1296⟩,⟨Z2229,(R (R Z6684 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3216,Z7370,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4854 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u95 95),(R (R Z5743 u32 32) u96 96),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6865,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,Z7667,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5870 u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2731 113),Z7020,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3680,Z7817,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31617 ok31617)
