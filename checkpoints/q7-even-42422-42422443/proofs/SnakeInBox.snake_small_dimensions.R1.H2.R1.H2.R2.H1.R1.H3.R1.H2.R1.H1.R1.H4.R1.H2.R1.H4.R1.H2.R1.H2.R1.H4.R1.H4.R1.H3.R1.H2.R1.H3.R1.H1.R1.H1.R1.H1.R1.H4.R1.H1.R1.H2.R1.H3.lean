import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s39186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 990899676335603724) (lf 57349)) (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 8117513259410799607882) (lf 1035927981061849222)) (node (lf 118760746303624) (lf 927847081589604392) (lf 118760746303624) (lf 118760746303624)) (node (lf 9298240007368016167116) (lf 115461539381260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 110510650499207) (lf 3375473) (lf 7453367392674450538516) (lf 110510650499207)) (node (lf 92487031301390908245950482) (lf 1080943082922999824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9298023803242437673012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863540) (lf 1098986074036666436) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1220629) (lf 878297595318222876) (lf 882795693897973796) (lf 1220629)) (node (lf 7010591510958326464662) (lf 131954818023448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 1080966172667183162) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389501021) (lf 7748371176069194350600) (lf 8389501021) (lf 8389501021))) (node (node (lf 990879889489084564) (lf 963877534855512118) (lf 1062942977796407338) (lf 990879889489084564)) (node (lf 8389140509) (lf 9150449837458353291292) (lf 8389140509) (lf 8389140509)) (node (lf 1876069) (lf 131955086458964) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 765693303332175884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3342667) (lf 1098993765584617484) (lf 1597575)) (node (lf 1400875) (lf 6641530507245635469328) (lf 9003002018643323879512) (lf 1400875)) (node (lf 129207314768011) (lf 117661435084840) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 972858889748545556) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3187075) (lf 8707809040083765051412) (lf 13624270987)) (node (lf 31339638579237) (lf 1134992876326060056) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 7896134304032744914996) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 115455701016658) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 963877533110681628) (lf 9002983975657512042532) (lf 98966046916740)) (node (lf 35737953542169) (lf 138546787287064) (lf 35737953542169) (lf 35737953542169)) (node (lf 1567303803656110108) (lf 1117004870659801152) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1056887) (lf 7969759126551875895304) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 109964049014848) (lf 7748515317645549535288) (lf 1564833)) (node (lf 17248559289) (lf 927827290783072284) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 8855419053356566134862) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 891802890870751244) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 7969732111551181389844) (lf 4630683653)) (node (lf 303117) (lf 1080943082922639376) (lf 303117) (lf 303117)) (node (lf 1695823) (lf 1135026961187029032) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1062939679261450276) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 107212047712272) (lf 7969741127546529169444) (lf 13892706443)) (node (lf 7852171285) (lf 112162266054680) (lf 7852171285) (lf 7852171285)) (node (lf 135804116164807) (lf 918839889314185270) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 738665108095467528) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48929945329673) (lf 10939433000) (lf 8707691956389057855526) (lf 48929945329673)) (node (lf 136351858475188) (lf 1080949679992406044) (lf 136351858475188) (lf 136351858475188)) (node (lf 778319) (lf 117661436018774) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 8707691939896383438856) (lf 1958079) (lf 1958079))) (node (node (lf 1319069) (lf 117661167542358) (lf 9002983986652628320312) (lf 1319069)) (node (lf 112713432342661) (lf 927837185984806952) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960349040680) (lf 107764958093380) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 91266444738572) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8707628896098669903892) (lf 13355786375)) (node (lf 131403384971407) (lf 9298023783451228373008) (lf 131403384971407) (lf 131403384971407)) (node (lf 184725470298128) (lf 1080959575597416494) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528305913909) (lf 882810542673657912) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 107214866432024) (lf 801730900605157412) (lf 1543675923)) (node (lf 1098977826827436180) (lf 112162668757016) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384969) (lf 1080963973643927606) (lf 14564384969) (lf 14564384969)) (node (lf 8389615675) (lf 6272559592575707807752) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 1116988376039227438) (lf 9003074048749571244070) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9297969746852769595420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 1080981571735781462) (lf 1892581) (lf 1892581)) (node (lf 2105585) (lf 9002920909869565952008) (lf 2105585) (lf 2105585))) (node (node (lf 98967120789636) (lf 131955087138928) (lf 8707809066472044118084) (lf 98967120789636)) (node (lf 127008023060679) (lf 112162400288808) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 1062924286098661384) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 97863514603532) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548869) (lf 3293509) (lf 909835981346619404) (lf 548869)) (node (lf 57727112241189) (lf 1135026963804553306) (lf 9003002010946742485066) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 1080969471201902632) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135037413930598604) (lf 12818645004) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 900799099506311300) (lf 3506545) (lf 882786897804951572) (lf 900799099506311300)) (node (lf 133602945179827) (lf 9298239956233342550032) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369429) (lf 981894682009878580) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147507) (lf 990900776048754758) (lf 8121147507) (lf 8121147507))) (node (node (lf 46732801155093) (lf 878301993364799516) (lf 891802893152731172) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 13690896408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 112163609378880) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 8707601867903835865096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120957017759892) (lf 1135014320695902262) (lf 9002839868166017318962) (lf 120957017759892)) (node (lf 1024029) (lf 109961632448540) (lf 1024029) (lf 1024029)) (node (lf 7047258149) (lf 1117010369023246422) (lf 7047258149) (lf 7047258149)) (node (lf 3457291) (lf 891794094777597964) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1335443) (lf 3260753) (lf 1098999263142838284) (lf 1335443)) (node (lf 129204361715851) (lf 702640712344371216) (lf 1098999263142936668) (lf 129204361715851)) (node (lf 8634058123378647646346) (lf 138552156323880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 1098959680724262932) (lf 1974385) (lf 1974385))) (node (node (lf 909820593553129611) (lf 3416479) (lf 8707836061681529323540) (lf 909820593553129611)) (node (lf 7852171315) (lf 105557411561496) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 981883680853753908) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 990910671653404760) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 1116999920441557020) (lf 1098968476817358884) (lf 3691192343)) (node (lf 66524279119897) (lf 1135043453861691416) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 8855365002464456196160) (lf 14832853197) (lf 14832853197)) (node (lf 974943) (lf 6789203534629336137736) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 963875884313002048) (lf 9002893914660080746552) (lf 1237135)) (node (lf 614467) (lf 963856087936303132) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 9298239990318203011150) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 990882084149297164) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 918833291707449390) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1062954526560845862) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 109964250185744) (lf 9002758795676143108132) (lf 7600842263877932630150)) (node (lf 134702591025331) (lf 981883680853491736) (lf 134702591025331) (lf 134702591025331)) (node (lf 972895731106496662) (lf 109963377279030) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956283577) (lf 828737101985054728) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252196339615170568) (lf 136352529055784) (lf 882796793409601574) (lf 84628054252196339615170568)) (node (lf 3959840811) (lf 783712102706954268) (lf 3959840811) (lf 3959840811)) (node (lf 17181671640) (lf 138552156946556) (lf 17181671640) (lf 17181671640)) (node (lf 8658067569) (lf 8117450172732132589576) (lf 8658067569) (lf 8658067569))) (node (node (lf 303139) (lf 131954818703472) (lf 9003074058645175894072) (lf 303139)) (node (lf 918844288368394372) (lf 864790088797028392) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925227) (lf 666607518017028104) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 828755793682972684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8707664924895688933396) (lf 13355901063)) (node (lf 16174669969) (lf 1080973871396290576) (lf 16174669969) (lf 16174669969)) (node (lf 50033618231379) (lf 7896026217641687826484) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434528969722038816768052) (lf 891820484734795844) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570256915) (lf 13691805720) (lf 7305739405685070168100) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 927847081589604376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 9298276005921082507318) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599003) (lf 7748299118475156291592) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 109964250480692) (lf 7231952432688632627242) (lf 14698373275)) (node (lf 8389140539) (lf 819740899725983772) (lf 8389140539) (lf 8389140539)) (node (lf 1876131) (lf 1117012567778066522) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8707809033486695284744) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 113260637093966) (lf 8707836088069808390212) (lf 1026919682161262724)) (node (lf 8486466157489772093634) (lf 1116992771199516712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194667) (lf 105014366601228) (lf 7584194667) (lf 7584194667)) (node (lf 3359031) (lf 891813885987192844) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1098987168514752524) (lf 1106053)) (node (lf 31338833158153) (lf 1135043456478969976) (lf 8707836095766389784658) (lf 31338833158153)) (node (lf 99740291233317385788735498) (lf 113263120072744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 134153237331980) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3252619) (lf 8707754996888236507156) (lf 1138699)) (node (lf 133603213598867) (lf 819740897712504856) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 927853685504589876) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 945866978798223434) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 109962102800412) (lf 8707773020082839044132) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 136353133035544) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820175514) (lf 1080973874617516096) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664527069) (lf 6789149491433807593480) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 516123) (lf 927848738104918074) (lf 8707755013380910923826) (lf 516123)) (node (lf 516143) (lf 1135017067730141212) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1135026966556016730) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 81370839941132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3195219) (lf 6125057704176870785044) (lf 872488965)) (node (lf 1053944578863022218) (lf 9297861653864642740240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629963) (lf 131948912214056) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584194665) (lf 882795693293994020) (lf 7584194665) (lf 7584194665))) (node (node (lf 3154255887) (lf 3383707) (lf 1098959680724336660) (lf 3154255887)) (node (lf 3825639461) (lf 131948911853592) (lf 3825639461) (lf 3825639461)) (node (lf 103367511432038939215151126) (lf 8043744285419708792884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 120953259155548) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 98966985670696) (lf 8707628905994274553894) (lf 14429642899)) (node (lf 66524279021593) (lf 837755296490520604) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733389981) (lf 1116998268757901376) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 9002812823478508863496) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 1135014321366990912) (lf 7969903268128231079992) (lf 2214830105)) (node (lf 1663171) (lf 8043744272225569259548) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1080983764853276756) (lf 16577781959) (lf 16577781959)) (node (lf 3244315) (lf 765703198936973324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 882795696851320965) (lf 3359067) (lf 7305658332095684329492) (lf 882795696851320965)) (node (lf 11142328850567594819598) (lf 7896017190651223769104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855776895174) (lf 112163609231406) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577880243) (lf 882798991828877354) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 1134996725959720976) (lf 7748398213060121411620) (lf 1140957193)) (node (lf 101716973625493) (lf 864791188308672536) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1117002670965456950) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284664) (lf 945830694041518088) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 819750800632234030) (lf 8707755006783841157158) (lf 3959660571)) (node (lf 102816351084699) (lf 900818891990007836) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181638816) (lf 1117005970708299854) (lf 17181638816) (lf 17181638816)) (node (lf 8657969217) (lf 7453376393276635529224) (lf 8657969217) (lf 8657969217))) (node (node (lf 1351843) (lf 113263389204558) (lf 9002902928456405270596) (lf 1351843)) (node (lf 1630279) (lf 98961684070440) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 882810539452432392) (lf 7449960523) (lf 7449960523)) (node (lf 3375401) (lf 972870983906312204) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13745036271623) (lf 3228009) (lf 7453313349478921994260) (lf 13745036271623)) (node (lf 16107552912) (lf 112159850397712) (lf 16107552912) (lf 16107552912)) (node (lf 102158438002440724053245970) (lf 9297996781644673400884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320629) (lf 945863680263340100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 117660831105048) (lf 828752498369429540) (lf 12013707411)) (node (lf 135802102669491) (lf 1080969471201902616) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694811) (lf 9150449853951027707962) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250203) (lf 9002677715489687502856) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946329101) (lf 98961684193332) (lf 8707691958588081111082) (lf 1946329101)) (node (lf 483357) (lf 918836589034422300) (lf 483357) (lf 483357)) (node (lf 1892515) (lf 1135043458961997944) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 990866691792273416) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952419553314) (lf 1117005970372755534) (lf 9003002007648207601732) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 112162668757032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 105014769303564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 990893079265738764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 972892974139195404) (lf 1597573)) (node (lf 10920724715757726105608) (lf 810727101253746704) (lf 9003002015344788996178) (lf 10920724715757726105608)) (node (lf 129207314784459) (lf 136352864600104) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 882810540257738772) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3449251) (lf 9002920916466635718676) (lf 2885902347)) (node (lf 8929061900174174208146) (lf 112160655245336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672078421) (lf 1080976072835465268) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130743) (lf 1062960569982378058) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 112160655564828) (lf 8707809048879858073636) (lf 99516339626117)) (node (lf 31339772715033) (lf 1080977167783411736) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 112163071623232) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910172) (lf 9002758780282980319240) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 990889781536456754) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 981896879422521372) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1080977167783460942) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 765702099425329164) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 7231862348601457147924) (lf 1409392645)) (node (lf 7315218469) (lf 112159850037264) (lf 7315218469) (lf 7315218469)) (node (lf 129756131049668) (lf 1080981565829988392) (lf 129756131049668) (lf 129756131049668)) (node (lf 140753663541484) (lf 972867685841567780) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 3539327) (lf 7231871364596804927524) (lf 9731956871)) (node (lf 64325255864357) (lf 112161863352344) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 9298140896832749518900) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 134148204068959) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 963870385950048390) (lf 13691543592) (lf 7453313359374526644262) (lf 963870385950048390)) (node (lf 136902151184565) (lf 927827290380107804) (lf 136902151184565) (lf 136902151184565)) (node (lf 139103053652125) (lf 9150666030031676768320) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056431) (lf 7748461248061741924360) (lf 2056431) (lf 2056431))) (node (node (lf 4362346521) (lf 113263121031246) (lf 9002956965054864048184) (lf 4362346521)) (node (lf 1459212463387459588) (lf 837765192095219752) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642343) (lf 8855419057754612645974) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 891803990382395404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 9002758786880050085908) (lf 4765048839)) (node (lf 11745419407) (lf 918834389205827600) (lf 11745419407) (lf 11745419407)) (node (lf 1071970524325265550) (lf 1117004869451841582) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056519836713138) (lf 882810542271004722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 13086556184) (lf 8707628904894762926116) (lf 9731956873)) (node (lf 828761849185206420) (lf 1116992771199516696) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426865689) (lf 963882482657837110) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410180837560) (lf 1062924286097981448) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10537361555) (lf 112163273687086) (lf 8707836071577133973542) (lf 10537361555)) (node (lf 855786745484361882) (lf 7896017197248293535772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 131954818023508) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 8707754990291166740488) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351717) (lf 117661435715670) (lf 9002920942854914785348) (lf 1351717)) (node (lf 12027736550504384708614) (lf 1135006070465789992) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 945830694914506760) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 1098971775351734284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 828743702276407316) (lf 22541666230281)) (node (lf 1466419) (lf 1117004867438575632) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113218) (lf 864790090139303988) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641205941) (lf 107759119622212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 138551552344088) (lf 7453367401470543560740) (lf 12013756563)) (node (lf 100617327796375) (lf 113263120072728) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 1135017069743407162) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 6789140484234552836104) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 109964250497078) (lf 8117459198623085019178) (lf 85837127537679366701088780)) (node (lf 4362510365) (lf 9297996768450533867548) (lf 4362510365) (lf 4362510365)) (node (lf 1990851) (lf 1117005970976735310) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1098953083654569992) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 136352529055828) (lf 9002956972751445442630) (lf 127005875364007)) (node (lf 119310502109321) (lf 1116994970222805032) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091621) (lf 107764957872140) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 891820483057057804) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 107759119400972) (lf 90117)) (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 9002956974950468698186) (lf 8486322024707295297670)) (node (lf 118760746287240) (lf 105558753935400) (lf 118760746287240) (lf 118760746287240)) (node (lf 1135039063399416036) (lf 115455096930316) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110510650499205) (lf 3441009) (lf 7748515297854340235284) (lf 110510650499205)) (node (lf 92487031319405306755432466) (lf 1134986279256752144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076883) (lf 112163609280564) (lf 51133264076883) (lf 51133264076883)) (node (lf 1117027414004498612) (lf 1098986069003329604) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15944596496403) (lf 810737553593761820) (lf 8707745998485074772004) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 136352864600088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 1135009369000935482) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 7969732104954111623176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084564) (lf 981891933365026870) (lf 9003074050948594499626) (lf 990879889489084564)) (node (lf 434205) (lf 9298023790048298139676) (lf 434205) (lf 434205)) (node (lf 7315726437) (lf 136353133035604) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 801722100888010764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3178833) (lf 118754235842572) (lf 1204363)) (node (lf 3959808043) (lf 7084252365015470014480) (lf 1062968266563846232) (lf 3959808043)) (node (lf 8634058124478226456770) (lf 119860458373160) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911023) (lf 990873288258060308) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3219847) (lf 9002956945263654748180) (lf 11476885643)) (node (lf 64325255864371) (lf 98959536488472) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 8043708256622689763380) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1062964968028889170) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 981891931620196380) (lf 990882084955062308) (lf 810733704834072708)) (node (lf 66524816023605) (lf 981902372551442456) (lf 66524816023605) (lf 66524816023605)) (node (lf 1567320846287716380) (lf 1135019269169315904) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1056863) (lf 765686710423339016) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 109964250579008) (lf 7969876246530466807864) (lf 1269911)) (node (lf 1153027620231119008) (lf 7896134290838605381660) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008066820014244) (lf 9150566958536455831630) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326229) (lf 909817289648668684) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 8117306064141126238228) (lf 4630814725)) (node (lf 892965) (lf 1116971880478474256) (lf 892965) (lf 892965)) (node (lf 5302214727) (lf 1117024657037197352) (lf 5302214727) (lf 5302214727)) (node (lf 7852679219) (lf 1098968476817285156) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 783715955024183312) (lf 8117315080136474017828) (lf 11745222791)) (node (lf 64324987297813) (lf 927840484519739416) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 8043645207327418089526) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 747672307484426248) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84626873552489231146975240) (lf 119859854393384) (lf 9002839861568947552294) (lf 84626873552489231146975240)) (node (lf 136352328261814) (lf 1116978477548240924) (lf 136352328261814) (lf 136352328261814)) (node (lf 17248788697) (lf 119860459274330) (lf 17248788697) (lf 17248788697)) (node (lf 1153058960071049406) (lf 9002839845076273135624) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12953329809) (lf 119860190535770) (lf 990893080071340088) (lf 12953329809)) (node (lf 125907571875973) (lf 95663149137960) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004648) (lf 12818645087) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 1062940778772611084) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 9002776801278559600660) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 112163608985616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 184725470298128) (lf 1116988373153251374) (lf 184725470298128) (lf 184725470298128)) (node (lf 68727329169461) (lf 909832140437930040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1812111379) (lf 107215269134360) (lf 8707664933691781955620) (lf 1812111379)) (node (lf 1098979476296204436) (lf 1116994970222805016) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711885015) (lf 1135007169977679926) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 6567707497755597504520) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 1135002774548742190) (lf 801734199140040746) (lf 14698111123)) (node (lf 4362559541) (lf 6863008536317934354460) (lf 4362559541) (lf 4362559541)) (node (lf 1925349) (lf 1117010368754810966) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 7969939270536971042824) (lf 17248952513) (lf 17248952513))) (node (node (lf 125356406513826) (lf 136353133387896) (lf 9002956971651933814852) (lf 125356406513826)) (node (lf 118210990497927) (lf 100061195714600) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 1098953083654496264) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 1062947375842476044) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 990900775847247884) (lf 155655)) (node (lf 31338833174537) (lf 1135026965952036954) (lf 1062960569982451786) (lf 31338833174537)) (node (lf 12175256455500754599946) (lf 1116998268757737512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399366860) (lf 6980100108) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 109960357789828) (lf 3178869) (lf 8707745989688981749780) (lf 109960357789828)) (node (lf 102816485367955) (lf 9298275985030361579536) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995625029) (lf 1080973873812209716) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 108858631249990) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 837759151358033948) (lf 8707755005684329529380) (lf 46732801187861)) (node (lf 1515577) (lf 117661435084824) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 927851487286640704) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224719085) (lf 9002749773083725561864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 864793393975787578) (lf 8117450195821876772914) (lf 270359)) (node (lf 532543) (lf 981894680399265820) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1135024767532761174) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 945837291111350284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3293521) (lf 129749620686860) (lf 1597587)) (node (lf 837765199679471754) (lf 8043483056850111528976) (lf 9003074078436385194076) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 1117005965339246632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 765702102982148132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946296333) (lf 3441021) (lf 9002983966861419020308) (lf 1946296333)) (node (lf 29140480991253) (lf 13422100504) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 1080962874132299828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926621122665) (lf 118754235899992) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 9003074047650059616292) (lf 5838675991)) (node (lf 35737953443865) (lf 783712100156768284) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353243) (lf 9150512907644345892928) (lf 16980353243) (lf 16980353243)) (node (lf 909407) (lf 7969795155348894924808) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 963877535526600768) (lf 7969885253729721565240) (lf 1564823)) (node (lf 680003) (lf 1080949679992766492) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 981902372551442516) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 90166933094412) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3227993) (lf 6272640663966070390804) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 900818891184701456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 113813078204559) (lf 810743596075876398) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 1062940778773078054) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 112161125957648) (lf 6789167521225479897124) (lf 1187857)) (node (lf 99517816152213) (lf 1080962874132037656) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068054) (lf 963880283634581558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905641107641) (lf 882780298318807048) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252200188107210760) (lf 138549404860456) (lf 8707745999584586399782) (lf 84628054252200188107210760)) (node (lf 3959840795) (lf 6715425576528734748700) (lf 3959840795) (lf 3959840795)) (node (lf 14765719712) (lf 113263120121934) (lf 14765719712) (lf 14765719712)) (node (lf 8658067521) (lf 882780300735184904) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 136352865214584) (lf 7748524331441874059332) (lf 319523)) (node (lf 8412634141899923931268) (lf 109963242799144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 738665109907603464) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 882798990016725004) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 9002812830075578630164) (lf 13356032135)) (node (lf 16174817425) (lf 1117002668415320080) (lf 16174817425) (lf 16174817425)) (node (lf 63227757764691) (lf 7084387492795500675124) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676543674628493180980) (lf 909834889686761540) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570453523) (lf 113262784528408) (lf 7453313358275015016484) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 105558753935384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 900825491073138746) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 8117233999950018412552) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 112162266964020) (lf 7305739408983605051434) (lf 8043618171440365453450)) (node (lf 483381) (lf 7896026204447548293148) (lf 483381) (lf 483381)) (node (lf 1925351) (lf 1135026966287581274) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 9002956938666584981512) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 113262784577614) (lf 9002983993249698086980) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1135007169977434152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501035) (lf 90166329114636) (lf 8389501035) (lf 8389501035)) (node (lf 3424567) (lf 909828284765110284) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 990902974870536204) (lf 1138821)) (node (lf 57728185999397) (lf 1135043458626453624) (lf 9002984000946279481426) (lf 57728185999397)) (node (lf 120410416455883) (lf 13422460968) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 134148203995148) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 3375481) (lf 9002902902068126203924) (lf 1812045835)) (node (lf 6863008549520194945170) (lf 837755296490422296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 112162266316852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 972888576562495562) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371454885892) (lf 109964250284060) (lf 7969939285930133831716) (lf 83418980840616371454885892)) (node (lf 35737953558569) (lf 138552156323864) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020317460381850) (lf 1117002671636545600) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345131228) (lf 7969741112153366380552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 107214866645050) (lf 945853785262669874) (lf 188431)) (node (lf 1581247) (lf 927853683893977116) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1135043459230433400) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 1062930883167813644) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 6272631656766815633428) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 810727101253877776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306960629957) (lf 136347495596072) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577380161132323242088) (lf 891802892548751396) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3408255) (lf 9003074038853966594068) (lf 5301739535)) (node (lf 3825639445) (lf 136347495235608) (lf 3825639445) (lf 3825639445)) (node (lf 103367511432038939215052822) (lf 9150548929844295155764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 1062970465587028060) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 102265520603176) (lf 6789203551122010554406) (lf 12282159239)) (node (lf 106115288719541) (lf 864776894657396764) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1135012667535818816) (lf 16980353229) (lf 16980353229)) (node (lf 2105583) (lf 7231952413996934955016) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 13691846819) (lf 909828286778523704) (lf 2214830097)) (node (lf 1728707) (lf 8855401011470265925660) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1117024657037197396) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 801731996492808204) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7748380189865518874644) (lf 1105927)) (node (lf 11745452199) (lf 8043591143241168617488) (lf 11745452199) (lf 11745452199)) (node (lf 113813011087502) (lf 109962840408110) (lf 113813011087502) (lf 113813011087502)) (node (lf 16846315731) (lf 990885382885965866) (lf 16846315731) (lf 16846315731))) (node (node (lf 2214731789) (lf 1135014318145765392) (lf 7969759141945038684196) (lf 2214731789)) (node (lf 134702591025317) (lf 109963377033240) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 1135017069474971702) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 972852292208394248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 909818391173873702) (lf 6107144219)) (node (lf 138001260109995) (lf 918833290499489820) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 1135020369217814606) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 7969885227341442498568) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 113263389466702) (lf 7748542345840383574084) (lf 1368227)) (node (lf 12027736550504854511682) (lf 963869282075574312) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 882780300131205128) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 990885382684229644) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293831) (lf 3260777) (lf 7748461254658811691028) (lf 22541129293831)) (node (lf 131954281660560) (lf 963882480107700240) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020455122562727954) (lf 900825490670485556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576181) (lf 972885278027612228) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 119859854393368) (lf 8707691955289546227748) (lf 14161191059)) (node (lf 101717107859607) (lf 1116998268757737496) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 9298023806540972556346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 6125057697579801018376) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 963877534721294388) (lf 9002839863767970807850) (lf 51129237020685)) (node (lf 1024059) (lf 837755298235498524) (lf 1024059) (lf 1024059)) (node (lf 1990891) (lf 113263388557390) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 8707854069482969071624) (lf 3260675) (lf 3260675))) (node (node (lf 88859811084653856798556166) (lf 1135020368882270286) (lf 1062957271447568452) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 102260219002920) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091627) (lf 93464864047116) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 101162049536012) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 990907372917112844) (lf 1138823)) (node (lf 10920940896786378440740) (lf 112159849906192) (lf 1062964968028962898) (lf 10920940896786378440740)) (node (lf 120410282221707) (lf 138551887888424) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194287) (lf 882786897200971796) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3473785) (lf 7969939277134040809492) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 85767544340504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076821) (lf 1117004869854494772) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880279) (lf 1098989367538212938) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 112163273539612) (lf 9002956954059747770404) (lf 810733704834072708)) (node (lf 66524279136297) (lf 1117005965339246616) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 963882483328925760) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 6567806576947399835656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319067) (lf 1116994973108994106) (lf 8707854092572713254962) (lf 1319067)) (node (lf 1581121) (lf 1080976071224852508) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 8043744299713359953998) (lf 15906676901) (lf 15906676901)) (node (lf 3195157) (lf 801730896981164044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 7305649324896429572116) (lf 2483134469)) (node (lf 352269) (lf 79170474672144) (lf 352269) (lf 352269)) (node (lf 129757137707210) (lf 1117010363385823272) (lf 129757137707210) (lf 129757137707210)) (node (lf 1990771) (lf 990882084351082532) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 7305658340891777351716) (lf 11745239183)) (node (lf 64325255864341) (lf 95663149137944) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 9298239976024551850036) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 1099008064269221996) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13745439023113) (lf 13691805736) (lf 7969822193439333613606) (lf 13745439023113)) (node (lf 105565532897460) (lf 85767544438812) (lf 105565532897460) (lf 105565532897460)) (node (lf 1135028616763637916) (lf 9298276011418640646208) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056383) (lf 7969822176946659196936) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 13422460963) (lf 8117540271112959230008) (lf 4362346513)) (node (lf 1459221259480481796) (lf 864786790262095912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738601) (lf 9150566962934502342742) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490079) (lf 909818389160312844) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 6789167512429386874900) (lf 9597689991)) (node (lf 16040452263) (lf 900822189719633936) (lf 16040452263) (lf 16040452263)) (node (lf 7583948817) (lf 927837186387722286) (lf 7583948817) (lf 7583948817)) (node (lf 2007157) (lf 882803389875388466) (lf 2007157) (lf 2007157))) (node (node (lf 10805715081) (lf 95668450738200) (lf 9002776810074652622884) (lf 10805715081)) (node (lf 1098979476296319140) (lf 1135007169977434136) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248486510676) (lf 1080976072969682998) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056315) (lf 1098953083653816328) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 95668451049518) (lf 990883184466690086) (lf 10537361547)) (node (lf 1126004372998078634) (lf 8043591149838238384156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 136352864600148) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 9002902895471056437256) (lf 17249018097) (lf 17249018097))) (node (node (lf 3557105701) (lf 117661435977814) (lf 7969939303522319876164) (lf 3557105701)) (node (lf 118211393167559) (lf 837769590141796392) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 972852292678778888) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 828760191729549324) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9739988966106397196292) (lf 3244397) (lf 8707691946493453205524) (lf 9739988966106397196292)) (node (lf 32439284441139) (lf 1135019265948090384) (lf 32439284441139) (lf 32439284441139)) (node (lf 981902380672499858) (lf 7896071253637961613364) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664461493) (lf 1062957271447273535) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 89620666974236) (lf 7748515306650433257508) (lf 14161240211)) (node (lf 135801968418983) (lf 13422460952) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 112162668970042) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 7231862342004387381256) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 112163273752630) (lf 8707755008982864412714) (lf 121506572230805)) (node (lf 8389140533) (lf 900825489059872796) (lf 8389140533) (lf 8389140533)) (node (lf 1990819) (lf 1135020369486250062) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 9003074032256896827400) (lf 3326211) (lf 3326211))) (node (node (lf 819750800901554310) (lf 138549404860500) (lf 9003002008747719229510) (lf 819750800901554310)) (node (lf 118760746303684) (lf 1135009369000722472) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507057823949) (lf 107758515421196) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506497) (lf 909834881834975244) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 1062957271447273484) (lf 155653)) (node (lf 31338833174565) (lf 1135024766928781398) (lf 8707836091368343273546) (lf 31338833174565)) (node (lf 1663051) (lf 963875879145439272) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 118753631862796) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 79174032212100) (lf 3457393) (lf 7969876226739257507860) (lf 79174032212100)) (node (lf 102816619602099) (lf 9298122862643030704144) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369477) (lf 927851486481334324) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135041812513980596) (lf 909835982755938374) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 9002893903664964468772) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 138551887888408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 8043744288718243676218) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 8117306057544056471560) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120957017759898) (lf 1080971125167358006) (lf 7969822200036403380274) (lf 120957017759898)) (node (lf 1024053) (lf 112163609083932) (lf 1024053) (lf 1024053)) (node (lf 7852597349) (lf 138552156323924) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 828743699054886924) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3211601) (lf 1062968266563715084) (lf 1335435)) (node (lf 102816082649227) (lf 900805697044971536) (lf 1098997064119681112) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 131955086458920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 81370840555540) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3375485) (lf 8117540251321749930004) (lf 13624369291)) (node (lf 3557187621) (lf 100059182333976) (lf 3557187621) (lf 3557187621)) (node (lf 51132995510293) (lf 9298086853637220974644) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 1098993765584617535) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966516703364) (lf 1080953531236483100) (lf 9003001990056021557284) (lf 98966516703364)) (node (lf 31339638497305) (lf 1135024762163740696) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492372788973043740) (lf 7896134310629814681664) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007711) (lf 8707628889501600137224) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 112163072270400) (lf 882806689014251576) (lf 1269903)) (node (lf 565315) (lf 8043708243428550230044) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 9298140911126400680014) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 945846087204503564) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 738671709728833556) (lf 10000343173)) (node (lf 7315169293) (lf 1134986279256391696) (lf 7315169293) (lf 7315169293)) (node (lf 7449731147) (lf 1135039055815114792) (lf 7449731147) (lf 7449731147)) (node (lf 7718199347) (lf 860280998456541222) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 747687705076613156) (lf 13892706439)) (node (lf 101716973740197) (lf 98961684070424) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 9150449851752004452406) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 765686706262343688) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054144109948558278664) (lf 131952334995496) (lf 7453367402570055188518) (lf 84628054144109948558278664)) (node (lf 136352328261812) (lf 1134992876326158364) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832836769) (lf 131955087179888) (lf 14832836769) (lf 14832836769)) (node (lf 2105473) (lf 7748515291257270468616) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 119860190797914) (lf 1062950674377801784) (lf 1319057)) (node (lf 125907840311429) (lf 1135002771930857512) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044840) (lf 134153237332063) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309861) (lf 1098969576328445964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 6789203541226405904404) (lf 13355835527)) (node (lf 12953444497) (lf 109960827142160) (lf 12953444497) (lf 12953444497)) (node (lf 22549495824) (lf 1135002771931168814) (lf 22549495824) (lf 22549495824)) (node (lf 112434676557187077582389300) (lf 972882535221231672) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422724115) (lf 13423370264) (lf 9002812838871671652388) (lf 3422724115)) (node (lf 1499191) (lf 109964048203800) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 8043744286519220420662) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599027) (lf 6789068426640514777096) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 8707664936990316838954) (lf 12550627467)) (node (lf 532539) (lf 7084369465202851627036) (lf 532539) (lf 532539)) (node (lf 1990885) (lf 1135024767264325718) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 8117513223126915891208) (lf 2105537) (lf 2105537))) (node (node (lf 125355399856260) (lf 136353133650040) (lf 8117540277710028996676) (lf 125355399856260)) (node (lf 127008023109831) (lf 963870381587218472) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 105013292728332) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 1098976173398310924) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 108858631045132) (lf 155659)) (node (lf 57728185999399) (lf 1135039058432458864) (lf 1098989367538286666) (lf 57728185999399)) (node (lf 12175328513094792527882) (lf 1135012667535654952) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 129755190755340) (lf 1957999) (lf 1957999))) (node (node (lf 109960827576454) (lf 3277173) (lf 9002893894868871446548) (lf 109960827576454)) (node (lf 133603213615283) (lf 85764591550488) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045651) (lf 1117002670831239220) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 1062958370959122502) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 864780749122306076) (lf 7969903257133114802212) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 119860458373144) (lf 35737953558581) (lf 35737953558581)) (node (lf 990912328639266970) (lf 109964048367680) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224719069) (lf 6272640657369000624136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 112162669617210) (lf 8707746006181656166450) (lf 778273)) (node (lf 516155) (lf 1080973872201596956) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1080983771027472474) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 972858889278226444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 134148204068876) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 8855139796094808195088) (lf 1099008059235991656) (lf 1053944579064422562)) (node (lf 121509793849541) (lf 1135020364117164072) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211053) (lf 860288694903832612) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9003001981259928535060) (lf 9887580933094851559428)) (node (lf 64324987412517) (lf 13690535960) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1116991671688134708) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1062968266563772504) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 6789167522324991524902) (lf 5838921751)) (node (lf 66524816023593) (lf 810733698323644444) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 963875879145603136) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 801715507442368520) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564815) (lf 1116999922857476160) (lf 891813888269008952) (lf 1564815)) (node (lf 1614019) (lf 1116978477548601372) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1080981565829988436) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 1062939679260966924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 6789149498030877360148) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 918833289694183440) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532717199) (lf 819750795330633774) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 860288695306485802) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 112163273441296) (lf 7231889378995314442276) (lf 1140973581)) (node (lf 134702322573477) (lf 1116991671687872536) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108004270018969750) (lf 981894682144096310) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956054201) (lf 891787497707765768) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107194376) (lf 138551552344104) (lf 9002893904764476096550) (lf 84628054252200188107194376)) (node (lf 8254873651) (lf 6862999529118679597084) (lf 8254873651) (lf 8254873651)) (node (lf 140752254075040) (lf 963883583377424462) (lf 140752254075040) (lf 140752254075040)) (node (lf 8658034801) (lf 8707745983091911983112) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 138551888207996) (lf 8117459212916736180292) (lf 352291)) (node (lf 1026930679425286276) (lf 112162266054696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 738665112055087112) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 891806189405683724) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7231952420594004721684) (lf 7305658333200028598407)) (node (lf 12886327440) (lf 1135017066924834832) (lf 12886327440) (lf 12886327440)) (node (lf 102158438020456222141603906) (lf 900822192135553076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187076642734132) (lf 909834883244310596) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10134659219) (lf 13086916632) (lf 7969822192339821985828) (lf 10134659219)) (node (lf 101717107957927) (lf 963875879145439256) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 918839889582620730) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 666607518621007880) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 112163273736244) (lf 7969822195638356869162) (lf 1286173)) (node (lf 3959857181) (lf 7084387479601361141788) (lf 3959857181) (lf 3959857181)) (node (lf 1990887) (lf 1117024662405972080) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 972852293282758664) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 963883583041880142) (lf 990899677141106756) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 864793387331960872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 105014500835340) (lf 7584194661) (lf 7584194661)) (node (lf 3473719) (lf 945857082320945164) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 111057654333452) (lf 1204357)) (node (lf 57727112224777) (lf 702640708586242064) (lf 990907373722501202) (lf 57727112224777)) (node (lf 129206509478091) (lf 119860189937704) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194347) (lf 738671709124853780) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3408249) (lf 7748542319452104507412) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 864776894657298456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 963882482523619380) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 990902975072010314) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371656237060) (lf 112160655302684) (lf 8117513238520078680100) (lf 83418980840616371656237060)) (node (lf 35737953558553) (lf 963883575726948376) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1135017070146060352) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975724) (lf 747672311913824264) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778263) (lf 963877535123947578) (lf 8707809056576439468082) (lf 778263)) (node (lf 1564859) (lf 112160655704092) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 963883575726997582) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 1098959680723648524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 6567779561946705330196) (lf 2483101701)) (node (lf 352293) (lf 819734300642836496) (lf 352293) (lf 352293)) (node (lf 1062970472097464516) (lf 138546787287080) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194349) (lf 909817291058266148) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 3441023) (lf 6272640672762163413028) (lf 5301985295)) (node (lf 7852204085) (lf 138546786926616) (lf 7852204085) (lf 7852204085)) (node (lf 119311441748167) (lf 9298122882434240004148) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 1098999263142862940) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 107215269134376) (lf 8707664934791293583398) (lf 14429642887)) (node (lf 136901614297269) (lf 109961632088092) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 8043744292016778559552) (lf 14832738461) (lf 14832738461)) (node (lf 2105535) (lf 7305739390291907379208) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 13691846851) (lf 8707773031077955321912) (lf 4362346525)) (node (lf 1613893) (lf 9298239962830412316700) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1135039055815114836) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 828753594659684364) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 747678908983590932) (lf 2617319431)) (node (lf 11745452175) (lf 9150395787665754980368) (lf 11745452175) (lf 11745452175)) (node (lf 130855776895118) (lf 112161863663662) (lf 130855776895118) (lf 130855776895118)) (node (lf 16846315699) (lf 105014769811498) (lf 16846315699) (lf 16846315699))) (node (node (lf 2214731785) (lf 89620666875928) (lf 8117333094534983532580) (lf 2214731785)) (node (lf 134702591025301) (lf 112162400288792) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 927853685638807606) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531563521802424) (lf 990866690986311688) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 9002956955159259398182) (lf 6107389979)) (node (lf 138001260109979) (lf 7600869292068403839004) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 117661166649428) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 8117459179931387346952) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 13691543636) (lf 8117477227315245695044) (lf 1400995)) (node (lf 12027664488512300269574) (lf 981883680853491752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 891787499385962504) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 93465468026892) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666164743) (lf 3309929) (lf 7969822183543728963604) (lf 22541666164743)) (node (lf 131954281660560) (lf 981896878617214992) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 918839889179967540) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 990899676537126980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 136352529055768) (lf 9002839860469435924516) (lf 12013723795)) (node (lf 135802102669479) (lf 1135012667535654936) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 112163609329722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 6272631650169745866760) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361941) (lf 1135006073083625524) (lf 8707746001783609655338) (lf 6241361941)) (node (lf 8389091357) (lf 8855274910680699322396) (lf 8389091357) (lf 8389091357)) (node (lf 1925315) (lf 981897982155374670) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 9003001974662858768392) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120682653817520134) (lf 117660831105108) (lf 1098986069003403332) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 981886979388424232) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 97862910623756) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408193) (lf 1062950674377408524) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 115455700910092) (lf 1204359)) (node (lf 10920940896786378440712) (lf 1134986279256260624) (lf 1098993765584797778) (lf 10920940896786378440712)) (node (lf 129207314800843) (lf 113263388508200) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 909808494965243924) (lf 16040943823) (lf 16040943823))) (node (node (lf 80396297311661228071944203) (lf 3506553) (lf 8117513229723985657876) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 1080949679992307736) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1135019268364009524) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 972892974609006674) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 927848736091652124) (lf 972867686445547556) (lf 85771907383428)) (node (lf 66524279136281) (lf 131948912214040) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 981896881838440512) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204256988) (lf 6789167505832317108232) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1319063) (lf 1135009371618508858) (lf 1062947375842918450) (lf 1319063)) (node (lf 11806492703664705568800) (lf 1117004868243882012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 9150548944137946316878) (lf 16443547845) (lf 16443547845)) (node (lf 3227925) (lf 828752495148040204) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 7453223277486374420500) (lf 4630618117)) (node (lf 892971) (lf 963849490866176016) (lf 892971) (lf 892971)) (node (lf 1062970472097464516) (lf 1135024762163740712) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913395) (lf 105014367158308) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892722831) (lf 878287698908119056) (lf 7453232293481722200100) (lf 13892722831)) (node (lf 3557072917) (lf 864790088797028376) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 9298276004821570879540) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 1099008059235991647) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143619751945) (lf 113260637044776) (lf 8117396146029278461990) (lf 18143619751945)) (node (lf 1116998273120780468) (lf 963856087935942684) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778331) (lf 113263389507662) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8117396129536604045320) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 13422460995) (lf 972878681561825336) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 109962840096808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 9298140915524447191126) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 945847186716147724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3293533) (lf 7231889370199221420052) (lf 10134560903)) (node (lf 16040452239) (lf 900825488254566416) (lf 16040452239) (lf 16040452239)) (node (lf 22549495886) (lf 963865983540953134) (lf 22549495886) (lf 22549495886)) (node (lf 68727597867093) (lf 97863514710066) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170760) (lf 107214463729688) (lf 6789203550022498926628) (lf 87970662170760)) (node (lf 1098979476296319124) (lf 864793387331960856) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549287205854937112) (lf 1117004869988712502) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 8389615723) (lf 6051198663690790535176) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550643867) (lf 107214061338670) (lf 1062940778773151782) (lf 12550643867)) (node (lf 1126004372998078618) (lf 8855247889082935050268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876611) (lf 138551887888468) (lf 876611) (lf 876611)) (node (lf 2105593) (lf 909801898499457032) (lf 2105593) (lf 2105593))) (node (node (lf 6778331173) (lf 119860459233370) (lf 8117513256112264724548) (lf 6778331173)) (node (lf 127007486189767) (lf 864791188308672552) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 990866691188293640) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 882803388063301644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061023700435124228) (lf 3260781) (lf 9002839851673342902292) (lf 9740061023700435124228)) (node (lf 92484965266054652776169490) (lf 7896134284241535614992) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089988771729391762) (lf 8043645206227906461748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 1062957277017636932) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 107212853018652) (lf 7969876235535350530084) (lf 14161436819)) (node (lf 135801968418967) (lf 117661166649368) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 1117004870257147962) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389566573) (lf 7305649318299359805448) (lf 8389566573) (lf 8389566573))) (node (node (lf 121506840682645) (lf 927848737836482614) (lf 8707836073776157229098) (lf 121506840682645)) (node (lf 532509) (lf 918839887569354780) (lf 532509) (lf 532509)) (node (lf 1597603) (lf 117661435084884) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 738671705165299724) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652258) (lf 138551552344148) (lf 1062958370959196230) (lf 1035927981531652258)) (node (lf 972888033719779464) (lf 109964048203816) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091597) (lf 108858027065356) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522881) (lf 945863679390810124) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 1098986069003108364) (lf 286725)) (node (lf 22542605918217) (lf 1117012567442522202) (lf 9002983996548232970314) (lf 22542605918217)) (node (lf 58829174300683) (lf 981890277923356712) (lf 58829174300683) (lf 58829174300683)) (node (lf 1135039063399416012) (lf 120952655151116) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 900799099506311300) (lf 3482023) (lf 8117450179329202356244) (lf 900799099506311300)) (node (lf 100617462112403) (lf 9298140877041540218896) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610195) (lf 109963243061300) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982748852) (lf 972886377539240006) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 7969885242734605287460) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 113263388508184) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 9298276008120105762874) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 738665112659066888) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120956816408724) (lf 1135007172595253302) (lf 828760194950823986) (lf 120956816408724)) (node (lf 8389042205) (lf 927851484870721564) (lf 8389042205) (lf 8389042205)) (node (lf 7047258181) (lf 981902380201885782) (lf 7047258181) (lf 7047258181)) (node (lf 3391755) (lf 882786895388639244) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1597579) (lf 3244369) (lf 1098997064119549964) (lf 1597579)) (node (lf 129205167055019) (lf 918820095554453520) (lf 9003074076237361938520) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 136353133035560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 1062930883168428052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3391869) (lf 972858890352525332) (lf 13624500363)) (node (lf 3557187605) (lf 102258474024984) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045589) (lf 963869282075836468) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 1098993765584724050) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1080971123422527516) (lf 1062939679261524004) (lf 1237015)) (node (lf 66524279119913) (lf 1117024657037197336) (lf 66524279119913) (lf 66524279119913)) (node (lf 1567320846287667228) (lf 8043708263219759530048) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 974959) (lf 9002776794681489833992) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 112163273834560) (lf 8707746009480191049784) (lf 1564827)) (node (lf 581699) (lf 8855364982673246896156) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 9150666037728258162766) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 972867685371379724) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 8707601874500905631764) (lf 11074084997)) (node (lf 892941) (lf 783705505637187600) (lf 892941) (lf 892941)) (node (lf 5302181903) (lf 1135043453861691432) (lf 5302181903) (lf 5302181903)) (node (lf 16577896691) (lf 882796792805621798) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 109962102702096) (lf 8707610890496253411364) (lf 13892968591)) (node (lf 101716973740181) (lf 963869282075574296) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068102) (lf 112163609296950) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141303956283609) (lf 801715503818178568) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054252200188107210772) (lf 136350381572136) (lf 7748515307749944885286) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 918829991964557340) (lf 1531963) (lf 1531963)) (node (lf 17248755873) (lf 136353133691000) (lf 17248755873) (lf 17248755873)) (node (lf 8658067577) (lf 7969876220142187741192) (lf 8658067577) (lf 8658067577))) (node (node (lf 1581217) (lf 131954818441328) (lf 1098979471933636664) (lf 1581217)) (node (lf 1026932878649893058) (lf 837768490630152232) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282196226605860028456) (lf 74773166129160) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326245) (lf 801734195516096524) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 801722104512135188) (lf 11208417415)) (node (lf 16174817455) (lf 981894679593959440) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 918834391621746740) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582258228) (lf 105015709335608) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5570207763) (lf 13691543576) (lf 7231952429390097743908) (lf 5570207763)) (node (lf 31339772796967) (lf 112163071459352) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 9298122883533751631926) (lf 16711885001) (lf 16711885001)) (node (lf 16980599019) (lf 7231790284410349322248) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 837768497676632116) (lf 9002812842170206535722) (lf 14698111115)) (node (lf 4362559517) (lf 918834390011133980) (lf 4362559517) (lf 4362559517)) (node (lf 1876163) (lf 1080983770759037018) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 945830695518486536) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682161262724) (lf 138552156905596) (lf 972885278631592004) (lf 1026919682161262724)) (node (lf 118211393151111) (lf 1080963973643681832) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 81370235961356) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 882806686598234124) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 1062958370958917644) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1135039060579942512) (lf 9003074068540780544074) (lf 57727112241161)) (node (lf 12175328519691862294538) (lf 13691846696) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 129749620613132) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960827576452) (lf 3309941) (lf 7748524305053594992660) (lf 109960827576452)) (node (lf 133603213631667) (lf 810733698323546136) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 1135017069340753972) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1098987168514957382) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237074) (lf 878307490923020316) (lf 909817291662245924) (lf 83418980840616371656237074)) (node (lf 31339772813337) (lf 131955086458904) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820241050) (lf 981894682815184960) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224653533) (lf 6567788562548890320904) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221207) (lf 112163273785402) (lf 7453376416366379712562) (lf 221207)) (node (lf 516151) (lf 1117002669220626460) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1117012568046501978) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 990873288056143884) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3162451) (lf 1099008059235991564) (lf 1089541)) (node (lf 1053937981793255562) (lf 9150287701274697891856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886871749) (lf 117653516222504) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211049) (lf 882810541331480612) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 3359103) (lf 1062930883168501780) (lf 1171471)) (node (lf 64324987412501) (lf 5637472280) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 1135006070466052148) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 1098997064119607384) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 95668450738216) (lf 765703203097755686) (lf 12282159251)) (node (lf 66524816023577) (lf 819740897712603164) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766861) (lf 1080969471202066496) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105595) (lf 8707664918298619166728) (lf 2105595) (lf 2105595))) (node (node (lf 855771900466610318) (lf 1135012670153392192) (lf 8707755016679445807160) (lf 855771900466610318)) (node (lf 1630403) (lf 1134992876326518812) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1135024762163740756) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 1098968476816801804) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 7231871355800711905300) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 810727103401459728) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 864786791604420654) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 882810541734133802) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973577) (lf 1080971122617221136) (lf 7305676355290286866468) (lf 1140973577)) (node (lf 134702322573461) (lf 1135006070465789976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 1080973873946427446) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284696) (lf 909801896485683208) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269787) (lf 810743601377476654) (lf 891803992664358950) (lf 1269787)) (node (lf 67623924883483) (lf 7084360458003596869660) (lf 67623924883483) (lf 67623924883483)) (node (lf 17181671584) (lf 981897981886939214) (lf 17181671584) (lf 17181671584)) (node (lf 8658034753) (lf 9002893888271801679880) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 138551888470140) (lf 8707755023276515573828) (lf 417827)) (node (lf 1026932878448541828) (lf 927840484519739432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742763) (lf 747672311309844488) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 945849385739436044) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3211625) (lf 7305739396888977145876) (lf 1122313)) (node (lf 16107700398) (lf 927853683088670736) (lf 16107700398) (lf 16107700398)) (node (lf 102157552558725185994768402) (lf 918836590645035060) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 945863686705791044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 117658683621400) (lf 8117396144929766834212) (lf 10403094675)) (node (lf 101717107957911) (lf 981890277923356696) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 864793388674187322) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 8707529810309797806088) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378253) (lf 98961684070435) (lf 828755796904312874) (lf 1946378253)) (node (lf 8389091381) (lf 900822190524940316) (lf 8389091381) (lf 8389091381)) (node (lf 1892547) (lf 1135039060915486832) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 8707836055084459556872) (lf 3227907) (lf 3227907))) (node (node (lf 30239321546759) (lf 981897981551394894) (lf 8707854102468317904964) (lf 30239321546759)) (node (lf 8486466154191170060422) (lf 109963645501480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 91265840758796) (lf 8389533805) (lf 8389533805)) (node (lf 3506487) (lf 972878680487821324) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1098989367538040844) (lf 1335429)) (node (lf 57728185999369) (lf 79167521751056) (lf 8707854110164899299410) (lf 57728185999369)) (node (lf 113813212455051) (lf 131954818023464) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194343) (lf 765693306889125908) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3424633) (lf 8707773011286746021908) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 109961631989784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076869) (lf 981896881033134132) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130775) (lf 111057654505546) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 112161126055964) (lf 945846088681275428) (lf 99516339626131)) (node (lf 66524816023607) (lf 981897974504865816) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 927853686309896256) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 8707610875103090622472) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778255) (lf 981891933633462330) (lf 8707836078174203740210) (lf 778255)) (node (lf 1564855) (lf 963882480913006620) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 981897974504915022) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 747687700647411724) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 6789140490831622602772) (lf 4630585349)) (node (lf 2885984269) (lf 109960826781712) (lf 2885984269) (lf 2885984269)) (node (lf 120960038027460) (lf 981902372551442472) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248952557) (lf 945846088077295652) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956875) (lf 3506559) (lf 6789149506826970382372) (lf 9731956875)) (node (lf 31339638464533) (lf 864786790262095896) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 9150566944242804670516) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 129749620686943) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 13423370280) (lf 7231952430489609371686) (lf 14429905047)) (node (lf 136902151184567) (lf 112160655343644) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 9150548936441364922432) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 7453313342881852227592) (lf 2056439) (lf 2056439))) (node (node (lf 2214797329) (lf 113263120769102) (lf 7969939296925250109496) (lf 2214797329)) (node (lf 1459221260487139394) (lf 9298275991627431346204) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1108016365720617126) (lf 1135043453861691476) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440927) (lf 882796790993436684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 8707610881700160389140) (lf 4764803079)) (node (lf 16040452267) (lf 9297969740255699828752) (lf 16040452267) (lf 16040452267)) (node (lf 130855776862350) (lf 1080976072432812078) (lf 130855776862350) (lf 130855776862350)) (node (lf 16309182643) (lf 1062942977796333610) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 107212852920344) (lf 765702103586127908) (lf 10035172900632860393480)) (node (lf 134702322458773) (lf 981884780365135896) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882073) (lf 112162400534582) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315055288) (lf 74773770108936) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590957988797898440714) (lf 109964250431534) (lf 972868785957175334) (lf 85232590957988797898440714)) (node (lf 138001260044443) (lf 810733700471226396) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 119860189937748) (lf 876647) (lf 876647)) (node (lf 2105597) (lf 891787499989942280) (lf 2105597) (lf 2105597))) (node (node (lf 1466531) (lf 13691805780) (lf 8707773037675025088580) (lf 1466531)) (node (lf 12027736546106338197510) (lf 1080962874132037672) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 909801897895477256) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 1062942977795899404) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 8117396136133673811988) (lf 13745036271621)) (node (lf 16107700368) (lf 1080976070419546128) (lf 16107700368) (lf 16107700368)) (node (lf 120410953375891) (lf 7600923348458071916596) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028021) (lf 107764958167108) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 138549404860440) (lf 7305793448880598712356) (lf 14161207443)) (node (lf 135802102669463) (lf 13691846680) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 1080973874214862906) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 6567779555349635563528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6241361933) (lf 837769597188259894) (lf 9002893906963499352106) (lf 6241361933)) (node (lf 532533) (lf 9150422815860589019164) (lf 532533) (lf 532533)) (node (lf 1925283) (lf 1080977173957705806) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1062924286098735112) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 119859854393428) (lf 9003074065242245660740) (lf 100617059360903)) (node (lf 119310502125705) (lf 1080966172666970152) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 105015708942348) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440961) (lf 1098979471933243404) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1062964968028782604) (lf 1335431)) (node (lf 10920940896786378424328) (lf 702640709391581200) (lf 9003074072938827055186) (lf 10920940896786378424328)) (node (lf 120410416439435) (lf 13690896424) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 945837291984273428) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3539321) (lf 945837292588253204) (lf 11476787339)) (node (lf 3825639475) (lf 1116978477548142616) (lf 3825639475) (lf 3825639475)) (node (lf 48933972254741) (lf 927840484922605620) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 990907373118521426) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 107212853379100) (lf 8707836070477622345764) (lf 98966516703378)) (node (lf 35737953542185) (lf 136347495596056) (lf 35737953542185) (lf 35737953542185)) (node (lf 1567320846287716436) (lf 1080976073640771648) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1056891) (lf 7231889363602151653384) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 9003074055346641010738) (lf 1319055)) (node (lf 12953526433) (lf 1135019266753396764) (lf 12953526433) (lf 12953526433)) (node (lf 16443547813) (lf 9298122896727891165262) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 882795691481792524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 7748371182666264117268) (lf 2483200005)) (node (lf 7315218445) (lf 981863889644093456) (lf 7315218445) (lf 7315218445)) (node (lf 129757137707204) (lf 1080983764853276712) (lf 129757137707204) (lf 129757137707204)) (node (lf 8255348851) (lf 90166933577764) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222795) (lf 89619861667856) (lf 7748380198661611896868) (lf 11745222795)) (node (lf 7852171301) (lf 109963242799128) (lf 7852171301) (lf 7852171301)) (node (lf 135804250415255) (lf 900825490804703286) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955257345633878072) (lf 666607512983797768) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759285257) (lf 113262784528424) (lf 828753597881057318) (lf 31337759285257)) (node (lf 1116998273120780468) (lf 981870486713860124) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778327) (lf 13691846740) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 828737105206640648) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 13423370324) (lf 8707836081472738623544) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 112161863352360) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 105013293342740) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 972868784883023884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 765693307493105684) (lf 11208302727)) (node (lf 131403384971431) (lf 918839886764048400) (lf 131403384971431) (lf 131403384971431)) (node (lf 22549217296) (lf 981880382318870574) (lf 22549217296) (lf 22549217296)) (node (lf 68727597867061) (lf 1062947375842582578) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 102265520603160) (lf 7231925407792333471780) (lf 1204243)) (node (lf 9002839869819446395028) (lf 109963645501464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248486510616) (lf 1135019268498227254) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389615707) (lf 6124985639985762959368) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 1098969576328986662) (lf 14698127515)) (node (lf 1126004372998013082) (lf 9150395794262824747036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106994141370981130044981282) (lf 981902379933450326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 8707773004689676255240) (lf 17249018049) (lf 17249018049))) (node (node (lf 88255274414891845003001860) (lf 131955086876784) (lf 945863680867319876) (lf 88255274414891845003001860)) (node (lf 113812943986823) (lf 109963377033256) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 74773770788872) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 891810587452260364) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 7305793440084505690132) (lf 9740061028098481635332)) (node (lf 92487031319406406334308386) (lf 981863889644453904) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 9150449850652492824628) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9298276040563618513076) (lf 1062957271447494724) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 8117450188125295378468) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 119860189937688) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 1135019268766662714) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389566557) (lf 7453223270889304653832) (lf 8389566557) (lf 8389566557))) (node (node (lf 87971467575444) (lf 107214598209590) (lf 990885383489945642) (lf 87971467575444)) (node (lf 1024065) (lf 864776895999770652) (lf 1024065) (lf 1024065)) (node (lf 8929278100447367282850) (lf 119860458373204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 747678904554258444) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583015338118) (lf 981902379597906006) (lf 9003074066341757288518) (lf 1035923583015338118)) (node (lf 110514207752328) (lf 112163071459368) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127590605) (lf 111057050353676) (lf 139104127590605) (lf 139104127590605)) (node (lf 3547567) (lf 972885277557686284) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefa404c85f1011079e2d0804f03cd1e8642f87a0a583202c3d1c7f10f454afe02781e4a57b14d42a74f499eca3dd42488f48a5774aec253848f1ed54aee7b284951ee94ae62b5856d0ded4ade2b185650ded49062da92408e771cec39c873703f20c240d48262a56b02f422a52b387261d940e383a2a5631d942a752af8c220e44058824ea52f074416b9296a55b0e942c683baa5571f843cc52a5a5021d4c3a152958eca4a52951c141094204423f0c8a10fc14a860e882d1252f012c0f35295838e1542949c0bd01b94a4607e848085d30e3c174407b806e0eec03d928d8ed2200a945c03707754a1e1d78065018e0fc20ffc1d300d6096c0ff47d991621f62942c1a1035a03723d9c8a90f654a0e3478192a5031b9c372857ea4ff1774313524583a607fa920c1d3248946ee063924083270e3c0f6861104a2064c1755185872a1bcc732c6150e8521ee1ca86f50e85062602683ca830f061c0cd81888f930abc25480e502251e06195831919811de62c481de8ee316ac02c83d88edb01f43e0876991461e020f0d1bd0eda43b494981e08e2705b427586f90a7507860f08f3b0eda43b410a81c90ed24a548e085812546078479d91a30ed21c4c8d883a90b021f143bc880907751db62cd91bf048e3fba36cc6eb0e851b5636c87310da91da601b80352542468a389c713074a1f22389c7c910f6159c2b183b5252220243bc87c50ed21c4c214876d0b3610fa3b6c1e11e764a548e0858121da072410a92a28e271da494a91c10ee2078479d929110061db43c083b51cca104c389859b230a08548764713a37647048df86fb080618c46ae8d590eaa1ba4389518583c23cec7f7840301a2461403e5277907a22c43d251858ace158402980572505399694a91c10ee207841da92808ed34a548e0877103c24a44401876d104a20043b4882f076a399427584f724ee46dc83a864108e6037c075918524fe4a062018d3ea4ff10c429885a300960b2c0914e6590f6078479d85670ac610a42158431088246fc7f780d10c6211823b8c4a90946124483a91bb236e03cc3b8487b9fde029c946916c9033495c40047718ace1594248928a83c307848df8fef0b36090487641e183c21dc48d880a722da08fc7f747718b9a078494290ed0b42468c94a91c10b0218c43b8880d8dfa17c23b8c3a50122008c2c085670aca21dc43d87690ee22064402840f076e13ac24892808f9320348d141e183c243b495281e121da010c1d281c90f924a548e085811cca01147f79075058649f440487790f8a077c11b928722d939960f090ed008607243e49295238216042b48567005a399440487790f8a08d48b6928703be0b0c156907501e246120f0c7c9252a0782732c3a524fa0efc83a849101e646da0f0c5690ace011c016859b237e158c732823d22da08bc118825503c24a5c14582dc8f931f2493f90ed00864a968d192938b324a4a93fc7c90b4249fc8d147c99fde1f2495290ed0b36091c8df52a9900a4a9e448887aa54b017c89d81cb252a47042c0820925470afc0ef480d8b42166494990ec8f9301848d58053003a20348d187c92543168487647c9803a014c03091ab101a468c2cc91bf0f9208e48b6480d8f8a1de440487bf0ed220342d383a7252a47042c085670aca0f641de84ad092211f48db47c980c246ac2d3805f22761efc3b487c900a6072c10481f304924a7e2b48563045d4a7637e866aa537169c94cc6310b814a5e2b48567008a00b493080db01094a1e2b4856104124a1a94ac59f21da165c949d285237d4a462c083ba8eeb1dd4446866aa51f1a8c09b8304a51b08fc11b91bf0b3643b2945d1b709ee11fa944c81911422002943d13b04a607fa942c2451fdd4a0e1f691aaa50311fc8db527f807a3fba93ec591008212a41df527b892a039c08952798d4604dc265527789d613dc8db83ab0c82039c239527582261f0c3cfc87f0f3d49ce095868d24e3052c35e926f8f5a218444e4125871e04a434782eb0d7a1fa44588892823f1ba4287408f824a005408f408d811e0044046526b876249aa936d261023549ae2f280a7084d49a6379835aa4c303bc07681aea4bf49843e452558b4e497c92d52418c4a115238ec62508b10f261d683c88e371c6c397871c8f9f075c16792408013002400192548efb1df43e747cd8f9a205642f8814a4cf228440c5265875a0f3a92bc7691019001e00380050552495a931c3ad0b420f3a930c8a110d9493e1d6924ea4bf20542e1877910e94976407881a906b1dd441a525b801200042d383d6a4b310cc1e7486f8eda21ba92bc3490c860a0a407c76d101d49562e6840ca4a7074416881e08fc70eb41e647cb8f96228c3f152518b42166c8f9524f8b3a0f3a926c1d103c1492e078812283cb07440f2479591421f220f4c1d103d1182e4438794826b04c409a802c8c0f182c2b18606a49304cc097802ca48f057c287524580d60802921c2c701e20a5a343c0ab01ad1a0634385650d014906078864d052d48fe0ce81a3030948f639983af0762116291dc17b02fa06ba91ac19f034a061214fd235056a0a7c15890e4a47311a44ed52378e6a1cbc0ae835ca46b48d415482bf21b948d687a82a5231148ce0318067035d48c61d2849f077148be9179231006200d47be5231a45e3b7401d8ebea45f00cc01c803f1d81) (ReplayFast.packedGroup 6 0x22e6023924c916f03f432b8298916b075c97a48b3872e4b62458c1d325f501ee1d2807a915f0c6c94148a989ae49ca453c1d32661228e8ed930a914300cc9514125863a0492343c1b30d0d226629e931a91230e64568488d806e4b12443c6e71cc9218646c894890bf074c98743cf87620f3a42bc8e315b10efe1d283be8ef30e9494541c983921de23e4c0410f9109f60e7827c873b0e2c1ce424f8722093a208c3a908210f4e1d383d287b30e9c1ec42eb871e0baa0fac1cb03e907c60e581f083e7072c0f9425187220942125c391049510361d4840c849b0e4412641df8392077a141c1cf050509fe0e7827e87770e941dd47ff808248c21dbc3a5076d11c61d5847087ab0e9c1ea43d7874e0f5a236c3ab08d911be1d5846e89eb14f427a47b18ffe1ec23fec7ff0ff91f7e3ff87de8faf1ffc3eb47af8ffe1eba0ccc86103311fc643088568f2f21843cb47ad90c21eb2007c7f1001d1f1e3f887c68f1f1fc43c747858fe21e123f3c7f10fcd1dde42f877690bb217c42e482b90be20aa3c6c85f0f191dee443877a910b221c44247dd910e1f723eac8870fa9210644c8840813b22a404e487f9152229a429c8a910a520e6454883890c722c4431478791621e1a428c8b110a120f6458883c8fd322c43f4486b90fe223242dc87f10b5213643f884c82af22440ab485991222162413c891104d2076448881c8f1722443c5484991462122412c8a310491eee45087ba8ecf22843b3482f914220ba396c8b90e5921a6459872c90cf22dc3964865916a1cb2431c8af0e59157e433855e8f7b21942af47bb90c6157a3dcc86b0abd1ede434855e83331eec0cc47b58f7206623d8c7bd03311e263db81988f0f1ed40cc41578f62055a04ec78701391dee3c4809c801f1dec00747778eee003a3b9c773001d1dbe3b7800e8ed71dac00747678ece003a99bc04d24c913ce29e84f2896314fc25844b38a7e12ca205c3a90815103e1d4840e88130ea42044473875611ca996c1d5266d49661d69258a6330e5498c43cd875a0f32973c39325cd4bce0e992f2a6030eb4980530583aa4c12975c39525d54bfe1d992fea523195c948527d874a49f23b8c3a70ee106261d68188a4d30e5493452538096494a131c39904c5078e0e881e284570754115422f83aa08ba116c1d504590f2e1d683ca878f0eb41e3442b876210aa212c3b10849108e1d88422a487075c9214303872e0c0a183c397060d0c261cb830888f30ecc23c4361872a0d821adc39506b50d661ca83588403074c10041fd83a607f2101c1d3040508c60ea82308527075c149429783ae0a5a240c3b3090111ee1d9847a83f7074c0fd43ef875e0fba180c39706010c161cb83048537075c14d429583ae0a5214cc1d7053108ce0ea823287e30ebc1f843ed875e0fb21f4c3af07d10fae1d783ea884f0ec42134429876210a223fc3b308fd0e8e1c983a2a6070ebc99652cf83aa4b3a2bec57d26054a5e2cf929683cf07440f3528f872e4a3a927c04d249d4d2607282812556044a3d4c8990f5107fe2da81fea68f13ec0d7534580820ef29a1c11326834b041de47d391321f4a99fc7ef1087218442147eb91321faa99ec15d02fd4cee3349339877a451e404888e935b451c4d6533784aa027c11753358fb21f42999c7a1111d4cc60319329248949662cc9258a65f17cc2fc857ea65b01ac2da83f0a657075c37586e505354ca606180bf00590ef61d283bca64f00642b381e4a64b15bc0109244a5c72a9431c51dba3b6121c250849d2105476e8ed8495092242128edd09b0952476a65fccbf25c62aac18a8bdea5c70cac9714cbf95ca32fc18c8bfc88fb0ecc23e5147a64a414c2549146a64b1254248904ea647074402392f30ac20792990c49523b94c7e254849523bd4c760b380b7035d4c6e0aa86e308d213ca98cc6eb06b52b46113835a879b01241e64aa58c2e18542bf493582b200b244bc899112d238e471893515520c5c5524935865e0c745ee48e386620c6c1968ad091b3238c46c832f1269238e198832d11c54c5e76b81711dd94c5698a817502ee3afa98aceeb02e23b52989c05f26230114042530f84a608b295fc5a1257d4c363f08800a61742348f5848923c54c2685691f109264862983c3a50082044496083bca5df0d9c5fc447d8cae11f25f4c15b035d2b665f48ad897034bbc5c0836516ed455634f83e1099926b682c91550926453223ec0fd08f925264a489ad065623d2982c3b10bca15fa981c56f004208021aec39506b93316023805f01090f3e21683ce97d33314195831517d13316605831919893b7e76f81711d854c0602783ce95b32b64559831315e54bfe079847ea5fb00640108084a5f74bc497952f9808a047497bc01d01094bd614d802d044a05941af52f380be0802978c5b30b5e1d0a140c1cf05014bbe1b8837d19e14bb61d980f308f94bae375835ca5d334845ce836719f939963aa8e64a5cf1d641d152e5876611f2971cad306262b92970c59b03c94b7e43a878390be1e0a96ec73f24754b6e022808aa5b30c1c96bc1330115405e8088443202d4b568e8844323b10d7e1ca835ea5a70e54375835ea5a305740c252cf8bca029c11852cd8b0e170a965c6230c3e15fa1dcc3a507714b263b08550a58f298c0558b84a58b161c1de52c38e6e1cbc36b43bf8b1a)) (q (ReplayFast.packedGroup 6 0xa02700ce011c1237a2677c37519dd38463b387989c1351b47048e10a8db0e541cb864d059a0a52704d3bb1c1237dca07c2c5281d4eee1ca839705964eea704c1a1034e05fc185865b072a1cd439f83931c121b443578b809c030764a368e00a53b1254320929c9c03380470454638aca15cc3044e01a85237b41ca8397041237e4021947b0f9e518c9dd863b053a0b1c0e487c310d638047088df7092251f63578668a8f737946fc947b008637b410481c90f8a2024a148e0109260ef2a3dc395072e0a7416182950c9a384213ac399072609d292ec05724b950ee03e92df0b8121163d8884527d9497622183d68013110c004925d24b521c640e88709bdb37b4a059285287551e62d385c0a8ef497420654758c964b92a1bd43703bd51ce325857e9cd7025404b8e4f28ae39aa03fc217006e202c401878510de01fc18e92cca8e315ac304546f80220792a36d46d0b12161c717546d9cee165471e546b8fd61e22a34c2e328c60b6aa33c5970cfa15cc30054658ac215ac3025463872a0e5c078829aa8c304ac9f1945fa4de051aa2ec5970e2219f2a2dc4f708f119fe2b9867ea8b3004400e8120867b0e5c1c9833ca6df4dbc0ef5457872a0e64a2ac5e5014e08caa29c84310cd514601a82ad03914df69be85c0a89f173c3dd544d872e0e4c42b544b8ba61032a21c01124c92286a2193331141510e2c282af2885512641a8812a6ff16249bf81c8a88f150405a8198a88b203c3b554438c8650baa20d265002207eaa1fc59924c950f61fa83cca8770e641c9826ca873018404554378f8a20241dd54358b4e0f4aa19c4b5286301841f74d0386ce0e04681542f8d5a1284334542d8c7209baa15c64b0cf950a61ca8397284f03f432b829aa84b01241e54e498c2209343efc7df0e593916116822b0ac6004c0f24ded9bda091c11d8e491c8a508e1ca839926e950861b38c70a83f2d3c5a6836916c150762cc8433078d506e2d3805707b1506625a92eca82f19140758470a82b03cc09054138b3a50461fc83cca81f0e541cb82950526159400a81e8867b503c19e533fa67e12caa07c735072e1cfc1c9833b0da15036023859f03d1502e1cb83992813017c0fd53ed89ae4fb2a03c38d0dc2218a636cb51191e0dd463653838caa4e0aa02c7610f65500e0e292c882231d9c3cc8110a803068c28953ff80aa00dc03f928d07714ff60b486f50a1d4fee05b80b900594e5e3ab9396a7f31a1c99dd33b07394fde0e392b0a7eb1a8418453f3838215329f8c1c50aa14fbe348812d05d54fb6095868d09614fae2ca83bca7d30c74094868f05d54f9e2de91c4a39347248e286b12459472635686b323914f9609b84cea7c71a3435c53e182b205fa9efc0fb01ee06ba9eec18525a2056c11853dba4c24f66022811ca7af04a40958cd8a7ab0e540ae81aea737031430c939aa7a705741af53d194d635b422d8d50959b08bc30e8acca79f18940638456a6a703049a953b5825a4ed29e6c29d27760a7a9e5c04d02414f262ed822ea78f14dc0e092d0a55f06ec95787510fb21fcc1ce53c5834a4cb41af53c3825a1a440cc87ef05d14f062cb867ea77f01540fa53bd82961eb43f753bb81e20a4a9dcc13709994ede1d983b10a194ed634882e8a763104c9d853b38cc6042c85653b18e5e1ccc28881a508a94ebe3d48788a75b069428853a98f1e202a65ec86f1005326e0c39235030a4ea406e493588ae06bc1ef893498ff07049bb4855993621540e0930f0a9e32f43b28c7ea7530114040939099374ea464d53aba6da0e729d4c53510a94e9e930812098ff0dfc63f5385872a4e129ccc0451cca00b29b1cf791e16084c7a14cb787b61142659c045195b39940424b5f80920f2242ac85518fe0df45af4c8d8f521fdc1ce4acd8bca115252ac7550bfa4e6242ac85516be29549b88c9a8f4f06c4083814d02f31e9c0bc4a55871232f242acb5f14aa06cc64d8c8d038e4acc3b292950a9e14cc294830b09a2138428a8cbd196e32b45668cb3020e4bd4095936310a94e960228120a747057c2968184a743158c2b98682a73f167c0f1539da49a078c009929ea7370f7c22b53998e321ce431c53978a66153a9cac1c10a6a4dda9b7d36f07794c3e3ab930ea7271944352539182b2056c016538f8252052a9c6c64b25d94e2e0d782f904c54e260ae92d2a70f1a6c3a153858dde0d749c1c6510e85093e309824ea70306fc968537f8b864df643787c0a6f71ba42958718a6f31cf413153778ec2153a9bac5db04594dce2ce87e2a6e31d5c29987b2a6df1f1c405536da5f6052a9b5d249060d4da637a8512a6cf1a449b2c12d09650a46377816105220d829b1c7a9028d4d867e8824522f94d7e02f9244a6bb16641e3535b8256052a9acc59b03c54d5e2da83eea6ab069406e44f582a6146c36f84f4a6a7105c05452bd83824af29a8c1690dea14429a7c3db08ae1cf4266534d8a5a153a9a5c61b0c714cee3cb87faa61f14dc9875331808e07a298dc76710011ece0e2854e8f4f1ecc3d3530f8382153a985ce6501154bee3d687faa5eb054c36f846909e54b662948478a58b184c12852a3906a201a945c6df09e54a0e0e085508f6f20243db52738256051a918c09f014e1152732c05b00ba06ba56cc19910cd2b4630c84569293164499d48e38c3218e246cc3db0999) (q (ReplayFast.packedGroup 6 0x1202ad3c68f0d795696163817ea51b00dc03e928d0ef1568e0ae835c9107225c44155a184be189a708ce11022554be01b805503e654bc03e559f837a05faacec24903e5566e03083ecab33190c0728282ab2f53441dd5595981a0e245995593858a0d72aa5c0e52a95564643188930d71563e00d822eab1b028c117558b83360d72a92c3ab2a4953f624a94fca7f306ec9fc546189ae51829e1c53f278551f62c2947caa73123ca9c536f8b0e4dba94cc58325314a762c5929ca76714749d948b1a81622c2ab3c0f92acd54de2c49536a68b161c9a246d9872a1b6294dc58325354bd628c92f4ab0f1654ac3433d85a20cf2a51c20f29454d360e0934ca74707049d148918de62242446c3a511194ac60e192b0ab1302f4568558780860eeaac2c01700322a92ac1c5870ef1553624a954cab0316441de557f89ee10a264dc1bd193555f620b80c108a555ee03083f725b54ee635193b885d31a3c17455798a5a31faabbc1c10a950ade15b82bb1e1555d639e87390cb22a92ab9c06907d555c62ee842aaadf16b41f6556d80ca06baab5c1bd017206baab4cded04120814733433da52e0cf2ab3c1a72acb4e0c14c5563817a06baab0c1b9028d23c60e983af0b6a4a02477c8ef11e215faaafc1b5037606e450a555d90b220caaadd55b2aba31e40828aeaaabb042c0838abcaab72a545a7810916fd556630e857ea76314a420993b10a9e066c0cf85110e7211522a6c1c70eca1532aabc64d0cf955563a986ceaaa706f49495551837e0e8aaa7c4431aed4c062d09300aa9b00fc16194fcaa97190c1405549890636aa93ac03f24ea077aaa3d3e32a8b20f444955018b3e5402a48c59f05a65242aa1c59f2a79205640a87c4aa730b04a9c5541804610aaa9fc4330c7154f602381e4a97f1f840e787bb05061724a5f540d85a65032a9dc0492a1d54e60ba86ff29f954de10a81deaa6b201495385f0a8a30854a28553386ba08c2a98c2c729d154be3ca877ea6df010c9b7552d8f0a205aa95c86d0b7d54a61f987e2aa4f495c3b8544f839a160ca27552581d61914a45552380960792a90c02300260472a8fccbd07755476025924caa3703ac1415519888653fa704c36d1c115426a84880283e716a402a820f03e5545e2ed8230aa2b012c97055138b364a82a88c0452a1f017c045550d8bb6180aa85c78f0159542643785beaa0f193407882cf0531541635a9503912e2192a80c2d303c553fe02c85ab07ad53f6320933324f553ee4208788a9f30cc445454f78ac608c2a7ac775100d51c62b09470a9e710cca78c599266d53be2b68296a9db029c2f2842aa9d7193414c54e981e20482999d3330cd5093e05a824e90932124401478b8f161dbaa73c3fb011521ce4358872a9cb0bb419d54e381e611eaa70c64301ca52661de88011016201c3f087a329314a461d99290a9bf011c97054dd8586077aa6dc5d90845536603083eaa7e71d5c29b93f2a9af1bd40b4835ea9ab0e041ba8adca6af01ac9ab54d38eb61b5a36cc7550db14aae9558282a9a332f42e054cba7be4b929aac19b26a953063ae87b2a97f0d1c11854bd80b207caa17c2371e493b8e77182ad055e3b72771cee305863bda066c04f00920334a5f44ef8ae608c2066c4ef019a01240278641092a50bc21784330482039c77f8f0502e613b4239883310b21482a17c4ef019a0f04024804f005e004c00894c11e123ddc2c982c3092a190407394bd0f7e1f0c417886b08e219a4a1784ad0d4e13a47b754c1805e162c94e84ee9ee74ff421540cd819a13ba6e5c75b0d9e20de39e863889df013c024804d04823b72066c049009e0134017801301ce3dcca608641092a09046e68dcb106e3bfc04b81710582532c3cc879d105e1e2c238847309de324c05682e305c208ec06680d3061609e477a93c30bb608c41428cd6a99f139c96454cd8d5a136a41bc4950c82039c2ec842909d611cc41b87a329970b040b8927aa9931ba428554c78bb61822a62c5db0c09530e12993c8a983012402794bf84823c2aa5cc69f0afd52d62ec84269ee70124027802f00260044a5a8f731e0e3c242c2929c9ee73dcc1228f769ee7164c16184950c82039c12294b91ee652f43df87c50f8620bc3d0886b08e649ec389866aa97b0b0c0e4823704123c9478b8253297708bc2b59244a9730b0c24a864101ce05cc93d8799105e11cc27584ed046e3d7c79294b78bca10a2a5ac049009e3dec1228f0aa95b013c026859d0b320f141e18d3f295a1254a5a902f092a090c7d754b5a95a1254a59c241048e44aaa58c013045d52b6a5682470482411aa57c253045d52b67c982431ef952ae04b85cd081952a62d3805707ad529e885911124bb169c92e529d85824a740b8888f0f4249eaa52c6eb0e29528e2d493bea9431cdc398949f8cf61c52a4ec0a5014e0d7a9f2c6a327c9526e1f483f100c2100a9f5c04327d55266435949785061f24704c3750cd507c670487bf03be15542a982810f9607c2704c7950fc23822a23c3f7010d3836a2388669be3165c3424de99bd208d41218df128463832a4ac5d90c11524e365867ca9231b2c341548f8d961a02a46c7fd113d522e14187e70f712d8e5b181ed166152263a794878d72227c3fe839ca90b1d3c1ce548381e60472a40c56328ff15cc33e547b8efa202a704c1f10ab2) (ReplayFast.packedGroup 6 0x112493f5729ae5247a48fb848723c15ca6b948485093a487ab94d22709224842b6ac1d72da95c9e02b805522a15c961648714ada7195cb6957238b1e077ab90c44322a55c7e221910eae3b460411a91269e3b3c7411c8ef8ae3745a411c90e6aa9f18c4aa757198c623512683c7390e661c540c58d06ae2f19ec2d15713ae262dec1b88ceaacf31d34b3c57158e721ccc38c571386fa0d945b757118e7203749aa80b72d520d7ab2cc1172cb15c3e8e2970d848a43c2b85cd211a322df45738d1f19821d3408381b12e130c74b3b570783720cbcb8053478e8204dc9a393e4adcb1d3cb72839cae0b0dc467656bb8e825ae69ef847a96eb0df41b28b749ac75ae4b5d8d5b09aa358ab3fc7390e6659faae6c7412b995c0e84e8491210d5a1639c873d2d095c063a8839cadff110c6b956fd83720512b6ec0f10239093617596dd0499220e4418632adf71d4431956f98e661cf4b7bc6770da15bd633b86d2ade710cc1ff56f182d606bab37d3192cde4baa99fc19d03520372174c68f267e0ba2b77d64d05c55bb61d783ad07f95baeb65829aadd30a6c1704d078ce64b2a5bbcd0706d20e045bb4d07976e0d9c68356c98e82177c11996c9013e06bab73c533087d5b96a4686baadc701640fa56e181de0472b6fc36d06de2e0ab6ec7dd0fd9426e234909aa77b4ef4afa56dba91a4f8ab6cc5d50c015b5e43f8702adab5b2c01656d381fa11fab50c2852d420d72ae8d5d10aa15b460cd854ead9f0dbc5b7551b8c86546ab66c4e9280556960ae95a506b95b2e3a095e381ea578ab64c0a32d6d5b1e2b885770c4d5afe1d796bead8b16641ff56c38b5a0fc2a48c7390e66524438a56c18c9a0a5ab5fc3b12cd65af605e8452ad77136426b8d54ad732bec57e84d316055ade2ef8232ad6b16b41f456b18ac25ac28c4c2a72311332e095812919955ace1b1837906f62de2b58c5630c4d59ae2b7966aad5f177421356ad9346244c1bc8968ad57004400980c8ad53177c11756a784f64ed2b52c0a3035d5a8e2bd847ead43068c182566d8c2a08b411780a32cd95a7e011811cad3b197c32e8b56ad170c74b45569b8a6e5012b40d6810f495a66084883988d220e2b4bc3b327fa282ab3cc4d92cf15a562ef822cad27210c3fd5679820e59e2b48c77d03e5591e095868d09b20ca4b23567983621ce4399831d2cf15a3e346812b28bf517c35e568b8e8e5a2ab46c4d92c8d5a2e0d884d9020e1974b3b5689820e2f42b43c28d2b455a163398658ac7f1cf409b963f27ca0ebc96581d303ae0c22b1fc61f0c461cf41d9963f2596074c1845683a9360feab40c1530f0d59fe29b8718acfb15b42b98626acf706742a75679acee196c38a55e582525792b3bc1290d1e5872b3ac32110a959ce0ce84ca82670c141818133248959c61ad958dab1a0d72b37c165045d599eb338308acdb185439c835d06be075c146822f004e2a92b35c5750c4d54960e79524acd3139c9f8566783460d82b32c1072c39598e2ea8602acc30574142835cacbf074c0eb8302acbb1ce43998714907313649f684ab107220fab2dc85310d159663a0817b02324fec0d756578baa1812aacc6212ab15956146835caca71d1c32e86b8ac8b04dcb2293e4aca34284242908aac9f14d43d9564d8e82592e930811cac9349bcab0564782121984b0e56458cae0c22b21c2d30e291f2e3e58282ac830ecc1d784c6ac7f075c1d986570afd58f616091208d7f042435f563b821216f43a684d90d7f19840a646bb8d7e1c8435d5639819206bab1bc6610cbe30d2b1ac1ed135957f626695fd098d58ce04f822eac634b94289562f9ae235743308c8eac5b364c3308c9cac57042459d56298cba197c5625623ac46318cb13c66310a9589632f865d17a1588e32f865d189558861978bc8ac3f1974aee561da8be1ae2b0dc023003a0322b0cc1c72c2f13849645615850a4a3ab09c137061158460e39396ac1b04b42584b5dac2258345ae5611820a041c655560f820e1974a30560d82122eaab05c7330e7a0ce43684be5825204ac5f255bf866e1b42a96c057283654b403e4ee39dc656fab04c105028d581e0cd850eac0b11a425856039ada13646ac5601a4ee052aaf0c129063a5784ad355ff89c24ee2afec13108fd2fa609c8be8abf70a1497555f9850a4bacafbc1a3061157d609482e8abe71a3425955f18252051aaf7c52b0a2157b62d3937ea5bf015c96f9478abd7498409c55e98e821cf418495e786a206baaf2c151275f4ebc0a355e381f206ba938c68f025249c2af0d26f0295577e0b4816108fd57760a5926f0d71576e09b8306abb3138c36b55d7803a021aaeac03500763b62ae9d58723ad52f62d594bcaba3067426655cf833a1542ae6d3df08fd3b8e0ec8ee31de20aac798549f87f2168a0c5c7390e66527a0a6c6bf113a1eb40a4c14d03160522966d2cd197a0edaae5caf71a120cbc6a355c98a2a10fa578c33115e122de45b8308ab8f36042f78d84ab8b17bc6a455c382d20d82ad8c06b2489019e03395b0ab8317bc614528d80aa4a3292fc5a903e6497c2e055bf9dc63c2a3b7d48d0d79055e0ab876eab7b1dfc03e55bb8e8e197c35c55b9845e56de009801b011556d636585a2ab67017c02e8308ab630bcc10055af89ae4d6aad6c7eb27dd56ae0788296a5bf4b7c03e55a9a7be)))) (q (q (ReplayFast.packedGroup 6 0x5f264f089df25955f1e123823d04863e62be2d7992e5d5f0ebc694372e5d5f0600b801f01155ef610497a8ae7b0184ab756bfad7e5cf2b42c2892d095ede45191db093e121485156bf8e665afc38887b2ad7f0774a6f97bd0baa0774b5f95b726e21ce439987170a560714bdc97b72eba0ccc9e4860501b21594ae68c0f2dd6332462997bfaf3207b4bd557bd83ba1ce439987172f725edc13757bb8c4250c4b5e56fdae024becb7e57b980924962bdbd6bf04ca02ec39c87330e2e17540e293710a6e14ac12b86050aca57345c296eb06fa3432b26c0452c995ed62cc83ccaf6716b4224959aaebb017cbb256cb90b22012b5fc7332d96070cb5f87110a9d2da65b481ed16915afe0ee96cb01b2099419981c30e721ccc38b85372d7d5baebc696eb21a208ec7d284911f5d5bae12082351f9e12447ec56bf8e721ccc38b81dd01064b84b5f83f701021754bae8453086218142b296eb2c9a0b82b75c7392daa5274b75575dad625d72bd8d69b02e240e2a1bc595008650dabaac4951ff95b2e0ee94df03ba0fe404183f7038a4dc439984e709c24c3c2a7852b0e220204baf873d068657e4baa87412f2202f4229964d2d96029417082ef2ac55d560ee80bb2d765934a6f97892eaa5eb668c837d17295eae7cb823b21695e6612082352f2e08247ea578daf1a5e62baac9ad2eaa5cec5c097a90b7a2dd65ba8d1eaf53487424990b0af1b08d41208fcaaf132cdc1b88bf0ae771244254973b0412427abaac9ad2e965d1e81c8209263e47d2ba2d73b2eaa4122b9dc491095240fa81cd039209e082484456c79f8a3ebc104902cad373edc7cf82092005529e2c8804109524ce43365361a6c2529a0eec1dd2e765b1cbc5969b26e25d02b9dc1dd0c6a18640e293712c2e037405c96c307fe0eb40c59747002e4992b63c1dd04d618d439c87332e765b1c1a1573b83ba186c31a826b267e5cc40e993252e8d5cc619a97aaae5707149494bf582a605445fa5711af520d0ab2ccbfd18320cbc55555a1850a4c62683c5af2b410776bc481dd2c86341a0eed78d03ba19dc39c87332f121c520eed6592f120774bd682652e4a5cecb3c9371181d59e6b5797112e625cdab2cd74506720cccb95978903ba5964b3c57af84823f5aba2d7892e8a5eb6b9d933f2f125eae39c87330e7a0d0c38a97a985920c22bd3ced7041a3b0abd2caad17fe0c545f04d07af164c9c0e88d069eef5e8c7bb820d1e2d5e8e10b820b22b95e8639c8733059a1c52bcfc25704dd07760ee978caee743cc7fa823722e15c461229710ae6b3db478982091e055cbeb978facac871ce43999642ae4b1ce43999724ae6308fc3b657258bbe5a54b92966eae575e24b9d966aad5f5abcb9a5711840e5cc29b0d36121a608fc7d356af847e091477a54a7a2fa409411b911e83bb5cf4b9d9789053a032c39c8733038a4dc4b3f84e101ba4a4c05b80b9017659f438a96a92d5e5b0cb88949105aa529c0ee9782a94f529cb958b4106e22fdaa53d22f285e529cb93d02b0482449aa53d72700fa1dfc3b492570f820724a5356c78cee1c52b35d66b22ba449c1038f76acd759ac78482091e2d59ae10a9772acb306f499f935501ba4a4cacf8185017659acb639658af3b2ff41be8b34af37310c604832f15615e46b589656af135e240e182650baa4a4cb589790a897026ca255799a19a08ec7cf5797848208d47d850db846a3b12868d0db219a124486857958946122c7b557938cf65e469b88604af1f3eac1038fc0af1b5e24bc5c1c325cd5e26bbf826eaf075e0c760978784763bd2bc2c5992cad0776b9b81dd04761db2bc1d781046e5d42bc0cec304123b5a3b6cfab041e3e5a0eed73703ba1db2821d11520861254892476d8eda085411b8fc0ae9b26b4103974caeff02ecbbec1c501b95dee1d783ad07fd5cee2d7973b04b6070c1374efb9e163bec2488f00aed75dac1a157798b2244a2bbbcaad184e0cbc5ff5775a21e083c85e5773a18e083c8935771a0da41f42489072a60f039c2499306aedf0b8cb6ed6dd05b55db6171976b85da0b82badd76b2eb63c1c779820d1df15d6ebad8213040a3c52badd75b1e7d5daebb5821704160844862576baed642dc10790f0aed70854103913eaed316342c39126aecf16242c7859523e55d962d79244aec71ce438a57618c4a09babafc5af04b64912baed3712cad5d6e1048f10aeb300dc4a4552f841e54bababd7570952124c8dc5757a35212548d04ee7aeae3b9c77484911de15d5ebab84a909263daababcf4f092a3d12baac49322351db6103876caea7440485c820f1df55d4679182091e195d3e320866aae9b26b41079129263e4112ba5d0fb2072125488256f1823a0b82b65c7412c9a0b8417196cb06860a1417796f0ae933cec87682072275341e683826eae8f1ce43998715031619cc55257458cee5972ba1cd0906562bdaba0cb8506fa3422b3ccc19182e304c59a8aab2cf22f7ab9fc6772aa95cf639993f0ae77096c13781fd06664b9ab9ccc0f198e34fcb1a8c50ae6f5cdc107821521695cde86b8207225d5cd676282391d815caeb958245047e18c486b572bae6608e4b958ec4ae6718c47d5572bae565cc611c8fb0ae5f08ec86c542f9db250bc784476d80aa1db29b0c23926c15cb62c1858d23cd5cae02a858f0edb00d43b681dea4ff) (q (ReplayFast.packedGroup 6 0x120c7534ba78a7e0fe41f98de328363a3a58cd8431b42104c75e8eb5306e3a0c0268eb90c62552426893f702021ca42a0818d032a1c8c5d38c7f257a34a458c875d1b4e0cbcb0e4ba7a9060474077850f023e1cbc39c8639174e366428e8da8aa931524abb854b0e5e520cb034da19d6a60dc741804d0a7a14fc6d08eaf0a9255dc2a587312906067475384cb2a913686c1b8e8330863af402685410a7a14fc75c86313092366c6d084e1272a5a7cbed5849b0863af475c86310a7a14fc20b9849308a36e2c24d8431d7a60dc7418eb90c62384c02683ad1b8a13843f198490ad2378cc26844b07ce00b404380db24c1613629e98251acd612e3b08548b09314f40688d67280a299ac23cd451a7a61163b088e2b08760dc741804d0b3210bc932583f8a8260f2c1bd8371c8660fc6f185412b0e200c4129841b06a117ac1fc045306e390c2a095871002200c92b882508be032c04280538a8214fc029806107aa3a3ac1ed5873077602422f580f8a82603ac1bce13306e378c01e854129be3af49568803104a1174c1cc6311d7160de01e804b0a82034422f882510064ab49708ebcb06b034470958338b9a103a9dfc03100f901fe2d48055100201fc3ca93bea463186491893c8a6634cc42b0935ea8ab5a54a2a8454b06314ac9fb582f83da569c10d87d7113d60b633786752ab160ae1cb86990e8553e60db807929f152de05394b6b05301acc1058278d2e1b42c12c7610c32153c0cf8456b0472afc03c8a4ab04316d41f6581f94da01e4582581d8d3e1332c0dd383052958beb179627190e197c6ad5819966a01e454b4adf97de01e456f56278cba589a327c6530c9e1d0ac0bc69b0e86194c2675815891a43eac09c4a3222b124488a58119b0a324c32f8d82b01f561cc04845cb01b06c40d98a1ab0172bdc5318079181d60264138804b00f19243238742adb706ec3a796db0739601636f85170e05600e08b8119265160061ae80ff0dea1bbc23c52c5816a4b1293bc10709aa051c93b84b0afff1a54349857eaffb0f449e757fb8ebe0ce4aa851c1a36e470424891a2aff3189496792b4afef1a3426b86bcafeb0f6c46c97f38352115abf8c12b0d1a1d3c1ce87f70f52210444b956127da125435c55f38256135caf957ef89c20f6c20052fba5f65c02bf6c6e90dca1cdc27295550cea57f41f09280afd70c2c95957e98cde5552bf3c02925c95f963aa8638ad971a5c2664525894e49f4b658524afc71d742738548afc304640c357df8bb210aabeec5b10e855f6ebec842b0ac617643f1843eafa74ae43a15637ac6e5f4abecc43b086e5f5e2cc87e2afab16843f1521d8916128c90e57d390aa30cc3318c46afa3074c13157cf9916292c642c45b19094de69bc8308af9314d4abb57c58ac21f8ab94c5ef2e515f0e03283eaa41b483491484ed24395ea628b846924315e862a083910c261f7c12856e583765b92a3fc59728fe180abcfc3b1075a15d42b3860308695e4e3258478aeef5ea48fa5773aee631cc1bf8c8eaee70ddc1c28d14aed315842b58602ae6708f486b5731a7ee09dab92c23104c55c6e1f483ef00ca1152b8ac06101111dbe3b7839c926b115c08c8935005a0f9c2745711809a0f22b7cc5d70c055bbe39c872f0c7122de09b93b924f256c445b56bf868a4a3a08ac75d0aa1043e08a8005021d5a1e1b48b3090c30ebc430567f966630341ba8bec84bf097cbae554d8b26553294ec0392539341e2ef8d06acd31654bb455ef8dd257baafac31d2be959163519644aa6f00d4a9b564d8eba59a2b1fc6ef2d0d576e35195daab6316d4ad8548b839e522a724c3911c914e2e1cc938aa5af4dc45af41dd8c4a1864137418b83164dc40ee967f25ae5e2cba041dd83ba4b5ca6f873301b2036c98787b32c9a549e38882e2963f0cac1968b1e83171ccc0c593f090c316b42bf418badde077496b96f901025e2c39e83f92ebe062c42b88612cbe0c0c14497a12e2e5afc552826e8b9f5ddc2e7963f1a41173e196833115cd062eb7781dd0106173c0c581e48ce720048b595272259173e9b897150ce65bbc0ee83f92e2e4b5cbc585cf2e2159b6be397728b9f186cb3686290df25dccb8d858d2e4a201495385f10b9e3f2412290caae4b0eecac3803d1f395c46137979f2e225f22b8ad6ef2cb95c46b999772addf18d42ea979303ba537c04192d72f160714987826f01765bbab5fc73d10ae2184b2f830305124b2a861c20d0426430ab21d143041243d289ed13d23860824877563f86562c4296bd63f03ba590c30d975d04d61cf4b5f867b0ce619dcac292d6ad0b005400e808aa5af5c4496b8342ac8758fca0196852c7e186cb92964303ba5d7414e83f92f8e5f14be156bfacba5a1631a963f8e664fc4be7968503ba19dc16496bf2c8613a49b8967f2c7e0994bae97252e2958fe33b86730cf60d0c09b963f2eba5cc2b42c7332d0a4fc2be7c7332d7e5d8a7cfcf9f048a08fc8664f9f9f9608e47cf57cd966e2fc41b38bfead0b077404096bf2c861ce439993712cfe5d7cb4297250e2a0b24b8ad3192f8e5c52be5c5dd08455c56be29788ad0b077404081c526e25afcb3f975f2e2a14ac27084e72c860fe4b8b873d01760994b5d83432d0a57e4bcf97cb2f922e04bc485bd2e395f2ebe497338c625ccc11f824521ad5cceb9982391fa9) (ReplayFast.packedGroup 6 0x383c31885410a7a048ca9583c908ba208c416925724ce1f1c26e8d292a6e37f46ff8dc72b365ecc2098d672e2b1d8431c552baa56371c01a82152e461efc3e0925710de13742e38dfd0d5a0fcc70241238586048c6f3552b87ea0fe46fe8e051beb169c26e86ad24ae54aa091c29d055a048c0788df4a86b01241fa97149caf032c725c62904ed385e01d81c9046e082472b8e4b014e52ba705c1970b4238fc7058599048a3ada0cbc1971c2e50d2c09c6311cf150d60cb94351bf55576023806107ee022aaa4c0cb01a2374c02383f72e2950d60cb82471cfd4a8e0098084902b205426e4eb9ac0e138469f4ea789ba39a270bc59b1c6209046fd48498a8218c46d4845d1ce2208c414925710b613742378e69094e126470d94191ce5065e02985650b02065c7538e171092010475c84a31d7a0edc4008e53105e11b275cc5650b023acc7118da71d7a208c4128ea924ae200c26e83b71d121244a0c8e9e9093385c2b285811c8621241dd8e539002200c92b882509ba369c7598ea31d1a128c75684b508f210d62a0853f2c0e10d4715c4131b29369e2a08da6909314fc24e86ad10920ef270bc59b0b02150429e94351002200c92b9267104a137422e8eb9080a384c20584090006024404d855b1c5637f42c08e431d7a381470185650ac6506425a847926a208c47298e1709460b0ca1b85bd129138ae2a085810b3650d4400925709ba3af42b1853d0a7e38e471992a31c5612d4118822f26a246ec6cd5435ab0e0edc2518e3a9d73166c29e8eb91c6655247444eb98b023af42cd94352aba381475c92a30086390c70152a3b02638dc23692a3076d3ae623385811d7a166c2b28eb90ef2202c3e38deb1d365a7e1619536ac0f14fc6be555d8a7a38d474a9549ab0e128c403885b0dfe147aa1ac5811d7a166c2a0853f007a390c1dd8803104a117c068936f286a3ae425a8e95086e128c6be5435848238da9b7c2411c713ae625a85650ac214fc23c92e5003a0fc41f7841307ee35f42518ddc9d4f065c02985650b0215047538eb9007a3af472183bb1002200c92b9267104a1374709845d0c6250d42cd8e371c6638d49b78e38a86b3a8c7468e991d5a4dbe27b84b508f13ae675381971d72014a75ec53f093a1ab41db88499092136a75cc5650b0215046f5859b1c1e18c422e8823104a495c40184dd24fa0edc24e8eaf89223a6a753c19700a609042c080430ac60eec40092671d5e08d46f980a71d4d3ad627092949d5f37fc2a0853d0816024404d8ea79be60afc1178253286e08246f74e138a8214f4aa4419780a6065c7094e9b9c06379c6fe94191c09384e2c08ddf1c263ac42518e2901a2382a709c581006e390c75085651c264bfc71284a90e55384e2a0853d09ee3a5c3bc880124ce102c04b8e0a832f014c2b285811c26065c2f38dc30b46011c74d84a3095212447588e251d424bfca4184fb02fa32b274dc3b71002201c933882f10b634a4236846f1d2e3a8475884f70e55222603083fa8e57150429e853f1aae365c6d583db09c20fea237c53d08dd065e74d983f301e3a6c037872b031a065c391863311121e5c12080d69c8712447214e9b9d6e166c71f4e8fa83238e2709c0cb0b0215047098e83b0760eea721c3bd254611b629e853f0c8211b2714c54108be60241db4e13807a382a6f1d57b1c3536a629e853f0c8212346d4955d08d93716b42811c9b5314f437d848d0a3d120e96d8e1a88df1bec28f405388de3a0c2a0853d00a6378c75c84831046495c93384dd1d1e384c6d48dc52a923a6a6e2c42f1d7a091495f8e429b53368498082151c8536862a0853f181e30741ed8c209a53150429e85cd0811120e0298de30a826102029ceb90906208c92b805308de3a0c02484dd1d1e1ffe1fa808a89bb150429f943489073ae42a0845f08ba11bc7418049090638a429f86311d7a5f5c26e83f907ea390c7578e8f0b4e0f4c40b88130f8e21343ff85bd09b6126c92c8eb48fff00fc15e81c888df120c71485410a7e11bc757849f0ffe201c401884d104a136c22e845f1d7218c42de8ebd09ba390c15e936e88df120c71480411b4211bc2a088011016200c92b87c7104a117422f8eb90a8214fc3188ebd09ba390c6d48de307ee34a26d4c4831c520af4a9b44dda9be60d46f1446f9d7215042418e2900821374757846f0b020eec401882508be032c22e86311d7a166c7218da9057a50da6d4c2151b5113762418e290a8214fc24f87ff100e200c426882509ba117c0a080cb1b5302346f1446f890638a4020853d08de3ad425283b9100e216c29081731c252c6625a8d5488df120c714846f1d4e15046d488011006499c412845d0c522c64c1c8ebc9633371429e853f1632350c6a084f90a56150c25b96d90e852c662a0853d08622c6474d5549812e102a6d4c4831c5201046d0c3bb0b0e3ae2237c04109260ee4951846e974f011c045446f8a7a14fc073846e89073ae42418e9b174e208c2a08da11d7a369e318845c9b4360dc74184831d362e9c41185410a7a14fc2cc8e1308be025c068840b1bc6206ca1e880f1a5350d47474ba78a8214f49338b198816025c7094483b06e3a0c24194f3085a3af49808e43048a384a241d8371d0601342a0853d1d6a610c75e8b192e2249942b28eb90c6211744119257174e3abcaa48d7f25fe))) (q (ReplayFast.packedGroup 6 0x20c62c28541094612a47038e23007a0eec400880324ae209426e8d9b08be3a2402280610196511a1e1c41109b6014c1e18431109620c473984a31d5120c62c28ebd093239d21e1c585086e20c475e8dfb1cda384c40f881b109a20941e184df0942121c6e98e1b1ce2011429a9482909710440298585109639cc7028e2901a2376ca6f936e9097136c21885d90822014c2c281230a8214f475e83c31cea212c41388591bab117428f8629108f1be430148319ce63814c238e928823136c09188471bc210cc21784111c0a3a4c709881b101e209426f8ddb287a385a208c12300a620c4208882324ae499c6ea8e131c0e129c6ec4dd5a82214fc74a8dd7094e506c70e8e85009a54a2208c123106250440298d9b094e104440d880f1bb2137c6e4804d0fc60fcc26e8dd49bb3504429f8dc71bce506c02695291bf91046a0885410a7a394c6ff8dc71bce102c208804d012237cc3f183f31bfa13749e494c3102e0924b488dee9b37381c26f8ddc9063048c02994111b3611b44188833104a207442c8dd91ca7137c7098dd69bb315047294d9b8a8214fc6ec8e031b3637f426e88131022216c413881d1ca711743148e529bb3504429f8dd91c263a446eb84df1046495ca0d8d9b1d093766a08881f1036216c41284df1bb23774a08853d0a4205b40b98dc9009a520a26fc54109bd378670797ef108e3ab409180530a8214fca088de101a2117c4119257105e506c2368e8d1d46366e1f98b189a9f366c2708d4eafdf383c09188471d5a50446f084db00a61504068845f1046495c93384dd1c263a3474c83f3085a1f8c759804d094e389a423c4db0246014c2a097ef108e1264759842d1c1e3a64709881b101e209426e845f309e3a32423c4db2fde048c02985410786211c4259257104e137422f8e8d1c1e613e068943d1bc15fbe219842f0246014c2a097ef0932381c74a8e131036203c41284dd08be3a24068943d1bb95fbe09180530a820f0c423884b24ae499c413885909ba117c22e86291ca6384c0688e85287a375a729c5410a7a381c6ff851f08121be42e48602996f1d742a444db996e136c0918e418092499226dccb709b653c465b84db1c82394cbf7935d00a614f429f984f1afa361c94a984d1a3614b42958b9730a30e046c5584f8a8214f41ed8d731aea61342958d7b0cba35e43ae8e36b09b388c2508ea8afdf014c2a0853f26ba61246be97ef1ae5612624c84a71c415a7e2ec857e9ca739040918401078d3906091805326024d74a78941107e6390440acde71b8e37f46f588152d3d39069ae83f30246504498085410482373471980d109ba370622f884f904e204226fc0d108bd136e65b812300a614fc99b8e2709be3ab435684a109b6211c42792570f8e1374746926526020f1c1fa802f1c82378410a82c30391137e98083c72822390426f8e0f01a2378265bc0530b0a14f429f8dc1196e612401e8ebd308e390c1dd8ead1d323a8c4008e5324ae3acc26e84f71d1a12d46c358499b8232dc7074e538b0a3af429e851509460edcb038e5308ea35fac23c03d1c264a241dd583bb0120eeaa9bc49d09521244c1d4eaf8c6a1d0a65bc12300a6150429f9537308e117c22e80cb0c521814b2b85c90ae617649878eaf01564b1c5c98cb7172d3abe2c28ebd0a8214f46ff84091036499c407880109ba49f475783b6b08f161475e8823104a495c40184dd07761de493e83b7308700f424898419c063a6c6fe8dc70ada3814a19c3f7286560ee2b985d91d223a1474994191c3954de02985851d7a048c2a0853d0c12181c2e485730bb218a422e8823104a495c933880309ba102493e83b71d0a3a4c70e849128323a426e0ce7f1bf6048cc1d882324ae499c26e8e69075e090471894df1ba603440e88dc10a7e384c73685d90c0a08ec72894b724d654dc918826914e560eec1d983f81a2374ca6f82411c6160ee2a0845ea9d30b2ca7444118a8214f404d85d3082160e630398378eae4fc2ab1c619256954de30286090c321d5437487430d3652e2705c0611b8250cc25a856d29b211e49728163002a03dc04381c52ac5065e02394388247065c02981231c15197e10a86310a821174416882510561f1c43c88752a6e171c2e0865f306b155c2f857b38a8234a422e9723904a206aa95c619299b1d6c31c4e8f8eb638de34b86ce9c2f137474347ff80c21ffa3e0c01d0239137e29f83f907e637847468035042a54b21e1c53f2999048e09186310b32383c2d082411c81048e2cc85a10b021504091845d104620ac92b887509ba0f0c7208e8d07ea0fcc6f08ead042a1ab42e343c3848e37ac15f952a8247048c2cc83c48247048c0b685990b42158c2a0853d08ba14d4416882908761f1c42d84df0786383c75985230a42198c70b43c38a7a09141e18e0689bf14f47208e3b07871bec29141238b3216842b285410a7a048c7208deb0c621174411882924ae499c426885b09ba384c7198e350786137c1e2842d1c7636a437d852308de38dc0b984991d1e385226fc5a10a7e0fd41f98dcd1c721ab426f84db0282121c70a94831c6d0f162a09846878716642b0801107860f141f68d4508925c52091c5990aca16042b082411c1e18c40918015009a0124a568de71b8e380c161821525ca54dc3df87c124ae21bc26e85c71bfa1ab425a8e048247) (q (ReplayFast.packedGroup 6 0x6340ca872328bd148e197876e835b00040d684e10006048c029853d0906355a26fc0bd08ad120e75884a3094e39e4712846d809a1f8a20ac64f08f106b629f853d27ee34d4268800300a606b46dd8dab0a7a14fc39481950e4619746de930f16462ec4083832f2c921af20d6c53d0a7e1052000c0530a7a14fc0d680010a5214cc6d58dbd0cba36ec20ac4e71abd0006001812300a6105424184f700010f566ca8d9d0cba367a000c5230a8214fc7458ea109be0fe473c85910922390c236800107a9137e75085231d16150429f83ff1bbe137c02b846d07ab51241ea452387e60fdc6ef8e791d4200dc2c88e42890706b429e853f1b0d10560d6853d0a7e357c0d684f702460f1c00180530a7e3a8473c84911aa9102629e853f1abd06b60018123082a120c0d684090852004c27083cb1cf110260d680030a4506b6241841500a614f42a281ad014a195c21441ad8906105402985410a7a102425c81ad0856108c6cb8013014214d425494831b7e06ba0d6c409096a197c0d6874108ad197e24184090972105402981af014255fc29e865789c2138c29984db9aae35ac32e8d688813120c0018053081214f42708d5689071054001805309ee13fc26d85910906107c2a285430a5a3a8432b80031d42370c1d881230a42197c09a81af0896113426798172971197e0298591005e390a32bce250082390a241c0530a52120a26dc00309b6148e2168e788a43005c014811c89bf4cdc75084951c491376a248770882b014c20a8419083a120a26dc003024613841e38e788907150429584e31ae610d66bd865d1af1105602984150bba1784091843509c20f1a20ac5410a7a105427185331b2e118e6d1865d1b4910d600180530a7a150c6e18e790e8612dc6bf840989223a821e7c4b509ee55fc2b98478800710d4029800308120f3c6fd44118c625eca1e7c43508220f3c0298003081218c42a084831cda34a440d882508c60914aa48e30890710d420883cf00a6000c20486310a821174122882b1c6221d4aae8dd3047e39442f280a7090616a4a578e4689074a641078e4708df094cad84435886a10441e7800300a6048c1f9943d078e1f8c216804f08de18c4bd982451c6911be2c28dc70cbe37aa21ac48308de10441e783f30006014c2c28123287a1f8c6ee804f086911be20883cf07e6000c31880530b0a048c2a084db0cbe1174414885b08de129c3f1804d009e385226dc411079e0fcc091805309b6129ca1e87e3009a372226dc0530b0a000c31886fb1b5210441e883cf09a2048c237885b10ba21f444785f10ab619ac14e81e72822373416182453081120e0298003081239d40298003081236a47388411079e18c40918541109211742b68657105a20a4a198e5b0f8e216c6e9945108de38c425395231c35104600186310822014c2a0853d08ba208c414925710b6137474486fb0a4605dc6fe4411879e014c00184090c62048cbd984831cd23a142168411260209147194483800618c42a0848288234cdca08930110290f3e0298003081218c4091854108225ecc26f84db079e120e26e848310210f3e7348e85085a0f3c1e3851f8092100226fc6310a821174411882924ae216c26e846f09323a1a26dc5851d5237d47444483904e1172208c053000618c42c2854108221ab422e8825105621e443a85bf0aae203221ac65f1c7510460298003081239cc2c28123287a376c32f92bf1c7110262c28da71d7a208c41292571006137493e83b7255a1de4c21400380a6161426d8411000639fc75e8ead0812128c25484911d66389c7518435096a3a3426e925710020eec01e8e0e886b03cc23d84f7087110262c28e7f1d7a3ab41db880124ae20bc26e846d1d1a3a8c25a83c30a5210d21e1c53d0a7e36aa001c3c30822136c02985850a8214f428f84370812120c26f852109ba204492b881d10020eec001803d081637fa26fc0530b0a124426f84a909a215041e884b50e5618a422e882510060eec3bc803d30811cae02985850922137c25481230e56611c6f38e9b01e615cc23d852f0c051cae02984a9024654dc70e860301e614bc23d44df9c06611c74844839bf639b4709881b101e209426f8dd309ba39a41fb8061109639c424a84828813104428f83c300a610246fd8e6d1c26207c40d8835101e209423684df1ce2374c4258ea68813136c208851f086e0f0c02985850246150429e83b71002200c92b9267105e209426e846d08ba18a429088131bfe10242e4872b0a56180a409c3b71006209440092670a7e611c7298e9107ee2c62290cdfd308e3a1228fc3c30822136c02985850246150429e85d9086220c429083b71002201c401925710b6209426e845d0c52204c28f8e889027014c2c283b7100220bc2368803104a10c44098d9b109a3a7a409c54100a616141db8803104a1174314880710b61764091853d0a3f211c28f452180a6136c20883c3106210c42ec81230a8214fc6fd8e75102639a42908dd309be208c417846d1ce212d4715872a9027150429e84dd1026204442d88271ba914862188e750a7a2134738846d1066216429081731bc521361fb853d0a7e12d4a6c84131b5520c621888311cea123473884a71c3603cc6fd85410a7e60fc22f882324ae137473484b5283211ec2b68413286629f40e280dd00ca0fc2425c3f71c15) (ReplayFast.packedGroup 6 0xf149a693b1086a114c25a84830a3d10d6001847508c60f149d884e1269a13442888457086a147e6a48b8506ea33d2288c0012762196c394818d032a1c8c2248d49170a2bdc08383812c3a342418e93f7038e4d1c663447588c600041e293b100061384271934d09a2196c394818d032a1c8cc1895cb170a599457b446380060f149d884e109c6351a21ac4bb089221ea210c59d078d0f1600184e10006134429e84e31ad22bfc1e283d586160cbc1ea8d0e878b14f46b480010cb61ca40c681950e460f1220cc06f01b90f9631083e508ad10460bd811c878b58740838b8b257a350a001c0010006104439e83c50c96573c26543c58e7a590430e80012bfa0f6c22483c50b3a1f8c00b8860878b1864000853d078a55642cf859702461064c098d668823000c29e845707b615249418d430a664a5429e8d0f17160e046b543c58a7a270a091ce7f1d5a127c2428e2725fe3a8a029c3b10b2e5a7a001c00308aa104c22b83db00a6115c1f283db08aa107420983b1000210444d9857f086a191c0d584ca80a700042ce85970c72014c0918e731cf218c42a484f716021becb014123800216742cb8053078a18c42a48eab09ee121475040539cfe3ab424284971d4613dc759400380a6000c091841189ee1522001c00100a6192c39e96410c3a1884001857e824700042ce859f0246106473684111cf1106620c8d291d2e38d4318980e8833499c400881b104a369cac38e3e824700042cb859d0b023a6473f98471c1d014e39e88351065000eae7873d11b24ec44d9400180a6048c001800108c610642a4852908422c5c40e44218842000420c85510342067c0ce84630a9214a4426812313ae275442384350e7a556423a84ca886b1bc43a184550d3610742bf442188c6000420c85490a5215046b980010832118c2a4852b0a52213402985411c6e10d220cc84d08c60004001812300a61504398872f2c82147c6cb8d9b2aee152c0cd819d0a22143c8aa84cd08ea0f8c20c884908421484425441993d215fc20c8d729b37118c28f85410a5235cc23185290a3e1d5c3ae80530a8210d26cbc0010a3e000c02985411b2e20746a54d978002147c001812300a615043f1804d1096352a28fc001109a147c53ec7330e625fd2423c56d0ae20f94423451f8246118c9d880530006000442687331a7e147c22883db078e2072426c4630a8214fc4268a7d0eba36746c8d3b11b1129f600084630a9214a4941929514fa357e29f8d1b16330e045cb4b17a66e212a53ec00108c61524295852910bb14fc6c5484d88c6000409180530a8214fc426885d0cba29f42a485510a56067c6cf851f08a929f6029885d0cba118c2a0853f0eae367c9d88d8a8a3f147c424485d8a8214fc6ca846310b34ec4b03484d8d4e118c00080530a7e1ccc2a485290a561dba425ceab0942389228fc41324ca0134c24984d09ee147c25084951d39147e71084871c3d11de28f926482c7058c016442188ee11d427b857f084200b4026984930992126424849d0932121c73a84f71ce12126739849109463a7427b8ea8903b20747554847aab2114422b841d035260742bf48358e721124a0084ca8a27069422585129067132426381a90e7a115a37dc1150d2e59ca231c0010a7a14fc23186fb1b7a1d5c2a488298a66361a37dc0010a7e14f4231805309b61d746dd865d1b55136e94a853f0a7a34d494183811761118e00084db252a000c02985410a7a1bec1ed8d271052118c6d28115038220c61c08ba4905314f42a084db00a6000c00086fb07b61d5c2a4881f8a6635d237dd2950a8214f440f819d033e070426696cb0e7a115c6cb8d271b462c5c5d2810709b21bea40fc1150aa21cc43998757099a5fcc23144db8a7a350c00080530a7a136c2a4875d103d136e26d8001105214f429f8e371abd136e29980530a7a136a414c53300a614f43ae84da903f1d5c26d44638a8214f42318d96903b127473c481588a2114c39e86578352133a291c45108a61ce49d6448382d24da2000c53f0a4600042738d550002139c001812300a6195c2a284828caf00043ae854f0002139c32b85290a46204e29f8d408caf0004273852308110f0e19c83a28003148c268800300a614f429f80011b760f0c591865d1b7a4c3c3ab8bb1020e195c185832f1a6a0f560e383a28003148c00080530a7e20441ea93b10edd0f562a0853f07a920463ab88108edf36246c5865d1af9148e02981230006138427185230ede204c29e84830a52136a231c5410a7a118a409c5330905204629596d12bdd1dbe270852302461dbc00180530a7a120c2958d42901b363c32e8d908edf138429184e300a6351c32e8d488a47138429e85231aae14a469f46f18dda1bc42bf45238006134427084e327ee148a0d6c61908a9000600081ad0ede138440645239ab61ca40c6872315f6148c686480d8246000c02984831a7d1dbe29f876f1aaa1dbc00080030246120c029476f80024fdc0d684d10006014c29f84e71a36581c6c48b0b065e195c2538eb08e571ba438b465f8a7e15042738d4c835b0004001812300a6150429f81ad0826197c3958d9d09ce120c6ca472b8002000c75881ad082614fc32f854127ee349426880531b2a14fc2a084a7162a1bee19786568cbf06b420980010006048c029854109c2120c6a546578e52))))) (q (q (q (ReplayFast.packedGroup 6 0x14f432b8d75252a349c299853510623692227d2950006150429e844f1a4e195c3868da5103e14d4418481f8006150429e8d748e1b000c2a0853d103d195e2a080030a7a4a5469395770a922e943ab83811b49113e94a80030002150430e844f0b2e1c34392843f0cad1c9600185410a52195a386c81b00061504386852917251c36000844f0006150440d8597087e2e4a227c81b0c3a4a5400185410a7e113c3868d250e4a2e8a40dc52d2aed1c961c08d9e8e1b0004323864b0c92187494a80030a82132c0d1850f0a5a14a434dc6571725113e227861d8eae14ac2a4444f8a820004001844f252a19f43ae85490a52187432bcd17070235ea30ec1c1000615045c944638a1e1cbc2a4411f8a56047a227c5510a960454386867c82c7059c0b14181820e1364b0e41238fc601340c34003889e0004001872f02461d743ab87650a86151c0c084e109a24ec432d8729031a1c8c6a38d092b96521a0c0d3b108c618740af9247271a0602231c53f0d35113e09193b100061d943ab853f089e346c6c584630a5a2c62231c53f2aee2c62227c0030eae048c9d88a7d0eca113cabb8316889f14b418bcb851a120e046a4412380061d9409184630a7a113c42484e1062d113e00187650246118c29e853f108e1d9453e831795fe0cbc687412388c614fc00187610a7a048c6dc87651a6a113c00086570b2e3adc2de8c368247000c3b0853d0246359c2708a7c8247000c3b284630002196c394853d0e46048c26884e10d72227c3fe8d0f031a1c8c1ce412380061d942318317000214f453e8d0f0cae16742cb844f0246355a227c0010cb61ca40c687230c62113a32bc0030eae118c35383170cfa0002231c00308c614f429f875d1b75118e001853d0eba118c53e8d688a2307142a5446380061d7429e84e11ad10c5e00187330e62000429e864d0c96118c3ae87570eca206c28883db1ad20004001864d08c61d5c3b2881b0a7a195c185928f0e4a0cbc18b8ad68e4b2bbc18e8cc28caf000c3ab80010cae1934231876509a2206c39887330c9614441ed853d0e4a343a40dc53d0a7e36f44148d348caf000c3b2875d08c6195c40d48298a7a14fc1c08369176248dc682481b8a7e14f46dd8d351646212429f853d103613646d5481b80021c9632d8729031a1c8ca43465780061d5c3b0875d08c6000432587330e6214441ed84cb24f206742a585150002196c39487250a7a1c8c6ab8d691ace35ac6668aff063a136435c8eab112a18c4b6b446380061cbc39980010c96144c209846327fa491c287819b034a115c3ae87610eae1d942a5865707b62e1400086570c9a206c947830b1a9220a41c08d209053535426880010cb61ca40c681950e4658740838eb890371344000865b031a1c8cb8583811b0a2c4c6c98cdf020e0cbcb3b442187e61082289c4510a261152231d3b100060004386876508c614b432bc53f1abe362a231c00300021c3432587330e5e1cc428883db0a261154209854324f21d7429684631a7d144632b8456883b165c30043d5866e5542001c3d5083a15440ce819f269e000c29e8d57276234fa20ec4e1000614f46ab93b11d710f56001853d0a7e36ac42c80038006206c987861d00060f5440d88330002196c20e87390a22153c9fb819b10524edc287864b25ca00a4aac859d106920a6394853d031a0654391853f1092599459145119036000c29e853f0a5620a220ec81b07aa000c29e853f0a220c2c20e852b2566211a20ec51100060f5440d86a7000215242a793f70336067c0d0845508ae601c27483b107ba0fcc41a88490dd2107428797e70afd212629e853f108f34d41978b22906b4fdc000853d0a7e167c2cb9717106a4ec465883791a6920d629f8c9506f2346a288c81b000214442cb937b103600042cf859d0b2e5c5c1ea80030e5214f40c681950e4614fc658968d1645144640d80030a7a14fc28893f7306220a2288c81b0006000429e853f106a34d44d589a90a562044288841d0a9e191c2bf819f0b62115a41ac72907aa1c8c000865b0006206c41986b9113e1ff40c6839c906714f429f84d109b215242958b229037000c29e853f10364af49a68d869037000c30e881b27620f54001853f0d36000432d8729031a0654391853f252a1344585881d820e5facb0e481b80020f543538681000614f429f8dbd070234d4591968b19ca204e19992b28d37614468d461d8a7a14fc5d893b1172d147e324864b248d10260b4848308fa102226dc16908131bd41ae43d5800614f429f83d508121524941851f09b620a46de451f80064ec4295885d000614fc1c48b96881314f429f84e71b2236ea1eac00308120f52288c6e90a561d0c226c1a10a9d10269d8881287ab1024001c53d0006067c22683d50aa213842718d6888ef517431c447588ee0fea1eac003033e154426884e1089a02f4000865b0e5214f40c681950e462bfc53383d52bba01e460a444d8006067c22693b10aa24d3427084e30a9e14ac23a8451097621ec28f4475889613dc9f284639a92331c57b8b852d16351a227c39d291a1ada226c00303521cf422784cd09c64ec439e80030352113c00084cd09a211340cf81a50cb61ca40c681950e464d3427095ef15ee351c5c28d49020e0e04b0e8d0906160e8a21ac19d02fd0f162b4857b0cf9000e001847509c2) (ReplayFast.packedGroup 6 0x24d45d3880d83ae1d161e282da899b1d9414081f102b605742708543008a4c3cbed82cf9a9234241b48cf485031cd40e08e6503e2138496d41f1838255dc2a8881b0e621cd414081f1099a05ec42481372aee13340e0881b0aa21cc439a828103e205ec42481a90d36500c29a930f252a04541a182cf252e07941658857246e0784406874510ba3482167c81b2aee13340e0930f022a500c94a85350aa20a0439881f10e6a05ec42481a90d3621341a181311cca590439782cf0cfa0b6c45a826e8e43091c7ce42cf83824c3c08a855128064a54abb853505021cc40f8881b0e42133439a817b109206a434d884d25fe2164303872f0e8a0d7416785a290b30d0c42c867d10ae07846908d1910bb136457348598c0e346469197291a3d2136b1f884b8e8a348c1b98cec8e8b0dfc1b28cfe899b206c0e085510e620a040f887350e8a1332406c6072b8e47246c144cdac82132c2668061101a03ecb5193909093132c424857b25fd2126b2084cb035e03cc9fd48338b1a161c2c8922c8edf161cbbc472196be49941fa85652bf907c6abb853528064c3c30387212aee14d440d80cb02da07c41fa88330ede488c8f48587204a00f41dd880b10061e3c41280ad08be024404b8441084a48123b7c721252a55dc29a81c1022a0a040f888330b9e0fd404080cb2e5a1dbc8d191bd1fde18c4423c03d307611923b7c3af038215443989295022a0d141a1876f035202ec05e95b129360c242b882c705751dbe94a81c1022a0d0c2a8872f068a59840e0881b2aee154439a96b9075e1ccc29a929528060454987826f0e3e4e440d782f304c65fe4a4d85610ada079433e876e906b468c8db849320e920ce0e095770a6a045440e4831865a2bc2414cb27065634e20f8c721050207042a887352aee14d494a940310360454987808107f611d41d692bf0b3a15942b4939108f220741378249017606bc2e781e1068a0d0c17982ef053a0b943b790252422488c88f9159232e03ac01d820903e11dbeae38829048a40643b79026905344843b79112903f0cac594481d903a207c6c484d51621207e26984d9161520765848d7d09ae360a406c0d9035d18062ba85670c011dbe3b7846910191ca6131826e8e43500cabb8535261e07042a8873510360454390847b01b24f7a390c6071a82351c69f8d451a86134cae2846924211c7e0ea97d0850307042a887332aee14d4a01881b022a4c3c0088013002a020c0248045008e1c8405d86070e52358c23d871f279e109440e8281221a447488f954f220d2076811971920490a063038d3f048a0a02394c1c10aa21cc439484cd0e8b068c0bf47298382154439995770a6a206c39491bb3042566c131856b267a08c2394c429296e15cc131847f0e4b49e49204721a8064a54137471f87d60fbc95a856b08510eae1cc87610c361d0a19ec69906090b9e143830085774e440bf41cb9f3e45d48818237200904fe02785a1079504460888e2f048608d473e94231c9d04461c981111cb237b40e58e6105ce0e541cb813f17b60d945ee41cb8222396419e8e19039606840d38df902fe05c415d83491c9e508c1238e7c857737b41ca839716c50446088940f1cc1072e3a0873507320e4c0e58dd129be50b20e5cded072a0e6415d81cb17710aee6f68399072639dc10783651775072e1078e76827f37b41068e76822337b41ca8397284e3804a3693bb1cde39ac7408e190756039c24a8039057604446e894df0e3e39f2088c1cb00aa04fc088471f872a0e5ca13946d277639bc740929d1c3117062d485c08e1b0e541cb82c705251a6e93093a485030a0485491e909264842140d651093e12248f0400b8b520b9c10685c310da1e543f081f500160a0232fc1cd012a1d9a32bc04f2fa9187600d92a288e71904239451f83824b22263d5b1018e60a2231c15f038214b40c1444f8a2e22620a3c147184e1d342274147828e139c607444f984a303c2318c21033a131c5ff94cf184e4fdc60f8747089e30a429b8b36898f1d443a78c25299e309a231c19d2c2d113e0ce844f1846533c61398310e8e30a2227c745033a049c28c8153031a13442a841958d2e131a0c6c7210e3e11a425884f30303214c41f41478e8a573a001d681028d00062a08001000614f4227853f1a9d000622784d10006000432d87290a8206340ca87230a7e118c29493f70a3e13842738d951a4a367458a832f030258745d181010382057c0c1451f8a82000c231852927ee342c227861d09c6118c29480010cae4c3c28f867d0b3a165c21f46578006150434d86570cbe2e1a34dc0030a822be232fc44f0c3a138c00080030cb61ca42a0818d032a1c8c34d8d508c3b000c2a0853f1a99118e9d184630c3a4fdc00180010cb61ca42a0818d032a1c8c5c98b071ae6345c34d8d788c3b113c00184e30cbd118e22780030002196c3948541031a0654391853f0a5a14ac231861d09c6353230ec0010a7e1c8c0ca818d0a821ca432d8003089e14b42958463170e14ac30e87248d370cbc0c04657800615046a5461d889e00043918195031a1504394865b000613445838d73103a35e2231c4d109c2139c6cf8ba31b2a2c546ce881d07023492227c001089e195c23185290d35118e30e859d0a9615240cd875d2856118a34dc6571036187494a80030a821a6a32bc0030a82)) (q (ReplayFast.packedGroup 6 0x235c9fb8549036e243c26884e709c224a4490832f2fe138660af93b68c03247c63f930f1c320eb41d884370c0138661d683b1087a275a70bc61908a138569ca979e92ff0ebc1d981290256060a38ec0c70e390cf6142833c830725fc9f289f482b3056408b81829c27194c23c4e0f8cba1364b3b4e0b89ca3a3a703c68d065e4fb4aa286b89c0b0e0467f4e0399fe5acca104af586620cb457a4e01866a5852693ce01057e349a700ce0120920aa481a4e01854e0b048724dff8e86140c6944dfd8e1e1c243a14df9886211526fad80908c137ce33c86d49bdf0a141a24deb8b621a8ca184de7814a10aa6f1c4f90ded378630c973c9bbf071408a4d95875e0f84a398d949bbb17542eb87429bb70ca45e446858c961a126ecc37d14612b2e5ae8a9d02162b2a6e3c2d506891c968dd87248cff158c33f413182624f7c6e385509baf1a44095960126c903f66a680fd24f137563ae92829ba743f48898493208137460988d949b9b1cf439986d69b935d9cb3491030b0644024f4c75f13d1371e39884ca9b8702940d74dbfb01236926dec38719e536ee3ac94a4890f468424391a88933423424c90869b7336e4854849d216536e624f84a9244d36ae117822b1b53178c1ae4da78b621a5c1f84da5807a0eea6d1c3f10ad610aa6cfd3390cd5365634b84ca85af0b5c6cf8d9505a646f424f90789b3f127425490a69b2b42c424f922485af0b4416b8d949b3b411415390e09b37555c16c4d9780820eea6cad1bd093a471a6c9c5910b0e471a6c8c03d1b17161c2d495969b1343c435690f49b0f1d5c299854895d72e2c5754d7b808212949a14d6b89ae04acb0095f29ad359340424d678c325b0a6afc3c9295a0f1a6a8c75d09c64fc2005c6430546002a6a7d341021d353635196128e4b1c949814d398bc213f42144d35814e17941174d298c9e11fa693c2bd054a41aa692c29d2c6d3476094946b2be9343e11580c128a9342e2b185730d09341618a938e99ff507cb5996df16d931c66388365190133969c1829a99bf096492244c5898a0fc23d8c38f02521ec2666c1a306b9330e34e830706120a241a24c8d89ce4a5261bc43123752e2e5c581c7272e2c225f4c2152f1d2f76377965497b7134494a4bb98ebe2ec60e183a297172e2c5904b15845608b40118b1497172e2c1c48a9a87871d7c1e14ba583fa07ec2b5958e97471d7caa84b8ba5660e8495e8b0887ab1d7c1ea4b878a721c6a5b1c22b164f027cb524b238666576a58bc643069209fa4f4c33712771a6436b493989f211e23a5d7572ee10a063b2955113d21d2c0f887652c9e25ac132839305024c3c0e080d906822c5c270808301025ae449d82bb0ace15e433e81fb127225644eb963512f524ee0e881d7078a0b8249cc93912760aea58bd59f02ba33d41b98d4893d307c43b2964f12d60994140930f09c65934bfd96852b6e11ec58b86cb1172567c0ae822b13d12c66bdd8454962f1d94aa8474b8eca1d2caa84b158ad615cc14c813295ff58945ec4af195e221541988bcc95e30c941948c2694cf6044b13962c93535b4c9f2496b87f22d7a3a5c1f1066e25ac98783330d021d94b27826507260a040e088b90e9525ae040806109d226a49f296d32b651d2eacf815b02ba08ac0d193e114ce2bc434e86a3135211e404183f912d60e143a5496b92d625b415d4af186125d7cbe9935e94cf056c0ae822b2da60a642b2941113d31d2c1c2837318dd1d2eb758d848503070414083970e964acc06c83330d351d2e140839703821d2c02f805d1cca05ec3d987310eba56cc18388e9858e0d12473c8e911ce00b23a5c1f114ce1d2c3d9873325b60fdc1fc84df086e0f9c1d88025193508762de821c8e971d2c53387b30eba01144d389a52722173c4f4474b94ce1ecc3ae85cf0e952b5e56b967516212b5e191832f15811d2e53387b30eba011408081f109a24c3c037874b11d2239c9c889e994ce1ecc3ae8281072e011408081f109a24c3c0e0808b09c227a2533c281072e04040f884d1261e070429a817b25b6138427385cf13d301bc06c81af024e27a40a487a5107a1d2c68d8d1d1a42346423493ec8e971d2c4e149e996122c2c5888b13161a1a3423496532a8a12c24e1c149135706e4646474b8e961d3c6c949a98d32206e35184e8901b1cf4bae8306859f3ef42488fc4850307c40e082810a9e05ec16784e10102206c40649358bb210a240dc39301b222d2406c1f1059e0fdc04084e709c2206c0e082810a9e05ecb27816d0686215c06c88b50e8220346fb8457012e109473148d983725fc242cc12903725bf2167c1c1008a0a042a7817b10b20364b27930f011601749ea82ce916b57ac0d7485d8aee15a4304485987264c2a40dc1f110361384adb484d9f5a08d47eb48499a120dfc6a4481b83820a042a781f1004602dc00d809102f605b409c81af2b6e20361c980cb09ce0fe41a188571cce04446fb85870e6b00f41dd93a901590a060e087350502203400d8023016e2fa2406c2810eca07c42a1875d0ec21cd4399930f038213a41fb83f90686137c06c96b924c24e941f38425099a326c0e8880c899b159c2bc893b13ca275c4f089e713ba16f432e867d24190f9e21b97df087d0a063b2875d0e6a1ccc0f8930f0382138414081a3034a05640ad93a50686133491e845707ce) (q (ReplayFast.packedGroup 6 0x2374507415191e60e345008e4f06ea27f4744815102da0d1c4fa802b004e0ebc1d9850b0e5a1c8c3a6874f141e10f448788dd1c4625940e389f30a5202d40b58a0b031a28149f2898911f20c744d181b1020e4eba0c6c39313ea0084013818d024e39ba285c3b107661b6c3718a0b0a52142a396c8f3071a2804727837513fa3a2473983af07620ecc39689f308b223749d88965141e20544ff8a0b0c22389c502472d91e62804727837513fa3a247398e230a52282c39689f912c91cb62a08151071a0ebc1d98613016a1cb443387f1113228149f2898911f206c43d84e8987620ecc28a851914164edc743c50b1d0b066c397854e95b30ebc1d883b32762205422889ff0c1a2b62740c5411c1939b640a89f29c9f28041ba89e69c4f596c44c4a0783725c02500d30f13ca0dc448d49f986ce10f20c1c8f3075e0ecc0c149f18e9a0ebc1d98e5110ce1a343478e4f13b527961d683b10a6610da4e5d7972f5524a6234960c83071a34347818291eb110c49448f38af2159c4f28e230a6614a433e8a0711e623d450048f391e627949ca89f913ea00ac00c811d1c4e13844e54929875a0ebc849849120fd23d647989e5272a24a44fc88dd13e211a47368e7d020e23d273ec3af07620ecc84a8443211d39b647989e5272a39b2479c9e51cfa14cc4794e7d875a0ec421b89e48f6f161c9a285a70f6d22f60d881b7117939ce1d783b30d1a39ca73cc3250662215273bc7632aa127fe29f853d13fd12be1c58391095d23861d883b311c127b6199828505b9250e198894292fb0ebc1d9897d27ca27b24d1c3af076604ac09489a29ce71a3c4d14e33875e0ecc346868f1c6538363098e0c930727d41d783b328c259dc4ff93e51305121e243849d090a46e24face7313e9391e05980b11c8d39ce73988e509aa26fa739ce791cee134473e43fd875a0ebca0183fc93eb39cc4fa84d10af2159c2ba856f11de136450089c11cfb593471d4e7989ae134c4764e7793f2135447a43fda5fa0ff273ac02b0042009c00c88d70a6a239a739c4d12c821cc41d783b30993573c2644e71a1ea45cc11b8ff69cdf09acb1c4e6d8056006408e4e6b85aa0482734c1db00420eb400c83af29cd399e34c83029cc71e542d54e5b8886369494494aa9cb305741ac4e53857e0af48554e05890614ea701ce051c0533361d683af07f512be21e895685af0a1418183010e6e33320edce5303b65bb4257857d1cb6396449b91570416081c16b911c9cb324dc10a8217041e44ec72c90c09cb75bb449b8f131eda08241068f031cb23cea257d6ed126e396c2578f6d04264c9c78144af875e3d4cb7683b327ca27047b184af03b63cec1998335121e23944e581b90e9e4eaa72dd6ed075e0ecc9f289c103b64c9c72d8e6306660cd448788e5139606e4bf889be9cc75bb472d8937075e0ec48d891ab2e924c9422c8e61888626e272dc9370422085c88e4e598ace4a841698e27137d0b5e16b89be9ca75bb41d68f47126e0eb48f38215264e43f20edd6ed1ca6076c72c8e53126e396c21e93252182083c88e4e5b92d20e6c1bd96ad27e6273a72ccf0303b75bb44b481db126d394e2b3801903d13946308860f1c8f256422c89d29c871d4cb7a45ab8b565b8a71cc39b04ed389e1d683b323b647ac509d0ab0926484a4d8c7370e29268e4c493e5140924fe1d783b12d79243e4d1890f127e26c24d3c4d12f6d243e1c4890f0df2269c4c2c5351c29253629d940491bb0ebc1d88e16887b237421e894d04ca26c41c4890e929b237413288dd127f4dc44d349278a56389a21ec8dd04d22374132843d134e23ce2ba85670c060eb41d88438887b2374132826911e610f44d348f38ace15d41d683b10c0a14e421b443d875a0ec429c843c91bb268c71c88f311ba099c4a68e4308b2249c72182e508b200842b792fd0402261449f93270ace15d4301966b0bde391a4c2c53513c125361338e4308b22534493c927123925361d683af0a724bf41ff89b491bb23cc4d18e391c862374409845912fa116c133898491bb253450988dc97d30bd410048dd91f20e1446e492788b6249a509c94d11ae00ac0108027003214e4473494d9c86253450992fd17d2394419b89090a7225ea728c567003207a40158e35120a046c47e8079064a3b9415e8ef897d314dc4944a13929a390c29b890511fa0ca403c8267124e58ec48f494d9c86159c00c81e917d2284c1c28329036e11641d783b1076627cc4c493e5140a4bf44a6807903b635ac2218efe94272fa42b3801903d2390c97e8e511312253450981db00f20c9419b8ef89ca30e145f4d2fd075a0ebc1ff896891e7268c71c8be904ce3942470c8f309062382728c5670aea180c72883ad076210e44f04e519c8611641c48e4788b627ca5f4c9a31c8e38e23b6cbe90ed9393e9f2897a9c8f390c22c82670a662784299845b13a5390e1338e430a662332721c5670aea0eb41d886030872233271fc19b074538ee97e96ec9c734fdc4d14e35837e4b9a49fc45b127d38ce48493e5124138c619c92b29c5f436c7604e2b8e9a38a62de94f89c4f0ec41d994c89c4b01e498a4e23875a0ec421b4e218a5a386270fc69709c659024d1c3ad075e4bf41ff89a288b318941d783b1018e116270ec19f04c5386e1d783b10c321162300c60118fe244ca0288bd0ec2) (ReplayFast.packedGroup 6 0x24da396cf1d1e811c8e4fa8e688aeb1a444944523a64e5d6a0aac52302aa239429ec3ad075e4bf41ff45318e221822291c155004e593447244c9ac9a009a227c7532ded11160ce83a283075abca1741558306055419588c1031f009cb2689368307009c0aa832b13ea032c97e81db09ce24da0a8c699060d000e29e8002804f0ebc1d9802703061d5c0a884e10991000e083800282a3060c4f289b4804f060c4f2930f031e05444e9891b13ae00ac01080270032239c08e81071cf905460c189e502a24c3c48d8153031e276c49389ff11e600ac010802700320ebc1d884592d7a114c4ac88cd015e0e440d988e7025621120c7c9d7247205460a883b10766263c24189dc831b11a4258818f2515060e0c689fd13ae00044c2891f07660ec40a88993090627dc0a986df11e61d1c0c189d711da25fc0d8844513d6113c4ae83810879113e1c88e0c888b06c44bf83af07621164229895d015e0e4456c418d8af2159c33e88f30e46148c222844f0e5a219c29884930a52205422187b10aea1d343a3818c8aeb054447983af076215d44f788e12d7a22f44a189828aeb00ac00c811d0af2159c33e815111e615d42b78469140a265449088ef07025a2c487898113da0e1c4b94815892600ac00c83af023a424a298c8f30a620ebc39685790ace19f41d991f90e46110c222844f10ce1ec440a486782a20ec41d98866902b0ecc0158019023a428c4798747075e47e42218ea50a2a05441d683b10a52234c36f881509e6214445298050bce10e2469c923020e238240ac74700020ebc1d881530dbe247446b8e33124211449f6860d28a514c61d7872d0af2159c33e83b323f21c8c221844502a223cc1d8899f125a120c50581530a611cb622288f30cba24b41d983b102a2267c2418a0b02a6148c254849100560064298811d1cf914c64968001075e0ec43d889f3140a1164b5e845312ca234c0578391036623e44d18844889f111429185790ace19f401583ad00320ecc298872d0916113a396c02b00320ecc90c84a5023a428a298c02b00320ecc25184910952047484e44458a461c8c2bc85670cfa0ebc1d883b3088a14c40e08c7f0a9e1ccc228872d088647e424591fa8e5b5e7c4e945318e5a11160b685310a6a1c8c00085790ace19f447989f5075e0ec41d989e713ba1d1c32e86df11ba11a44ed93e5102a25ec4e98e75071e1a3c18e84452b21237600088f3075e0ec41d991f91d4a110c4e988dd102a27844ed8e7513e2210c9f6453182a20ec41d985308a4705441d883b30a4623ac29888eb0a4623cc47a865d0a6a279a47ac8eb0a4615e42b3867d075a0ebc1d883b325aa478c47a846911fa274c40a89da91fb148c29a88ea91eb14d44ee48eb8a461c8c2bc85670cfa0eb41d783b10766386439691f125aa478c27689dd13de2374bcf472d91e6197470a89e68a471c8c2bc85670cfa23cc1d683af07620ecc396852311d623d432e892d2d2e14648ee91cd08d2110c7368a0491eb0eb41d991f123c613b4491851d2d2d23ae2bc85670cfa054447983ad133e265c32e851723e1148e2bc85670cfa054447983ad075e0ec41d984830a46267c4c8865d25a91cb60a883b107661cb4433ce05131d1cb62bc85670cfa23cc01583ad00320ecc39691e30cba24b408e88f9020e420a396c3ad0af2159c33e872d07620ebc96a815111e600ac00c85290f6223ac2348923023a219c47048eb875a15e401585670aea15bc00c8921023a23bc433c10721191ec61d783b1076612b440a897d13e62474b4588ea8e5b1c8c2bc85670cfa0544479802b00320ebc1d883b30cba12544cf8483141611a4502881513e6047447a47238af2159c33e88f300560eb400c83b107661cb48e991d90cba123424a89e70e46420429a811c8e5b15e42b3867d02a20ec41d9872d0f62480c245872310ce14c62988483131d219e2bc85670cfa0ecc1d887b12406122c39189f5240e1cb429a89dd136a11a427089da8f631cb42bc85670cfa23cc32e84a313ce14d4391472d805600641d883b30e5a1244254811d21291cb62bc85670cfa00ac00c83b10766480c249811d21311c8e1d683b10766475490084912411142e1218fa2899b1cdc38b444f823a4c220aac30b2566243a0a8c8f30a161d1c37085790ace280433e838d13ea0ebc1d988fd1c4224044eb89dd0cba14f428b815127ca276c34697a908d2113c90988510fe2150c45289f110ce1c0c4f0860d0bce18e20a8c90113ae142c47e8e210af215d41a38a010dee05442b3867d11e60ec41d9897b02aa2334391940509991c8e4fa8e2113ba25ec347872313b60554466836f12da0d1c0158579053614f43a386e1071a0ec473a831d2ca6224c431860d1ca20da495a872d13c1055671089dd02aa145c29e865d0e8e27d41d683b31c8e24149848e750d1e06dc18e87b1113e594a482c9f50056008401380190202239c0db9708920328044c288fd91fa142c1b4890e91fb00ac00c811d02a20e6c21e8901123e15e42b38a010cfa00841d6856f076624144848203135a07b447e490582a2235c2bc8567140219f448f890511e60eb41d983330e960cc447e49058a1605441b789048e5b27d40108027087a243c1c9876304d61d0c97e93270192076c17084bf25b91c8e4948181089d142e0a88a01125a26144f3418d93e6)))) (q (q (ReplayFast.packedGroup 6 0x2141b988c511be01e445e472d83ae07541c483731266396447d4521aff6075c0e883390a420b62391c72306d60e0c485472392ce0dc4481471f8e3e259c1b989748e3f0e141b5899c8afb45048e283c5841243ca012c57d0e4615a401285770e5a219c1e29371038a02ec301871f0e661ecc2a8852908560374a088438917f0d941be890a917b07440ea8182913306ecb8047db9a9a13a22bdc9af06e6262a1e2c3c50afa1d9445e43c58e5a15f443383c50ae314ccb9843c58afa1cb444c88590af6139c95e852103ae07440e981d5078a15c49fb854f033a067c9bc83432eb60b7c47d894112964ecc49845718e5a15f444c88590af6007c391857109c20fc41ff886708661f6a45ec72d10ce09da3edc7230fb622f445f47db83a2074c0ea96790fb522f64a2845b127915ee391857b0052007c2b885490aa21004294819d033e0fc423f871f0e7a132a452d29504ed228e294842a91331c8c43389b7118e116c4e348678e46074c0ea826704d2186c9ca8263033e4e5c42c8867122226841c089cc90cf1d842a7801f0ae2585c1f8953f07fd216600f8017010921163b697811d8120563ae854e8fb707440e9966a8e5b15f4396826501761c7c39989a50052007c012801727e213444d9964d09c2278c2e788e713aa23644ec472d9366232c2be81d303aa1f6c4ef861b04c6067c39647db8afa1c8c22d89d08e5b2754014801f004a005c13394cf2c2e26942e788e713c620744ec81bb2fe11c8e06386250e3d18060c088988afb18044aa836506fe254c2be89628c2701e40a446018c02254c309836b129d184e30089530c260dc447f46138e5a0ccc4a8833912c21a3c49788db0616184c300895303a2074c0ea872304d6257c3a685bd0d6e224c3f495f506925e6486b47238fb6258c396833312a20ce44b0830b0c02254c39181010a6e061a3edc60106e6254a396c60112a6075c0e8872d129e0b6c16c87db12c60dd447f97fb07891f6e71a85208e5b18044a9836d06de23fc71a89628c27075c0e8865b0c260a7c16d894e8c270c2c32d860112a6075c0e881d303aa24bc309894f05c20ce4199810112c2236c4a8895b09b21c8c135895f0e9a16f4ad3889d11261eb43f481492bea0d24b9b472391b604a4497801f03a2075400b88c3010a01e430f87a50fd257d49f483491dea0824791461f836e01e40a146138c020dac4a9460183ae075472c88ff0c020d640cd835b0e5e0e8c46d81d303461cdc18489510afa258c19c89612d16256a300c1d703aa396447f894f26320e1c4b1457d83ae075498c45798c3e098a2b7c7b10daa1a6419d45678e6e1cc471f835c8a7b12d49ab4523841e085486044c980321d6c97144af84a609ba22cc6c10d8e1d0a227c5572a6910f640c83ba87fb16a42c482090b850f6639e87330d9d0ece34a85b68763476c45189a7142502260248088875f0dec5cf43ad841e26b20f4c3751901055603a837b06f22eba03accaf07022d5a015c26b0685009e9aa817e80331c8c01384e7003100860dc92fb2ac1006640a93270e4600ac0138021075a15bc1d9893712d21d744df81e9003221141078215127e26e403a86cb066a080485c90bf0922432203ad32702aa0ebc1d890e9088643aa00cc02b12d224dc00c80210116159c03a8629264e055401383d92eb615f4992825b04a61a64c15872d089e5be21ecc02b12d2205400c802101161c8c03a8155004e27d41d683b30d960ce419a8ee7121e25e4080885883d31c8c01389bf003200840458155075a0ecc0f48f3f1ece3d2c36584911ef107a60158969102a0064010808b02aa0ebc1d88845038a24fc4dc81e92366110c8d641e980ea18a4013833904de076e05d80dc810f4dc413b402b804e27d401080190056076c6ef8e3b010d00ae03a8155004e27d41d783b100561d7470f84e7138212bc47288c9137e04ac22d81b7137226d49d88453257a27140578003122500ae1d783b12d7a0a74013802b00321d7470f84e70f66270447289b9137e04840f481090c0227120f4c5291369063eba68ee680eb07a403a802709ce0ff203ac1e900ea063c22c8155004e0ebc4bc88c92b1209a44dc8957016a184c0f682510fb61fac9f78e1f138107a64e480750992233a03ac0cb25fa5dec22c8979003200840658089031e01d422c856f0402148c4fa80190042032c04481db0ade080401385790056159c36583d9087a243c4ab833903da0a5c0f489691e323bcc1568f0e87b327d400c8021019602240aa802700560eb41d981bb1c3e23944e089bf1996052c3488ee70f4a047441e8e21125227120c7c937031e14f203ac06f2ef6219c01084590ade08041d789c9126e23944bc826900ea255c0f683d9229e085499390ba87b311644bc89c904d2255c0f683af2b1226e41d888a52e42161c1ec48a5875a0ec4221914487b307b40aa80270d4e169c2df886d258a495c3ed95ad07b1219e42288e48f631d6c367460188d239f222cc02708b20cd419b87b1139218044b44845919201e449b4601921e0dec1bc96ad139e14dc300481591ca1ec601384e719991166013872308b2139c4e444598f62009c4228151264a116497e8814908b4bf40d48e1b102b14f449b88e5102a01e4464481582aa0ebc1d88f351cc23cda3d8c723004e139c00c802101164c9c13493252eb6) (q (ReplayFast.packedGroup 6 0x277e1c48d1493bb161cacb49db8b0e53446d249d980aa16a4a1d443d887a5462101d2f10405275e2c3844324b60eea4e9d4d30daa165c48749d1922606ba342c59d0d09273e4e78fad0b063eaa4e7c5890b1e40aa4e6c135099d272607a8138938f164c01f94dc938b31ec563831518d127069c182968acf159c59249bf8a1226e24d1c9a3137e403c11b917a937f08e41228fcc9373178421545078a0e23324dbc357046126d6284842a84670d5c11949af8486269e1209024934b058c20d80a893473e84885823f219d26860b2899f82c200b24cec0a50851266e09780fe933323fc06e4997a9ae5b4a44cc079036e0cac9b68898860b0a141824995a60a176c21c499387c20fea4c8c8bb04c5263e1298d3488e31904238498d81b606ba4c5d3f5025e12024c4d64d0685261e157954a930b12a43e492c12b01260e4c189852146128c8414985891612348464983ae0642b24c0c61908aa46ecb19497f818e2b424bec6992b7d25ee2de83310d7525e60df933c92ef57146a24975884e10942f0850e916f165c6f88d0b0c8e192449e860281fb1a8c09b88b701fa00b447f8165035d25ce08384d92e1125b632795a892d346ec5664967924a0fb24b2c1d30e0a1c2c2fb92f10afd21ce2c2866910e6170a4b1c75d09c638da4b0c5570819257e2ad866a92bb156c20645958c82165203dc0d100f5256e01a937e92b3013c92c4957804608c24aac0112489254e4a98325063e2b924a9caab06422ff208dc045023525460b98d7a929f01046a7494b8082044c96083b880ff01fcac1494584c609b24a1c013004604824a0cad71a422b9c1948c74927f15cc2b2860491ab0e543ab86eb12351f2e1e483c7002215841f646918d224ed422284b30c8a1f2ca5e48ad8a561eca455d56911a9159ea6a8a9306d22a520c6c8ad0fe222ac420818c888b1a44b0643058666159cb5083050e5e111249ec6371d5d24e62fa89378bf615fa499c3392f1524c633c86710afd24be1c987630c9d24b6135885688e3039c24984708b2b165402184911b3d24aea6b829a8da71a5c36949298eba4af2493c76525792496034956c92475cac95a89232d7a1ccc1fb93f0924702f458c972a8e3f598414288ef0e3d248614c829e818b0314016491fab6246ecc14491d8dd21c522e3c73d0e661b422e2c04d2829154e2e385530b89246e2d697dc8f9b1f34a5e46f189b211a470346018c0215d200cc0190de1058e00c81628577006415d491380324e42488c0192fd9243e00c97fe921b0064c01490b80324daa484c0193059241e00c96d4920b0064aac4903803255d2480c019193523fe00c93fa91fb006496548fb80324e62453c019114d23e600c932e91ef006455248f580324a92479c019250123be00c9248826b006409a402d803200b22bfc0190afd00a632984f90901005e0148017024123b629492b091d73734a6648e7874a369401e931a91cb41e4104903691c30394321948a91bf5cdcba88ef491bb209423048db9a9a0d0a46bc50f07cd23566f68e3d041a38b2469c2051f8208dc89748d1846e44b4104916e919f3ed41048ff2919b069c3a146bf89b21afa465c58d1cb523260228e6a918f0e6c70148c5817a37e2461c03d077123061548b1680ff082c03f433d866a0cf2262c5b1098922fe32989388edf16543b742e7825e0b9a37dc4e30df522f634997e88e1b03c438648bb8032092401293288d7f0ca435f4859866258ea396c38f27850d8e1b196de8e4717f4b73471f8e6e0c222bdc58d0be11486290930f0af514860eb81d50af64c6439181d703aa15ec98c8521121600940e885690aee1cb49b88859121a09ac30297c704461c7a42cc1d703aa15ec98c88be8e5b075c0ea857b2632148439688bf12191cb629088bb03ae07542bd9319121600940e9881310b2241c46a872d11f514862bd852126e2075c0ea931906e22632290c52103ae07542bd931906e22312433c75726f514861b881d703aa15ec98c8521117e262a42ec54f033a0c22290c57b03ae075498c872325660c2c0d980250162032c0eb81d50af64c641c8801f03a6005c4098521010a0dc44bb89331336237c34781ed00f204a41758dcf0fde1e5c0cc816f01ad1cb60f680790e5a0d24787472d804a074c0ea81ed00f23c3238fc1d103aa5ebc86c457b8e5a1c7c0eb81d506fe0e242bd8e5912191cb638f81d703aa26bc1b2837d133a3964495471f8e3e23042b4857710ba09ac301802503a2074c0ea88670bde1cb40f6874490cf219c38f85690aee21741358603004a07440e981d5129626740f682232262090c85a4867804a1c7c42e85690aee09ac30188c110ce252c0f681d503a2074c4e5486783ae075472c82e503a2074c2f788670e8b431c11a91308e3f075c0ea871f1cb2230c4838389130d1c7e45e81d703a21c7c29083330e89230642e826b11822832461c1d703a607541ad83590e6e57da460c1d703aa0dcc4cc8e590712249245ec98706e625da433c0250e5a0e240f6890690bb009412492b3038e0c2c42e894b11a209c44e680250162585ca6792c9140623dc4fd8a1109a204ac03c81b702961e943d5883d0c164fb43438469125655e4504485d804a07440e981d50e5a21741c483851396240c0f68813120d21763968025049209c40eb801f03aa005c9ca8e5910ba) (ReplayFast.packedGroup 6 0x550c45c80472146171a099c5a70b7e21d441584648013500c13487610c72185400492bf07f256e4be340099e8e09a43b0863901b6185c39c873d04d618a400481d1117254f402385810aca27bc8518133211e424a099c0cb026611946df902693df501406c80db0c7218543a0873904d234d4b5496952b7210e401180a32c2e06bc9728c7b0906598429d4009af8e09a43b086392eba18a40658d35001111ae1d38dc91f3e0b2c2d385bf10da21d492b88091b4a561c95683b71f2e3e640208771289e3df4256846b0c7627ba285c5bf197a3692004c24720d60024285506ba0d63eaa165d733047209147ea4133808e22e40e8885702660a1416590989e8f09a43b0863901b2036c3a0958904d6062ca02940326e214dc456869b12d65f2c739964d1a12320c1bc8b849ce722e4bae83450b9e3d1c1228f85119e39ca8b9c6d128261b5a8b8c20913b93d1e21c85cf1e8d45662c49082a2ab00dc4ec4aa5841e2a928a2c9df02ba33aa841c035210544be01a89d8a243441cb9750e1a416213c8ae458f8472163c1228fd5042a43824ecc20f13b1447e889910f006243f2887cf63221d444e7b18efea21b5dd477f51078b1257548415103848a08fc01890d721fb160c96f50e1847200d496f8fd4a17f091485f90e8a1b72134867c23b048243624d7c9af1f4d430695f824704863e82459d50f116542fe1228f6321d5040e081950aa15b403c11d917aa157011c45c81d12022428e92982c5213b0d6c84ccb6d19d6020415d50119de63fd26fad35f008e22e40e8830b10ae04cc48582850596006c6fa50099172550c06584390b9e3f7c80791cf23fe46bc01e9253058a42448c8817113093f7e45c8fcd058a42541ad884a9f9b46d4427914092ab078c926856112a93e267c48d35048e08f47e64f89aa7a15849af858111720a74aa184390b9e091c7f490091ff240348088fb924a60b141d485cd0b523e247ef8041130a0dc44705095ab1a3912849c23d1f91423e9af8047117207441858857026622cc1658285010237d615d8b6c801300244278df4a02b3f04427901491bb5c7481591f31a6a369446e920aa107085496f5075885613fc21f4df59f6e37d47dd506ba00640540218df5888637d49564f5f853a50da78bcf171eb2213c7af4eb391de0d0a427d5190886213a2e9c3310656344a04dc5d30136110ca3b9518970707b46634b79ae86303a5b6ceb316f22db41b98b82a06b08f47e55027a34e3f9c11f9168a03309ac7b6c92d068659b27b1c44329565c8c23049a7934e447a7a9cec91df209147a04f4b84823fd27a3cf9d21d243ac87388cb21e53c8e12291a69d330e541a88e989e3b028c0164e55845631ec5b14e3d9c7a08dc72a4f138d4604dc18382c51a993c3e123823d1e1a3b141078fb09e1b091c11e8fd49deb1584a374ef3848e08ec8b84ee383c649342b18013084d2aa65518aa906462aca75ed66b0486091c3b68ec09d735d6c45592f103f93ade09b86a3050a0c225bcc36506fe2de2759c37d07120dc4679406d80da244a675ceb31a2a0dcc6754eb386fe0d9467c4eb1b00e4e0c1704eaf86ee0e0c1c28b829d5b17cc2fc88f31cf93aae02697d69d533b8c7738bd09d4f10fc29494ec9d4b376418444c189821d0a751c0a304611bce3a686bc86c30d8437786f29d43126c8564e9f872a1d0c719d1851c653a7648786ce81ff12dc07f4e9b9bba180a74cc1af1d2f03d44e04e958dea570a749cddd0ded19fe2cb867f0c0515de2ff85f71bb115a62bb85690c0531ee00d8c7a9d2324941f84b5d8c9e4b9222ac41708a92b2e5ae8acb163925f63af897c9d1b24941f74e8ba46607ea744d4ef07d939f66ec87429ceb0cd449886d09ce72ab459b8105179939b673683fe9cdf0f646e68931067539b620184e52d8539ae3a9982a940b49340f18011140939a617981c5035d398630d8249004a0e643ad890f0e85396e97882009ca31d0c9788dd90401393e17a87429c8f33349154e3f894a260a71dc98309524c2271bc5d71c671bbc2bf4e27a70e1a7c2bf4e2387c216da710c61b049200941cc85f913c5387e37b87428de71bcc2bf429185220d8437a84789c3713dca764e19892612a48104e158c9e532a706cf871f2a12447c54e079fde1ab47f94e05a79e53b2701c4a9094e479224dc49f0942126c8f84df992360fb26ecc6a10d3a15fa6e7c4bb2605367e11885730535353e2f087429a171b0c3648742999b12a425391ee99371a943a14c7b804604e2634d81b01fd2fa60a9872c96f74e0c9214b258d8a1b343a14b1989761a9258bd56b13bd2b660c5966295af4ccc0894aa5806e161c96f4a938c121b942bf4a61921e1b42511c11711fd002e35785850015284e928921b092248b2508cddd1bfa1822507c3ff097a100a506c6a51bf9282e34c86d09413166ca864a058ac208024fcc5b317d127d64fc89f49407278c30142fb83d637b49c182fb140337742bf49ff8cee27f63a9871493f71cdc39786d093bf27ec4ef8b7a93f70dfc1be8b9093ef27dc1bf837d175d27e61bf8dd893ef34cc1c48b7e93eb288c1c48a6093e75dac1a249f1ab2a0df41bf8b4493df4bb47d249ed888652a4427c84f08c127ae53c8a710cba29ea4f3c139035d14c62cb853091bb200c22188dc93cb49041ff49e3921e23d24f0c70b300d))) (q (ReplayFast.packedGroup 6 0x45bc7f9823721e10ede2c39509076d21d60208f7c909b39e42cf831f064e2bca2cfc59f10a91ffe02487fe8d3f1a7c2db482b8d3e388a3c1d13721ce08248d24745841a084c85c47418b3e58845544645840a457a2cfc331065a2af22a9c8cf1f39142e8b48fe7046e439a165c599284907361ca81ae8307558c1f840fd8b12276201ac3f32805002600481cd0eb6238c31c80fd039a1d6c31c86170c2a238c353850b106e09a400495b104d618a4065933f059600d495f859f0da2060c736956e83074d5499f8741002255ac92682c503160d645b64035acd65c740c1855310ea1e0c01a80550e8900d69df807d006a3eb2165c61503aa5aa400d96c32ade1394736882b1c1503f630b861504d256c413580db00c23784b61808307ee382c2908741126203f473741cd906e09a400495b104d60734165802b068a0b14322830885970b2c0e6850b106e09a400495b104d6404442b83070c8b4cfc034877f174d0b2e0e692bf04d2002469a884d1346273cab183ed12ce0fc20e6c50b21b609ac1658343039a4cfc32241cd80121dfc0e6464584d609a400495b1106e163c1cb8645045a06f44438b6c859720dc13480092b620b2caed830700d21f3e6b397148597142c13480092b6209ac31480cb1eda24b487991411fea47142c4803b0f9e276416547cfa38a09a400495b1228216a431481cd07ea01ec8d3450b906e002413587cf11ce142c99f928526aa23743ad88e30c721ce430a86170b3e1b3c6ca8aa507e1365639c9355250a4cfc27283ed154b0044ab5924d031627be1af8b6c8b3f07442cf893103c52376473933f0f9e20dc13480092b6209ac4f688dc906f1cc441b49ed860e0c24162834491bb142c13588dc8a171f3c00482691a6a558c4d189cf0a160fc24e7c01100364a7c0f249a38ac215aca5881e48cbf4d54942865f01b9142e3e792bf11ce142c4b3c4e10805142e1348d352ac6239c9428009038a142a473c7cf0012011c3bf943891bb0d0c4968ef321252136a9e85610012018406d82691a6a558cacd961707e11f3e3e797c6905716746ca47cf8f9e09a4b8a861502651f3eb8a80091bc21dfe1fb94028cbf2494996856b07e119165b1858f860e37bc184450ba6aa03744b3856b26590b2e135892d06863d4a0e6c00904d234d4ab1959b0ad656e203dc04322e100263b086390c2a09a431480090596142c09990ad02664d543a080cb11ba4afc2c7807b1f8640145528ed880f74afc322807b0b0e040e11d917480f700c402b92bf25be2764bd1914b2262450403d83bb039a0254929880b11ce040c82b464584763c922c7d02b04764602285c00905961d8431c82690c52032c28591fd201e3d6488589a300621624b5489d900365d948a8450b80120b2c3b0863904d218a4065850b2eca006cb54818322425c72285c3a72cd6142c2c7818300ae441c7d690c721b200c49df89d92a5a1dfc2c284ad0f2a197c89594a301be51d4172911901d6039c87187cf208d163e2858d351e2e441c415450bae3a34d487042cb80121d8431c861504d218a4065884d257e0b2c4d196a900365d942c785830a163e847dc912f1d99142e2c182451dfa142c85d458fa01a091488442cb8c5209a43b086390c2a002442692bf05965d9400d96a92f8d0b2e1d3862904d21d8431c86150012213495f80cb139e34d40c182cb2cf2163c2d390fd2536440c7cb922f10da3e6492b8795289e506ca51863b095a0b949768fa50c8219147d787cf1f35273e4f689cf202a27bc4278fa321063b3a4f7cf9721063b0a4f6c245223e443c88989ed221921369aa8741109a2376bb281c52465213609980cb048e3c342c1884d047a3b148aa8fca909b08f47d8450b80622762099d6332ef900260048133257e142c42692bf219d20ae863884f2221142e13487610c725aa409995b708c30fe4a014133801218a4065813323fa403c8e7827f8b0e211a099c00904d21d8431c80db0c2e185439c873d04d618a409995431172062c13f90ab06161b446fa427f9172062caa1975d0e72032c69a843920123f7c18585c6826700243148dc902665c740e585a704fe1a9c2df887510123694ac38fac84ff04cc004971d0396372413487610c725d7431480cb108e3eb47e1820928f221b43ca85ab05ca4062099cdc9001209a431480cb1a6a23742d381330d4e16fc43a88091056118422195d3222104ce065862904d21d8431c874101b200246e480db11ba5aa405181af2d2a0d1c69a84392eba09ac2e78fcd06860d1417282ef053a062c4f7863b08ca208c41587e110ea09fca3c90e3041244d2004c0092182002413487610c72036c30a873904d604cc0e895431172011c0c58f890b8e494c1629095213904ce00482690ec218e4bae86291b9204cc3538dbf1f42442485d90f70b52142a6dfc2451ff240347dc846b808616a48b8413384d21d8431c800913465aa40118d3508725a5413586290196173c23288230fc2499c099846b068a42fc7f4446b81b21d8431c874101b609a4b5480a3035e1854adc961718f60b94a029695068e024469a843900121ce414e89ef050a598431d853b04fe13acc19918e826710e40c593c7274a39ca004c7610c72185413582690c52032c7a3940300121a9cb2695b92f8211ac95f941105961604099446b8d4e5d7406d873908d6) (q (ReplayFast.packedGroup 6 0x1db201ac189006a09f4134928526aa303cbad81c51d1506261358343001206242f985210bf2243c004827d031218d42fc8637250a11820c4c00904fa09a4a3881fd03125d6c01a826b18360dfc5fe418984fa4a14135833b06860024a38803504fa18dc31a85211312063c2cc8189079618249aa82e1002a176c2eb835f19c9063e004863504d60d0c290863728e20cec4c49403164a175c362827d04d207f401a818f058e09ac9aa81c501ba4cb41ac8cea831f4d54acf8c0f05c22db44fb828b10f634a40c749898d862e0a01ac03504fa4a124a6c35501f20a6a01ac27d001225344c48aa5006a10044eb87112809275e004826b04d209f42908e75125a278c2fc85f30c6e18d44eb8737288216da5a6c36506fa2d324ebceb90e2e53cca939265038a005406e89c1278a275a4f1c5211cea13442fc86370c6a07f44f188f311f25d6c3a18651300e4e1c14f8aa310aa2f245e981b92fe22f4273ac5f90be618dc4878a610e0a24f2552c989129a09f4004863504d209ac1ff95b12eb62a942d88df4954b17e42f986370c6a14844f188f311f21d0c32898072cde275e14f8bc706ca2f224c4c27d001218dca389463131216643048ddd13ae1004b2684e10d49275e01a898984fa0ffc20184e1001209f4a3888e6929b09ac4c4482390ae01ea3a0c5970cf909f600486370c6a148455283970e8209f44eb826b2ee509f65528397001218dc31a852104fa1d062f985f91bb21186508940484fb118455289d704d659341a28269001251c49af95db0e82518c13e862910464f249ba80a3004625345ddc6f52c61208e1a285cf00f51d06134800928e24d7cb26946313ae4f04135834501060204552839701b2036c29086290bb234d44118609035e1664097940307ee56245dd8299053e21543a0807a82cf059c0b286f69ce30e5c477802d035e03e41844aa584d250240048ec304d2502413589d7067609f406c80db001218dc31a862928060fe4b26892d154a01ec9e4937501463a64975407b9396221c28585a900f63e74736c23b21952a96a3193c1154a4dd474c829f18ea0df45a94aa5a8c64f045338e7093af275c5528397001217cc2fc85211bb218d46facdfd2809301e6038fd1046a3e9a603c23b0482434a600d6eb2f592a961348c01180e59345524c078012508c135892d068637dc11d8e4c980300244eb85f90be609f406d86370c6a09ac60095b72d0a301c1a1940527b2549a6f7cfef047645b2603c5210cee3a744878a61164a1b64374932b02d623ec1704c01801209ac4eb89e30bf217cc13e86370c6a09a42908081010607ec6008343280a1c44b6e9526980b31ec0d74c018cee3a741fb83b293c717e42f986370c6a14844f188f311f20d0c3a186510c8e0b6a4ebc27d01b2036c135882d27b6275a5ddcd3529ae536a4ebc00904d609f441694710c6e18d42908c011bde275c00485210c6e51c4135827d105a30046f7863511b20024135827d105a30045dd96852b6e036406d82e105de0bc414281af127a05ac280940498030024a388bbb2b6e09a49e4935f1d212eee004826b04fa20b4a3880d901b618dc31a85210102020c5dd8def13ae51c4a31882d0a4218dc6f78635180223641704c018c6e0bbc1788285035e377449e81630ded2eee004826b04fa20b431b86352c9a0d0c4ebc2e311b3165c4b3482d872a2db2411c163133909f6987882304fa09a4004947126be37d406d95b72d0a4f244e58f2504d60d14004826928e24d7c31b863503460574ab383011059208e13e80d901b614840408083057639b4004852101b6020404182bb04fa37d4135834528c64f0406c86370c6a208c63a837f1939208e9e6829f072a3a5c9ea427d84d20024a38935f01b6148413e95b72d0a4f244e58823105a0e5c73a88fa905b09a44674823801209f4adb968528c651c46fa80db04d6567c99e815f104624d4ab1959b2d9a11fc9f2482386860a6c16c427d8a4209a4004947126be518c6fa80d901b618dc040808312020aec489811728ba00b47868397035e09f416b82db26ea0bf40548ddd127a13f437b427d81b60204290808305760024a3186350c6e03646fa8901122653cc08b945d1e1a0e5c0d7813725da0b9401680910a2a0a74134947126be05b413585e70c52032c16382f71bba24f450886db0b02500c26883f727465624a6d86f7068e208c13e88d906fe302c6028bbb18021d1c34680b52f4109f613e969b1f763ee416796fe84fb090413e4823904623641bf8c0b180a300c60387470d1a19740c6980490471194411882524ae200c78b827d2d363e847d189d71f5509f6232882d0f1e208c3f080ad108e001413e90de9e2f0824ac3824120053c36135834328d2585c45a4df5a61e5934004946301b618dc31a96851bea3c341cb86993056377478b815d1e4b4e940bf4f17872e559437b95b302be4b6c0bf4df5801251c431b85211bea3c36134800928e24d7cb268ec3ab6e4f24748c8cf139539d60bd94049ce70b8499e829a9cdb0e5c34d4df5872e37be34c8ddd1ce9378679e91c3042a43ba6dfc3dd2b1136562c3951f0b7d2e0e6ee893091bb4d5494288dc954b233c6f649e79cca279a46ccc47156a303461a8c3d065e23624d1d2312792006c1f84967b00e19f2473c1c526aa2376b958e90919f303c5c18c50910f) (ReplayFast.packedGroup 6 0x419a474d31311d1288e2c39509077927a63ad839713d21a64c158335144615ba7dcc1a9198624e2474c61d008a021448588e92b6525ce0d8897292cb17fc4b2495b842a256a378c74f0de1063628b818c9c1f1d1c70742bb8a420aea7cfc1b91f3d3db60d88f6c9bd31cc46f44b4d86ee2d32701c4a11c0538862f98e2095b3002456c498580822612146c6ef051922b63ab88ac9273148449c494d8caa2532262c06909893ec62fc85f30a4215fa411c1eb10453ea6004826c800706c40014fa7863660ba740c3911d01383e18e8e0e9a3b0e3c68e4f9f89a65fc27c4c16130013db609592769eb3083c92f49018a4224027a9d1bb2b613a8647b85b693db3484691865d1a31126e1a1861d0a42011c6628eb313d90afe15e82bf20f9125e24b8ea089333d4c24d84989ea747948f584a721093d1e7a3906d09124682750c49d1d413d1e242849f20e51e0683a843886271e041894f25ab6639c278bc32b157d38fe2478e3f23c5300e2b5801b24892abe6198c03065e2aba786c32d06562c6a77ac9531795242eb2f890a851b0a341ad4ec3a34646ac7f791bf119646c2189cae706262b5275cc52111fd3a6659a8c1b07022ff274bc75b0da13a4e749967f07020d9c5fd4e93968a5a1c5994e9185160d620f4c1e918d536f61a982e086c70d8c6de491d923a05aa71dd3091c764c844c14e6f96a231cc1c08c8e9c7b4f7c6944e279c4e1d0a38cc7550e31388e02594e89beb07f477a81fa9bd3074c39b8dd9116137164878e9d0e0a1d0a212c0a5084936fe9199244980b0474bb64b1782be2c5a5eec31f065a21525c1c6e90e8527460de80d90102020c4e84b71822e04640164523ae6a148c8ab820722392c6602f83b2962f069c466815d1d25228e21c88a3087d2b9628284fb2fb12a9649e8a239bba165c382860893df185430b8e6e93c7068c4e488b505c10f161e29140936b37642db492d808a371247cc6150c2e24c42e348239bda4bc22e9cdcb0cea1322230c7552e7e22f431c869511f109ae6a695b127c909a648d8e8c806b18e44719570805710bca4a4009806a0024970804b0026537c134826b27924d5401584612b3e4b4cb8944618056002401a94df267e4d54135882280f7174c572832d160500ae004803529be4a1431b86350b364afc1ff807b0bfa1184b26802b00f50b362c289d880f700d400492e10096537c9aa959f04d24afc1ff8013279209ac2cd81e3002a074403d8b6d29ae0d645ee835f058a0b34142893913f60f8442b84810e9627da230c5b108c1060e10789dc805700d400494df250a18dc2cd81e325c2012c31a81d111f23ab4c03938300560b7203dc269006a4afc00494df07fe56c42cd81e325c20044a38860900f6176478981828cbf44dc1078f3280f700d495f800929be0ffc20192850c6e4b84008859b28e2518c30485d91bba558c6d38b18806b01ec00480350bfa09ac32f9355267e208e29089df19d65dcc0de959f27aa0464511465f84d6002401a85fd00f6036c8a289df19d65dccacf839502324c2a2cfc521030a061c022891280f7002401a807b0866501220dcfa9047643520b3c241046a3f4a097d0ed04823fba03dc009006a17ec2fa82690a4204bc942933f07fe56c403d8dd9061224f400482690266062401a85fd04d6059a099c35326e901eea028269001204bc1ff95b1006a17f431a826b00f616c4711813302cf4e544f84133918a56c40c481c50cbd01ee1348009025e0ffcad89355006a17ec2fa86370c6a14842bf938526ea59341358629125a0d0c03d412f801200d42fd85f50bfa18dc134826b0a42036c06c8081010604cca05935f03f64bc42b68dbf02ce10dc41181af026e04bc17982f9005259349ca89f11d5e19f44fb811d05b6167c3a541678ada148469a89b502ce106c0d792b905f20d624dac8ef136a06ba411c56d02ce1404016816125711dfe0d180a911dd04ce00480350bf617d431b863504d214840998dd90efe208a455c241204608247df482d9d5e2d3c1bf8b60904704cc1cb80d901b6002401a85fd0bea17ec2908dd9127a02040418e71104606bc31b863504d618a4054843112022db475789f11d3e0d642db82ef050a0fdc03d89d30b3d04ce041808101b2036c00480350bfa09ac29086290266069c1ca8ded284604444169099120210c4054802d022e0cec4558de91b2238f2099c0090a4209a431a8637006a17ec06d80d90c5209ac2fa813301b2036c29087371c4e243c42b834300f64f240518c048eff4dd474f877f0b6d208e0d181670caa0c2213ec0a513cd04ce099964d04f91db648988b484fb0d0c4114133a7924dd401181651d3e388c4f34035801204cc9ae80090266166401a83970c6a148413e85f30ed9239e1b88b4e84fb0024099827d26aa239c2cc826b13af18242ed85d713dd239e29081bd120253cc0bf4133806a0e5c00486350a4204cc2f985f90edb37646fa428786ca0df45b8418f850a0d62099c133031e303a099c00904fa4cfc9aa818f28e200d41cb826904d604cc58b92448267002413e82690312176c099418f801200d413e818f07fe09a4ad8828687970cbc1bf8ab4850f576ca38839711cd063e13580090a4209f401a826907fe56c4b268345267e51c40c78309050e0b1c02888ff2ef9063e1cb86a311cd0626bc197370476)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc31a83432eda0b8417882850b6e3ab442548e98c6e18d41a1861d0a4217ec2fa8fa91bb239f44748dbd2eda098c2db8fb88033150c00c853a93c723f41314945ae8e26b23d8c19502620cd427381150eba067c13b85210f62372c4f786cf07f61a4c34a8599116215fc2ed894493a345dc8ec914d01364742394ca5f08b6345a392c5fd04ed19660ca8276890b01140be817b195909f613e8d1a8847108c24284d309ae2baa242caf309aa34c2211cd3715da1364696427d95ce135c6904195a0a609f429080830102036c06c8009090a00b40ca890104de089429a930f1095065606d80d904fa020c040813100121c942908485005a028c0d7833513c613940ca826f044a509cb78427d8106020406d80d90e520aec930812113d20364290808101061ca448980db0576498401680a913a22404004826f058e09f41a182f7026e0bcc86782630e72196447e949f03e109f6290808101061ca448980db05760364930802d01522404098800904de4f3c19a827d1cd240e40ca84f7084610b41fd5087af8e436a829d64d068940e62b592f30af13a3eb9d97bc9ba74344ba290f7013643e24f4cdd30106020406d80d9001204c429082bb120227444898e8f095e176c137825713d20d0c1a282f70a6a42524f4d2610a4227a427293a5066a22d2747c0830102148406d80d91ba60aec930802d120253cc48989d1026202a421883fb274a39a41a182f7212939a6272827c9ba7020c04080db01b21ca4b2687258a420d0c1a28725090a5bc24f4c3fb0766166450148f5ada60b82394c08301b2036cb268345090a0d0c08e82e1050a5db439485211157036c84c47298012062c39446c9a20623d213ec521066a121413e802c891334646c2837b192511860858109153104c6244813111561b24230899384da4d2c13b43af875e31d45a983811939232604182bb24c223224c4c00904dd22ae1fb813108c2372c13b8489ac9a04c2242d2612bc60b82230c1312c9a11821d7c3af1a460e1c5be43af86f20eba230c06126223f0c290813107ee1ffc13b86290eb618d44f4924106763ac4230898925ca264c6ea89f11156121424448ab9156374a242c49f090a414c81f846b213d1226b4d90390482122487d4c05962e05fa4c9cdd513ed26263ad899313123a3a4f4c75b0d320cd44f4982b0f6217f43248df08e47168c17082892609058e0b1900102ea3e1a0b1c17702e2421a098c72306860fdc3ff806104de09dc12480d901b6020c0f893f1004a1cc409881630872301412980a71ce1301613b834304de03640f893f10e5e1ccc3ab826305da0d6c5b6416380c20d0c391826f04ee036406d808307ee07c49f887310e661d5c124802502c639c4131822516d9058e03083430e4609bc13b80d901060fdc0f8851127e21d5c12480251cd2058c29d4131a7e21d5c39987310a220d141a19095118a5da4294968328fe04c409b927908fe30146615185a572246a8c0c70b0e0a39f28a8c6252d853c76a5b91ba954b0774b61472585de578c78e81ae8e47018400493111f861874290834506860fdc3ff984b25921d840cf8aa50e4614a401a86350bf617d421891511f5234a473e872522f736f41314035806a10e2552c009154a45c641b96ef075609b2552c3f72592067c0cd806100124c4430e8345068618d4004826d154a1cdc17a82f106ba455ea8b8262954b18d43b083ab154a36f4bb68262a2ab06dc6b551518c6e17ec4b34435834610d2350c6370b2e3ac455289670d423ec2898d1bb260544bea8b9378a25718c442751218e9a53e2392c7252b61447e14c967d2ac9447629d93f6a22701049a15111abc600b2261c4c309720fea7efcfdf0c0d443e93c83f727c9425600490950c0d33a618c8ce8905720ac479401980321d0a71fc9391c77185c2db49839c76260c2538e3e92771d7449d510d95e22ab2885cbcb06522aaa883c5971bba1c14301510383f20eca283c5071c790736b60864d01eb03e407a81cd052943f642a8bcb0b7a322a877c7530da1438e29494c0a1c32bec643810517112e0e3ac8b82a1b359f4c034d4f8bba353a86ac9b92ae260aa869d75d09bd17862ee85e11649433e27b847aa18306c4b234f178e9a06dcb234ef58a5211ea6edcc1d184a116c51c49539dea254c78b8c7295533574686837b190d1886a6c94310c424ad2426c84d1552376c85fc32f2ce9376e6ed8c0aa15b60ac72d50ab87120df464050a3ab660cea18fc31f064a2baa847c3970d323772021d08f1a6900fe021803e9cfb0e5c73e509d83165b6284ac18b1bf934ee69c8742932b181c1cb89f91fbe5db2418c56b0ac615cc4ca4829af3620c4414481f903e34ea847d3cf24d522260238889010936f62f18dbd046121d601e8874807f00ec01f8f868d9f1cdc39786cea10b34d421c4e1b8872386c21f50838a524ae2189c3132f492c662908085163215fa6e2cf8900592dfe3a98dc496e72dcc5d7836916fd41d63648988a0e71594301506b80a610da5f9cc3516760dd45f95023920a115a80ccc0f1a8e16f46a250158e6e1ce42db407b80f65962808cb9b0b7a2e72807c28506ba1cdc2c75009814e00b27efc5970e1637743024fd3a572208a7e6cd83183e16f46c04b7596ea16f49744fc3802a4bda7dfc5bd14f13eee9748b750b7a5f32152c2bd054a) (ReplayFast.packedGroup 6 0x1cbc84c83b187620d6a1ecc31700324afc44443cd862e00641e68ddf01190f3695f964d11110ec61ae8225133d0c5e00c88b9058a011c929940d062e0d0c1d883cd07b2543c78984e887b3036c06c800903960e6445c953d0aca011c95f94df03a2020427082bb29960f94a5083d91f765eb45099777263e091c70643e581b60aec0e588ab09b6340c29d835b0e5e1eca1ecd5a1095e57e21e6c3b1003255740e593cf11720b14a9e8563008e4afc92994df03a210e421f8b7726e214a46f3835911550ec618b801929be09dc41b849a862f00640e583991172537c36683351326036406d83b109ce138c3d995b72d0a279c1e683d9115a0c5c4ff43d98a7605a45b643cda61e057442543b18032537caae81cb279e54f42b192bf09ce56dc451426f8f02399200cc01904db0e640e5c98904d904c624b8498803304c404680db2d0a56dcbe080190ffe01241e497d7005a543c73281cb068609bc9dc85a284df13a46a693e515ca5b4a0e5c131011a036cadb97c12d0a0064024802d1cca01741e685652a1e5f5c0e58699066a0c2414c8351210d072e098808d01b656dcbe09685003201240168e65079a16742b1950f001209bc06c833b03960f64367826304620d44ad2892d05c1072e366833b02620234adb801900920f241e6859d2a1e002413797d701b24af449688bb22f62c9200cc131011a036c06c96852b6e00641a1834503960b241f2818b076260dc04643e5811a002406d80d92d0a51fc1f285a30d4604dc9dc84cb1a9a06bc48f864b0a0a11fa2d1cd630fad0f96046800928fe13a46a684af210d072e00c8345068604c404680db01b25a14adb81cb031660dc1d8c4e90eae22b498786a3026e1d0c0d783178dd605aa0e5c019068a0d0c098808d001209bc06d80d901965a1418b80611bd6022c01783b107ca04dc26581af0b4611048dd850503e2144429d847f0862330c6e484af1d06072a1f2c06101160114464808d001209bc06c862126ae098c967828505c10ec6098831700c2022c02288c900320d0c1a2808d001209bc06c84e9097a0ec42d191bb07ca5db439182628b4723246f5808d001209bc06c95b72b3660a42b5858f2e490ec6030808b008a23246f5808d001209bc06c95b72eda163c8ab431780320d0c098808d001209bc9e783b10b464ee40f88d6326c22ddc18b45a380320d141a18131011a036c06c95b72f8213a435185a3008a0b1ca888f248b4704c4046800900320d0c27486a301b2036c09b93e5068a19642d184af0b1e2db22d1c131011a002406c8019068a09bc1d8834309d2168cbe0976d2c8a278a32cc1af02be23d21d8c08d00120d0c06d80d92d0a181c448865909d20ec40f889f68cb304dc9f281af08fe13ee27d8505086d0ec61a28343011a002413780d92d0a56dcbe0889125ca0ec402282c72a2224b4759871f225d0066098808d00321b2c6ef4567887e10e427e89b8803304c4046800904de56dcbe0856706761a646ef875d09c61ecc32c95b500324dc4bb18e6b0d9234e43104019826202343ae87b31bbe138c2b3833b2d0a4e94004826f01b256dc00c88c928624d5c310982b04c613f495c8d3906a64af44ca4019826202346ef86592b6a1d743d9856706761a64b4293a5001209bcadb97c1279e1a8484384af04ae0eccc1580190bc626dcacf46a18eba438c4a24659826202343ae8ddf09c6159c19d800904de036c06c95b70d4219649b888ad261e22c4b5c8c008cb302343ae87b32d0a4e9419d800904de56dc303889121c64af4218847f0cb2545c12b982b06a626566938e6e8cb35a149d286590675251686a843891930774b9e48b1aa2e095c3758e6a8acf0cd4098808d01b60364b4288b11bbe1d7427187b313ce159c098808d01b6036419a96851bbe138c4f3800904de253459288bb84ae421a458c131011a002413788b10c0e530429a89de91630cd404680db01b25a14adb97c1031622c417088fb2a2224b4131815d2a2d22c63a9932b19ca22c43a182630d2e0d444f348918ae641ca3d8c7b116e633bc69946bba30a0fba2b7c56f1a591a8603087b309c618841f784311a72246a32ccaa91cde349c17689ad0cb2306c1bd8bfc8acf0b840bd892c8263159c0988195801245c2098c1950262159c004826d1176371c1a283430c36165c31b98070d4207e630d85210bea24e46ec81f90b6d159e0ca813104ee036406d8081010625141a1834505921484464899513d209bc2578d4d0d760fec2ce8891306e159c3eb48918a4222441128b188faf269c12389ae8d7725141a18195068a0b244ca84af1a9a09bc09893cf04ee14844f480d901b602044648dc70106196c185806f09a20fe45bb8d0317025f345ba86bb113e1f5c10f8d378482090c8154d038a42089401688ef1f112dde75384388acf108c5bb87b109a613642b34b199bb23c924f4c5970bb6543456c9180932b421c0ca89451b8e0d141a18277010203642cb826f15b2098c4ca937128fd2516b26827691771b2c36183fb0092167404288bb0ce2193485148bb810a017c7e188bb0a4223f468582630bc62c6232ccdd30adf26b47478944832b06541a2865909ce15ba3d8cd0316e506560ca826d0cb21ec4474c8372dde0eaa3d8c1950cb21ec497c848518fd1ec60988659032a1ec4474852113d134b6ba2974a93d3)) (q (ReplayFast.packedGroup 6 0x6619c80188e7f1cdc39e873f1c4d26762ec899c81eb03d414b4d93a79e49044a24d9186660c5a38ec94524821c724cbc997284d31de0db8e0e95ff49041fd42179d82085c7d54507826e1a8c28393e495e32154561832f18ed0a8e7868d2b06620a8a530c211042e448a522c371071233e2511d777263e427c2489088936f028c4db49578bc60d4c4ab8ce493d72f744d349dd802a008ca7b81e493b3349457f8854934f383438fce192eaa401a143c2872e0a2df2226c0d113b1082e0c6980482a306941ac40d38416054479280d30ec214842f985f914c239d4298844c81a74acc3b0820b02a21b2479280d30e3e165c3688699197d1c7e304908f197d0ece34b95d882a3082c79285fb0a421d842fa8a610bfa1c7c1cb8e6702a219340ce893911ee37c42a783b312360b5c841471f84164acc3648cbf01a51b2627384028417034c959820b0b9d197e25d888888e3309c4d38aac84173c9406985210bf64acc42b884d1b2237ac77b40d388e239e4792863508e21d84004975b0cbe09b4364859b2a2a079400a80d3258e602c9a68ee51a7e34a42498f3881a73c94bad859b03ca0054a8a81db0d9209b423887610012139c27083ff16ba0f44069930f1c0e082c60040d392ce2bc410589eb1612360c6be80d301a235aa238cf25001218a49ca85fd08e227740ed8a1f146e285c52281b109ce13845218a3b147a1d1cb0744719e4a18d431485fb0bfa4e543b0975b04da076c97093592a2a005414e84712566277a238c65f0e3e1b2427384e107fe259c5ae83d115e21d2c6c99581108e200473780d301a220bc7888f391dca16a498384711ad6288a53fca2914fe146c5414f3197fe303c6138aad09c230847cf8c1e9e4b23a4789d2b3039529562998a549def215c1cb884d0ec214842fe85f51b2239f46ec9383050a1bdc18385292cf53bce25b8dfe84171d2c773820b13593ace842966c9d4f1d1c7d34e8f84da39d25bac35316e93a0e59b80ab147123e629088f9299934ce69983be8f9b1f34a7f4e79801218a44ee8a389b2314842e788570bea0c0a3bfc1a90efd2ce659c83891859277673789dd01a23ccc6c88f1093bb3b247f3803713ba3ed2737cf3f01a23fca050c0a1035d27762d489dc9cd70e0c59b4d139a262f62734cbff06fa2cda70ed383300e0b724eecff313ba3f9a703c9e10e0a246c7d84af1a38e450c1078f42864f2bc48868ac1064e2c426f7c5b71d3d37ae14488f69ba710e4a4e878106bd27264e495e69b8f0aa41609064889f0eec22789dc9b7b04a400146b591261ad2699d2a90af5344e1c48b2c9a0743a486590b7013643aa2c6c58d2a6a4ab2677cf412282083c8e24487890e4702668cf4305863b9258fd265002a34a2557caaf163e2bac1988d3085473c3457442a185420ae41518ef685433cc41508f0a97fb00441f749ff93fe2ff45e5832318311cb6058872c94270324930484b803a212a1f0c0090ec24b240e3899283b7076c6688a1307c2507465b43e199a2284c2cc81db0eba1b5cb268521121e176c94a81cb07c209da509c1db19a21b543ae86d70806165c49d92951bbe3754290890f197e284c2fa827694274b1c5094cd183b61d7466893f11149334647581da98072c3c50d845b160d30065ca80ab14e10f86136863525920f8470e4bdd946e02ac59a4ba586362b525bac5e30ded2dce6098aab09b2306258cd68b18312aa64118dbe8a3f5c3c7f941db8a3e071495981db0395278ec1489e2932b578c14b451f932a4acc28f827693af377435183f0932b275c3ab92b313264acc13b81cb0c36275c3ab826d0a4217cc2fc85490e1239f471388571552358c6f7825313292aa62a8819f0336152495981cb0c36100c1f0840124b2098c4448013270a545a4ebcaa9256609dc31a86370aa215240cd8ae513ae53cc58c49d7a566275c95f8b198806277a4ebd2b31632166421989d696330b8c2018b039d5e39ba572c26d11b12aa6959819504ed284ec058ec893ff2f74689832718e50f8631b83e093d327a476442298452098a4f4cff3042a3e72283c507035d278eaed83e92ae616c418349b9a98a595c13149458c4a25124cacf3b227646f41078994920b241455549af86320cc466849a7863a2f824cfc99f048e08ec8be499f9fa208f481249959e763fbc4c4c0d1146d0f862908403080216642da92412b620f847569303005646ea4a2c0c704c524165ef831d18311b2636497a7042e082c7e048f586323372464c2531162072c182822d180608aa1f0c40107c2490417d928e8cbf197c8d248b184a62e92455cad306362c0a444c74312361a92425c01b02d648ca3e0c0110f810c0e6ec83028e47072c13b80bb04c51c862c3858d23891c7e01b80411dc91b267f98ec9041e3ed2350cef321263fd2333c6671e9643ca336d5e30535199e12187208aab19b42aa86668d073d4c981465984ce56c2325ce071fed18862cb893f0d05168e4488df08a0b095cb54449b920a4ad224bc4971cf22c0c1938abe84db0e4c1364497a216306214cd5e305310f96ae08c2487b33eb40b89046879b0f341ec8171207a40ec04d903287b33e8c7cc809b1f410f367cb817120610c5e00c88b9058a0c5c1e6834307b202345d380db2b661cc42a843d9862e072c00c88b9058a011c92981d107b2036c040983727e2) (q (ReplayFast.packedGroup 6 0x35a42ec85d06853c467998f109b37366c1714f9f8e9a1d245db46d78eba139c36b4a6194c23dc41098f0494270ffcad880d28d8f07242c4937c8d835484509811c883b519c20e86c70d82377270ccf0101a23e92208c3971c3104c6268813081df03bc2084ead801242725c1c0090c09188e3119102852311f41484653865e3e7a2efc5d70ca50ece3ae83b284530e4c5c140bf817e08a2130c5df04c126fe05289be8d2304b43484e198eaa3ab21e5c32d07950bee0eb82fa91c30abc47047b7874e1eda5ddc16917750a4607d829093a327444524deb87be115251ac2b324960a7a4e8c41313a214cc9fb872493a313842098a35053a09dcbb4889104da09c4409876525664fdc3528249257a10c429484331d3646ec23c85810b36406c8d083f725f20b848198e190ade34b44d6803f03be50dc3df89d11bd61e5424a94bd239538665c5918f1c320f36bcc83cca3431384138827710264acc80d847906161d9413683ff07e21f041709033234215bc8d4d181142d46860c4918f986a0e2459d501ba5e641921efc3df0181184e2da83fe88370cc4309416782ce106a7e8c1a303523f4278bc17702ea3e12733cf8f2052125480d48198ee220646d24a3588264d6413b8393230a0d04270876527ee071c95e84310a5210cc299808f04e222448dd912f1cce28d44d382411a59399e69382ed1e2e15bc1c18e669e2f0e0c78b8a1ea30b4acc13b5181934e0344773517d96ae0e246574cf386ee0dac1c28cf2a2f71ccc1d14f6d81e256ac7dd8292947f14d40c34413947e3db451f8413127e181ca78827707261d6498784e127ee204c3e092f90e1209c41ff915111113e8e2428a0f24753e662458f991f463cca8b8c5db2cde4dd251fc41328ca24fc30387570e564c3c13b839310264a549fb84e104e211e43528ddd1bfa181412d85990b36449451f503384e20e7c12b825512ae40cc35284bf2bcd457e9f08e7292af255c3a14f1d9e3a25128abc70f0e12197c6fe5143ad7e0cfa820c0a118f624d2209c4132082023a898d3190bb659ba454ca231a5a085477344138826215413b92b306164a5427088a9149944beb69847908fe353412c93dea24b15bc5a6ce83134d28d65278cab08b6327a209c6070e564d6469382b32da60d042098a3524f22072209d3590566349c3038757068240943028599127e0d1417882ef08261cac17696d309c2376c2b78a3e88270e4c138839f0c4a031c20942958bb64dd4b1989952cdd03e614b829501f24b4a473cb4d11ce31aa395c7570a561caa130c2612c6502864ce80a112694106987860680db48d491f806d03090ad642b874a85670afc15882b50566412215fc2bf21ea0b0481b473f8e621cfa7b6d4f11e930fec201806126210d8e1b18bfb06da2d12786ce3706bd394e0588d1c9c533c347a44a3f9c522e2a454cac1179a01e44544a3dabc60a4a51ace532c7a4102396ca8d16562cf459781b70e59285e50f8a3f146a290c50b8a3d08d21a3c7b651218b7a220a6eac4e71ba9445656784d519694436943930304c51ca63948d1ea217005402696e8a04b0e5c1788ddc8357420c0d59429204912ce26b868d0256551c25947db8fb60cfa7a2c0152bad1dbe7a2876f220a16148804395872a38dc59250ff8b0e4b32060c0c108ad43e634781292bb9436e1ca829288ab00b40608454a1ab16c49c950d1838205fa851cd590b7a356a84cc5ad2861424e0cf8550a11f1d5c3d950898d1a220a842c119026a48ea78bcb4116862cec5468f1716792f1e5968bd906ea2f1a3b6c1190ed9420e4158e26a1032e1469f85191a8541fe3318c1a8983193c26050738eba3a7269dc5431a75419689883fe931715b4948898aa0a711f47a982e0a09f48ec3e04cffa4660bccb1c4c6d834a067c0bf4b319286048447780f10611231e17782f108270d5446681ae86df31b41b796cf17210dbe1c3836d19f10d8e1c3836e840f3de4103915e83d307a467f88c706c507a646381e919fd0dbe1b78b3082a31484209902302a24ae2062c77f0611030606080c4a073115c0608934a067578c67244cd8e621332815c68f29112f06308860f1781409639f84ca9fa70e5c12c82f32475378e27183448ca71c243298de289834bfc27c84c11ea535fe0a98e8091071d3444186f297d32e5462a8a711afe335c6be980d01622fa27e8c0a90269140628081ae91b70b1c46d41ffa48207fc73e4fbb8caa4f4a1aac1af06aa0a627dcc4b508293eb63748e129e8b1dbc2c9858923e9354e5368d6f08b6354a6bacd751b1a116c53a482b8e7220aa792cfd32489122e792848b1e893e8e10a8f0c9f333d2479282151e21355e27384e307d5146e6ae8b890a36355a7a9c64f25d93d2eb4995f29e6748747994b1997be306c59a8b1915553d16c0a91049e67477c24691f49d0b0d6c74283589e4b449488a90fe9e2348a48f6849124293c36bca8f45091a3d3a77bcafb182601e45324e79a9ae5b4c1ad83590ca6577a73ac2c729c9270e03c89c2932f0b1c4cb89829cdf3c2c894820f2191122e251848b2235180659d8b2f167a2cfc3008b309ccf38645c5415582aa31e2454cac1149a32545e68c99036e16f43a688a89c53360c7e68d8114e2307c8908d7c9c332eb45d48bab14522ebc3a38e289c1b59f47584deba09e4174840809b20fd) (ReplayFast.packedGroup 6 0xf44268830b018a3ac409982e122ae16c413c8957132e062417440c587fe56c419983d109a20c2c162966f0e564c3c9fb8fb90a2a03140a883ad169905461b88cfa818b30bc5f18600805303140148344818b03146c8834300534a540628fc305124e94062828906820c5c133861d279218d431b839f04da3f0c1fb84d129be148401484e127ee2d740a88d27079a120470b8ad1126a31b4a6b8bc70ade45f21e6cd2727ee179c95e8529086214041e684c089030314a6f8289005218d41368fc309c218dc5ae83170a420fdc30e839f06824fdc0a88d2704ce4f2426885e728c652d4240817f02be14042b78c928903349c29d8bbb178e15bc1e68b5682a318d431b82f1204a559443d8151270616dc49b41518c6a18dca318c050a7500a6062828906820c5c133861d279218d431b839f04da3f0c1fb94df26be0bd4176805f0ada51c44118c051a4e054467f80c9137e141c21b80290901130642a8b6116b22d6c2608b5689035bac8be41518ada15840a88e168513031418b839f04da0a240228cb306ab03bc9fb4289818a0c5c1338d910c3a4f2431a8637073e09b47e194df06163ac4170892b051224e48af911c851318d47e1826d0c6e537c1708ce504f23ac413394090c3a4f241fb856b0d3e16dc2408737278a0d7c9e98ad1029e379c144856f142e28ec3964289a31e272c1e68b6882673ac43528a00818b04cc1a280c5037e1d8c1c9834107fe18d413395b10512144c35183db141e0f8c6a689430e8603249c183548a274e541339359080613441ff85e728e2268c9fb95790a2a062428083850a250a261ff8133068a1d8c06282672b6218d40df839306820a243518d4d27063012144c0c5272a0ffc0998345018a099cad8947113460a22289cd25156a311c61a8c3d2d323102280c85517b22f4c5ea8bd109831d1cb13844d8d1a082a144c7630c6a06fc1c9935912f24f84ab28d2703122f32062c133011e04cc1a293f702660d141a0840307fe148414485f50bf610c46ec84e10d0614a4133935900a21d8c1c985210c6a24f47dc80c50a020d4c69384c10ade1132280c18906c613065e89181146511369178845048239bcba988c310161e8c22680d10156386493d8edc889b28841c48a5686c70e0c1c28b44818b1bdc9ba865501890a26099840307fe13841a282672b6214eca38876306824d6431a89a31d2a06241b18bc68267113463f844d02660d0c1cb840307fe0c2c290828924a60b1ca9087c10ec213846b39053098217d42fd8dd910ba16d474f87b11f323a4a260c7610a9e067ca3883f1035a24d426d8f311f321ec2144c44d02660d0c1cb840307fe148426085f50bf63764280876109c2153c42e819b033e0a24142847d1272218448d8fa90dee098c967850c8a0314840998343098217ec2fa8dd9089a0e5c1ff95b10b6a186c49c87610c9e3a7c28944c1889a04cc1a1840307fe13043b084e10a9e066c0ce819f201e1404170847d0a27260c3d845018b36275c30485d9035913061cb82f52eda166c30485d71279113622693950a4204cc1a1844d0bf617d46ec839707fe1304144828510c21d842948e1e898304cc1a1844d0a0214842fd8431072e100c1ff82e10f821d84270890309821a0c4f8884513ee09044fa8e6f2ea6124470c45018a4204cc1a1844d0bf610c41cb840307fe4b8416292a100220054481876109c22d7434189f7075a27c2226c13306860e5c1ff9471089a140428982e105e20a14abc86370c6a24f495b8a108a270d0c1cb81170232144c46d88a71f45144e1a1839702fa05ec49283f12af2072c7e98f1c8a03166c950860918da17640d6863713ad1136a38813306860e5c20183ff089a144c17882ef0a7613842a281cb127a4a1c2804513a8e20e5c17084e10a7654843e08d6707e2136ca8b81cb2376251417a8d3a889b518c1cb840307fe4b842cd80152b0a18242ec85d70a761d8427089d716ba144a099d3f7089a4e542268bf318ee0b1c1ff833324821d8c1c983d108060c2c2708ce304ce04ca671c27909a211f41748529235104ce1ff8635270624e448d8133031131de2268bf306661d8c18582e10c6a099c9ca839307fe13040809241080654849e484e10a52062450b8a3b16762d145468b2f18ee2d0a51dd6eb19c5285e50b8a3a97e711342fd833306164b8416292a127ee4e5429083ff080617ec008890304ce0054920876307a2179c270839309a22d742948bf3185e2f8c59d8b45167a2d0c59f865d0d1a1d1c1054be3875a2e2c5d48be3175930be50f83ad14512fce5f98c2f0156269c671c389186930be1d68b8b00f23b7c1c48c6503da338a5f9cbf3075a285a5f9c38915050eb677383ad14452f8e03c91549207240c25a8d66889b4fdc1ff840307261d8c19994630c6a197c304859b04ce0e7ca38844d09c255e444489a30dee396414582c71ce50ba65c58c3317c630bc5f282e8889b0ffc20183930ec60ccca3186350cbe18242cd826728e214ec22682c72832138426d89a320365bac5f9501b87fe49040c4444d87fe100c1c9876328c618d432f86090b3616041339471248218a4170922f09c211f435289a310f606245f98ee7134e288c22689ac8cbf175c32f8ddc93af0e5ca3892e10b3600444eb86089d2b3a54178887a9e674f5c9d74a2b8a2e28aa0ddc1bb2676)))) (q (q (ReplayFast.packedGroup 6 0x36413583410a6e27342728df881db48d404740afa7ee000c0768521015e045c47f81c30a5a0a0406e40af80065b840768265058e0ccc001810103860e4c1859521023a36ac9308359015e02f494a84d104522aac5de8c11166a2f7c5f781b107221504af2422981da070c1c98003023a498406c80bd0f8254841689087252a138407682d104ca0024a7983ff04520fc229bc003282a49e41a08dd1024103b600181c307260024077808f2a62048493080ed04ca1d94b2785370c0e494c5a69086932b5a14adb835511f5012e0e185211331000e0258003132a0e84047964f181d000e0258995008a0994185833306720b5408c8b732e562aac5de8bdf18262cd4608839102522c6405a872b00063052025cde7008a0994025804d002600440e180091c0e4a4c1148be88b5b31243a14229872615ac2d885ad045e421ca3297691bfa08a2703c04d008a100a4cac04504ca012c00989952b622dba6fcc2652b6237e462481889bf30e840e18393252637e24cac04503864a4c4ca4b6f908a062412393c92cd5265694a804504ca012c009801116de0cdc4ca4b6f96de379c2744b6f8742099400a83930012381c19993e5011e4e8c5b74e07808a09940258013002226560fd89949bcf011402683fe9b6f36dc8734de1866e0c5a6dbcf231fcd36a6aed829a90eb37f421b403f807e21d26d0c39b0395367e6fb8e2d046e39324e6c6971399359e6fe908e8b7316e43324d25811a076a050c45108ae06a4050496d94d602ac5c742af855e566236cc25311924e7221ac3990a42166c2ed951326b24afc97082d3058a004c00a951709b6349430d84350eb60ce419a8e9d121e0e5473088b10db237bc2b68357265a182403481af0a8a28fc23f898313ed01a625e8068886b166c2ed9513257e4d6416982c525c2004ca8b8d2507320024014861b09b6148431b8267265a094c21a8d670bfa1b64975873f033625b496389a717e9359ea89935925c2004ca8b8d250bb6099c9968253086a18dc2cd92bf29be0b4c1628399001200a430d84db0a4218246b3819b06ae389c4b68e99075a36765c483891ab9359e30d82c50b36564c39b8e371bde0d0c9fa8eb7033a55cc61bcc370a9d10d621a815d201e0d0a69dc5211cfa0d0a692d2e100264d64162859b2a2e5434975819b272e5312683cd4514c6116c69e40cd9eca033476a4cfb85ea07f2671c1c127b9332e71782412f0d32ce4648522936b0bd44da4c7780124dc4b95976917d1319e2b08be8845708bc11585e32b4531262f1822e985f1d0c17a8202980b06f40c2811702322da25fdc6050bb2126a5facd0d06fa2e225f9d71f2211009e0de802697d30fb427083f08ad35da42cc85692a1a0d825f1c5ad24fd01a6034813897ab10d45b1843527a92f1e1778bc697a7353409b8bc789de06ba5ddc4b929952dd69c18b750e852bf60b8900495a7332c57e812d15a52dbe97f967d1a512da675c923a941b24fca328a0c906b3d1c41a4b579d46098a5a6d6331b522d8a568c6eb14c31d5c38a4995914e4f240c448cd932a2f2a145c28b1f1114260528509119908ce05188cd0bc608ca522c3eb07d20044be24a3ba22e4074122921a942f2cd45c785bd1719283e8518c12935326a49474a018a423c324fac59b2989002e00589f1848e400a005c2471fce401c7db800b1fb9275e5308de08a13142421449cb8022396a4e0c0a32bc60d446cf491d9b762472114c22907cd26fe12d8e4e89df028c1a884ef0531133e39f84ce92eb578c4ba49b59a0e1d0a4d1c833134647d42c591f29347160c2c291f6851b49a414645079d5e141a4cbd71325d6277a4cac3831669262e5228b9106e62dba4bac9952cfa12024abc56b0ae61a946a74937840a4522152c2a51b3913fe5e68c492f7e319a1b1c3631a25109627f8424926b4d5c13189452d6924ae2c894f492071cdc397910690bb217489e428d851a15fa46dc2471f55229e84388b11d7921862cc94c490bb448c102915a905b0dac1c28bfa905734d484347b18b620fc2396c72d0476091c8b2898522e91cb632a89850d3f40d480246559f8e08f47f14601a2ea025480245b7807a3afa289c5f90be626d42084507a15620b2280cdb7164257cc6d74481a1b627021e6c9750a190ba61368e9a805300a41748c8d062d0ba6364802885130c5c36441518e224fda014c15105121c440149730851300a4a3f815193a200a631a863704da00a40a887111c0e0ffc0d5d3f7062d0546014826d0c6e2362062d295062d00a631a85210052031413685f90be61d541a28341073e3764099cdfd0a9d031606284031b222bfca6f8f49005217e42f987550a420b840998635035504ce0628f490806537c1708d9107f6018401487551ace435436c826d1f863392062c0290bfa17e42f98755061614841368635018a537c6c883431f86099ca0490830e564c3c69492f905c209e48928be8818b0ffc31a826d005217f42fc85f30eaa148406283431bb239f42088dfd0dd223c4415898b02660b1c42e41339306061c5ca8b0914e2389460f40c58a4200a43aa863504da17cc2fc83ff04ce56c48418333073e13442fe830b018a040492982c722e259bc395930f27ee41043e085150e12246c1f881ad015e062450b860117ea06cc6d08bbf155a0e4479940c58a420ffcad890830666) (q (ReplayFast.packedGroup 6 0x42dc2c388188b57561c11b86728b3f439c11b9168895f12bc87890e9216e161c2d5947b1b4912beac38237100244b4731916a8137154c7ce8fe91f923ed47f3809b2b0e3fac40080a524ae1e543b885ab095a0b944f343c58c620f121e5c72f0e720e8c3914155a816036c040800902aa12bc12988c929762c9c45883a326be0be417f872f0ad659c458a41558102036cbaf940b017e0364041841f29be11540aa930f0eae423c45693712c9638f4388952705661d2c6494155883e1154a6f92b303960f2c6b4940b017e036c06c808101060024448860728fe05542cf976f0a0d055695985290a6a44bcb25976f0e960acc0aa445580120fe4c1b842395ae144220fc0bf0d41105e4d092d287970204baf940b017e08042d986a10012359cbb4432d81b604dc196910e860743cc7ce90e921d618c47b142e785ce58ac59642e7820a5a22151c2810a5a4fda0b2cd0f005a115420b877f101902febf58d690106020406c80db017e05941a3830305460cc45c08d690102173c06d85350b3d0a8e17380830102036406d8d69017e0594151837115290cb698e96d2854702fc04080d92ebe0f2c041808101b2036c6b480bf02ca0b9c00488290a420c0c5798857289a244c0d788ef109a232409b8aed0d1a0cb457786e30b7a00043a6838d0546183c4318881261e18cc2f78af48797115c1fb81f0865b26942e743039ad20b9c041808101b2036c05f816506e60dc4606930f16650b9e6b48083010202fc06d80d906ca05960b282e717f22fb41978aa685cf1484426800910ae0a144d082e682cb14844268857289a0cb41428165005a49849ef8161133505964268857050a00240b282e7895e0d6205fcd690a42213442b830b0102020c173802d07960c0c05f832d865a0cac1988cf0865b2b8c1968adc817f0c0c041830b1ad2215c42682e70102148401680bf2bb60024414838d0cf61d342de8331065a2bd40008aed0dc21a3420f8aaf08461974a82441f865a0cc4306860f0c220a8c55b91bb1bd6107c78e467b860602fc6b48373103d0c0e6b48857109a020c18582e70102148401683cb017e0c0c623867b17f10f2e1e581ca8cf70da4605430381060c2c6b48857109a0b9c0408521005a02fc1818c0d10ae21340e583cb06e62fb21e5c991044a0a1439e87392ccd0c0e1e580bf9ad22134004818b017e075439140bf9ad221340c580090e46072c6b4884d0316020c185885705ce020401680a7017e371467d83030cf60b6a67dc0db01060c2c6b48857109a0b9c040802d289a2c9c17e80a7306e35a4426818b289a0fe46b38cfa9b8b537c95f8cfa9ad3020c0408d6899f710e42e74b6398f62c9a411c7370e62208c67d44ef835e14845b184ef164e37126e3d2c31b9a42b26c4c7110a62518ca3885d528ba33fe2cb8a9308b106863b08521034233fc2fc87110be63a720d0cd630ec215440d0852119fe17e42f987090c6a389a67fd2950ec24a0c4ef4c69a072536a549c5d7152526460118013044a2642502c2c505da281260ad2590a9519fe2cb96f92cc6342c33f4bfd8b3210bc3024bbd8b3250424c6cfe5131a09048724a7d8d3243ba4d8c337039526364d89359131926c67f28a7d13612dce95f80d296af12d43414ad78866181a53eca7d2a2a0b7253ec98d1fca08ec9709167139b004c21ac435279126c6123919e929f050424f894e931b467c1238fe491b707ec6c893308d370fe406243fd853a1a6c693431181b226320fac5a9102e495c3be87c710da07d40ef831107f90e1e46d838707022f2246dcb2d06f62cca2dbc3bb0ef216da463cdc7231241f215dc1bd0106020415d48658e6226c242eccff1d15214e3e5982901a520fe1e383c90ac22ff2134c4bb04d11f9e6c08d7308b629c23dec99104e11b5e20a8c688da32eec0d744cf899e13a2036c52100d902663ad80988d770e7c0d746b3a27a430c42e46b1846e45ba349cd890d661ac48944295852a15065e391708a7f0e4c001926c8a6f06940ae8b5689fb231c07a44f18e22236226ec6310973090c46d419188ea0f1a079c0f3032111de27386d71be6243a1a7c61b2cc50b5e004808c859f190c0728ad684d71b2c95942298eca0e4cc03847727ed055e0dc84d70d1a0cbca44414b8eba60ac1cb964d256a1ecc26f84fd26ae0b5c35d40e989ce1b5204cc6d10c721a4c34a893880ef0cbc3a6868d09ae184405881b7072204ac29f9707255e1fdc3fd87f30f5221040cc886302964fb404c84f101d20d3c038807702ad064627083db14fa424c22b41218d1a1b7c23493ed107e2104429886503224a2a079c3db0e661cf427095d081db000c0e1839301da4e9a003c00702f64fda003c265022e0484199940905aa0b1c14e80030a4203cc47f84ad24a605b405781c30726032c47d81af012256dc94a84b907f255ec3b7800704d65a6c1678fa11f4a3e6c1148f96859f4fac4009257105e0b3c7de94171f650b3e1048771201909ae06587350482437c87b90fb217208a626e9416800f1dbc11487350482437c87b910521f6440485c81cf0c8603ac1d385a700b21dc440b880f0fce003c3de951b000e17241a3822d219908a6b63969b059e124480e82091f49048607980030241045e001852101e6070c4cc40f3a4a6099429080af0006070c1c98023003a498408b80f301e2) (ReplayFast.packedGroup 6 0x36404080830012087c183833903ae0554170815128fd055600495e302aa279c0c589a1112219b2183c00b1ad20d02181c43127ed0aae0058317005a0e841c9859705560ce456c88d9005a002c0a88316855700240058317072600b40a8867e843f002c75a8316818b2bf4845402d80160c5c01688b9010607942c082c524a60994a8080a7018a05be69a81038206200440387e110d605bc11e8247028e3f2a0b7c16f047641848c181710e5905be32a8fd71f2640bc1a482ae828f08f41238f811fb2195439684a9055e190c704410382061a7c6cb8f93047a3e02081c2471b4a040a062c00900160c5c13280c509a200b40ec9253057622e46c88339014e10e40a383f72d7a020c0f285652a020e4c05f80db01b2000410f8aad177e30742708be503620e4405a8c1f2996041c4d3816f275d087e05380c507ee5af421c800b062e00b445c83391b22020c0f2856524a6020413288db2a0207641c980bf01b6036403780090556087c62c8cdd09c207b46c194cb1359087e3a685bd043d0aae62b8d7719b607b410c93352589087e268821f0faa226cad386bd0d1a138466c414797362cdc5ce9011168e2d9c3a68fa6805b0314053800b062e09941c980db01b20204041806f0012421c69a84392c9a13840168d91274e0aec27782f3028e2a645cd8b37173a40445a98b950e9a1afa0a3c0cb05562ab46138c21179a307c0a390c085573724bd8803f0776200c412846509ba0e0c1ec88550b7a34da14fd03d2076411c4658f7c845b026c1778dc3120d0316062800a83af1db4b254155abc633944d089e6814f1a6c005409ba70613f2016c5211caa2d8c4d089c91b55002e06d8083001600b41fc8c14805b002ca6f809b02aa02fc06d80d9010600b47ed85531f3a3f9c0eb9436805b00b400594df013602fc0408083048243a487383f7007a43b473694df0012075405385972a1a53148b887110e0a10dc1d892ce814f439c86e90f50d26190c24e829f129102962cb94c526e25432016c155017e002ca6f80a7216e37b41e880db01b2020404180cb045a00b489c8443014a60f489b422da16e08b47da429ba16e08b611b912c814f0f4400594df0136055405f80db01b202040418009014e37dc2a98f9d045a00b47f59519102e495c3be8801297a09249e4937501464bac2b495871fcd08b605f800b29be029c054c0a91f39075e6fb829d05564e9c7c240a9846a3f22053c3d10016537c0aa80bf01b603640408083015209b4016845507a20904873803d087900b62ed81d5014e34d49678043005a4f3c21893df1ee505962ec8bfc8153002ca6f80bf0476090486540a588aa002e05f800b257e199a005c0cb0106020406c80db017e0554005809b1fb63f9c7f98ff50c623ed42358f9d03a2073c6fb88b92a860a740548ff707ee190c7f4884f1fd602947c2926120121a82052c5871b2e12a43db88070bd61dd2005c0bf0d42075405f826d0136055406d80d90102020c33388b92a860b74930802d0122029400591a6814b02fc33388b90136550c16e808303ca160413680db01b2032c01e83bb10161e3c056816d2c95026e05f80db01b2020404180a50136152c35040a99fe63ed47f78fe70c963fdc2d4849d076d026e04d80bf014a036c04080a902ca46ec95a917b039505961f885612a7a199a054c08303ae020406c80db017e09b4af1802d01361ffc052843907ee0554aed83db01523f44261822d04da036c06c80090cda1594326953d0daa121c7e6851e8153075c0d789a10152576c3d88306815319b4a13856d0ca2132c1f840a5814a026c0eb815501b60364040808304da578c0168165134202a4116c2251e2505960eb80d901b6578c01687ff001208b420f826525ce224430385ab02ca0a6a116c5db164e08b48dd8257098a16ac6fe843728ca24fc25740a5a9be026c0eb8155017e036c06c80810106152c6cf95e3005a029418193532bc600241e5835f083e4b9c2d5d769112212be6d483f0883f578c0048723154a576c33682930aca2b62181c09b07ee049e00498388137026c0aa80bf01b6036404080830196049c2578303238a107cb86430381b2036c2a580cb060646bc8a091b52a32110c6e0430381b2036c2a580cb083e0c0a2a5c1d728ae029c8884303848a0c0a257c1d71fe63fa46fb8ff51f6a18c4af1884f005a029c7f5441f83ae036c06c80cb04da079495f8e232bc616040168091014e107c7f98fe91fea3ed48958fea883f032c12391a720f605c439a41278136075c0aa80bf01b60364040808329be09b4af1802d014e107c1fc81270aa60bf63c1803d05fa10f687890e9216e43ac2c3843c85fb09042a94127883e0fe406d809b017e09b404181d701020364af1802d164e002417e94c5127e181c2cb8aad00123094268812701b6036460f8bbb2eae0084bc58bfe85fb107c04d808303ae020406c80db04da578c01680a72d7a020c0eb808101b2036caf1802d014e0fe421b8b270bb600249b885430a5213843018b6305fa2dd412b96b0883f11541fd409b8106020405f8155083e026c1fc80db095e10cc2a544af883e020c04080bf02aa50fc04dc0d901b6537c6cf95e303ae00b404d84af11a239b22cfc209225912be0eb95e3005a167c25782e50b5612b44f389a1014a28f47af8d028b57167c2d590f121d2))) (q (ReplayFast.packedGroup 6 0x1461d087b304ca00241c983a101de38341998339014a070c21984dd00a25a14a049397257a23b4a2e847f0012058458c8c1282c315bc507979908a5014621980a50a42070c06e802700a223fc0b085808aef4dc42a544dd83861372077c1c30aee53cc07784dd801613741ff80dd017231da077c57700060b1c29081c30726160cb4295b701de23ea2c1c0a503860e4c9aa933f180a0d642c0d397131515de1d087b28ad30cc49f3455f8fb21fa4457454b98360e2459a45419d82091c78444fd81da2ec2279d30f0d01094609481ed016201e434387930f221fac3ec82eb0e4e0942277c5e908be209c2af430380ae0c0a1efc70d16f5007e00f83de89bb002c201406380c6337a01fc3b5007d05860b08e908997176c99640a580120292264c69127dd113e2c1844e872f0e5c89744c5809e442a0ffc1d303fd005e00b8b30895f3bcc5ae41f98bf607e21efc01107bd0606279818127d9126e593822e891f1d343a48d70891b399c246807f091e4082246c48d094e3e2a1ccc48d1dd10dae821836b2092123c88d436b891a129c81f4351a59e0daca8b4295939a4b820eac00b04ca56e208dc3172efd0296052977f095d029605294df001612bcadb951704ca0c5c24d839901b65a1408d84c526e20a54847411b83aa046c16d835111f5131650484af04ca126c052977f00160c5c49684c385c6141a1c3c387181a2f641bc8b4489833c5c7f8817120ed12be2ed9633045e5df400595b689374c3c0de85db0c0e14d49ee44878016022a1b5c0132fb10a56a9382b3190509363ab84e11935080e0a0808d0406303c3038141256609349878b85258e21141b89359058a27d4243424d8406181c3ac9465072626cc126859b26b24b84479833313950936101814104e2094c242420382820e4c3b181c72566099c31a808d0406208c6ee81f507b6166c2424203a56605040468c0f04ce080c5c292c7108a0e241b89359058a35248988cf484074acc94a8141011a303c31a839313664fdc6c481c70ec64c3c9a6946326ba34fc101951325fe2114c0582411df5080e6368e3d075905060e180090726181c49f94652f1609940a081fd1906080c9e480b70529080e1c1836b170a4e2467a41fd801235141328c510c225e2c1858af712660ccc6a39019198e233c0fe868f0252431411a824c82830024303826518a2303c1c9978b0eb2519457b8d45136607642cd935929be4b84a8a88f312660ccc00882031a8e406466388cf0e9a3e9c78a814120a9121e98c8cf4890b602c66544658b32059424d445590023692229cfab0476435a21ec5d50c4d10d64158438883f1ac4878426f83860e4c005953d29be2e9cadb92bf0ac609ba20bc3ff080656c403584e122a100ae2cc802a87fb061c4fb43db84da4cb412994c31162072c05182f30d750f6618a802087af24dc88041338eae04ca0fac7610c7228442a7407f87b23e5485881f500fe41f49708013086a0f5a03fc417211a07d41ed8ef100fe0ff482c4417a57e07d2181c0970062034418195bc87fb1b641ebc23b20c50166104858900b107d61eb904880b301640fa951887b7011c97083d9a166091c7ca43d784823e521e5c4e32d950ede02b944528350ec62d486c6865b4a3c17d95da860f0b54047930f291d0c0e933925700ae110c4b083d686034d5c4a297c31269089e2fd8ea11271069e3b182671e490616a9e80d282fb05f455a8beb063a311a0bec17d19d22ca20bec33106362b6a060d2f9008a030430e8fc3262605f491a8301034e072c18185db044e0612181d23519c60c020d3d381034e08c2180c2752aa239dc39987bc84eb09dc0e5861b04c5061611885e3034e09dc38c8184834f15cc2b18e35174619f20c2c521060d03060be923f06064a5c022800b037a0304a87818525a210fc0af950706020a041898666818305f40de8185034e0c0c060417d8a4205ec0be832d04ea002cb4295b704da23ea13ac27509090cb6004826d09090c1e2b18573099219f2181d24f28265f22060d23f246a1484022930f038231fcabb93a30a9e49840d7957b0e66056c20e80c107cd0aee71e847f01b63d12156cea302fd0aae6798c7106e60dfc635422d82ba3db41ac421f88a2098422941d7a3c247dc24a908a8357083410990ba82ab1d143c141519c9616fa05fcf43055a3ca2053c5990805020e2c8866a810300245fd402d85ea208c1328342801700b40058317001202fc303830301b6002c18b8393005a002405f889101b20544132976926be0e846c880830102148405393a70576181c0aa809b1a9a532c19b94df05560ff442a85e7086e4ad4b4184d10a521304689856f194e32bc5c58cab189632a464f812b0d1a1d240d886df1afd055639e85d50c4e39c4abe83f7252902fe155800b062e05446c8802d014e14841d082650726036c06c8081010600242a0841702aa06ac39e975f1ce2008c05f911f045a0cb449140bf82a20364005852101060204053802d055605540d5873d01b65d7c73880230c1a0c5c6c882650726150419b94df0bce02fc00483fd0612353442a877f219e2f8c1fd84d12dd6329c5e88cab0d1a44820d5c70929be036c18b80d91b2209941c993a70a420e8404d8dfd185e0ff435185770d3a532c649856f179905560d5800a82a300b4a6f800b0a420c5c1d0839301b6) (q (ReplayFast.packedGroup 6 0x5be2179300800b4afc16982d100fe001416290690c8600b419c83171dde0cd4353829d211605bc3668f93039609248458eef215e4d2c06882772a5e4d54013905713ca265a09ac585049900b695f8005005a0b447c982d300fe42bc2c281351dde422c0c182211192415c2d4820f0b6e276c40086290f2a5674138422185a200b4002823b20c1060e168802d026a00148458f9305a601fc85785851dde0b148348da51002060c1728343073e0994110810283071f843ca94a31182415c36c9060805b04d4970804f005a00a40c1824f873e4a4c0284183a5c2013c0168029026a0586bbf81ca805b04d4168802d004e0b4409a8295086a0b4414a83ad05a20a54162802d1cb20e4c14a82c5005a39644c480d1041e29ac52d85bd04760d94534816104ce2972016c2d1058a04d42cd92e1009e0a5416981d1005a093c1888333073e060c1468580887b16f4534428da6325da41464183a5c2013c017859b03a218a413385fd1bea060c21acebf04763b820c1c98b051a16940c183ad9f2208ec82f4183875a3e1c0c18f7e875b2f7411d820f20950c4639289de84ff034413f424f80122b641df872303960964bbe402d84da093c18883ad00122b6484a802d0e460efe1cf929300950eb69638ebf07273e0c7c0834905010c4698c947105190a0656f8a5a849f01fc14e81fd258e3e1c75f8f831f223e3c2c38643049b1bfc251822e83fb00248478606826b4afc1688005008e4b8409a906104763e4a09ac00505a2011c0fe92e11b224c8c82b908b2aba424416989a3058a04d484b951924ae11547c941fd800a0b4c168807f058a0a74a6f90a920d242bc84586430d5a36e44a4803d1f2505be6dc9758826b4b3c69a84db1c0900de53f8a310a322a1a002c2d1048e4afc7c3824705a60b4403f82c5000a190c7c1400585a2091c1628f8302de1b6416982d100fe1bf4123829d039e001401b813503fa3dfc107844e845f19ac8a3888c826b0b441238f90800b091c00282d11f2100160b786d9257e0b4c168807f0dfa091c162829d03a23afc7bf80472a7a16a42b18565000a006c243861c800b09b411884db000a269caef847908fe04d41888fc2800b0e942c5866b1116223ca5f8809000a0efa0b7c2d102dd07f61d2858b0bd2560c40088070f7621ac2dc416f847a091c7c0416185a2412c0e583331be905067778f2f1ef626147a6404b816a014429083a104ca070c1c9804b02824a540b78161210e002407788b1189226d20b7d5b7210e10d411785632821058629080ef16dd05061328051009605041629501257e268c929816f0871050695f81e3249a158c05bc0131145012e02581c304ca02dc0a0839302be0884929817f170a0dc41c4838319ea4b4c1ac82c5191d057e7328ba6828302d402883a104ca070c1c99087045e14146248dab0ad615cc554874305e24a545b786c50d4a12fc18840dd85e63a2a05bc05104ca037405b805104ca421c1178b850ad60e241c18c8303fa352206ed2532a024afc9aa88b9174e268c16289cf020502de0af828126a902d605b80b5015e014406e826f181d037695f8027181e5b9c2a5404b8026008cadb804a816f070c05a800b257e037405c80b703c60ffc6338402816f070c00580dd016e02bc0138265016a088495f805107420ce41998161028210e41c99295114613844ab4161816a54040b04221a73a03749aa82c5016e36aa077c013004656dc4cc40b581de014429083a104ca070c05a9371181e002c646822110260eb41178c4927421c52110cc8d252a138413281c300120e4c72a8b631b761bac117856b0a0a436412640b581de02bc13281c307260aec0a080ef04420e4c0e18265074202bc94a93f7087a137419983390002134418588ed0a6a02d427e8bc10e922ce41c48b2b167e2d0c5978391049e1b7c34787de89fb00245588c311682310cb458be6816b2ad46168b45186a2f145f58c41072202d46de44dda7ee2f3429a8d12887b0a7421e948f1a4d10f6004843d016e09846248b250e860bc41a0443d978e25d215dcc6d17a905860b0852103860aec1d6c0130046266215dd2bf074201446dd87150ace5e220b0c0510742070c1c9800b2d0a56dc0779501174e24747324141966e045e1c48c2881df421c028c0ef02820aec0b0811700a22f2c1c28c1a822f0aec0a0811701de09bc0138576857705049b88141075a537c02880d9022e03bc1d08265038600241c988912ed219fc21e935f0136349cbda88ed057615bc64343ad82820e841d684330f650eb60e180dd00120584bb48063014a062407781c301ba00240b0976900c6224408b83a104ca0e4c0ec93592a02166c19c83331d361a9494a84d1096e0eb46ae8a0f1992314c7538d5a82c34dc40a0c0ef0281045e077820324a60e8402884fd0a6a023a077c3a10386002400580dd017203bc929816100a213f4a7983ff011e045c29c976907e1058607781c30016037405c800928ca4a545f494f107fd03be0e1800b01ba02dc9aa852107420994004839302c2519430397911b7e03bc26e929527ee13846b38d89141a0bc44098d2716de2f3226ec393127e4afc9ac859b07fe100c199865f0c0905860e1800b01ba02e494a93f718ee5bca077c00b01ba02e4004843d01de1b142728ddd11ba5b1450140ef814e10045018da71bb9) (ReplayFast.packedGroup 6 0x25622585452d71024604082d3257e0eb404082d3257e268c00282c5131a039414e809102ea35ea048c2d30102024481482472455024614e82d3000a0204162898d039e039404892bf134600b46cb880b05020e94019815105a210e420183ff013a05c44a5800f092602541238ebb243e460c70d84f7096a112cb5c8e132b164b3a04ecd97100e21ac40087e1006640bc31882831f8a1b640a3409185a605440408f7b00e7091c76d402d82a20b4c0488073005a4afc7a7402d81c2195c16980810206024403980cf013a47dc380863123e214d45c680090059033eb2e8b872fca195c5c6863123ed0276039809101020b4c32b8c1b02de083c36c914c80e7195c071407181ca18c437e80330b0a033c06a8073021a04ec03c8071013a21b443b98352531027632180e5039e1bf42c287e1055e261c1c68349069606643da87ef013a17c443e887910d621bc33285c127d102762ae85cd0ef61d9a039c0cf0c8603940e786310dfa00cc2c287990f3a1e6c3d087e1254e21bc44782af0be219941c6834d06920d2c2ab855d0b9a172c35486ab253221a4039809d0ecd038e07186fd0442040c0a8808105a210fc2998b91004e0932110c0e30122054432b810f848e3b2a071c657000a0b140488081231a03940a88f4d0066038c081829d021e07ce08987990fc20dcc157410f81c61bfc37c81030cba043c5c7833913bd043e0408091053a0b4c0028103058a4634072853506ad038e07085850122040c0a88081000a0b14169829d0cae3d348c68033059e129c72385330a6a2e42070c0910102038432b91f281c3024432b89f08123040c0a88081000a0b14169829d061601044198091095249f440588070f4621ac3e4800101c23cb48ce8e5d129e1bf433585550aee18fc31e874d0d7a18b4a8140e1858a0014048810324fa202c3d187c9000212a414e80410226038c070810f24f6201c435880124ae0204169883302a208847978e5f232a253c09e919703e644d429e9191283652a4223878910824fb4258863d0cd10886002809124fa2014953880710d612a404082d310660a7437e866b0ab618c42bd4091800a0b14169898d01ca010414e8103010220cc1da81511b2e200492b9113092635ec0e783a505a2160c2c481411d760d5c6dc921f044247fc02b925d283652a43b3920f095a110404884f709d217842154221896a14f411088bf09d2458453086cd257a083c74c458981020b4c4198583000a365c403886b10021f8402083b502a2020416282d305a2091c0a38edb0db218c41418fc48b0702041698281a45a091c816410382a2020400282c505a60b4414e86570502040a0f9d58310161e1440087950b52083c02a81f3294643fc9ff8e5300f913f60048d588507083c6c542818082268c27e8d971002202c40387e10f4621ac0b88281131a40bc0728631071216342ad837105050a0602084a905020fb42c0c6310dfa15de4af858c89fb4c5c4d187791002202c40387e10f4621ac0b88fe1205a13762548280893b1bf4321844f8cd6113c445443581ca2282081c2d3086a401c21a82c51fba10d424e808105a6268c16282d11f6e1b64081449d82a23b2c04082d1018a001480184558b52083c94c886d089f1f841b882ae886b05c4002400f8f461e3c086800f00e202b21f6c1711fc50c463219348807300e418843ada3ee0e4e123900686af391c4a591ee862300cc0208eca82ff06fc0bf42958932380c09884a524410a360b8803901ca190c1a492ab02250a062c880e50c86525a0feca771f7e28e20cbc04700c2065c0eac00b010905be8bb823d23ed05460a8800b008e07942b285630ac23644136831706720e7c1d0861d195a05bc282823106ae1d0c75a86a482df020416992bf13460b14168810282a3011c0f2856301020b4c95f89a3058a0b4418b808d03aa040a040c081000a0b1416994df052a4afc0a8816f04763b2c76389851db505be78f8f27130a3c6a0a8c2d3058a001404094df052a4afc0b88ecb1d8e3b1476d834924fa4c34157408181024afc2cd82d102a200a40b78c6d052a4b8400881c1261e05fc303860928c61d842ea8b1713f2080c13a416f85a228fc0404151810201bc168802681034afc0a88029052a00240b7859b03a224fc040805125c20044756872313f20024303859b0c0a09b43ab8ddc82a305bc2cd829505024b8400881512cae01bc13683bf0e4627e484a81fc82a3166c95f828103a20b1414a8150850305bc004980a82df4afc0b78009005217f40168389049b607c60d4221867213a20c1c92b2b0105be0b7806f049e05820b7c1d1058a4afc14a859b02a30a34014816f06e200b6c0c8a24800b0b440028295075a00b4002829506720c5c1688435005a001414a859b05a60b4403f82c502a23e0c7c0864306924afc6f286a700fe0a747c381352eb23e3c24e89a71f1a39e42ef8b2515b205be014828082a30b4c168807f0b0a00b400282950b360ce418b83350d4e05bc9708011009e072c124871d030600a413b86291eb2088412685b7197a0542126c5a50b4e08041f69050844308ec82e418384da002456c8723040227e4a3288752ed105be002816f000a166c0168339066a074497082950396060c6c98013296a5f7c21894d72fc25c4a0c1c26d0bb20ce418b802900122b6450186130e45))))) (q (q (q (ReplayFast.packedGroup 6 0x421a0a8c25f04ae05420fec26d011a0fe40148039062e0e7c1d0861d27ee3f0c1418c8d068213840d2814f0a2a0c2c268806f013618e412687e7051600cc119856f0d024c3c2958d75051a07f480880ab07061e9c560428d854a28ec2348c9484670bd41298232851702341fc80291172421a141c26d034a14a495e87810ace10e45bb816b0bba026c1ad428184b65d7201cc26d008a0c5c1cf8521132a09b418b804500160d5401c424d84da385211ec26d1ca1088653280ab1711087e5698d451a12331c1ec8af683e709b436841e7a90208c20ebd51d000a0e8a081c4a502050746055848c81f303e498c41cf837234120ccc2a7055201fa0c1c7371c6505be573807917fd058e347816324de1bca0b1c1b12be10546af496c8828f10e4533414184da534c67f8e96827b05b4047813b14ce1a0403f413b82da04ec5848461158104ee0828107192504d6136867e82270b8400282dc82234f3c69a821e821f18c4235410d80de076a081c4a300fd03de2d0953c81cf52cc7d78243205d03160629183047640ba071c26d093503865678381151d037e50b80ab17ba10f44b640d5800a4d62067c26d04c216b204ecb8b151a042c5514091886609b4388841c810326acab0407d8f06154c03e8081014a0a6c1048e6c8103161c06583c5108d01f62a9841f014a147a039c8e5209901c6ad890d280af017ca88800b262101564d881fa809f00140f34039862e0e7c6564033800a22e2016c4a90b225382007c0091561001601c800f0c860014039803301ca073c016808105a60a7402789a3013a033c0b880d523e601c4146811322ea1e6492b8055239e0e9c02b85a7295238443dd8441080e49ac8eb4055800a05c40398033053a00e407281130f361da4007831105ca0204920914b01a20154107807c80e3020404e829d000a00b401c8073001e013c16989a301aa47cc21a91e9019e05c401980e5039e0b4466681d700e2037c8e78091096a475c1d4868301a2452c05680550f15037e14e89a3019e035466681d700e212548f984351cfe39ec0b8803301ca073c1d38057076e1ddc3b587730fca203c3cf8987055e52a40868445025a0d2c223813d29f501c6300809700e2475a06ac0cf02e203942549112819f190c01980e5200a12a4a4c409d809e00e4007864300e6001414e86fd013a091c04a8fff086a400a04ec00f009e00e4002829d013a091c37e8643012a400a04ec00f0dfa020402780390c86001414e809d048e025434f4091896a024204ec247001e0204169804f134600e4321800500e6073c01682d1053a027425384a9134e40040388ffb0752173406787b911c21df41a380730db23914ace8fb6819f169c2d48ff916ae3eda04ec6fd0c8600cc22782ce801f0014039803901ca073c016808105a60a7404e9301245a40bc0b891f71346003c8898951092648ac90f80710476460a007d1f7074a40bc019920f012e003c4059582818b08f41238fd8813b00b498082d3000a020403982d1058a0e4c4d18247013a40b2039c08102a201cc0168005058a0b4c16880c526020502062c1711db101ce01c802d02a2001414e80730c861bf404a9301021d025602084a9030501ce0a882d300e501c627b94b680730b14169898d005a05440408005053a01c438d8039012a4c044c6918b094e1bfc6c240958b1602540679198812b12a4020858b077a201c435858080734674797919b0b0a00cc0ba9539232a4c0401c918c80e30b14016808100e20254980918c812b01c4162802d2602091c7ee4083acba5f92027c04f005a498a038c071058a0b4c4c68005095200b469f4071858a0b4c4c68005095202044198041005a0a7493e88011016201c41787a310d601c4073974f08e61c4c93d4071800a0b14169898d24fa200492b83b502a20ffc20184a9005a0204041919d1e5e465403880910d0644d41078c1e8123433c01183ce8107001416282d3131a0ed40a8840307fe00b4168927d100e21ac2548041053a1bf4a5386a7053a1bf4041863b0ab634cc11e8629012218c48c94091896a3f34972916301ee0a2c4ee402d853a0b140028091005a02041698833012a031402086fd0952365c403886b0106156c69982470c623f82067c6fd0952365c403885b02ea149a062cd97100e21ac40587a310021f8426e409581020b4c0168833000a365c403886b10161e8c40087e101220544162829d09ba467479783ed1b2e201c435880b0f4620043f084dd24ae12a4020894b129e49ec06f9197232a00e48cd8ef500e312b425a941b232100e6254894b01be1bfc09a80390a4900b695f802d0102572201cc4eb0c7611fa016c039005a00140b892bf200500b601c92bf000a05c40a88ecb058a3f741688163022201c40488585005a0204169829d0872115420183ff1f6e127438f84f70a86105c7dc407181020b4495f80c480734afc00281510072020416989a3012200b4162829d03a202547ee90031d9640146fd90010dfa53f41678ffd09423ffc21c84f707fe12d43188071219e22fca2d82cd004600742b685730aca3edc6d182010892150c73e4095800a0544048802d01020b1416982d1053a091c8f7918d0872039401c89a308060ffc06781f30222075c27b84b508f2433c2b98023012a228a067c11129fa478427b84b508f2433c2b980230856) (ReplayFast.packedGroup 6 0xfaa050c0ef189e02846468c52860717e42f9838c836b22f42e940a1807e291c05081b71575028655d8bc3036a318c181832518ba00fc52380791ad60f4462995af0f4a21441cc8c5b1c2e18646d08c4f27ee071c3b1832707fe238c216802b306202821ccc1b51b42313c9fb844318aa58449ca852918ca2d2427a8c5e864f3684627929500724aca192cda1189e3ad462943039576318c1988bc2836b00fc13840ef86fe0df4632930f169100fe01f8c13007e0c0c5e1403f807e06d407742fd85ea10020dac00b07360582077c03f073600940e580ef06562bea077c0bb01de13f40da81b915f506d600497010ff2221457d81b51a96183c69f93711aa2357450785ef2df506d6b8087f70f5207146aa81b508324d6a0dac4d11bbe358a077c0091ab24f3c1e881c50c4a4ad40da8301014a03bc96785e515f6281c3fb87a910820c943ae82fd1712593c9a68428864b00245078d6309d260dc91185ef0a010bf60dc8ddf09a20de46aa8c8726ce4d6c664806f267e0cf20dac2fd037206d454d930f06fe2c8217ec0091aa2283c2208d5b01960bf4268983706fe357217ec751073a1fe444287f7112e1bcc39386890d165bec2f689bd137613ba01fc325007e0bf46258385261e3192192c03f05fa312c1c18b4885fb0994192403f807e0bf4193964d1a190c9e19c8bb8807f2bac1928265007e135c6298c5d0eca0a7a01fc2650012318401f85ef18ca584462a403f8eca2ec494a826517860cc40048c610b7a0ccc01f8c4d0d1e220c307972b18b50c966278d0d060702ec005977c85fb34c41328c62853f13849f8408794aa021a111d06f060641c2043d611010d06ae95d807f07323baa060cbb912a501f61da94df00720304005829f00f9030601c808d07ee06ac060880124ae088c89f91ad29fe546422091b30c3a52d2060c03929be06ac06483b50a42230c6d295870ede125435984a501824112111c03929be06ac04683f701920bf49e7861d044652d41029153229e110c5378b0706560cc419280ab1a2e35e464897fb17250bf6a6f81ab011a0fdc30e93c911a6088e862910929fe1104a5a8bf2835702341eb82710c52072ca6f8039019200f42c383bb1006209443783f7076a18749e481ab05fa110422e41ab8356084c10685a7216a16fc353833106360c9c55c8ad504460c1457043d7811a537c01c80c9007a161c1dd880124ce0fdc1da93cf0c3a52d417e81ab0426083485e844328962c1c85a831906560c94a8b8cd51a2e0c1464842fda96a0bf214fc20316f109b61fc82ca819303242a941558f0605541eb41e783ce0814109915c8193032410282131f81079e893820d218d03267d5820d1f2d00e601f808d07f200a41fb861d1f860c5c0648333000a0e841cf90870a0a044431c827104aa00e42b3883102a21e040a384bf069900e601f808d07f200a40648005210e0c5c1d0861d0a0a18e4138825507ee04444648fc306660ce401c839f06161344037926b27ee138428a87e7079e0d342b7814f180609b414f933d261e079a14fca271726116c5cd426daf62041c3d38241053d00fe18b80c904ca002c02595b7017a2b3422083332812001401f40c9862e0324132800b009656dc05e8acd00e2110445c803f8072002cbcc90872f6a114c065978d08be00fc2c3983a81930c5c1d0808d07ee0fe401480c9279e238c138415f84da057a06ec26d01b912be136866c894709b4b2544a184da2d8a099c26d026507d613681f4893b09b436b426984da09a224dc26d09e112561368d88892709b467f447384da371a15dc26d057511ae1368b1e88c309b460240a184da028222cc26d178d026e136809a88ab09b45e9444f84da2d32225c26d16d1112613689c0888f09b45ba443d84da26fa21ac26d0d8110ae1369084884b09b47a9441f84da413a20ec26d1f71105e136923a882b09b4257440784da10521f6c26d1c390f661368888879f09b45ae429984da0a621e2c26d10950ede1368902875b09b4a6543a984da353a1d3c26d21590e961368fde872709b471e438d84da2dfa1abc26d12cd0d561369074869b09b44f3434b84da3ac21a4c26d1d190c461368e5a861309b468542f584da2c92179c26d13c10b96136923285c309b450842dd84da22da169c26d12c90b461368924859f09b448d42cd84da24f2162c26d08b10a961368ddc853709b46ff428f84da34a2146c26d1bf90a2e13688b4850709b4b5c425f84da193a126c26d300d08ce136938283fb09b473241af84da49820a8c26d0e85051e13681ae819309b404683f900520c5c1cf8147195a011c0a888bb04da054439c8317073e051c65680471cca187404683f9005203240d781fd05de0d74b5b908683fb09b47e1808d062e0e7c119834082a309b418b839f028e18740468fc302a2217412c81af05e613844f3415184da02341fc8317073e051c656804702a200a4843415184da0c5c1cf8147195a011c1d080390c3a02341fc93f71f8607f40d7809b02a23784119c4e513cd05461368029074218e41a082f702a2159c3a141fd84aa5aaa0a8c26d1a9a1f9c5ae856f02a24e84a9941518fce15bc3838680828f07f41408317073e068c0d2808d007232341a081510e7a0fe401483a10c3a4fdc7e18283084a0c2411994eb2cba051c062423392f2535c147853b2922)) (q (ReplayFast.packedGroup 6 0x9cc006896b1abe1f2ca0e8f69203e5cac15b400d87e64d741f99711059e09cc2108329069e487c90d800d16be3da2006c13f2232085409f91190b26407c01d90a1094e05cc16189c724ea1f14006878d01a202b21a7c3f31abd0ca6167827307e6357c90b42cf87e612d441f42b781a2298a139c3f3027e10841e383c91abe5c444b5922f0ac200441f784b5059e0adc13942cf9f4a3c0488b80d10c6235140048a6284e709cc318824520423e2c16183b11f7a08e42378fce856f09cc10a82451da109ce122901c84470a7449040a7856e148405394df04464b243b086350382071c18b82cf07f609cc030931315fe16d4239841115ca130a139c2232592071c13981ca859f088c05397b9309509ce111984b014e5ee411192c9033618d43b082b7014e18740cf82632a2e4e140e383170a42176c4e981c13096537c1fd8f4904e60b3c49c853105c60eba167c5611b36141a139c8d51f61088e15b88a4814f0adc053840108064a54111984b25921d8431a8433033e0b840e585b10c6a029c29081db04e6531c13a806b13f109ce2088e210685088e94a82b704e6088c1a780872f09088e15b929504e60b3c15b8165252a09cc8dd83290c0e5434bb4889128fe088c1d9910c86531d5c3888548859f0adc0b291bb0a4227443ae907312c61b3c16785db22190ade004800b306e108c201427f885a104a127c029039610ccbf1984b26ee0d0c1f9819d198607e2125c20f272a00a421993f70a421664111856d26ee066c31b863504660d845b64223805210cc107863530960fcc2fa863727ee5f8c2cc85210afe088c39b822706863ea4176873a84475f8c9fb8d3a806f29fc01b851d1455083e01481ef88665cc207ec00b049d024e23e811280633e1401883911dc900c683c820f20da00c4194907a8063088c107906d01a200c42cc92bf012640dc838915901fa1764290906f209a49042da8dd903dd088e107906d0c5218c483d809302ca41c2049c20f20da4afc81b821501a201bc20282370446416c0528093146d083e7c2907904fe41ec15b8ee5049603441dc820f07390ee62c3928d073b08ec82686d920b509fe13f863120f109fe7c2907904fe0e4615b839120f509fe13f8ee48723091c7c24329848a4afc81b42c985920edc30183038e160542164c5fd05b90adea6f824ba06e09047c2421984320ac466842199df20adc76e409181220b2454b4133a52a071c362813283df10bc2cc816515260b320e7c3291a5506ee29090ef1d1e21920a0cb0d0aea2c2a08fc12b2c0903960d883292c1102c6293814081270fcc0ed40738606024c0728009144e2a640db8073172e135c59b807926b61ea43fb948516fa1e9441e93ed08ce1eb444e812b0d1a099c5a3839101622e5426e965308d2053c5cf811f1731035e05881ed27de1fbc3f687970faa1f7406b8219046e092a072c073172e0c0c0728303166e2e6c0398b970376289c7158a9883772e6c049830300e62e5c34686a7166e4044379889f0ffa06ec5be889d10862a649f68303166e024c0398b970d1a2e541328469168e2e6430888ad224217bc5cf41bb8126281c54c40e589a62e52049c553060501ce5c28eb50aaa0c0c5be955f0e9e2a64197839d0fee1ea42b780732bfe2d9c0e784d9172901ce2b983f501e60f8c2aa8a27172602cc5be830315320cbc3a7856f03761384aaf839d0fee1fac3d487f30716245448c8b37062e02140cb8f49005e15dc5b3924102524fa4afa81cf03de0554039849901ca13641dc8093263515de59b83030e9e0e743fb87d32bb607ac12082188ae715bc2708403166e2a6418186a7257e076c1a28b9509b23c0c65982351e4115be2aa8a99144e01e459b4555860600245cd8a990d4e138414f98370eca2e7c2aa8b7c8623002c0ed41418c321d6ca95939b039625fc8dd83dd0bb2050471089d30e6e1a6401583f70621149e004952b0052072c4bf91bb07ba38840154303973a149c1818b848abb0a94304455b921e0a32181d4cf038e072c27389170c3623a418194cf038e2df41bf8b9e8a4f2e7429382772c9a2e122aac1b9173a0cbcb8087f7112e2e5432e84d912f62cda2a9ca9906622cda293cc8d17091166b2191c6841344cc1049186883f083486442c9820e042c55f4091820e04245a8405d80ba18a406588a480bb024402e80cb0c5209c413b845b15f22bdc3b281c7186d0246065805d011a16f403c83311e7e035478382411dad017631486a7019609dc0e387650a9e4acc014809113a1016e02d805d083d090e76c82431d810736164845903990f6625d83d88a4b53c40c3451f8a4223da280c249004a23f2090c2572d290006000812089fb000468e44f780025412278c001280d13be0008e4889bb00043c4449980021e1a21ec00110c50a564848308826310f41a141038262126414a810321490e9e4fd83a680fb09b403e44bf8c920b32252c75b0d860a9436585970a4219bc47b838c88f7072c311833a86230c4406944618136349a22ec711058a1d02216c7110c0d10960798d7c883316640c843eb84be109497f84b709f2054217fc4e30eba1b4a01ec03d25590bde17f82f701a50f5e1eb833117490f5e47a8b108777260c01f43b58eba593a0bfc46102fd0e66582832b1a290c9eb5d961b08f501f603e8154864b58bc03f40ef85a2) (q (ReplayFast.packedGroup 6 0x53e0e586350b3217cc710838d001a11ea09cc59924ca0054a788e0b009e18dc31a833902260d2c19a85270396131409c856b28e24cac73041398b324994008839507e20642044c0510012166409c814f032209b4044935d02724afc13f408980a2002409c814f257e18dc31a859903b609b4a7880890056366c1ab8e1714ce0acc6488a4d015a07460689016811316649328015257e014400485210c6e18d404487090dd61ba437287050a4a088c23582e300e629340e88c9283b7014400481390832053e006943503b504e69ae8139001a029a09cc59903224afc02886370c6a1664a789265002204e44fc82a505c2182410793f713e504e6a7892bf00a24d7431b859909c204e4a63860928c651c411782a50d4a409493481131a4e31bc1b98c9c82730144004935d0b32499400982cb1c2e005431a84e1002253c413692bf0a42144c9878343068204e40398267073e08a4c0693c92d56044c0a38279029e062451c8c1d184e2ab45f080b309f90b2e2ec802b296a10a4295982484ff5d6c6138c1f09c22ab4610865325662ffa0b2ce4103b5030e27080a6811318dc31a85990be6510c11e406784fe4d72028c5210c0e24fc033846500a2072cbbf800b0595019e0b282712376376c13882770c0e05948dd8067257e21840c485990c0e09dc13881652376019c4dc819f25ce030c01c80890ffe11d2121c2430482150217fc10d093e00c2179c12f211d0bb60e0853525a10b9634a8e3a859f012c18b42bd8b3a193428f42a380164a4a14ad7650c7102460488d9c842b1a6448540ed846e167c0e4404b8032001445c83be80330064132804b1a6a02f44b495b7077d00661df801900724a5200cc3bf0096421c0768521074200240578215076e165c00c8341052a04d200cc0bd00322b6494a845702a20d2c1ec4215877e2aac0768bdf025202bc11a968500de002418582150032044c94a82a31832285c13c84d103624ef210acbcb119a085469340ed877e002419b8333009602f4adb968501da0af487e823588a608d41208fd4857b0b3c2298235057a417a167c2a300120e0c50b40ed866614840e180030a7e03b4477844a851b366c340424b80b6022a0eac4b92e4d062e15c86af2bd9022e0ea808a82d7011c662805f090d03fe04780ff0939019e0288759049605ac2b185f7054a4acc4fc944300cd05ae0b586050b324acc033c02900cd05ae138825b04a6074c3ac85ff051a15fc4798233047a006c00e818b073e1c5c98c816b05c9062e3ac827104b60a340c58716851b0934169405180a25e2a125c5af0b660a349fb406784e2019c2fb820280cf096c129839f00ce018c0a387590a42080c2ff88f30afe054411e82f30466133400d801d263205ae297853902d508be3658740841f1c1418141d9845e03f40ec820f272a092c04742b78c6e18d4a618def0461092e014804d0056385c15b824f1192092a15bc7c104ce0e7c21a422f81fa00a41f980a683b303f4a78802881fb002c07e816083174acc2fe8277025f14cc0978171005a5e2c65f412f83160a340b89837001204bc40d418b82e200b4bc587110b8e062c4ff417180161c3c14f81c502e215842cc88dd07fd05c6387829f2c9a14cc005802d2f161c445c1856b01520ffca79930105c62502054c1c511b90256047803101270244870402d8a661c4401686d5261e024c04a92c70c96351a04ac02d306d024e388802d0daa024c1888412805b4c3c0ec8093005a166498094c5015100b638881d91fee3fcc0f080930df23f9c0168fed012a1904248803102e2139c20941718b0a002c0478ec9053a08ba016c1d91fce0784049870f0e2200b420984e102e100b67fb85c7304e0fac23e80311fb6231c020802c812b3fdc7f38fed0582190404a41e1a5665d020ecc0930e1e1c440f09827261e0764bc5974109c2078615b84e703c10ade0498711261e05c40ecc413258d05c6049930f28ca1c44052978b09d2002c2a2935511ba4b4c1ff94f326020acca9388e681274c3c04982b70be617e42908709059a1cfc6ec87111d1e17f40b881d905c60b6ca7990d501e24f641ff41d98a4217cc2fc8709059a376431a8e8f0e1e537c0ed9515257e0fb41ec83fe82e3023c018817100e5024e2f985f90a421c24166873f0c6a1c4438786f9059e3fcc17681d91fda0fac04941d9853a3fdc2c2864103b23e744ac94df1fce3b24248822e83b30a747fb81d90b2a0b8ca798fe685db1c44384930f1fee17cc2fc8521059a1cfc31a870f0df24d647ce808f00621cac9598407048a3fb41be954c859f029c15bc5f30bf2148438482cd0e7e18d438885fd00121c3ca0e82b7261e4b1c7fb8fe71fda124498792b317e90ade12f840728b62042122c08f2ab600c210fcf1d04a6364a0f0d41d25661c4439582ff0a6614843a986d50b8e29f474784d1080e34fcbab821e825f181c34c83a514f9043e340962700fd04360868f3b03c246f412291a3025e46fc167913b021e0ada167c12f237e09140868f3b03c254f416790ec825f043479d94df025d09160868f3b03c20adc7f782ed048a46fa176c10d1e7601240f080a70fc50b3e11c916d08de263c76142b7aa7a43b205fc0bf1df10a5e743850c84e70bb44cd421585263eec14b41738ca6325209fc29d08c20aca056cf6108863d6a006c3f3059e) (ReplayFast.packedGroup 6 0x84610b821304223b5a078c0f12795083e0e0881484130c7487c40eba76a111407584c8840f204c13b420587f600bc1ff41e7840e39ba0edc89125b2181a0e9ca651ab2116c6a541a78cc2351a04ec2e70139061e1e281a68307040423140b58386012c15180b482b30dcc5f7415586620c746148be106e60c145f8411f90ae0d0c08640ed801230245a083811889037606e807f0552419a06ec2a705822632067c4d5023d027e04f80ce819b1cbc0c140c98346037204cc5db07b5015e39b8056810b0ea4284404182ee0c5a00fc1a50081007600e801e8003145c000407d8092033202fc44f028d016e0f3857c80af1cc4134404183361122017c05703b600bc0058045010a016c63f92f8805f074c02b800b005e537c0ed806f062e18dc1fb81cb12fe010427382e301d221341598bcf14662f24059874f27f22cb495e8f308083076c01794df03a6015c31b8635001614841fc876f07ee0c5c30e8fc300be056403e820502aa17d42fd8099008212a41de8aaf10021f840648231056e0d1c1718dd9055e12040c340c9a9be015c01781d3062e05641fc815509521dbc02083bd10161f1c0ed863500fa0264557800b1f8618741fb81cb12fe18dc2908275019206940768d0308621054bef88d70dda083a076c041058603b202fc05700163f0c0ed81d3005e537c31b863507f20c5c02f83a704122abc11182bf05c6324a111c6370e4a4af44fb42098c6e18d411180c3079d076e02b800b03a609da0c3c20921b904be31b863504be11fc0ed83ce80af0b5c0e981cb049200bc13b80db01b256dc113805f2a1e015cbaf8049025e423c3038891077614f426f83e709f607ca097c1d304ee089ca87804900be5d7c02b96850396092418b94df005e04bc2a186072ed214a4979803f051e0b8c5058186844f074c13b80d901b602940e58249062e00bc39187330b8e153cbdc812f02ce181c44884e90a52576c01f95cd0569074e95981d307f205da111c74b1446084c696421b8b8e0262076c0ed110d083e28783cd0e6e089a106c5f50bf614a437b8e7c82b311640ac8213083d08160188205042608348184205a08a081482a41878e96288c69682b121f9059e02d92da805f00bc111859728265f0404680092cc6059c0c3402fa826074c017800b09ce05d49598725043505d6a3f81750e81074e18b8177001600a20bbc04b011905d632384be805f05d40bb802f0445061e44886072ed241aa0bbc1750502165ca0981770bb2180c004802f011905de21b820e82eb0a040e994130e22125416e8167001218dc2fa808d005211dc24d41678e2222441db845c805f002c30e94c300ae550ca098029030e00bc03984c10452059c11a817502ee084c7be4229aa86504c114978c805f0a04a098597086e00bc2ec8de9059108a60c38e8300e639ac0b3943702ea3df2017c0572826002c014954305b2193402f808b005e1874a6181d30b2e0b4c21b85d900a6180c2d286292a86504c11a82d90c9a5e346ca86a70cf9088e38587110445086e38587110436088e3d9808c84374c3c136800b0052550c03e92b31cd1083e290859728e21824249948083b713e425b82cc832712bc0894165849a014a0acc6452251053e02592b281d303a40a78c472c22309a0a7c0e90eca309c95e814e81d3306460580e910aa0564987837b188d056642a8c0b06f22d0a074c159168603a40b28c26832311a48508631213d05965598c33020e302c0b28c43272e361c0cd84d109c230ec095802110ae57ec977415982ca310c4a381c1184e4af429a87332fc205646f58c2b08b624045214165984e4e540a78087188d053e1c48b4281d3311c0748b428283002c0b040e98702302a058d8231795017602e830b256602c202ec0e915ee0174b26814e81d301746468af680bb2c24074807300ba04f40588b1103222c2c3468b130cba05045878749103a4f8c449889d0fe24bd458681650fd21f644218813155a2b540c993672ffa2ae20b2c141161e01745898749160e183c2788ae129ae49ac20440e9816201745898141161e17bc57b876516121d246ea92951d6a4d3458884d116162c3432e844c80bb0174573930f01d1053e0a08b0f1cae286a02ac073011e015202ecaad02822c3c02e85bd1622053c57b405da5660e7c02e8b110786059202ec1652566001402e41919d6a2bda02ec141161e1d34959830b0eb20ccc56a868f00ba099455c86110abe07b43e888811126086c31986b70472179c32d84ef0db61c5202ec141161e286c02e81d4829f4c3c0a78ae100e6076c0448dbb0321076e039867707062b020a7c073029e2b04718819186fa2b9a0a7c36d00e505060a7814102cb2b041c1930f00e5053e5898141070a2b020a0c14f0162099c55c8aad15ee3234b0c8b1116162c2434692b310260c2c56a812d03da0bac3f787e91086224c0a0965330622c4a0a7cbdb016104e634b8e0b0eb6244445e867511ee0542058cae7016203a61be807281634c3c1bf8b128113139c0534055827600c2028d35d01120154074808900a2166429080551d1e51c431a849302c9015604480510c6e166402a86c3094a157202ac0510a424d7404481390b324994024801500260044a788e0b009e18dc31a80b104ce25f402a93c90902349c27f40b18c6a1664058814f0c1251c42eb83f105f9)))) (q (q (ReplayFast.packedGroup 6 0x9dc19c808f04e246ec0484099806e046c452407d80fa00dca3f407d806e046c13b80370c0e00a4493854b023600a401b860727ee249c03e833308625da404680d504e246ec04c87c1040221149e88d5301be088432e81e6813300dc0148607124e4fdc294811b086601f4218808d01aa09c408991bb2da602460aa81d280fb023c048832480cf276404e807e806f00dc014820300ce01f4014802f0132035401b811b090901f60338761005203542a481a10132301a033c0d500ce1d8401483170a924a0c0d085232f39019e0338037261e00a44244067805e00a401b811b01aa4b1c422979c806f00a42fe939513be4a54017807d01aa4e54014811b006e304c1108844806f1d842fe85fb006e4a540e3863500ce00bc1338529086603549ca85f50052046c06493c9265a54841c9815481931d842fe85fb006e4a5431a8067005e01f4294843301aa4e54014811b019210740aa808f06720ccc0c48b18819301f49ca85fb0bfa00a406481a30426262a064c7610bfa17ec01b92950c6a019c03e80d5272a17d4014811b0a42032404783eb0672133a064c635252a00bc2948433272a17f43b0852102aa24bc73c96d3025e38fc106811301f603fa03ec0d50bea00a408d807d252a071c133802f0192038c0ec9395006e01f413381ab038e17d406480e3252a00bc21980290a5203542fd85fd0ec2046c31a8131030e1bbc73c949302a906ae3e0808f102607ea0aac8a913d501f62fe93950052277a01bd377033e06749fb85fb0bea17f43b080290236148431a803704ea0d440aa8dd910f601f20aac155006e18d49fb81cb00524ddc0cf811b04ea0d443b08317309603549ca85fb0bea17f4290834306761a9c73082290d960e5414e86f5080e16944fb8e290916256c788415580524ddc0cf811b27ee00dc13a83510c6a06743b0984b0bf617d42fe8521085e1f8c4c09351002201f41a18d5705ca0e5203ecdd9088e3a9201bc635309617ec2fe8761006e019e3658356806f02649fb93950bfa00dc73a8e8516d900de01b984b0ec218d4098809926ee066c9fb831701aa17d4014811b00ce01f40d5982502aa260c0eccef7199506ae920853d04e501f63b080370c6a612c098873700ce0a6c4c185fd27ee0ff2033c437006f612c3b08635026202649fb81cb26ee067418b80d5272a17ec2fe86290052046c217846d0fc6247c00a806706860f2c1e78297006e3bdc28d807c806f06ac24680d1006e07b2033c5fd03f21bbc5b64029823600a405384e7009e019c10b8087086607649fb824f02ea27ca10bc0510051019e08d80a70052139cb98843300cd04c60a882f51046099c09841ed86d606ac246823701a245fc8ac917882ab10542819540824b535c4ce8358823702a4087c04b0236072a081c103007d039637c810e81435f942fc85f30ab5015669f8c1f01420c7c14e805d01ca34640928a7102aa36040f6834500aa4c3c24441ed93aa139c0448dd5036a01cc1c08d8482ab116c6b980f31afa38ac6c183791baa01ca092c0e51a32307c050831f053a59341a28055261e0dec6c240e5983e028418f805d0eca049453880092c9a00fc14f8d811b063f343088d7d103a1d34bfb908902562274ae387ad261e03940394125983e028418f805d00f206dc1168c8d252a58646c184d11afa0e0c346935b00e61eb4987889d2b76361206bc76109ce23e431c833513dd028602e8c1f014234640e5832b049200fc538827700f2186c06b8d830112533206bc1b9290a1fdc3fd87a90f2e56bc6be961701e607046b9807301661a1a050cc9300ba307c06b81250012099c53880a1261e204c039821719ad04963ac805d183e360471888131b063f341158cd70e9a29c401f829f03da207409240d79926035c6c095c700ba1d941168a712c9a00fc14f8d831f9a05543088d7d103a4222116cc8d0457032c6c0805d183e360c3f38e2b0849035e649805d183e00241338a71014201e40db92b32c320c2c1998d7d01ae335a114c4e3196d089e6088a3708b6305a103d1bb0395060e8b2823b1fc5047e2828638815f299c0734027804e002464692950d960274047807f015e3a0cb0880ec815f02bcb08836281db2f2c83f8c12815f023c04e8c8d00120234c058ebe804f003c9598337272a4c3c13381bf004e20b45e640278eb64cf44a1822d2d520f7c115400f804e003c1c28bd6801f02bc0078206815f02bc074800f1c6209da057cbe7004e1be45588c310e8e197426c968b0d1e0c745a086b9015e03b444a8c3f0eca21fc28b86df257a0f9438140ed97ce009c6048ab118621a9c32e84d9015e047c61f8c170de203b2057c027001e290455881b71862060c7074027804e02ba076c4e1187102be0078276804f3114b088c24801f08a4622800f07122d02007c00f18124acc0078c090096002c0578026801f30c4076930f188a003c1bd8bd6801f003c5f380ed044e2fdcb30872f2c9e3092113c0ed261e0da4622400f844e03a4076930f188a197400784d9073620a40dc902a81db0e6c0768229a6e23092113d64d182d088e0dc8f4b2909085e18c8250831f044c1a04029815200a20b8c5e3136d03f65b6818f0a0d02a6005817107fe002407e97690016030c054417182e210cc10b41718012181c07ec0fd02e2423a10bd3f70281084e1af90151401) (q (ReplayFast.packedGroup 6 0x1a42fe800d0052029c01780d2814f01a42fc8dcf11e20b32034c0a7017500ae0d6819f0746081a011c637004617d42fe85fb0a42081401580690cb216d40ff80cd055501a601182050052034c1fb80a68057008c10286370c6a17ec00480290056034c1fb953d00d208cc1268f4905bd01a600485fb0bea008c015802901a6148410283f713a654f42fe87411e920b8a015c023040a18dc31a85f50bf6148401485b503fe49042bf82fb0c920b6ca9181128047029c21980a9005631fc054802b015e02a4044802b00520fe495f8051078205d4bb78a35004500ae015808700a100ae0f786068047002401583f31c2e0144014821b086618dc01189d7026201a406893630156031c9ca8b60818f215495e969c80d3295c527851d257a2882011ca33004627640e88bce80af01a4014805705be014401492b30ec24af428340bb801200a469240698052015c16f85992df2181ca86843327ee0d6c1554057805202ec02b8069017600a416c8089010e1882034c069017700a416c86350c6e09346f880af8bfa0142034c02905b24d7404385a280cb4c3c047405785b2168a012c24703050066283815d0555005e35780e8800f041c02a4003a61e0704012876503ae000c0d792b327ee249c0148307082e01a41998337015d000e0d481a5004a07043b281d72af64acc02b8019000e554cb2688dd02fe000c98183410b62005a02bc025256600a43b281c103ae015c1388255210d015e95980290eca019402b98452ade18e202bc4e10f9d0096abd81cb0492009402b83f31baa031c05d890d04b209dc1a280d2818f070408e814705a2031c145805707e62a940e5930f2af603c40a085350a8614b413b899305ee00a4170815101a64adc237906505f2049202bc1c1023a0b440638aa52af603bc02b83490ac25cac13b939503e9031e08e81cb049200940e0957b09c2138c25e8147121a0d14063411d8396092401281c102b605ec0ae80f1023e138c08e8de306860b1c5b881f71a9904760ad815d038205ec078811d023d03c60a080f0823f072c18092cf0a0a08c42b5971a823b0704abd84e1097a0474063c1cb0176031c13b939510a504760a3841726aa03c69bb8276817f533415e8dca812f1d8c08f405986462c6a026c1cf15e100eea138dd10525008e2cc941100460904099402380a2008c0148219026610bc77f8f0b012e3c1c2198f051dba129c2178eff0052161477c86af009a3bf42d3803b10e2170a026c3f3182500ee2d3844312ba21ca011c13300a210cc2178599005211b41f980231df23c1c77e8eff1e163c1435785850b4e025c22185c310da495c93383d3081612b427584ed29c63c02011c59908da0fcc0998051086610bc014803b00463cd479f8f3d1e6e169c04b8443009a07243df925724ce0f4c20584ad09d613b4a718f38809b0a7407880be804704cc01d859908da0fcc0288433085e04d47bc8f5b1ec2016404b8f19004620843e381c9053a03c4150402380a210bc7b0859908da0fcc05684331eea0134a25840d08163c9c2e484eb09da530c42f8f6b0046171497f963f023904d601d85930572077c3df87c324ce21ac09a8f571eaa3d44357809726fe155c2ac840f28fa145c332413580760ae42c981df0f7e499c92b818b1eba3dc404b8443081a102c2ab84eb09da0f4c7b384ad29c504ce028842f0b3200a476d8ec11d923b3c2c9813308da3b5c1f986af1d9a110c92a818a8267014476d8ec100523b2491784331daa3afc2538ed70b260ae40ef87c310d61abca3e855926fd04c610889e8825b01143e0808a824717942bc4067811e019a08dc11b169e2a3c18a8b4a8237046c54a830d1521046e190830f16c903fe00d8013011503ee1eb847081eb11a40c040df80e6041c01840d58666064a048c0910ebe4af402a40919c6203d40488baf070632ba048c38522f901f606a8bab00fa0e0c655407d80fa03fc6d6812d01be36cc007831b0d1e0e3c07d8db50e8e0a740488a8101aa2eac0d98b1d00f2135c6eb94f906ea56bc2d385bb1a021e943f4883d10a24ed425882792a4a136c36e8db1087a174427a40ff963a024471c8d2f252a003c0488a8100f2037c6d9807d063603ec6da874701aa2eac0d984d109c2283c938407d8122338471c807c81f7024471c8d2f01eb584402a40df812238e47188d2e81ab024406a8e391a5d035649380548193001495940918122015205ec0bd038a128c022972a813b023c565803081234dc404881c3163a00fc6da892711da4a545d58db103621b7c0a9809d09c2139c6d68db302561a343a38e810546366204ec14f01210266198800e812302445d5837d1a5d024669781bd0a6a0d949688d0080fb204c69740378b325074091402980fa00dc08d85710052046c03e930f258e024408d8029006e01f445286cb09c64d74987893f011a035413b81c706720cdcc188133011e11e44d3827104ba096c77b80f5108a3aa2048c11b006e09dc03e930f023600dca32893f0052023406a8521038e4fdc94a9831092a507413880910132023c3e0833304024b1c4228c0e8133023404c89a711523a0a04cc3972da6063a048c08d1dee283c6008ed680fb00dc290807d2ed202441aa8134812300dc08d827727ee00dc03e875d0c0e026436282e90b32258c08d8029011a03540ed84310a6a) (ReplayFast.packedGroup 6 0x56619589c280031d1c000412d802a04b206dc85501de034406d80f1019a589c0ab414ba566052a0aac073015602920a7c015005204ca0a5c01501f9051e02880fc82830fdc9e74139983601e406040b9817238ac6d7400980125f3a058c0090161035e29080d6826b0024113413380124612098c521027104be0048326825b14840da41278012264a092c0091ded048e0048d0682430024394411f8a4210aa08ec0093015044e0048dda82231484498410f8a42243a081c009301903f6004827681ef002413840f18012293a077c00914ad036e0048a4881b3002452540d180122942066c0091431032e0048a1e818f002450e40c1801229b205ec00914c502ee0048a288173002454140b580122962052c00914f102860048a72813f0024526409d8012288204cc009151502560048a2c811b002450a408b801228ba040c009151101c60048a7680c30024518405f8012297a025c009150900be0048a7a803f0024529401994ea002600f80090032012cb26929504ca1d940e2972b2efa02e40178005009e078c63383fe805f00249aa933f003e00a40178341210e017c178809e809b2bc4190804c80b7254c04a405380120232013c629004d012600a96ee808f4acc016801504ce54041cf90872fca18540908261039a59ba022c0152fc900f600a8f6f048e3b4a01bc037007a01149598d10807f1354939403d807a14d46a2403d841e35b40238d110e9e00f45c6803700fa2c0403d9603020e194c04e80811ac204a46679615007d011e01b92b2807b35b458080991ada01f401b8b012c064c3c6b7865d021a13a49598d1103725224347836906f6333c67b9615191500de014803d000a00dc68881770666229c0074037806e35bc987804586fa2e3201fc36719ed00de6a2803f09a201146888037038214d4968836919ed0116580803d00fa38c402583331ada29a40078ccf0e8e19740db8079041100fe01b81c10a6a4b442a68cf706d2344201ec03d171a4c3c64583851add00f61c18c8a806f0e245c6402f803e043c0148009005e229c05a8140805f00241998160803f4acc00cc00902c1002e95985ce8013002c167800900320ed40e288150016059c00f8093018200c200fc0d90032071408a88150016059c01797c12d0a03fc9b890e307661d7401b803d003e1a64c1591731166159c008814a803f007c1a6403d81fe4afca9e81970ac6137c451403787661d7439e85c7213245cc33886790872408cab8401f85b2253416282e28013002400f80370ccd007e06c8019038a2054005816701fe2d7c1d988b902d654f4023954302be159410a85c7003e0eb41319738806f00640058bb916f1002600482f30c0d006601e8037008a0064288802f087d006602481cb0492002c00c80ff006e14d4096803f00a60294a6f802f05fe142a029c8a316ee158ca9e966c8093002c00c803704ca4a54137802f1d65006603d8053252a23b44f18018808b002c6078045005e049a022c00b0012351402e8d470ad225dcbc5808a807b00dc00580090196110402280a10092117c6a2805d1a8e303c80c88250ad23fcc8d2880300790126022800b001201ec029849700c20994182804912ee01c402d8159183502860228441006e002c065843f08be14d405e88251006028403d8053092e099494a8071164613a2050c0310142409c6db81970221022e005930f2e81011601b8009005e60dc94a976900890186bc5807a80a724144d788aa808b072c9e78061011601148dd824903ba002cbe08009005e181c44888c500a6040a024c00b008e065c459873d09bd00de78982650176036c024808b03fa0364005953b01ee002401b89df03e22ef402d8977257a14d4399843b024614da05dc00b25ad00de005807b01ee002cbce80370ccd02be12990868153005447540a78eb60142050c7211b2d021600a8836803f007c0894083802a0652035c76125660142034c76100c7005447140578dfa32ba028c009002a264a016c015010500ae00a88e8804701141254015815200ac011801500a20ffa015c0bb008600ac2fe802d13bd010e01492b2805b4e54015c029256600ac00492c7005a18d4021881128c62db43b0935102d221ec2418545096e07cc09784cb0521010e01492b3002a00ac00492c7005a010ca6b9712805b00a4959863500ae536c00a9081005a402c80984431a7900b629080290a76028403d802c80af005430c8c691c2d00ae98780292566212200cc9a909d1005600c80150046029ca38806900520fdc1f9802b01a500560148019305202a4069859908da00540538b7305c60a341d98a44802b01a400c8029005e4d6400a83f301a6029c0119471005701ac5f440158032029c014982913c6034cbeb8eab002200547448056803301a401780630c32029c03480290c6e00ac2da93572482247c32c846f09760cb42fd80850032000c07e4019a6ae16d4014863724820cb42cd85fb0a42247c0b280a700d649142378659098e5db400c402b8c6e00a40698051085e00aa031c637005201a41f980d307ba18642908659040e018c0b28023014e1764304859b00d200a41f980d308de4904509865900320b6c142976d00062db200cc5070556006409281c12715029e0348521005217e42fe87550be6003405386190152034c03588f1047902a60178068814f))) (q (ReplayFast.packedGroup 6 0x6dc00083390666306c6b88cd30b7a5782042c1390151020e1cc8c1a8103001c607407d80e601540858c8280e34acc0084037824e0054199821e8003000401b400980020022035c00100f901a60008134801f0004007406380022b2a02dc001024501460008112809f000404a404980022a72023c001010100d60008070805f000465d402b80022eca013c0011769006e0008c9880334a540084015800203da008c0fd00030004041806b0ec6058430a8069002a004400c804f000a02dc92640118022020c035839f0ec6058430a82670092005404b969501c6028c1ae82ef1d6a31ea00cc015210d00463b0806301060044000929509d24acc0299395010e005400d8341003200141218b190249006e00093f70a524acc1cf876102c218540158015066604dc0719087009e49340098034803300541a08005114d00460008761002a014c00c8011003602140b086151146195c9b98e9701060ce419b88a7004d006600c84e300024e540438761002a00ac14a802f00a21b2c0238b03073e0cdc250809680a300049ca92b300b5011e0009395011e024c3b081610c2a02140248053010e005474b807f01da011c0278dd306dd011e00a88452cd608fc46f402f8ec2058430a86170222582c02840018002134400cc01507c10006023807300320004041802f04ce01ac00a80bf019e00e4002925312aa4e747878eee805f020c133802f008e01cc0e0810105760284987801509e6299c06240a180d6020c02380730382099c15d8015000a421a037c385190500be02380730382533c029805500324c3c034876100d602cc00a8161022a00ac9a686170d96138c1f4812f1a92350469e8d43015a11a437e8f688003011c03981c10002533c6074001808e01cc02e80e9181e4c3c61481c10ec255e4b0b805502c2308c610860d0001006698781c10ec2017408e94cf2af2585c02a81610c1a006403c80e91852308c0008c20803300bc052801900020282016c02d1799011e02380a700dd011e037806b008e0ce41c48383193901be0358083008e01bc09e8005019f0054121908701fe025a037c047027a01bc0358047002a001419988a7022d02fe00a87d7133e00149ce40b3816601a477180cf0026006c0f2856101fe001495f80bf01a5033e05980691dc6109c2b5856303ca004495f8005030a02fe015924481670054034926b210d01661a580d4809b0134578805915d102a6029805f80be052c7a0405f848e3b22003c4d90e9a16f419886a700f2116c0ac841b10b2053400387ab0faa08740f580a900be204c64a405f96463ad402f4089808e003407d92b302ca4c3c02a808919b63374715845b0153336466a80f3198d02260398107036e01e409480a9011236340a98519015602fa054c073020e363c0a9851902aa02fa044c1070b7a13640af405f834e320a01ec05d000f3424003803d00ca02a407e403d800e4c3c03980cf00be022468b80b317fe01e40db803d1a363484ad787ab0c161a1a003c0cf007a346c095805f17fe01e40db8d23000e035c690827d0d1a1d1c4f695dc81af375468440cf819e3422003cd09000e033e18583130b9e139c49d400780e6017c0448d1701662ffc03c868700be00f468d812b17fe1e4c3d480070c3d0226034976100be00f468d8bff1a1201a468f8e2b1a421d742738551033e115c1e8805500be00f468d8bff1a1201a468f8e2b1a421d742738551033a3754039812b00f206dc04484d5020e05143d2883d26ce0a1c19e8cc081871d1c34680cf00020634c02883d0c561ad201ecd0900ba03e406180d701e6345c01e95ff026e1a8c02f82870b1e1bacad8845b0756347a07cc0d71a42015426c80c300e6041c01e84e124f2119c02f8d2313da1474255883b0f5e106c5ff40d780aa00f427080c300e61a8c0448e01066a33b472183751a45030e06181c12c2e3422061c0f9024102fe0bc8142807b00f402a805d09b234841d9803d00aa017468480f301861364690833b01ae048201ec05f02b60c4c05f83170686138c01e8d1f08b6345c07cc0f31a1102fe08684e11a1102a627381668113022403980450216139c047805d0152346c26a90a9017e347c31890a6817f139c09683ae8153139c05f80a90262382c37d8685051102fe0798120808b03f4639801518ea4e54043808f2ab6320463c81e901ca533c2738049033602a418b86c9017e0d72006c065001a06ec099400d805200343a98339024d0036032800d011221942739554805b01e404f400d80ca053c4fe86cf00ca053c38d85332cba011407e84e300ca053c4fe8fad00a60034987808f01220474773400d80ca046c0438599079200344fe871b2cba004c69c802d08a2048a032c0f900ca153413580f88237021c1e3410f827601ca07cc16b01f90196032866f0cea140428f80f680cb1c1c18492b30e0e1d4c0a8869702fe19d40878677305619bc07c85e508125e4c0328175058a0c24388816f261e14cc0c1811b138a0df455e8c7d2ab6135484d4183906a4c04333417fa61e14cc14340658cee01920bac3770e0e1d4c184982b0cee4c3c1c1811b048905be04881478ea6051a0b5c66f0cea147c022407b873601ea0b4c32f0445059e00a8dca82cb00a443341638cb606620b0c0150c7100d600a803482bf0c740b1415d89ae5a3a0adc16f00bd) (q (ReplayFast.packedGroup 6 0x4af400e88a700a1005e012800b029e039cbfd814f0cce00a4bad801703a9007e4bc801e804b053c0129087002a095c12a8013001206fc00392b30742026ca478d2728b200bc1ea84e505ea05c4145402f829e009495983a1000e523c07392bd14cd009600481bf029e4e7c0f1951d0ac615944bc8c6d055a0a6401280c480270054000c001002200a4034894500264a52000c0110002001c042803500810006000802f0b7a053c0148007010a47140198f76802700dc008825704aa00bc95983a1073e0014a809253249a00240f1809b0026158c06e8001046216f44bc88cc806f095401786a700e200dc1cf8039007613a201cc02f0d4e00dc0a78007008209540298071073e0ccc453837307122cd45f792d1267a089401c403b805211541a0403780e200dc0038255005e1a9c67589df228a089486881c125a200e608f84e8806f001c155802f0d4e0cfc01c803709d100e601786a7067e00a417887da806f095c12a8029228611541a9854702a100be0198011005a00dc0038085005e03a201bc00700820214008802d01d200d60188177006900c60028030806b053c014966a80630e14004402f829e00a47bb8cee80530044959802f005202bc00a402f8022010c00881c70eca075c36c92b32a02281400280c5001200960b1802502c60b047c1401f803e0e841cf813f00b20022011c2550029007e15982e30011006e00d808d000e0e24063401b8022249c02e4019805a001c0114009803e01149fb802d000e0024035801b0a6a0062011c68100cd008634684d32ca5007e1cd80108033023c017400d8046017a004c00d00122154016803100890036004885500320034077401981b2002442a802d1baa0062004c037001200d4068800701de1a9c01084d101e20334b1380c3003e14a49fb80da8043008401bc009013d00d6004809f0012008427080d88043002400380ef2f924a5400cc09d07020112004c035000e1a9c0048c9d006e3254022929527ee134402e805514ce04f406180730a5a325a004c019001200d4003802101c2194c5ac838119690086004800700e9006600c93b1006a011494a892709a2023c0108aeb194e38ac5e84021800e1a9c010803919722d6c08380e48073001c01c8cb51c562f6201cc6a701ca589c08380c316b100860038a8f07122b3a00cc035000e116c6528c911942006428a85350a522d546518c9f0dbe054c23481811585006601a845b19421a9c9fb80451586013400484d70ca604ac00c8020806b001c22d86a7006a32146528c911d6a138402297c907022d5201ac00701e6320c0208035008a249c047809301ca321a01bc0090736001c1d740318012001c03a8009000e038401a80090ea20e6c22d8007006232945b080f3020e44540ac83868063002401840358012001c5a88381008100260048dd51252320a004c7510716116c0038855001200dcbe4803509a21384318862d00721a3401d865300ae055a01dc007159e2b0cb1493b109ee1b7c564403990aa32d45638ca7217e589cb72403780ba324402a80f302e500d642a816d0ea2001cbe484d109c200d45678ac32c522b1456393b10d1a082c564403590aa1d4400390bf2e0e1fd443f80352db6194c0b48caf12e225bc64f83d100ee4f3cb114035800e32d46508ca72762589cc028cb0801321543a8838b000e2afc641800900f60104b8397c927621fcc3fa8c8910fe1b7c01a862f0c6210f43549805190d00d62688855000e58bcb72403188b60e045aa8b5101e62d6409584d511322cb2017c06301ca00ba016d2b327ee024419c8029000e00b429a808f191a4a54a47809300fe00c433180408063014c0588eef1dda1bf4318802e805b323402e8339000e01bc01d4019993e04145d04007810e006401681c7028e001c016930f011e01cc09d81c712820d14018402d8eae153c295851500aa4c3c039800700ba020c01a84e109ce00dc32d802d007a0de464b885510723252016c007006e4c3c02e80730066053c959950104860e0c0164037806a139c2708007261e1d5c2a780830a5614540a7930f011e01fc02e805500e61d5c01b8dbb0e2a1b6c01c8661192e32540a980f4807321541b68cfc806f4c3c5688286806b001c987808f0eae153c041805d0a5601540a78035095a138c03980011906351c05e874d0cc225cc040403580e6320c01a836d05065b4c67a81a525d500d602a800100fa350c0c88d408067008c0294007829e021c01980650022001c02a403394c21b9c37580330022204c95981c71d6a001484384a1046100ce043930f00661d5c0f0803700b5001e987807300ba196c40980fb0072001c01a8089001d001e02e810702061d344b99461016a001c5f04039814a02240744033b0620042011c019001701c4019802900160fdc1fc8015279e2ddc843400b8072139c005805500ba00443b293f72aa2008c06f4039807201440a08014809f013c2f7806080932a842f78048810b01042f78000810714cc0874041960a00ee01d80832fd600ee0088bdb027202a401d8cf900820bb46a440418272004404a8c8f07062e4201dc139010a004404a8041007502560008339091e025201dcd5d191e02140088139000204240a487a50fd200ec19b8c1b10b235c201dcc8f068e04e4669827b2d4e57d46b28d7109c600ec79540958182) (ReplayFast.packedGroup 4 0x22005494a80010022004c1c48005003a001c0a7800b0006003c0238331070601e400480170019000e00281b1003a00b400380150492138400184d10036006461a8c3d053a041c409817d17d600fc3d287e9107a0dc4075401b8e9a06c42de83310172041c00d815d00960e0c03c80090666003200dc3310b7a1d340d8815f02ba339a002c0070052002c00d80ab07122ad41c1800925660014422401d805a001c00e8389165100760168007003a0e2404c401d805a03a4005838300f20024959814f002f0014121401389c2000c0a7800b09a2001c01697eb2566004c074808b153e2edc03c80310485004e0168013000e00541248017001e2a340658b3d00322d147cf8021102619744498b2f09661fa49f7845b0f99005e003814f0052007c00b8aa10092007200fc14f0052013c030801d806259aa00bc00700f206dc00b802b004e1a3409587472c3d005e0db8079005a001c7cf85bd1c562164af0800910262daa009cb3b175a2a6c05d806b1c562ea2001c0250192053c8438023029e421c00980252ff606fc00380032902005c4bc82ac802f0094009800305aa4aca001c14f210e005412b801f029e421c0128017002a095c19983a1001606fc0148119000601b40bd84e10516)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39186 : (runProg 6 (evenMask 217) (s39186,get4 s39186 0) p39186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h36 h38 h40 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z6997 u70 70),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),Z4688,Z7804,(R Z967 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5260 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2800,(R Z6078 u70 70),Z2800,Z2800⟩⟩,⟨⟨Z174,Z3826,Z7129,Z174⟩,⟨Z1259,(R Z4886 u106 106),Z1259,Z1259⟩,⟨Z2135,Z5541,Z2135,Z2135⟩,⟨(R Z3014 u106 106),Z6566,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z459,Z4132,(R Z7254 u116 116),Z459⟩,⟨Z1388,(R (R Z5018 u36 36) u76 76),Z1388,Z1388⟩,⟨Z2331,(R Z5690 u106 106),Z2331,Z2331⟩,⟨(R u30 Z3197 30),Z6758,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R Z719 u70 70),Z4448,(R Z7486 u116 116),(R Z719 u70 70)⟩,⟨(R u30 Z1516 30),Z5146,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2541,(R (R Z5799 u38 38) u106 106),Z2541,Z2541⟩,⟨Z3352,(R Z6886 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R Z7026 u70 70),(R u65 Z27 65)⟩,⟨Z1023,Z4754,Z7845,Z1023⟩,⟨Z1917,(R (R Z5279 u38 38) u84 84),Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6151,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7161,(R u65 Z233 65)⟩,⟨Z1290,(R Z4920 u76 76),Z1290,Z1290⟩,⟨Z2152,Z5560,Z2152,Z2152⟩,⟨(R u127 Z3062 127),(R Z6663 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4168,Z7286,(R (R Z509 u76 76) u106 106)⟩,⟨Z1406,(R (R Z5041 u76 76) u106 106),Z1406,Z1406⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5723 u38 38),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3233 63),Z6788,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4514 u36 36),Z7646,(R u79 Z745 79)⟩,⟨(R u88 Z1650 88),(R Z5165 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2577 113),Z5829,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,(R Z6908 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7048,(R u1 Z44 1)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R Z4781 u84 84),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z1977,(R Z5306 u84 84),Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6227,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3984 u84 84),Z7183,(R u79 Z341 79)⟩,⟨(R u30 Z1307 30),(R (R Z4970 u38 38) u76 76),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2229,(R Z5599 u38 38),Z2229,Z2229⟩,⟨Z3100,(R Z6714 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z580,(R (R Z4226 u84 84) u106 106),Z7341,Z580⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5070 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5755 u36 36) u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6827,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4568 u36 36),Z7681,(R u112 (R u79 Z788 79) 112)⟩,⟨Z1751,(R Z5214 u84 84),Z1751,Z1751⟩,⟨(R Z2670 u36 36),Z5915,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3489,(R (R Z6929 u70 70) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7080,(R u65 Z118 65)⟩,⟨Z1171,Z4858,Z1171,Z1171⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5491 u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2981,Z6454,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z408 1),(R Z4076 u76 76),(R Z7224 u116 116),(R u1 Z408 1)⟩,⟨(R Z1339 u94 94),(R (R Z4993 u38 38) u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2273 112),(R Z5635 u106 106),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3128 63),Z6733,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4362,Z7397,(R u79 Z656 79)⟩,⟨Z1499,Z5114,Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z5776 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6862,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4612 u38 38),Z7757,(R (R Z911 u84 84) u86 86)⟩,⟨Z1799,(R (R Z5238 u38 38) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z6023,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R (R Z6968 u70 70) u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R Z7001 u70 70),(R u1 Z7 1)⟩,⟨Z974,Z4706,Z7814,Z974⟩,⟨(R Z1892 u38 38),(R Z5265 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2804 u86 86),(R (R Z6090 u70 70) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z190 u84 84),Z3831,(R Z7134 u116 116),(R Z190 u84 84)⟩,⟨Z1265,Z4902,Z1265,Z1265⟩,⟨Z2140,(R Z5546 u36 36),Z2140,Z2140⟩,⟨(R u63 Z3019 63),Z6587,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z475,Z4140,(R Z7262 u116 116),Z475⟩,⟨Z1393,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1393,Z1393⟩,⟨Z2341,(R (R Z5708 u36 36) u38 38),Z2341,Z2341⟩,⟨Z3211,Z6762,Z3211,Z3211⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4468,Z7577,(R (R Z723 u70 70) u94 94)⟩,⟨(R u30 (R u22 Z1520 22) 30),(R (R Z5150 u36 36) u106 106),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u49 Z2545 49),(R Z5805 u38 38),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3366,(R Z6892 u70 70),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7033 u70 70),(R u65 Z31 65)⟩,⟨Z1065,(R Z4761 u106 106),(R Z7850 u116 116),Z1065⟩,⟨Z1922,(R (R Z5284 u38 38) u84 84),Z1922,Z1922⟩,⟨Z2859,Z6167,Z2859,Z2859⟩⟩,⟨⟨(R Z244 u70 70),Z3875,Z7165,(R Z244 u70 70)⟩,⟨(R u30 Z1295 30),(R (R Z4926 u76 76) u84 84),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2156,(R Z5567 u106 106),Z2156,Z2156⟩,⟨Z3073,Z6675,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),Z4184,(R Z7291 u116 116),(R u15 Z518 15)⟩,⟨Z1410,(R Z5056 u76 76),Z1410,Z1410⟩,⟨(R u112 Z2376 112),Z5729,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3242 63),Z6806,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4530,Z7651,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z5836,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R Z6913 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,Z7052,(R u65 Z65 65)⟩,⟨Z1129,Z4815,Z1129,Z1129⟩,⟨Z2015,(R Z5422 u38 38),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6286,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,(R Z4012 u36 36),Z7187,Z349⟩,⟨Z1318,(R Z4974 u76 76),Z1318,Z1318⟩,⟨(R Z2237 u111 111),(R (R Z5610 u36 36) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3110,(R Z6719 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z589,(R Z4248 u84 84),(R Z7359 u116 116),Z589⟩,⟨(R u30 Z1452 30),(R Z5095 u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z5760 u36 36) u38 38),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),Z6844,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4580 u36 36),Z7687,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1760 u106 106),(R Z5224 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2700,Z5959,Z2700,Z2700⟩,⟨Z3498,(R Z6934 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7105,(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z4865 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2084,Z5515,Z2084,Z2084⟩,⟨Z2989,Z6535,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4088 u38 38) u76 76),Z7229,(R u1 Z424 1)⟩,⟨Z1364,(R Z5004 u76 76),Z1364,Z1364⟩,⟨(R (R Z2292 u76 76) u106 106),Z5652,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),Z6742,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4384 u36 36),Z7424,(R u79 Z660 79)⟩,⟨(R u30 Z1504 30),(R Z5120 u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2529 113),(R Z5781 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z6872,Z3318,Z3318⟩⟩,⟨⟨(R Z915 u86 86),(R Z4622 u106 106),Z7761,(R Z915 u86 86)⟩,⟨Z1812,(R Z5245 u84 84),Z1812,Z1812⟩,⟨(R u22 Z2757 22),(R Z6034 u70 70),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3572,(R Z6973 u70 70),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7008 u70 70),(R u65 Z19 65)⟩,⟨Z984,Z4730,Z7835,Z984⟩,⟨Z1897,(R (R Z5269 u36 36) u84 84),Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z6098 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3854,Z7143,Z194⟩,⟨Z1280,(R Z4908 u76 76),Z1280,Z1280⟩,⟨Z2144,(R Z5551 u38 38),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z6607,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z483,(R Z4150 u36 36),Z7270,Z483⟩,⟨Z1398,(R (R Z5027 u38 38) u76 76),Z1398,Z1398⟩,⟨(R Z2345 u111 111),(R Z5714 u36 36),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3220,Z6767,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z733 15),Z4484,Z7603,(R u15 Z733 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5156 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5810 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R (R Z6898 u70 70) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,Z7037,(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),Z4767,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1958,(R (R Z5295 u84 84) u106 106),Z1958,Z1958⟩,⟨(R u40 Z2871 40),Z6195,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R Z7171 u116 116),(R u15 Z308 15)⟩,⟨(R u30 Z1299 30),(R (R Z4934 u76 76) u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2212,Z5572,Z2212,Z2212⟩,⟨Z3087,(R Z6691 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),(R Z4198 u84 84),Z7305,(R u79 Z551 79)⟩,⟨Z1414,(R Z5061 u84 84),Z1414,Z1414⟩,⟨Z2383,(R Z5736 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3249 127),Z6817,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4552,Z7662,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z5844 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3445,(R Z6917 u70 70),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3733,Z7059,(R Z87 u70 70)⟩,⟨(R Z1154 u24 24),Z4820,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5464 u36 36) u38 38),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2953 113),Z6311,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4046,Z7196,(R u40 Z366 40)⟩,⟨Z1328,(R Z4980 u76 76),Z1328,Z1328⟩,⟨Z2242,(R Z5615 u36 36),Z2242,Z2242⟩,⟨(R Z3119 u116 116),(R Z6725 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4318,Z7368,(R u15 Z621 15)⟩,⟨Z1490,(R Z5105 u36 36),Z1490,Z1490⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z5766 u36 36),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3273 63),Z6848,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4590 u38 38),Z7740,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R (R Z5228 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z5990,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3508,(R Z6941 u70 70),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z146,Z3795,Z7110,Z146⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4869 u38 38) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2107,Z5531,Z2107,Z2107⟩,⟨Z2995,Z6547,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R Z7235 u116 116),(R u65 Z440 65)⟩,⟨Z1371,(R Z5009 u76 76),Z1371,Z1371⟩,⟨Z2314,Z5661,Z2314,Z2314⟩,⟨(R u127 Z3164 127),Z6747,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4395 u106 106),Z7432,(R u30 Z688 30)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5129 u38 38),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u113 Z2533 113),(R Z5788 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,(R Z6878 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z939,Z4644,Z7765,Z939⟩,⟨Z1817,(R (R Z5249 u38 38) u84 84),Z1817,Z1817⟩,⟨(R Z2774 u38 38),(R Z6042 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3613,(R Z6978 u70 70),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R Z7022 u70 70),(R u65 Z23 65)⟩,⟨(R Z991 u24 24),(R Z4737 u76 76),Z7839,(R Z991 u24 24)⟩,⟨Z1905,(R (R Z5275 u36 36) u84 84),Z1905,Z1905⟩,⟨(R u127 Z2840 127),Z6130,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,Z7151,(R u1 Z211 1)⟩,⟨Z1286,(R (R Z4912 u38 38) u76 76),Z1286,Z1286⟩,⟨Z2148,(R Z5556 u38 38),Z2148,Z2148⟩,⟨(R u127 Z3051 127),Z6623,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z502,(R Z4155 u38 38),Z7281,Z502⟩,⟨Z1402,(R Z5033 u76 76),Z1402,Z1402⟩,⟨Z2355,(R (R Z5718 u38 38) u106 106),Z2355,Z2355⟩,⟨(R Z3227 u94 94),Z6778,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R Z7627 u116 116),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5160 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z5820 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R Z6902 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7043,(R u1 Z40 1)⟩,⟨(R u22 Z1083 22),(R (R Z4775 u38 38) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5300 u84 84),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6215,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,Z7178,(R u79 Z331 79)⟩,⟨Z1303,(R (R Z4957 u38 38) u76 76),Z1303,Z1303⟩,⟨Z2219,Z5580,Z2219,Z2219⟩,⟨Z3094,(R Z6707 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4218 u38 38) u84 84),Z7335,(R Z562 u76 76)⟩,⟨Z1433,(R Z5065 u84 84),Z1433,Z1433⟩,⟨Z2394,Z5750,Z2394,Z2394⟩,⟨(R u127 Z3254 127),Z6823,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4560 u36 36),Z7677,(R u15 Z764 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5210 u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2652,Z5854,Z2652,Z2652⟩,⟨Z3464,(R Z6923 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,Z7067,(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R Z4829 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2029 u111 111),(R Z5479 u38 38),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2961,Z6410,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4056 u76 76) u84 84),Z7200,(R u88 Z385 88)⟩,⟨(R Z1335 u94 94),(R Z4989 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2258,(R Z5619 u38 38),Z2258,Z2258⟩,⟨(R Z3123 u116 116),(R Z6729 u70 70),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4336 u38 38),Z7390,(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),Z5109,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),(R (R Z5771 u36 36) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z6854,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z864,(R Z4598 u38 38),Z7747,Z864⟩,⟨(R Z1789 u36 36),(R Z5234 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6007,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R Z6945 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3811,(R Z7115 u116 116),Z158⟩,⟨Z1235,(R Z4874 u38 38),Z1235,Z1235⟩,⟨(R Z2130 u106 106),(R Z5535 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3006,(R Z6559 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),(R Z4120 u76 76),Z7249,(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5013 u36 36) u76 76),Z1381,Z1381⟩,⟨Z2327,(R Z5671 u36 36),Z2327,Z2327⟩,⟨Z3177,Z6752,Z3177,Z3177⟩⟩,⟨⟨Z693,(R Z4432 u36 36),Z7457,Z693⟩,⟨(R u30 Z1512 30),Z5137,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2537 113),(R Z5794 u38 38),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6882 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z961,(R Z4668 u106 106),Z7786,Z961⟩,⟨Z1859,(R Z5256 u84 84),Z1859,Z1859⟩,⟨Z2790,(R Z6062 u70 70),Z2790,Z2790⟩,⟨Z3617,(R Z6992 u70 70),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R (R Z6998 u70 70) u116 116),(R u1 Z4 1)⟩,⟨Z969,Z4690,Z7807,Z969⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5261 u84 84) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2801 u86 86),(R Z6079 u70 70),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z180,Z3828,Z7131,Z180⟩,⟨Z1260,(R Z4888 u106 106),Z1260,Z1260⟩,⟨Z2137,(R (R Z5542 u36 36) u38 38),Z2137,Z2137⟩,⟨(R Z3015 u106 106),Z6567,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z460,Z4134,Z7255,Z460⟩,⟨Z1389,(R (R Z5019 u36 36) u76 76),Z1389,Z1389⟩,⟨Z2338,(R Z5692 u106 106),Z2338,Z2338⟩,⟨Z3198,Z6759,Z3198,Z3198⟩⟩,⟨⟨(R Z720 u94 94),Z4452,Z7488,(R Z720 u94 94)⟩,⟨(R u30 (R u22 Z1517 22) 30),Z5147,(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u49 Z2542 49),(R (R Z5800 u38 38) u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z6888 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R (R Z7028 u70 70) u116 116),(R u65 Z28 65)⟩,⟨(R u22 Z1025 22),Z4757,(R Z7846 u116 116),(R u22 Z1025 22)⟩,⟨Z1918,(R (R Z5280 u38 38) u84 84),Z1918,Z1918⟩,⟨(R u127 Z2850 127),Z6155,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,Z7162,(R u65 Z237 65)⟩,⟨Z1292,(R (R Z4923 u76 76) u84 84),Z1292,Z1292⟩,⟨Z2153,Z5561,Z2153,Z2153⟩,⟨(R u127 Z3063 127),Z6667,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4172,(R Z7287 u116 116),(R Z510 u106 106)⟩,⟨Z1407,(R Z5042 u76 76),Z1407,Z1407⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5724 u38 38),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3235 63),(R Z6790 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4516 u36 36),Z7647,(R u79 Z747 79)⟩,⟨(R Z1655 u94 94),Z5166,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2593 u116 116),Z5830,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3420,(R Z6909 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7049,(R u1 Z45 1)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4782 u84 84),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨(R u40 Z1978 40),(R Z5310 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2921 49),Z6231,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3990,Z7184,(R u79 Z343 79)⟩,⟨Z1308,(R Z4971 u76 76),Z1308,Z1308⟩,⟨Z2230,Z5603,Z2230,Z2230⟩,⟨Z3101,(R Z6715 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z586,(R Z4236 u84 84),Z7342,Z586⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5071 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2492 112),(R (R Z5756 u36 36) u38 38),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6828,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4570 u36 36),(R Z7682 u116 116),(R u79 Z792 79)⟩,⟨Z1754,(R (R Z5215 u84 84) u106 106),Z1754,Z1754⟩,⟨(R Z2671 u36 36),(R Z5943 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3493,(R Z6930 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7081,(R u65 Z126 65)⟩,⟨Z1181,(R (R Z4859 u36 36) u38 38),Z1181,Z1181⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z5492 u106 106),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨Z2984,Z6462,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z411 1),(R Z4080 u76 76),Z7225,(R u1 Z411 1)⟩,⟨(R Z1340 u94 94),(R Z5000 u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2274 112),(R Z5637 u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3140 63),Z6735,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4366,(R Z7420 u116 116),(R u79 Z657 79)⟩,⟨(R u30 Z1501 30),Z5115,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2526 113),(R Z5777 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z6869,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4614 u38 38),Z7758,(R (R Z912 u84 84) u86 86)⟩,⟨Z1800,(R (R Z5240 u84 84) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2744 113),Z6027,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,(R Z6969 u70 70),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7005 u70 70),(R u1 Z9 1)⟩,⟨Z978,Z4708,(R Z7815 u116 116),Z978⟩,⟨(R Z1893 u38 38),(R Z5266 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2805 u86 86),(R (R Z6091 u70 70) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3842,Z7135,(R (R Z191 u76 76) u84 84)⟩,⟨Z1267,Z4903,Z1267,Z1267⟩,⟨Z2141,(R Z5548 u36 36),Z2141,Z2141⟩,⟨(R u63 Z3023 63),(R Z6591 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z478,Z4142,Z7263,Z478⟩,⟨Z1394,(R (R Z5023 u38 38) u76 76),Z1394,Z1394⟩,⟨(R Z2342 u111 111),(R Z5709 u36 36),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3214,Z6763,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),Z4470,Z7593,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5152 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z5806 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z6895 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R (R Z7034 u70 70) u116 116),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z4763,Z7851,(R Z1070 u86 86)⟩,⟨Z1923,(R Z5290 u84 84),Z1923,Z1923⟩,⟨Z2860,Z6175,Z2860,Z2860⟩⟩,⟨⟨(R u22 Z261 22),Z3876,Z7166,(R u22 Z261 22)⟩,⟨Z1296,(R (R (R Z4927 u36 36) u76 76) u84 84),Z1296,Z1296⟩,⟨Z2159,(R Z5569 u106 106),Z2159,Z2159⟩,⟨Z3082,(R Z6679 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),Z4186,Z7292,(R u15 Z519 15)⟩,⟨Z1411,(R Z5058 u84 84),Z1411,Z1411⟩,⟨(R u112 Z2377 112),Z5730,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3244 63),Z6813,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4532,Z7655,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z5838 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,(R (R Z6914 u70 70) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,Z7053,(R u65 Z69 65)⟩,⟨(R Z1150 u24 24),(R Z4816 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2016,(R Z5424 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6287,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R Z4014 u38 38),Z7190,Z353⟩,⟨Z1322,(R Z4976 u76 76),Z1322,Z1322⟩,⟨(R Z2238 u111 111),(R Z5611 u36 36),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3113,(R Z6721 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z590,(R Z4250 u84 84),Z7360,Z590⟩,⟨(R u30 Z1453 30),Z5102,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z5761 u36 36) u106 106),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R Z6845 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4584 u36 36),Z7735,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1761,(R (R Z5225 u36 36) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2701 49),Z5961,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R Z6936 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7106,(R u65 Z130 65)⟩,⟨(R u88 Z1228 88),(R Z4866 u36 36),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2086,Z5521,Z2086,Z2086⟩,⟨Z2990,Z6538,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z426 1),(R Z4092 u76 76),Z7230,(R u1 Z426 1)⟩,⟨Z1366,(R (R Z5005 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2295,(R Z5653 u36 36),Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6744,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4386 u38 38),Z7425,Z669⟩,⟨(R u30 (R u22 Z1505 22) 30),Z5121,(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u113 Z2530 113),(R Z5782 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z6873,Z3319,Z3319⟩⟩,⟨⟨Z917,(R Z4624 u106 106),Z7762,Z917⟩,⟨Z1813,(R Z5246 u84 84),Z1813,Z1813⟩,⟨(R u22 Z2762 22),(R Z6035 u70 70),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3575,(R Z6974 u70 70),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7012 u70 70),(R u65 Z20 65)⟩,⟨Z985,Z4732,Z7836,Z985⟩,⟨Z1899,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1899,Z1899⟩,⟨(R u63 Z2826 63),(R Z6099 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3858,Z7144,(R u1 Z199 1)⟩,⟨Z1282,(R Z4909 u76 76),Z1282,Z1282⟩,⟨Z2145,(R (R Z5552 u38 38) u106 106),Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6611,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z484,(R Z4152 u36 36),Z7278,Z484⟩,⟨Z1399,(R (R Z5028 u38 38) u76 76),Z1399,Z1399⟩,⟨(R Z2347 u111 111),(R Z5715 u36 36),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3224,Z6774,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),(R Z4488 u106 106),(R Z7620 u116 116),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5157 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R Z5816 u38 38),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R Z6899 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,Z7038,(R u1 Z37 1)⟩,⟨Z1075,(R Z4770 u84 84),Z1075,Z1075⟩,⟨Z1967,(R (R Z5296 u84 84) u106 106),Z1967,Z1967⟩,⟨(R Z2881 u24 24),Z6199,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,Z7172,(R u15 Z309 15)⟩,⟨(R u30 Z1300 30),(R (R Z4935 u76 76) u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2214,Z5575,Z2214,Z2214⟩,⟨Z3091,Z6695,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),(R Z4206 u84 84),Z7320,(R u79 Z555 79)⟩,⟨Z1421,(R Z5062 u84 84),Z1421,Z1421⟩,⟨(R u112 Z2388 112),(R Z5737 u106 106),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3250 127),Z6819,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4554 u36 36) u38 38),(R Z7664 u116 116),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5180,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5850 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z6919 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7062,Z88⟩,⟨(R u88 Z1156 88),Z4821,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5466 u36 36) u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2955 113),Z6335,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u40 Z368 40),Z4048,Z7197,(R u40 Z368 40)⟩,⟨Z1329,(R (R Z4981 u36 36) u76 76),Z1329,Z1329⟩,⟨Z2245,(R Z5616 u36 36),Z2245,Z2245⟩,⟨Z3120,(R Z6726 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R Z7374 u116 116),(R u15 Z622 15)⟩,⟨Z1491,(R Z5106 u38 38),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z5767 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6851,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4592 u38 38),Z7742,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5229 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z5991,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R Z6942 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z147,Z3797,Z7112,Z147⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4870 u38 38),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2108,(R Z5532 u36 36),Z2108,Z2108⟩,⟨Z2998,Z6551,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),Z7236,(R u65 Z441 65)⟩,⟨Z1375,(R Z5010 u76 76),Z1375,Z1375⟩,⟨Z2318,Z5662,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6748,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4400,Z7433,Z689⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5131 u106 106),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u113 Z2534 113),(R (R Z5789 u38 38) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z6879,Z3323,Z3323⟩⟩,⟨⟨Z940,Z4648,(R Z7766 u116 116),Z940⟩,⟨Z1846,(R (R Z5251 u84 84) u106 106),Z1846,Z1846⟩,⟨Z2781,(R Z6043 u70 70),Z2781,Z2781⟩,⟨Z3614,(R (R Z6979 u70 70) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R Z7023 u70 70),(R u65 Z24 65)⟩,⟨(R Z992 u24 24),(R (R Z4742 u38 38) u76 76),(R Z7840 u116 116),(R Z992 u24 24)⟩,⟨Z1906,(R (R Z5276 u36 36) u84 84),Z1906,Z1906⟩,⟨(R u127 Z2841 127),Z6131,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3862,Z7158,(R u1 Z213 1)⟩,⟨Z1287,(R (R Z4914 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2149,(R Z5557 u38 38),Z2149,Z2149⟩,⟨(R u127 Z3056 127),Z6627,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4156 u38 38),Z7282,(R Z506 u76 76)⟩,⟨Z1403,(R Z5034 u76 76),Z1403,Z1403⟩,⟨Z2358,(R Z5719 u38 38),Z2358,Z2358⟩,⟨(R Z3228 u94 94),Z6780,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4506,Z7628,(R u79 Z742 79)⟩,⟨Z1606,(R Z5162 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2574 113),Z5823,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3413,(R Z6904 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,Z7044,(R u1 Z41 1)⟩,⟨(R u30 (R u22 Z1084 22) 30),(R (R Z4777 u84 84) u106 106),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5301 u84 84),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2912,Z6219,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3978,Z7179,(R u79 Z334 79)⟩,⟨Z1304,(R (R Z4959 u76 76) u106 106),Z1304,Z1304⟩,⟨Z2223,Z5585,Z2223,Z2223⟩,⟨Z3095,Z6710,Z3095,Z3095⟩⟩,⟨⟨Z567,(R (R Z4220 u38 38) u84 84),Z7338,Z567⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5066 u84 84) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2399 u106 106),Z5752,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3256 127),Z6824,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4561 u36 36) u106 106),Z7678,(R u15 Z766 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5211 u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2662,Z5855,Z2662,Z2662⟩,⟨Z3465,(R Z6924 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,Z7070,(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),(R Z4839 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2040 40),(R Z5481 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2965,Z6411,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z396 88),(R Z4062 u76 76),Z7201,(R u88 Z396 88)⟩,⟨(R Z1336 u94 94),(R Z4990 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5622 u38 38),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3124,(R Z6730 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4342 u106 106),(R Z7392 u116 116),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),Z5110,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),(R (R Z5772 u36 36) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z6855,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u22 Z875 22),(R Z4600 u38 38),Z7754,(R u22 Z875 22)⟩,⟨Z1796,(R Z5235 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z6011,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,(R Z6959 u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3813,Z7116,(R Z163 u36 36)⟩,⟨Z1236,(R Z4875 u38 38),Z1236,Z1236⟩,⟨(R Z2131 u106 106),Z5536,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3009,Z6561,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),(R Z4122 u84 84),Z7251,(R u65 Z450 65)⟩,⟨Z1382,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1382,Z1382⟩,⟨Z2328,(R (R Z5673 u38 38) u106 106),Z2328,Z2328⟩,⟨Z3194,Z6754,Z3194,Z3194⟩⟩,⟨⟨Z704,(R Z4436 u38 38),Z7459,Z704⟩,⟨(R u30 Z1513 30),(R Z5138 u36 36),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2538 113),(R Z5795 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z6883,Z3327,Z3327⟩⟩,⟨⟨(R Z964 u84 84),(R Z4670 u106 106),Z7793,(R Z964 u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5257 u84 84),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2791,(R Z6063 u70 70),Z2791,Z2791⟩,⟨Z3618,(R Z6993 u70 70),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z6999 u70 70),(R u1 Z5 1)⟩,⟨Z972,Z4692,Z7810,Z972⟩,⟨Z1871,(R Z5262 u84 84),Z1871,Z1871⟩,⟨(R Z2802 u86 86),(R Z6083 u70 70),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3829,Z7132,(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,Z4893,Z1262,Z1262⟩,⟨Z2138,(R Z5543 u36 36),Z2138,Z2138⟩,⟨(R Z3016 u106 106),Z6571,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z471,Z4136,Z7256,Z471⟩,⟨Z1390,(R (R Z5020 u36 36) u76 76),Z1390,Z1390⟩,⟨Z2339,Z5693,Z2339,Z2339⟩,⟨Z3208,Z6760,Z3208,Z3208⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4460,Z7573,(R (R Z721 u70 70) u94 94)⟩,⟨(R u30 (R u22 Z1518 22) 30),(R (R Z5148 u36 36) u38 38),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u49 Z2543 49),(R (R Z5801 u38 38) u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z6889 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R Z7029 u70 70),(R u65 Z29 65)⟩,⟨Z1063,(R Z4758 u36 36),(R Z7847 u116 116),Z1063⟩,⟨Z1919,(R (R Z5282 u38 38) u84 84),Z1919,Z1919⟩,⟨(R u127 Z2852 127),(R Z6159 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,Z7163,(R u65 Z238 65)⟩,⟨(R u30 Z1293 30),(R (R Z4924 u76 76) u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2154,Z5565,Z2154,Z2154⟩,⟨Z3068,Z6669,Z3068,Z3068⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4178,Z7289,(R (R Z511 u76 76) u106 106)⟩,⟨Z1408,(R Z5046 u76 76),Z1408,Z1408⟩,⟨(R Z2373 u38 38),Z5726,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3239 63),Z6791,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4518 u38 38),(R Z7649 u116 116),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5167,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z5831,Z2594,Z2594⟩,⟨Z3432,(R Z6911 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R Z7050 u116 116),(R u65 Z63 65)⟩,⟨(R u22 Z1095 22),(R Z4783 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u40 Z1980 40),(R Z5311 u84 84),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2932 49),Z6234,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4002,(R Z7185 u116 116),(R u79 Z344 79)⟩,⟨Z1316,(R (R Z4972 u76 76) u106 106),Z1316,Z1316⟩,⟨Z2235,Z5606,Z2235,Z2235⟩,⟨Z3107,(R Z6716 u70 70),Z3107,Z3107⟩⟩,⟨⟨Z587,(R Z4242 u84 84),Z7354,Z587⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5072 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2493 112),(R (R Z5758 u36 36) u38 38),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3264,Z6842,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4572 u36 36),(R Z7685 u116 116),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1757,(R Z5221 u84 84),Z1757,Z1757⟩,⟨(R Z2672 u36 36),Z5951,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3495,(R Z6931 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7095,(R u65 Z127 65)⟩,⟨(R u88 Z1216 88),(R (R Z4861 u36 36) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z5493 u106 106),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z2987,Z6474,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4084 u36 36) u76 76),Z7226,(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5002 u36 36) u76 76),Z1341,Z1341⟩,⟨Z2276,Z5638,Z2276,Z2276⟩,⟨(R u127 Z3151 127),Z6736,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4368,Z7421,(R u79 Z658 79)⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5116,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u113 Z2527 113),(R Z5778 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6870,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4616 u38 38),Z7759,(R (R Z913 u84 84) u86 86)⟩,⟨Z1808,(R Z5241 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z6030 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z6970 u70 70),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R (R Z7006 u70 70) u116 116),(R u1 Z12 1)⟩,⟨Z979,Z4726,(R Z7816 u116 116),Z979⟩,⟨(R Z1894 u38 38),(R Z5267 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R Z6094 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3847,Z7136,(R (R Z192 u76 76) u84 84)⟩,⟨Z1268,(R (R Z4904 u76 76) u84 84),Z1268,Z1268⟩,⟨Z2142,(R Z5549 u36 36),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z6595,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z480,Z4146,Z7267,Z480⟩,⟨Z1395,(R (R Z5024 u38 38) u76 76),Z1395,Z1395⟩,⟨(R Z2343 u111 111),(R (R Z5710 u36 36) u106 106),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3215,Z6764,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),(R Z4478 u38 38),Z7595,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5154 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z5808 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z6896 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R (R Z7035 u70 70) u116 116),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),Z4765,(R Z7852 u116 116),(R Z1071 u86 86)⟩,⟨Z1955,(R Z5291 u84 84),Z1955,Z1955⟩,⟨(R u40 Z2862 40),Z6186,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,Z7169,(R Z269 u38 38)⟩,⟨Z1297,(R (R (R Z4928 u38 38) u76 76) u84 84),Z1297,Z1297⟩,⟨Z2189,(R Z5570 u106 106),Z2189,Z2189⟩,⟨Z3085,Z6683,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z531 15),Z4188,Z7295,(R u15 Z531 15)⟩,⟨Z1412,(R Z5059 u84 84),Z1412,Z1412⟩,⟨(R u112 Z2378 112),(R Z5732 u106 106),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3247 63),(R Z6815 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4548,(R Z7657 u116 116),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5176 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z5840 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R Z6915 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7056,(R u65 Z70 65)⟩,⟨(R Z1151 u24 24),(R Z4817 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2019,(R Z5436 u106 106),Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6302,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4016 u38 38),Z7192,(R u40 Z357 40)⟩,⟨Z1323,(R Z4977 u76 76),Z1323,Z1323⟩,⟨(R Z2240 u111 111),(R Z5612 u36 36),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3116,(R Z6722 u70 70),Z3116,Z3116⟩⟩,⟨⟨Z591,(R Z4252 u84 84),Z7361,Z591⟩,⟨(R u30 Z1454 30),Z5103,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z5762 u36 36),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3269 63),Z6846,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4586 u36 36),Z7737,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u106 106),(R (R Z5226 u38 38) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2706 49),Z5963,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R Z6937 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7108,Z139⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4867 u36 36),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2104,(R Z5522 u36 36),Z2104,Z2104⟩,⟨Z2991,Z6539,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4096 u76 76) u106 106),Z7233,(R u65 Z434 65)⟩,⟨Z1369,(R Z5006 u76 76),Z1369,Z1369⟩,⟨Z2300,(R Z5654 u38 38),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z6745 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4388 u38 38),Z7429,Z671⟩,⟨(R u30 Z1506 30),Z5127,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2531 113),(R Z5786 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z6875 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z922,Z4628,(R Z7763 u116 116),Z922⟩,⟨Z1814,(R Z5247 u84 84),Z1814,Z1814⟩,⟨(R u22 Z2766 22),(R Z6038 u70 70),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3577,(R Z6976 u70 70),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7013 u70 70) u116 116),(R u65 Z21 65)⟩,⟨Z986,(R Z4733 u76 76),(R Z7837 u116 116),Z986⟩,⟨Z1900,(R (R Z5272 u36 36) u84 84),Z1900,Z1900⟩,⟨(R u127 Z2834 127),Z6103,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3859,Z7146,(R u1 Z200 1)⟩,⟨Z1283,(R Z4910 u76 76),Z1283,Z1283⟩,⟨Z2146,(R Z5553 u38 38),Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6615,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z485,(R Z4153 u38 38),Z7279,Z485⟩,⟨Z1400,(R Z5030 u76 76),Z1400,Z1400⟩,⟨Z2348,(R Z5716 u36 36),Z2348,Z2348⟩,⟨(R Z3225 u94 94),(R Z6776 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z737 15),Z4492,Z7621,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5158 u38 38) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z5817 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z6900 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,Z7040,(R u1 Z38 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z4771 u84 84),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R Z1971 u104 104),(R (R Z5297 u84 84) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u88 Z2889 88),Z6203,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7173,(R u15 Z320 15)⟩,⟨(R u30 Z1301 30),(R (R Z4936 u76 76) u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2217,Z5576,Z2217,Z2217⟩,⟨Z3092,Z6699,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),(R Z4212 u84 84),Z7330,(R u79 Z556 79)⟩,⟨Z1424,(R (R Z5063 u36 36) u84 84),Z1424,Z1424⟩,⟨(R u112 Z2389 112),Z5738,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 Z3252 127),Z6820,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4556 u36 36) u38 38),Z7665,(R u15 Z761 15)⟩,⟨Z1712,Z5191,Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z5851 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z6920 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R Z7065 u116 116),(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),Z4824,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5474 u38 38) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2956 113),(R Z6338 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4050 u76 76),Z7198,(R u40 Z371 40)⟩,⟨Z1330,(R (R Z4982 u38 38) u76 76),Z1330,Z1330⟩,⟨Z2246,(R Z5617 u38 38),Z2246,Z2246⟩,⟨(R Z3121 u116 116),(R Z6727 u70 70),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4326,Z7387,(R u15 Z634 15)⟩,⟨Z1492,Z5107,Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R (R Z5768 u36 36) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),Z6852,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4594 u38 38) u106 106),Z7744,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5230 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z5995,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3512,(R (R Z6943 u70 70) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z149,Z3799,Z7113,Z149⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4871 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,(R Z5533 u38 38),Z2121,Z2121⟩,⟨Z3002,Z6555,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),(R Z4116 u76 76),Z7237,(R u65 Z446 65)⟩,⟨Z1376,(R Z5011 u76 76),Z1376,Z1376⟩,⟨Z2319,(R (R Z5663 u36 36) u38 38),Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6749,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4418,Z7451,(R u30 Z690 30)⟩,⟨(R u30 Z1510 30),Z5135,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2535 113),(R Z5791 u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z6880,Z3324,Z3324⟩⟩,⟨⟨Z941,(R Z4652 u106 106),(R Z7767 u116 116),Z941⟩,⟨Z1848,(R Z5253 u84 84),Z1848,Z1848⟩,⟨Z2782,(R Z6051 u70 70),Z2782,Z2782⟩,⟨Z3615,(R Z6980 u70 70),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R (R Z7024 u70 70) u116 116),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),(R Z4750 u76 76),(R Z7841 u116 116),(R Z995 u24 24)⟩,⟨Z1911,(R (R Z5277 u38 38) u84 84),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6139,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z218,Z3863,Z7159,Z218⟩,⟨Z1288,(R Z4918 u76 76),Z1288,Z1288⟩,⟨Z2150,(R Z5558 u38 38),Z2150,Z2150⟩,⟨(R u127 Z3057 127),Z6655,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4160,(R Z7284 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5039 u76 76) u106 106),Z1404,Z1404⟩,⟨Z2367,(R Z5720 u38 38),Z2367,Z2367⟩,⟨(R Z3229 u94 94),Z6781,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4510,(R Z7630 u116 116),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z5163 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),Z5826,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3415,(R Z6905 u70 70),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7045,(R u1 Z42 1)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z4778 u84 84),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R Z1975 u70 70),(R Z5302 u84 84),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u49 Z2914 49),(R Z6222 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3980,Z7180,(R u79 Z335 79)⟩,⟨(R u30 Z1305 30),(R Z4968 u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2224,Z5586,Z2224,Z2224⟩,⟨Z3096,Z6711,Z3096,Z3096⟩⟩,⟨⟨Z576,(R Z4222 u84 84),Z7339,Z576⟩,⟨(R Z1442 u84 84),(R Z5067 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5753 u36 36) u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6825,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4563 u36 36) u106 106),(R Z7679 u116 116),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),(R (R Z5212 u36 36) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,Z5856,Z2665,Z2665⟩,⟨Z3467,(R Z6926 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,Z7072,(R u65 Z116 65)⟩,⟨(R u88 Z1165 88),(R Z4849 u36 36),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5488 u106 106),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z2977,(R Z6437 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4068 u76 76),Z7215,(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1337 u94 94),(R Z4991 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z5623 u38 38),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u63 Z3126 63),Z6731,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4344 u106 106),(R Z7395 u116 116),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z5112,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2519 49),(R (R Z5773 u36 36) u106 106),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6860 u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u22 Z877 22),(R Z4604 u38 38),Z7755,(R u22 Z877 22)⟩,⟨Z1797,(R Z5236 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2738 113),Z6015,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,(R Z6961 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3814,Z7117,(R Z164 u36 36)⟩,⟨Z1256,Z4877,Z1256,Z1256⟩,⟨(R Z2133 u106 106),Z5537,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),Z6562,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4124 u84 84),Z7252,(R u65 Z452 65)⟩,⟨Z1383,(R (R Z5015 u36 36) u76 76),Z1383,Z1383⟩,⟨Z2329,(R Z5678 u38 38),Z2329,Z2329⟩,⟨(R u30 Z3195 30),Z6755,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z710,Z4440,Z7481,Z710⟩,⟨(R u30 (R u22 Z1514 22) 30),(R Z5139 u38 38),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u113 Z2539 113),(R (R Z5796 u38 38) u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3328,(R Z6884 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R Z965 u84 84),(R Z4672 u106 106),(R Z7794 u116 116),(R Z965 u84 84)⟩,⟨(R Z1866 u104 104),(R (R Z5258 u36 36) u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2793,(R Z6067 u70 70),Z2793,Z2793⟩,⟨Z3619,(R Z6995 u70 70),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R Z7000 u70 70),(R u1 Z6 1)⟩,⟨Z973,Z4704,Z7811,Z973⟩,⟨Z1887,(R Z5263 u84 84),Z1887,Z1887⟩,⟨(R Z2803 u86 86),(R Z6087 u70 70),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z189 u76 76),Z3830,Z7133,(R Z189 u76 76)⟩,⟨Z1264,Z4897,Z1264,Z1264⟩,⟨Z2139,(R (R Z5544 u36 36) u106 106),Z2139,Z2139⟩,⟨(R Z3017 u106 106),Z6583,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z472,Z4138,Z7260,Z472⟩,⟨Z1392,(R (R Z5021 u38 38) u76 76),Z1392,Z1392⟩,⟨Z2340,Z5707,Z2340,Z2340⟩,⟨Z3209,(R Z6761 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4466,(R Z7575 u116 116),(R (R Z722 u70 70) u94 94)⟩,⟨(R u30 Z1519 30),(R Z5149 u36 36),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2544 49),(R Z5802 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3363,(R Z6891 u70 70),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7030 u70 70),(R u65 Z30 65)⟩,⟨Z1064,(R Z4759 u38 38),Z7848,Z1064⟩,⟨Z1920,(R (R Z5283 u38 38) u84 84),Z1920,Z1920⟩,⟨Z2855,Z6163,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7164 u116 116),(R u65 Z239 65)⟩,⟨(R u30 Z1294 30),(R (R Z4925 u76 76) u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2155,(R Z5566 u106 106),Z2155,Z2155⟩,⟨Z3071,Z6671,Z3071,Z3071⟩⟩,⟨⟨Z512,Z4180,(R Z7290 u116 116),Z512⟩,⟨Z1409,(R Z5054 u76 76),Z1409,Z1409⟩,⟨(R (R Z2374 u38 38) u48 48),Z5727,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3241 63),Z6792,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4520 u38 38),Z7650,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5169,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z5835,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3433,(R Z6912 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,Z7051,(R u65 Z64 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z4806 u106 106),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R u40 Z1984 40),(R Z5312 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2940 113),Z6255,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4010 u36 36),Z7186,(R u79 Z346 79)⟩,⟨Z1317,(R Z4973 u76 76),Z1317,Z1317⟩,⟨(R Z2236 u111 111),(R (R Z5608 u36 36) u38 38),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3109,(R Z6718 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z588,(R Z4246 u84 84),Z7356,Z588⟩,⟨Z1447,(R Z5093 u38 38),Z1447,Z1447⟩,⟨(R u112 Z2499 112),(R (R Z5759 u36 36) u38 38),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u63 Z3265 63),Z6843,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4578 u36 36),(R Z7686 u116 116),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1759 u106 106),(R Z5223 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2673 u36 36),(R Z5955 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3496,(R Z6933 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R Z7104 u116 116),(R u65 Z128 65)⟩,⟨(R u88 Z1217 88),(R Z4863 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,(R Z5512 u38 38),Z2083,Z2083⟩,⟨Z2988,(R Z6482 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4086 u38 38) u76 76),Z7228,(R u1 Z415 1)⟩,⟨Z1343,(R (R Z5003 u38 38) u76 76),Z1343,Z1343⟩,⟨(R u112 Z2285 112),Z5642,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3152 127),Z6738,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4374,Z7422,(R u79 Z659 79)⟩,⟨(R u30 Z1503 30),(R Z5118 u38 38),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2528 113),(R Z5780 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z6871 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z914 u84 84),(R Z4620 u38 38),(R Z7760 u116 116),(R Z914 u84 84)⟩,⟨Z1809,(R Z5244 u84 84),Z1809,Z1809⟩,⟨Z2753,(R Z6031 u70 70),Z2753,Z2753⟩,⟨Z3561,(R Z6972 u70 70),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7007 u70 70),(R u1 Z18 1)⟩,⟨Z980,Z4728,Z7817,Z980⟩,⟨(R Z1896 u38 38),(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6095 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3848,Z7139,(R (R Z193 u76 76) u84 84)⟩,⟨Z1274,(R Z4907 u76 76),Z1274,Z1274⟩,⟨Z2143,(R Z5550 u36 36),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z6599,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z482,Z4148,(R Z7269 u116 116),Z482⟩,⟨Z1397,(R (R Z5026 u38 38) u76 76),Z1397,Z1397⟩,⟨(R Z2344 u111 111),(R Z5712 u36 36),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3217,Z6766,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z731 15),(R Z4480 u38 38),Z7597,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5155 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z5809 u38 38),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R Z6897 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R Z7036 u70 70),Z35⟩,⟨(R Z1072 u86 86),Z4766,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1956,(R (R Z5292 u84 84) u106 106),Z1956,Z1956⟩,⟨(R u40 Z2865 40),Z6194,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z300,Z3880,(R Z7170 u116 116),Z300⟩,⟨Z1298,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1298,Z1298⟩,⟨Z2204,(R Z5571 u106 106),Z2204,Z2204⟩,⟨Z3086,Z6687,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4194 u84 84),(R Z7304 u116 116),(R u79 Z550 79)⟩,⟨Z1413,(R Z5060 u84 84),Z1413,Z1413⟩,⟨Z2382,(R Z5735 u106 106),Z2382,Z2382⟩,⟨(R u127 Z3248 127),Z6816,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4550,Z7658,(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z5842 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R Z6916 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,Z7058,(R u65 Z71 65)⟩,⟨(R Z1153 u24 24),(R Z4819 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2022,(R Z5457 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2952 113),Z6310,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4040,Z7193,(R u40 Z360 40)⟩,⟨Z1324,(R Z4978 u76 76),Z1324,Z1324⟩,⟨(R Z2241 u111 111),(R Z5614 u36 36),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3118 u116 116),(R Z6723 u70 70),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z618,Z4314,(R Z7367 u116 116),Z618⟩,⟨Z1467,Z5104,Z1467,Z1467⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z5763 u36 36),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3271 63),Z6847,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4588 u36 36),Z7739,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5227 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2707 49),Z5967,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,(R Z6940 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7109,Z141⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4868 u38 38),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2105,(R Z5523 u38 38),Z2105,Z2105⟩,⟨Z2992,Z6546,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),Z7234,(R u65 Z437 65)⟩,⟨Z1370,(R Z5007 u76 76),Z1370,Z1370⟩,⟨Z2313,(R Z5656 u106 106),Z2313,Z2313⟩,⟨(R u127 Z3163 127),Z6746,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4393 u106 106),(R Z7431 u116 116),(R u30 Z679 30)⟩,⟨(R u30 Z1507 30),(R Z5128 u36 36),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2532 113),(R Z5787 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,Z6876,Z3321,Z3321⟩⟩,⟨⟨Z925,Z4632,Z7764,Z925⟩,⟨Z1815,(R (R Z5248 u36 36) u84 84),Z1815,Z1815⟩,⟨(R u22 Z2768 22),(R Z6039 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3578,(R Z6977 u70 70),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7015 u70 70),(R u65 Z22 65)⟩,⟨Z990,(R (R Z4734 u76 76) u84 84),Z7838,Z990⟩,⟨Z1901,(R (R Z5274 u36 36) u84 84),Z1901,Z1901⟩,⟨(R u127 Z2837 127),Z6111,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,Z7150,(R u1 Z201 1)⟩,⟨Z1285,(R (R Z4911 u36 36) u76 76),Z1285,Z1285⟩,⟨Z2147,(R Z5554 u38 38),Z2147,Z2147⟩,⟨(R u127 Z3050 127),(R Z6619 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z491,(R Z4154 u38 38),(R Z7280 u116 116),Z491⟩,⟨Z1401,(R Z5031 u76 76),Z1401,Z1401⟩,⟨Z2354,(R Z5717 u38 38),Z2354,Z2354⟩,⟨(R Z3226 u94 94),Z6777,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),Z4496,Z7625,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5159 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5818 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z6901 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z7041,(R u1 Z39 1)⟩,⟨(R u22 Z1082 22),(R (R Z4774 u36 36) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5298 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u88 Z2900 88),Z6211,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,Z7176,(R u79 Z328 79)⟩,⟨Z1302,(R Z4955 u76 76),Z1302,Z1302⟩,⟨Z2218,Z5579,Z2218,Z2218⟩,⟨Z3093,(R Z6703 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4216 u36 36) u84 84),Z7333,(R u79 Z557 79)⟩,⟨Z1427,(R (R Z5064 u38 38) u84 84),Z1427,Z1427⟩,⟨(R u112 Z2390 112),Z5741,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3253 127),Z6821,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4558 u36 36),Z7673,(R u15 Z763 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5192,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2645 u116 116),(R Z5852 u106 106),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3463,(R Z6922 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7066,(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),Z4825,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5478 u38 38),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),Z6343,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4052 u76 76),(R Z7199 u116 116),(R Z374 u24 24)⟩,⟨Z1334,(R Z4986 u76 76),Z1334,Z1334⟩,⟨Z2252,(R (R Z5618 u38 38) u106 106),Z2252,Z2252⟩,⟨(R Z3122 u116 116),(R (R Z6728 u70 70) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z643,(R Z4332 u36 36),(R Z7389 u116 116),Z643⟩,⟨Z1493,(R Z5108 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R (R Z5769 u36 36) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6853 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4596 u38 38) u106 106),Z7746,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5232 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z5999,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3515,(R Z6944 u70 70),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z152,Z3810,Z7114,Z152⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4873 u38 38),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2122,Z5534,Z2122,Z2122⟩,⟨Z3004,(R Z6558 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z447 65),(R Z4118 u76 76),Z7248,(R u65 Z447 65)⟩,⟨Z1377,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1377,Z1377⟩,⟨Z2326,(R Z5669 u36 36),Z2326,Z2326⟩,⟨Z3175,Z6751,Z3175,Z3175⟩⟩,⟨⟨(R u30 Z691 30),Z4422,Z7452,(R u30 Z691 30)⟩,⟨(R u30 (R u22 Z1511 22) 30),Z5136,(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u113 Z2536 113),(R Z5793 u38 38),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z6881 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z960,(R Z4656 u106 106),Z7768,Z960⟩,⟨Z1853,(R Z5255 u84 84),Z1853,Z1853⟩,⟨Z2787,(R Z6054 u70 70),Z2787,Z2787⟩,⟨Z3616,(R Z6981 u70 70),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R Z7025 u70 70),(R u65 Z26 65)⟩,⟨(R Z996 u24 24),(R Z4751 u84 84),Z7842,(R Z996 u24 24)⟩,⟨Z1912,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6147,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R Z7160 u116 116),(R u65 Z232 65)⟩,⟨(R u30 Z1289 30),(R Z4919 u76 76),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2151,(R Z5559 u106 106),Z2151,Z2151⟩,⟨(R u127 Z3061 127),Z6659,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4164 u106 106),Z7285,(R (R Z508 u76 76) u106 106)⟩,⟨Z1405,(R (R Z5040 u76 76) u106 106),Z1405,Z1405⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z5722 u38 38),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3232 63),Z6783,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4512,Z7632,(R u79 Z744 79)⟩,⟨(R u88 Z1649 88),(R Z5164 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2576 113),Z5827,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3417,(R Z6907 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z7047,(R u1 Z43 1)⟩,⟨(R u22 Z1086 22),(R Z4779 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5304 u84 84),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u49 Z2917 49),(R Z6223 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3982 u84 84),Z7182,(R u79 Z340 79)⟩,⟨(R u30 Z1306 30),(R (R Z4969 u36 36) u76 76),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2225,(R Z5598 u36 36),Z2225,Z2225⟩,⟨Z3097,(R Z6713 u70 70),Z3097,Z3097⟩⟩,⟨⟨Z579,(R Z4224 u84 84),(R Z7340 u116 116),Z579⟩,⟨(R Z1443 u76 76),(R Z5068 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5754 u36 36) u38 38) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6826 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4564 u36 36) u106 106),Z7680,(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),(R (R Z5213 u38 38) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2668 u36 36),Z5883,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3488,(R Z6927 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R Z7079 u116 116),(R u65 Z117 65)⟩,⟨Z1168,(R Z4850 u38 38),Z1168,Z1168⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5489 u106 106),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z2978,Z6441,Z2978,Z2978⟩⟩,⟨⟨Z406,(R Z4074 u76 76),Z7217,Z406⟩,⟨Z1338,(R (R Z4992 u36 36) u76 76),Z1338,Z1338⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z5624 u38 38),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u63 Z3127 63),Z6732,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4358,(R Z7396 u116 116),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),Z5113,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2524 49),(R Z5774 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6861,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z888,(R Z4610 u38 38),(R Z7756 u116 116),Z888⟩,⟨Z1798,(R (R Z5237 u36 36) u84 84),Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R Z6019 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R Z6962 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3823,Z7128,(R Z165 u36 36)⟩,⟨Z1257,(R Z4884 u106 106),Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z5540,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3013,Z6563,Z3013,Z3013⟩⟩,⟨⟨Z455,Z4130,Z7253,Z455⟩,⟨Z1387,(R (R Z5016 u36 36) u76 76),Z1387,Z1387⟩,⟨Z2330,(R Z5679 u38 38),Z2330,Z2330⟩,⟨(R u30 Z3196 30),Z6756,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4444 u106 106),(R Z7483 u116 116),(R (R Z718 u70 70) u94 94)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R Z5141 u106 106),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2540 113),(R (R Z5797 u38 38) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z6885 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R Z966 u84 84),Z4676,Z7796,(R Z966 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5259 u38 38) u84 84),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2796,(R Z6071 u70 70),Z2796,Z2796⟩,⟨Z3620,(R Z6996 u70 70),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39186 ok39186)
