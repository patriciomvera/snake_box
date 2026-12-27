import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 1134992876326060056) (lf 4362346513) (lf 4362346513)) (node (lf 13893165199) (lf 9150422830154240180278) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 129749620613188) (lf 7718199347) (lf 7718199347))) (node (node (lf 109960827576454) (lf 3187075) (lf 109960827576454) (lf 109960827576454)) (node (lf 8781505959233624260750) (lf 16912449560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104575551798932480008470554) (lf 14631370842) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113643749955258445950812216) (lf 8560117987306438590472) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 131954482479144) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925142) (lf 9150512887853136592924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 9127583752) (lf 1990885) (lf 1990885)) (node (lf 909375) (lf 11945934898) (lf 909375) (lf 909375))) (node (node (lf 6107389979) (lf 819734300642705424) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 8264952088618760306734) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 1564732) (lf 16846266603) (lf 16846266603)) (node (lf 3375385) (lf 891813885987225656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 963865983540641816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512453668972421186) (lf 1008908577555349562) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724918087124272316468) (lf 1044946171204460618) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624500363) (lf 927848735286345744) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 85766202261532) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 1135043458961997944) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968632) (lf 127552744914956) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 12080021544) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258181) (lf 1044909887320743944) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 134152767569976) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 9297861653864642740240) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 1826904) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162407) (lf 127550328864828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 109963377033240) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134155184259220) (lf 9150666026733141884986) (lf 134155184259220) (lf 134155184259220)) (node (lf 139104664461493) (lf 129749620613208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 702640716170477700) (lf 117660831105048) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286613) (lf 8855247889082935050268) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101304989) (lf 131956428636256) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 134150351650836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 1638595) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67624059232299) (lf 524328) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040911047) (lf 14966489108) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 15838576708) (lf 17249018081) (lf 17249018081))) (node (node (lf 990878240020267148) (lf 109960826978320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489772093634) (lf 9150404814656219037748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 1099000915765919782) (lf 16175194319) (lf 16175194319)) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 1941645) (lf 136347495432216) (lf 1941645) (lf 1941645)) (node (lf 999917328870719638) (lf 1008919572671742016) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 101164197019656) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 1008913529384468508) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102548) (lf 1080949679992602652) (lf 134152768102548) (lf 134152768102548)) (node (lf 106390194929471084095537184) (lf 9298239994716249522262) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719069) (lf 108862791794726) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 981902377450422358) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 15033172008) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835915977) (lf 122605479329812) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326217) (lf 134155988795496) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 8265105194513416765456) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 1080973873812209716) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 101161445654584) (lf 132507192107241) (lf 132507192107241)) (lf 3408193)))) (node (node (node (node (lf 548869) (lf 3293515) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 4295295000) (lf 15100813469) (lf 15100813469)) (node (lf 16174932169) (lf 1080963973643763766) (lf 16174932169) (lf 16174932169)) (node (lf 16443662515) (lf 108858027212870) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 16107552912) (lf 1080981565829988376) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139091) (lf 16913072252) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 909801897425715208) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422773267) (lf 927848737299611694) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558581) (lf 9298167905236374257692) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 860288693024784392) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 127555295051826) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 9663873040) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 109962840244270) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 778308) (lf 16040943787) (lf 16040943787)) (node (lf 3490073) (lf 1044936275599523896) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 819754091852234776) (lf 127005875298439) (lf 127005875298439)) (node (lf 14698602707) (lf 13423296570) (lf 14698602707) (lf 14698602707)) (node (lf 16712114419) (lf 115455096979538) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887580933094851559428) (lf 107214463729688) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 981870486713860124) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057693) (lf 131955220676686) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 828739303156154380) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 1008908582051905594) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 837769590141796392) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906709733) (lf 9396019212) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 14093533244) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 1116971880478474256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 8265069182209072152622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 15570821224) (lf 139104396091621) (lf 139104396091621)) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 1116992771199516696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587207) (lf 117661166649408) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1062972122370768988) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 136350381572120) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136882) (lf 900822190524940316) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 138554572243056) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 801722103438393364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 14362894422) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 136347495432232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 13556711498) (lf 3195139) (lf 3195139))) (node (node (lf 778273) (lf 1134986279256588304) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 8264979113515059462196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 122606955561002) (lf 16040911023) (lf 16040911023)) (lf 3424565))) (node (node (node (lf 22541129293831) (lf 3539313) (lf 22541129293831) (lf 22541129293831)) (node (lf 61026049810447) (lf 117661166649368) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526963769431) (lf 1080981565829988416) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 115457848393736) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 98966985670696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 963880281889751068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 9150666047623862812768) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609606975724) (lf 120957419880486) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84626873552489231146975240) (lf 1117010368419266646) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738221977629) (lf 1008923970718318632) (lf 35738221977629) (lf 35738221977629)) (node (lf 136905372803273) (lf 1099000914557960212) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293453) (lf 828753595465138214) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 9150593946049359642640) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 119858847760436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177961) (lf 122608834625596) (lf 16175177961) (lf 16175177961)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 117653515862040) (lf 352291) (lf 352291)) (node (lf 16175079625) (lf 117659958689846) (lf 16175079625) (lf 16175079625)) (node (lf 16846315699) (lf 1062958370959122502) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 63225878437907) (lf 1080987063388209176) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139035) (lf 981902379933450326) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 6789068428839538032652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 12080021539) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 810743593928343592) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925315) (lf 122604673859592) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 12348588088) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 1116971880478343184) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 1080959575597252654) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 14966898758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490077) (lf 8560199078488010473528) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 12080021528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 119859250413626) (lf 14698569875) (lf 14698569875)) (node (lf 16443662517) (lf 1044950569250971730) (lf 16443662517) (lf 16443662517))) (node (node (lf 1206980094371930116) (lf 10939269144) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061901273685835922) (lf 783712101364776988) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567320846489067548) (lf 123159664394326) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980599019) (lf 97866467393556) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931263069331460) (lf 1116999922454822970) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136901614297269) (lf 1008906378532012072) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 76972189843468) (lf 1892455) (lf 1892455)) (node (lf 8658034753) (lf 15838576700) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 7896017190651223769104) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 9150548926545760272430) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 15838576735) (lf 1957999) (lf 1957999)) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 1008908577555300376) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 138551887888448) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 6124949611188743929864) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 8855274910680699322396) (lf 134702591025331) (lf 134702591025331)) (node (lf 778319) (lf 9150548944137946316878) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 81369766526996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 119860189937704) (lf 138001260044443) (lf 138001260044443)) (node (lf 62129454243881) (lf 122605479165972) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293443) (lf 14764703832) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 1117002668415320080) (lf 778255) (lf 778255)) (node (lf 15638012041) (lf 12080119860) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946281) (lf 1099000916034355242) (lf 62129856946281) (lf 62129856946281)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3309941) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 136352864600088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956297302) (lf 1080987063388209216) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528440295513) (lf 129751499767816) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1224996691971768328) (lf 327715) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 1135017067730141212) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 1826879) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 97867943788586) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054252200188107210760) (lf 1135026965952036954) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 532543) (lf 1135026961187029032) (lf 532543) (lf 532543)) (node (lf 1117020816129425608) (lf 14966669354) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457297) (lf 909820588183748650) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 819740897712504856) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 138550545711156) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 111057050353732) (lf 1974509) (lf 1974509)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 136347495235608) (lf 1466531) (lf 1466531)) (node (lf 131955221397648) (lf 109963645550650) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727329415221) (lf 111057050468426) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 1135039055815114776) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191345281055680184474) (lf 1117015866312949856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 9395732492) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 819754091852234792) (lf 66524279136297) (lf 66524279136297)) (node (lf 8929278100447367282850) (lf 945830694914506760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023647) (lf 12348751928) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 900805697044971536) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125514752004) (lf 927851486078681134) (lf 178125514752004) (lf 178125514752004)) (node (lf 13429788193594314408036) (lf 14093639762) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440927) (lf 8707854095871248138296) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 1116991671687872536) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443400341) (lf 138550948364346) (lf 16443400341) (lf 16443400341)) (node (lf 16712114405) (lf 1099000918718709842) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321394720901) (lf 1335320) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864371) (lf 810733699129049116) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980353243) (lf 123159932829786) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 115458653700116) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1597504) (lf 99516339626117) (lf 99516339626117)) (node (lf 16644513974) (lf 12482723880) (lf 16644513974) (lf 16644513974)) (node (lf 16040927463) (lf 76972190007308) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 14093533252) (lf 17249050873) (lf 17249050873))) (node (node (lf 720662262378037388) (lf 837748699823554576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007083520135) (lf 819754092523339828) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584210991) (lf 16376389748) (lf 7584210991) (lf 7584210991)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 524312) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164807) (lf 15033172032) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 666607515668217864) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 134152768102578) (lf 10469507100) (lf 134152768102578) (lf 134152768102578)) (node (lf 1827023) (lf 9150566962934502342742) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 97867675353126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 138551887888424) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196226605860044900) (lf 1004413777510744084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 127558113624156) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 123154966773776) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 1116991671687970868) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657386792662171752) (lf 1004418177570586674) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506491))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745419407) (lf 14630469656) (lf 11745419407) (lf 11745419407)) (node (lf 1549304248956297240) (lf 1135039055815114816) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 66528305946681) (lf 828737102253850632) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731940489) (lf 117658683621416) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 123155772080156) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 630578720997998600) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 11409227818) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 1135030264486920288) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 1117024657037197352) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 12348547128) (lf 7315742795) (lf 7315742795)) (node (lf 3195157) (lf 1098976173398392882) (lf 3195157) (lf 3195157))) (node (node (lf 6509830173) (lf 10469212184) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 9298167918430513791028) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 6376063044) (lf 1990771) (lf 1990771)) (lf 3162439))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 98959536488472) (lf 6509830161) (lf 6509830161)) (node (lf 16040714383) (lf 109963377115190) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 909835982755938374) (lf 16577896691) (lf 16577896691))) (node (node (lf 109960827576452) (lf 3219847) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433745) (lf 963883575726948376) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357961242) (lf 15034024032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643491687329514818043960) (lf 8707691939896383438856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 136350381572136) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9298086840443081441308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 14966390792) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 108863597101106) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 837748699420622864) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 819750793988456494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 778300) (lf 15906726091) (lf 15906726091)) (node (lf 3408153) (lf 945857082320977976) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 1008901980485435416) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470404365078690807826) (lf 1080966172667019322) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936101522781798452) (lf 1062960569982378058) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 109961632088092) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 117661569302606) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 6789149493632830849036) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 1008905279020367912) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852630117) (lf 1062924286098661384) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 557116) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 810727101253877776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834057990151) (lf 123156980039726) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091627) (lf 14765514844) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211559) (lf 134148203937852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 12214255640) (lf 1400875) (lf 1400875)) (node (lf 16376283284) (lf 9298239979323086733370) (lf 16376283284) (lf 16376283284)) (node (lf 16980549813) (lf 129757338239064) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 123156241842200) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 9297969746852769595420) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218653) (lf 136354475212896) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 747678906030800916) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 13825761358) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 117653516058664) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 747678908379611156) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281824) (lf 16375513156) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 990879889489035404) (lf 9664200720) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7896134315035445444742) (lf 837768491032854580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 1004400584847409194) (lf 16040943823) (lf 16040943823)) (lf 3326259))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15839084684) (lf 138546787123224) (lf 15839084684) (lf 15839084684)) (node (lf 1108007568553951382) (lf 1080977167783411776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 9127297032) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 1080953531236483100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1116978477548437532) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 9298276023513268551766) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 111061815083046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48929945329673) (lf 1008923975214694486) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064504349) (lf 16107044904) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803301) (lf 1004423673115541524) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 134156257230956) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 9150548910053085855760) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 1135017069340753972) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194349) (lf 1004418177973239864) (lf 16175194349) (lf 16175194349)) (lf 3440961)))) (node (node (node (node (lf 90119) (lf 3342667) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 13422100504) (lf 15100813457) (lf 15100813457)) (node (lf 13893181585) (lf 1116992771199598646) (lf 13893181585) (lf 13893181585)) (node (lf 16577880275) (lf 990900776048754758) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1117010363385823256) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 963883583377424462) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 1044909887320686600) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570256915) (lf 1008913530592428078) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813353) (lf 9150666010240467468316) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892547) (lf 828737104602660872) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 129754318340146) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 963849490866044944) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 11677466670) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1826884) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 1062950674377441336) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 837768490630152216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16309215443) (lf 1135017069743407162) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 122609640079442) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1206973497100812292) (lf 100066497314840) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273753084066) (lf 1008892084880736284) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1567320846489067610) (lf 136353267253326) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255332411) (lf 8117396131735627300876) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836931263069331474) (lf 1008913531397734458) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524816023593) (lf 100059853537320) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443580645) (lf 14966423564) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 720956) (lf 8658067521) (lf 8658067521))) (node (node (lf 86322065875085) (lf 810727102059282448) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 9150512897748741242926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980517101) (lf 15570108511) (lf 16980517101) (lf 16980517101)) (lf 3506473))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 12550791339) (lf 1135007169977434136) (lf 12550791339) (lf 12550791339)) (node (lf 65426915254355) (lf 123158724870208) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147507) (lf 1062977062656868447) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 136352529055768) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 102265050841116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 138555109113976) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 828743699323617300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 14631067738) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 138546787123240) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 828743701672427540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 127556905664586) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 13422952464) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 8855274923874838855732) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 1004413778987139114) (lf 16040714415) (lf 16040714415)) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 3178869) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142112669538808283150) (lf 119860189937688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53332287348761) (lf 1117010363385823296) (lf 53332287348761) (lf 53332287348761)) (node (lf 9150697582724241866934) (lf 9127526408) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 100066497314856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 1008916278163537948) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564941984) (lf 9298240000213807661152) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609606975708) (lf 127554489745446) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054144109948558278664) (lf 1135024766928781398) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311925) (lf 1080981565829988392) (lf 68723839311925) (lf 68723839311925)) (node (lf 9150666052579048063176) (lf 12819152934) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326221) (lf 828753596807315494) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 85764591550488) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 123157382692916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 111057050353724) (lf 16175177961) (lf 16175177961)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 119852807553048) (lf 417827) (lf 417827)) (node (lf 15101141137) (lf 123157516910646) (lf 15101141137) (lf 15101141137)) (node (lf 16309182643) (lf 1099000917913403462) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 1117015860944044056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410684874907) (lf 1008923977697722454) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 91268860657676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 11677319208) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925283) (lf 891787499385962504) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 108863999754296) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 6641530507245635469328) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 1116988373153087534) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 13557555274) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 990893079266000952) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3244381) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 963869282075574296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 123157785346106) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 1062964968028889170) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720907) (lf 13086752792) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 95667980976156) (lf 1482805) (lf 1482805)) (node (lf 15101305051) (lf 131955757547606) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 101165002326036) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626131) (lf 524323) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416630964) (lf 1116992771199516712) (lf 12416630964) (lf 12416630964)) (node (lf 7047274567) (lf 891789698409218060) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 16375513148) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682645) (lf 8264952072126085890064) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 9150593962542034059310) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211051) (lf 15839518828) (lf 7584211051) (lf 7584211051)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 1116994970222805016) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215151126) (lf 13825065024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 6789032397843495747592) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956875) (lf 837759151358033948) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573461) (lf 9150422815860589019164) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843423) (lf 8265123242996786741326) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419772) (lf 1098959680723976212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 16107462768) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 123158724870184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642341) (lf 891794096455729172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 15570108504) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 1135017066924834832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556839325832) (lf 927840484519837748) (lf 127556839325832) (lf 127556839325832)) (node (lf 70926084186217) (lf 97862910771250) (lf 70926084186217) (lf 70926084186217)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 138551887888408) (lf 11745452199) (lf 11745452199)) (node (lf 1549291054346977304) (lf 1117015860944044096) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 70926621122649) (lf 134149546344456) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 9731956877) (lf 1335336) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 113260167282716) (lf 135802102669479) (lf 135802102669479)) (node (lf 827459) (lf 122609640030271) (lf 827459) (lf 827459)) (node (lf 1056887) (lf 101166478721066) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107194376) (lf 1080987068958376032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516155) (lf 1080987063388209192) (lf 516155) (lf 516155)) (node (lf 1117024664621465800) (lf 12819251250) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490065) (lf 828760191998033970) (lf 3490065) (lf 3490065))) (node (node (lf 2214830105) (lf 837755296490422296) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 8265105214304626065460) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 122609103093828) (lf 17248952553) (lf 17248952553)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 138546786926616) (lf 1368103) (lf 1368103)) (node (lf 131956429406352) (lf 12482773050) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867061) (lf 122609103208522) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 89619861864464) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 1135043453861691416) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675162) (lf 1135030264822464608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 9395798028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 107214598045750) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 837768490630152232) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 74773166751752) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 120958627840056) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 85771570872336) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 1008916279371497518) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639371844329750628) (lf 14966997074) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3473695) (lf 9003002001051137835064) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 1135006070465789976) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482261) (lf 9150512904345811009594) (lf 16443482261) (lf 16443482261)) (node (lf 136905641205941) (lf 120952655151192) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731940485) (lf 548888) (lf 9731940485) (lf 9731940485)) (node (lf 33538661834773) (lf 900818891990007836) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832853149) (lf 131956025983066) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 9932832788) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 123156241842240) (lf 10537312389) (lf 10537312389)) (node (lf 16644513972) (lf 1008908577555300392) (lf 16644513972) (lf 16644513972)) (node (lf 16577798375) (lf 1044912086343999500) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 720964) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117288054694580748428) (lf 102264245534736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 900819993112264756) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 122606687060006) (lf 7449731119) (lf 7449731119)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 117653516058648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211661586583) (lf 16107044928) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 91268592222216) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 963877533110681628) (lf 13892706443) (lf 13892706443)) (node (lf 1098979476296319124) (lf 927827290380304412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 139105067245789) (lf 101166210285606) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870385950048390) (lf 16912769148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 13825065000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196222757368004648) (lf 945837291984273428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211529) (lf 129757136912476) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 131951059927056) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 1135006070465888308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723052) (lf 1004423675128807474) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3522875))) (node (node (node (lf 900799099506311300) (lf 3473785) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 15033171992) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1135043453861691456) (lf 1794139) (lf 1794139)) (node (lf 70926621024345) (lf 828737102790721544) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10805715085) (lf 119857706909736) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 131951865233436) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 666607518017028104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007679) (lf 127554758180906) (lf 1007679) (lf 1007679))) (node (node (lf 6107144219) (lf 702640708586242064) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 1135043453861691432) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 12819300408) (lf 7315742763) (lf 7315742763)) (node (lf 3277077) (lf 945853784188928050) (lf 3277077) (lf 3277077))) (node (node (lf 2214797329) (lf 1008892084880637976) (lf 2214797329) (lf 2214797329)) (node (lf 16040714443) (lf 9298239976024551850036) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 14965997636) (lf 7852679251) (lf 7852679251)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 6510092321) (lf 100059182333976) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 12214337590) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1004413780866187334) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 1974447) (lf 1117005965339246616) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357895706) (lf 16107765872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445145505848) (lf 74772696760328) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422724115) (lf 11678277678) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 8855419025868775440412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 747672311309844488) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 11946098738) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 79169132363792) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 837765192497971246) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 1826876) (lf 15906726059) (lf 15906726059)) (node (lf 3424537) (lf 101160975827000) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 1116988373152940056) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512451469747699730) (lf 1116994970222854202) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250566708) (lf 1062972121162809418) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1155085) (lf 89620666875928) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 10469310492) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 119860592590926) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 8560036924712169029644) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 1116999922186387510) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279119913) (lf 1080962874132037672) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315693637) (lf 666609717040283660) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 13288128572) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 79169132494864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 131953073193006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177963) (lf 14764728412) (lf 16175177963) (lf 16175177963)) (node (lf 3309863) (lf 1099005860212703292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 81373256810629) (lf 3539297) (lf 81373256810629) (lf 81373256810629)) (node (lf 10994736881380318601250) (lf 1008906378532012056) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16376365204) (lf 9298276008120105762874) (lf 16376365204) (lf 16376365204)) (node (lf 16443547829) (lf 1044956066809110620) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973579) (lf 123158389325848) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353181) (lf 138553498501216) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 6789203541226405904404) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 13826023502) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665770) (lf 123151745286184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577781959) (lf 1004396185324437524) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 120959567364166) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 963849490866372624) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 900822192135553076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 93464864194602) (lf 16040943791) (lf 16040943791)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1638424) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 1135020364117164096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 9127362568) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1116982328255512604) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 1134992876326354972) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450662432) (lf 8855446081551400173658) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139104664527069) (lf 115459861659686) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48932092846101) (lf 1008923977362178134) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860085) (lf 16643981352) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789388489) (lf 1044916484390510612) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195149) (lf 801731997163995174) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 9150566924451595370512) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 113261777895476) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194345) (lf 1044940129259290680) (lf 16175194345) (lf 16175194345)) (lf 3473729)))) (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 123156108116112) (lf 327704) (lf 123156108116112) (lf 123156108116112)) (node (lf 16175079631) (lf 1135007169977516086) (lf 16175079631) (lf 16175079631)) (node (lf 16577880243) (lf 1004423676470984774) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 32439284441139) (lf 1135024762163740696) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139083) (lf 981897981886939214) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 1062924286098604040) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570453523) (lf 819754099167117364) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 9298239962830412316700) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892515) (lf 105012487815176) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 134152364916786) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 981863889643962384) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 963865983540789294) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 13289119814) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 1098979471933276216) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 98960341893144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430134419) (lf 113262180548666) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 990907373118521426) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094371930122) (lf 107214597963800) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929043885775664726162) (lf 1116978477548240924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1567305453124927516) (lf 138552290541646) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836929063844724740) (lf 1080966176089964602) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 109963377033256) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443613413) (lf 76972189777932) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 14764703804) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230805) (lf 900818891184701456) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 9298086850338686091310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484325) (lf 15571083368) (lf 16980484325) (lf 16980484325)) (lf 3162411))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 102258876825624) (lf 11745452171) (lf 11745452171)) (node (lf 65426915254343) (lf 131954818023488) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 1099008066416705644) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301723147) (lf 89620666974236) (lf 5301723147) (lf 5301723147)) (node (lf 11363716799950966136852) (lf 7600896313666168111132) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 778331) (lf 8043744299713359953998) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 8117396136133673811988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659591) (lf 14631329882) (lf 5838659591) (lf 5838659591)) (node (lf 138001260109995) (lf 1638440) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908841) (lf 122605479100436) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 14093582418) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 963880281084444688) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 9297996781644673400884) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 1004418177033715754) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408183))) (node (node (node (lf 22541129293829) (lf 3228021) (lf 22541129293829) (lf 22541129293829)) (node (lf 11142328850567594852390) (lf 123158724870168) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526426882073) (lf 1135024762163740736) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 120955406614536) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 102265520603176) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 1080973872201596956) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 9298276029010826690656) (lf 843877) (lf 843877)) (node (lf 1153060609606910172) (lf 129753513033766) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210772) (lf 1008926174237950042) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311901) (lf 1117010363385823272) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117024664621465828) (lf 14966636582) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 8707755006783841157158) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 783712100156669976) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 131953475846196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 122609640030268) (lf 17248952557) (lf 17248952557)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 123151745089560) (lf 1368227) (lf 1368227)) (node (lf 131956429406408) (lf 136351656640566) (lf 131956429406408) (lf 131956429406408)) (node (lf 9224480056519836713138) (lf 945866978798223434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 107212047581200) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 1135030259721961496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 1117010368754810966) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 97865930522636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 927837185984806952) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 909801897895477256) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 111063023042616) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 6862891436130552741904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1135002771931004974) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 14966931530) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 1044936275599753272) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 1008905279020367896) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443482323) (lf 131953878499386) (lf 16443482323) (lf 16443482323)) (node (lf 16980582645) (lf 1062972121699680338) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731940491) (lf 13422059544) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286643) (lf 7600842270470639566876) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103322218715) (lf 136353804124246) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 9932603412) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 1335360) (lf 10537312403) (lf 10537312403)) (node (lf 136351858475188) (lf 1135007169977434152) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274535) (lf 945832893937762316) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 13288128580) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682637) (lf 9297969740255699828752) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023060679) (lf 9298167915131978907694) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 16376127604) (lf 7584211047) (lf 7584211047)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 1135009369000722456) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038939215052822) (lf 14362001472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 8559919828922833928200) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956871) (lf 89620667170844) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 9297996768450533867548) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827035) (lf 9298167932724164952142) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 1098959680724205588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 131954818023464) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129454227497) (lf 1004411578487455764) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326211) (lf 15838576728) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 117657408552976) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1008905279020466228) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 122607492431922) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391803))) (node (node (node (lf 9740061028098481635332) (lf 3375481) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452175) (lf 13825064984) (lf 11745452175) (lf 11745452175)) (node (lf 12691900407449987498008) (lf 1135030259721961536) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 66528306077785) (lf 6789149491433807593480) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187983) (lf 548904) (lf 1187983) (lf 1187983)) (node (lf 135802102669463) (lf 117658213859356) (lf 135802102669463) (lf 135802102669463)) (node (lf 876647) (lf 14965997631) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 11408998442) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 1117015863829921888) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 1117015860944044072) (lf 516151) (lf 516151)) (node (lf 1117024664621449416) (lf 11946156082) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522833) (lf 9002839868166017318962) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 85766202163224) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 8855401024664405458996) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 115455096930372) (lf 1974505) (lf 1974505)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 95661806960664) (lf 30239724216359) (lf 30239724216359)) (node (lf 131956429357200) (lf 927843783054721082) (lf 131956429357200) (lf 131956429357200)) (node (lf 13724936103172250681444) (lf 990902975072010314) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476885643) (lf 10939924496) (lf 11476885643) (lf 11476885643)) (node (lf 133602945179827) (lf 810733698323644444) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029609626) (lf 1117024662405972080) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 115458116829196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161240211) (lf 109963377926198) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 98960341893160) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 122604674023432) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 127555697705016) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 7895909104260166680592) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 1117002670428586030) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441600868458) (lf 1564760) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490079) (lf 8707908139066776682552) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019272) (lf 837769590141796376) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16376365266) (lf 9298086856935755857978) (lf 16376365266) (lf 16376365266)) (node (lf 16712114357) (lf 122610311200856) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537279629) (lf 1597464) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299827) (lf 98966515908636) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103053766813) (lf 136354072559706) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 127553281785876) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 136352529055808) (lf 12147990677) (lf 12147990677)) (node (lf 1531963) (lf 1135009369000722472) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 12819005460) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 14764703812) (lf 17249050849) (lf 17249050849))) (node (node (lf 990879889489084564) (lf 7896044212248988041232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393151111) (lf 100067638165556) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 91265841004582) (lf 16175194347) (lf 16175194347)) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 123151745286168) (lf 1400973) (lf 1400973)) (node (lf 135804116066455) (lf 16643981376) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 93467615510536) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 981891931620196380) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296319124) (lf 981870486714056732) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450695256) (lf 9298167937122211463254) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067180253) (lf 11140562982) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 48929945346069) (lf 16913031292) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738222026805) (lf 14362001448) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803303) (lf 1004418175557320724) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227913) (lf 134155183489116) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 136349106503696) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 13423247412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723048) (lf 1099000916571226162) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3350935))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452239) (lf 16107044888) (lf 16040452239) (lf 16040452239)) (node (lf 51133398278219) (lf 13826064462) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 7305739390291907379208) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187981) (lf 123158389325864) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 136349911810076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 1004384089891045384) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 101167015591986) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 79167521751056) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 900818893197967406) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 12348809272) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 1098976173398622258) (lf 3293461) (lf 3293461))) (node (node (lf 4362346521) (lf 1080949679992307736) (lf 4362346521) (lf 4362346521)) (node (lf 13893197967) (lf 837769590544482358) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 122610311200836) (lf 7852679219) (lf 7852679219)) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 102258474024984) (lf 10805813393) (lf 10805813393)) (node (lf 15101190345) (lf 1008906378532094006) (lf 15101190345) (lf 15101190345)) (node (lf 16443662547) (lf 945864779774967878) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 1974417) (lf 1008923970718318616) (lf 1974417) (lf 1974417)) (node (lf 121510733439179) (lf 16644636792) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 74772696825864) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570207763) (lf 13087653934) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 8855446047466539712540) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 828737102455177224) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 120958225186866) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 109960826650640) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 102266258800686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 1564740) (lf 16040943819) (lf 16040943819)) (node (lf 3473689) (lf 990893079265771576) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 127005338427527) (lf 1135002771930857496) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470512453668770955282) (lf 1135009369000771642) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 1099000918181838922) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559947) (lf 10939072536) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213598867) (lf 927827290380107804) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 123159127523406) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 828739301277106188) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 12483584058) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 1135006070465789992) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564549) (lf 12818939916) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 13556596796) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 9664004112) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 138550143057966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980484331) (lf 14967079004) (lf 16980484331) (lf 16980484331)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 1080963973643681816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 1638464) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 1062970465587028060) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1140973575) (lf 131954482479128) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299797) (lf 837755296893321244) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135030266232520860) (lf 136355548954736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732019293) (lf 801722101559345172) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910023) (lf 14362632278) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 131948912050216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 801722103908155412) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 1008885487811166224) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 102266661453876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 93464864260138) (lf 16040911055) (lf 16040911055)) (lf 3391797))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 113263120072728) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1008923970718318656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 111059801817096) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 1135014318951071772) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 13423050780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 9298239996915272777818) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 11140792358) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846089) (lf 1117010366271782998) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860061) (lf 16912449576) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835899593) (lf 1062930883168428052) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 828753594928267302) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 117659824472116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974511) (lf 6375899196) (lf 1974511) (lf 1974511)) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 319523) (lf 113254932480024) (lf 319523) (lf 319523)) (node (lf 15101190289) (lf 1008916279908368438) (lf 15101190289) (lf 15101190289)) (node (lf 16846315731) (lf 1044943972181205062) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 32439150206995) (lf 1008926169741606936) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510733373595) (lf 1117005970708299854) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283625) (lf 81373255860236) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659219) (lf 837768497676632116) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 9298275991627431346204) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 74773166587912) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 12348522552) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 1008885487810838544) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 1008901980485582894) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 13288333382) (lf 15772246187) (lf 15772246187)) (node (lf 3473693) (lf 101160975892536) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 109963242799128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309248211) (lf 117660227125306) (lf 16309248211) (lf 16309248211)) (node (lf 139104664576181) (lf 1004423677276291154) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1206980094170578948) (lf 107214866432024) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061900174174208146) (lf 1134992876326158364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12839492374438441861148) (lf 119861129461846) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599027) (lf 91269397528596) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 1116994973108994106) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279021593) (lf 12214255656) (lf 66524279021593) (lf 66524279021593)) (node (lf 134156258181349) (lf 105012756250636) (lf 134156258181349) (lf 134156258181349)) (node (lf 8658034785) (lf 15570108476) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230797) (lf 98965710602256) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 8265105211006091182126) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 15839256684) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 12482723864) (lf 15772016811) (lf 15772016811)) (node (lf 48934106488855) (lf 136352864600128) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 76974940848136) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 810737553593761820) (lf 5301723143) (lf 5301723143)) (node (lf 101716973740181) (lf 8264979100320919928860) (lf 101716973740181) (lf 101716973740181)) (node (lf 778327) (lf 8265105228598277226574) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 9002839851673342902292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 15033720928) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 117661166649384) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642343) (lf 81370236354580) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 129756465823826) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 1008916277358231568) (lf 188431) (lf 188431)) (node (lf 128106595147913) (lf 109963242897460) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 1004423674591936554) (lf 1974385) (lf 1974385)) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594852366) (lf 131954818023448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526963769369) (lf 1135026961187029056) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440393833) (lf 127552476479496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 10939269160) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 1117002669220626460) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 9298276037806919712880) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 134151559610406) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84628054252196339615170568) (lf 1008926176385433690) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570810909) (lf 1008926169741606952) (lf 68723570810909) (lf 68723570810909)) (node (lf 1080992019110461640) (lf 12819185706) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440913) (lf 8560118005998136262698) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627507527822) (lf 810733698323546136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 136351522422836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 108858027065412) (lf 17248952557) (lf 17248952557)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 131948911853592) (lf 1400995) (lf 1400995)) (node (lf 123159128375440) (lf 138550679928886) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007157) (lf 1004418179181199434) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 734172510832263184) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 1117024657037197336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 1080987069293920352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 101164465455116) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013723795) (lf 981883685752750132) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 1008901980485435432) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990819) (lf 1004413776705437704) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 115461069619256) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 702640711002193936) (lf 1286173) (lf 1286173)) (node (lf 178127595151426) (lf 13423198254) (lf 178127595151426) (lf 178127595151426)) (node (lf 68727060930661) (lf 14094426194) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408159) (lf 8560280143281303289912) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 1080962874132037656) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832787605) (lf 136351925076026) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028021) (lf 1098993770618060882) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537246859) (lf 286744) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579221) (lf 6862999529118679597084) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709890977949) (lf 138552827412566) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 9932668948) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 548928) (lf 12147925139) (lf 12147925139)) (node (lf 136351858475188) (lf 102258876825640) (lf 136351858475188) (lf 136351858475188)) (node (lf 6912794663) (lf 1004418175020449804) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 13556596804) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572181645) (lf 100065222246416) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 6863008549512073887796) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 16375513183) (lf 7584211023) (lf 7584211023)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 13422297112) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038389123694614) (lf 14630469696) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 81372987424776) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 10940022812) (lf 13892722831) (lf 13892722831)) (node (lf 101167217918100) (lf 109961632284700) (lf 101167217918100) (lf 101167217918100)) (node (lf 1827031) (lf 8265123247394833252438) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 93469628776486) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 16644333688) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 136352864600104) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642281) (lf 909808494965243924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 16375513176) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 119856431841296) (lf 1319063) (lf 1319063)) (node (lf 50033081278475) (lf 1080962874132135988) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 1004413779524010034) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440955))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452267) (lf 14362001432) (lf 16040452267) (lf 16040452267)) (node (lf 1549304248486510616) (lf 1117024657037197376) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66528306077753) (lf 6789167505832317108232) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940489) (lf 1597480) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 119857237147676) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 860264503768612872) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 11409063978) (lf 1056863) (lf 1056863))) (node (node (lf 1946378259) (lf 1117015865977405536) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 1135030259721961512) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 14966734898) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 97862440943666) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 109961631989784) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 8855446060660679245876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 122609640030276) (lf 2105585) (lf 2105585)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 11677319192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 981886979388473402) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 1004423676739420234) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624369291) (lf 13087408144) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 837755296490520604) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 1135039060915486832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 9395961868) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 109963242799144) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852597349) (lf 990866691188293640) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 129754720993336) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 9150287701274697891856) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 113261375242286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517284) (lf 778328) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522847) (lf 9003074058645175894072) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 1333122668064743462) (lf 100059853537304) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14765670548) (lf 9298167921729048674362) (lf 14765670548) (lf 14765670548)) (node (lf 16980549861) (lf 127550328922200) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537246853) (lf 117658683621400) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 8264952078723155656732) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980386013) (lf 138553095848026) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 129752305074196) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 1638563) (lf 12147925125) (lf 12147925125)) (node (lf 33539064487979) (lf 13422297128) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 9932890132) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 15570108484) (lf 17249018097) (lf 17249018097))) (node (node (lf 990879889489084556) (lf 9150422809263519252496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486173319) (lf 8264961099116549947444) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194343) (lf 1004413778718703654) (lf 16175194343) (lf 16175194343)) (lf 3227955))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 131948912050200) (lf 1941675) (lf 1941675)) (node (lf 1108007568553951430) (lf 16912449600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 97865662087176) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 1008895937198424092) (lf 13892706439) (lf 13892706439)) (node (lf 134152566751380) (lf 1008892084880932892) (lf 134152566751380) (lf 134152566751380)) (node (lf 12986944728738600517664) (lf 9150666042126304673878) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224719085) (lf 11140628518) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48930482233365) (lf 1008919579315667022) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738222026781) (lf 14630469672) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789404873) (lf 81370236518420) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260681) (lf 129757942218856) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 138548129792016) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 1008916279774150708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200706664) (lf 105015708975160) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375425))) (node (node (node (lf 109960357789828) (lf 3539321) (lf 109960357789828) (lf 109960357789828)) (node (lf 96218744414351) (lf 16643981336) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033349713947) (lf 14362935382) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950943288) (lf 828737104132898824) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187977) (lf 131952334995496) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 138548935098396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 12818907144) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 11945869362) (lf 909407) (lf 909407))) (node (node (lf 3959644171) (lf 810727101253746704) (lf 3959644171) (lf 3959644171)) (node (lf 11806208975238779568160) (lf 98967723868206) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 14966784056) (lf 16040960235) (lf 16040960235)) (node (lf 3326229) (lf 101159633649720) (lf 3326229) (lf 3326229))) (node (node (lf 6509830169) (lf 1116978477548142616) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 102266795671606) (lf 16040714439) (lf 16040714439)) (node (lf 8255332403) (lf 127550328922180) (lf 8255332403) (lf 8255332403)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p31347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154858c04100f142be383870f0dcd0e761c4803d025a41cc1ce50a196664282856c185016e06e2855c73b0b561ba2854c4d70cca0ed423250a794e201bc4e850a587a60fe41e450a386be294a605c3930b1e14621abc37906ad1ed63ee87b49667302c19483131665302e5a48317181542865248a190622298284fc01b004601e284ed095212d426e00f8078a133063c1ac509780aa08c284ac5470a861c82849c24b06a90a561098294a1231ad41ab4c3798ba2bf41af8c36a0371cec80d4a4194820c4452b508f917a0ca449c4ff9842a14fc11647b79ff21eda846c0c904e10d661bc8358a1170de435a8358a113061c0df50878b92171428c5085889211da841c21101120922840c3d307fe0f227dfc46d08d632625ecc52107392f067f8876294733efc51c8bd917720cb45e04bd986260c6c5ec4a399f7e28e45148315145941fe38787050d3d41f665d8cc90946330283dc7270da93f861c6857d1fc241da83cc03b073d41de108808f04910e7e292839e8e8f14942bd83890422022401d87468feb20dc3fa477d906e1df283ac32f0c4141ce3fb877f8fba1dfa838c5070a121b027e1c5491f8541be294853f207d41b638a87110e1e089418281e7050141ae2dc8377019209ba834c72b0705419e265873309c51bc605e80b70de201640174fe78a463f9a832c7bd0eed418e81f87390e4141861c884d909ae0f2282fc68d0d2a1c8282ec08f048d1ef644087bca0b73c4411a8edea0b33d042918f42a0af146431385aea0ab047c21942e786ea0b9a1cdc037073601c4829c75b0fdd408e1b89022a0a300dc1cd504f8722016c07083c8845f0854030827b045d41361758fc2a097025c1f4502f831206141f4502586e21ccc812902f20931f7c823c88f0f6d411641d904391121e32810c6512041410639984cb0b6e0fdc2ee8ff9101940fe35886af0a3140f610a822ea077025c1f54fc3842a3f0a81cc58b07d60f9c01386b70a3140de29586350ad940d629586930ad940ce35984bd0dd940c62dc85dca05f16e410e8270a05b025c1f6502b8d6e10bc24d50298996081481184e3204f1f9c420c843108140961ba8311204708141c3502186ea08742dc8271039e0ba280fc6ad03020d1a80ec3790d7a406e2de8720a033134c26084eaa02f13541bc86bf0e4140562b08696a02718d437541c38c26047c15641c1838207540e1500589f640142cf501186520c5c602500f8a6e013c1d5475b91061d6a806c3d100f9402e01f80f901811a8635a87208d3b1a84383869ca0131b242cf50078ff21fb21cbc389072d401642b8881108d400e2bc859a9fff0e241cf4ff58af6166a7f9c39b0b3e3fbe3f8885990e621627d6c6cb0c451eb67d687ac8e9f1d3c43786228e8f09243d687470fda0e7a7f6c66902b20c027f1c0ff00f9200e4018fad91021fb279bc0f900f53bde293803d073d2a9e334815908c51dee42e877a9013074c41688890f2d1fee40188810ec51ebe344868f0e411e860a5864f02e21a143c4884310f9020e359849a8103020c00980808b430e4c3d0459d8a7e0bc402e823089df1684277859c8f4f146c0a047a38af2167a3d0c58f01420faa3a9c6bd06a9001e00380050f4d146e088810f03dd00260048fdd006e3fba061c55b1fe61e82004cfed019201b406580e501863f74004851a8e9713642e58404801300dc01a8eb71b0e362c018800900063bdc2bd8feb0f5e1ecc3a587530f461fec4048ff51fd23b7c79a83910de2030404b83dd1e6d1bc60d581b1016e07bc0878fac8ddf1bbc38286f08a3700dc77b8feb0f5e1d2c3fd87a31e7e17d401a8eb71b0e362c01880090002146c7f18edf042a14fc2b783cb1e6a3cec1d384491e720e5408a8fad003a02dc04b822f20062a9a7d6c215018200bc0d58fac9fc717d401b800700023ffc10f8f350a623f8a28dc0371dee3fac3d6874710ae15ec28d500384f610127d6c1b11f59400602f802e9f7b08641698fbc8f4f17f414a47578eae1e9a7ffc009000e000429b821f07523ff63d287ff906e1ffa7fdc7030bba22347fcc88f10bd3fde44088028ff31d1c3fc4ff5800e000429a821e9fe722044274ff191021eb27f6cfdd006e3fb47f7c2611e813fb607280cb0192065c7ee80370062002400180c11dee025c2bd8feb1fc23cda402cfe510093fae00380030af6091a40cc74f10313fa600480011faf14cc1d448518e96214228dcf3f1e46146c7eb8fe78d96167a7f2c74b0ff53bde12e8ef69fc70f2c2b74fe187ba3f7e7e987b29fbb00dc74dc0331d353f6e401888110ad3f6639385dc9faf14ac7a14fd58bea15ba7e9c75310113f4644087a09f9f1efc3d8c8730f613f3641f877190ca1dc27e5c15302ae00ba7e4c15502a200ba7e3c6b30312126a7e2c0c901dd3f0e0308230870b0dc41c24fc1859e044c1564fbf9f7e3f04193830f147d3f067df8c0b061a29827dfc32106120c7c5244fbd822618241564fbb83ae077c0df4cb594fe330c2358cb49f7306140c483ec9f6b1c3438581ad036607ba7d9c1d903c206fa152c2150a120a941194fb19f623ecc7da8f329f6f1c34382825106b13ec67d882c3056a3c327dac2b91dfd3ece7878fb19e420af477e4faf80b23eb602e81ee87330e241cc4fab9f523eac0198e8e9f57395c7d4c0350072393a7d3c2050705) (ReplayFast.packedGroup 6 0x451688d85da8f271e4c445514383021ab41a45141895243ca89fc181090944f602a903ca1f743ec1ee513b8a7e40f289cc14b02e144de3958384a26b062424e51338b6e0fd2898c17b094e44be353848490531dfc414512da08e09ba895c1930d7e12722efc71708c917662ef86f50bb144a60fb91278e6a0e12892c7730fcd448e39b83848f7721043dd50f38e6e43ca890c0cb07e9447e43185dca23b1acc24e511b8fd221a288cc20b09d5445e8218782a22b082c5ec5113a2121392888c20909d5443e3c487e6a21b16dc2ee510b87ba44264208866a20f03fc04051058b7609c2881c0ef220342342ee478f81e21dc43c750ff90321fca86fc81521bd43f63538482a1f71b5c87cc85d107543de83390f59f9a03ba873d0e7070543ce1c290e78fce21041ee50dd8fea1e7286cc755107142de028805303dd42963a8879ca14314a42b6509d83a6212a849c0ed0bb642363ba8868a0df007403c50698a4e436282ec5292169415e30b8444a0a30ebc2325039819603ba814c1590cd22a9c2158305023e0aba3edc7db1089408608f8613055d406e36a85230dad1bc602186f0a02b0e4c85250138a5a415a7f9c3891fe5402610a90e69fc3085484e439b87120e6a7ebc31920411e8623687a09f8b148c8044fb786e240a27d3c37921b92f662698fb684af0df412b4893806e2f62448c6b12035223e0478fe0911b0ddc846488986fa424a443d0b72141220e10a906e91030dc4834439f87120e7a43cc38920a121ce2be905c90df0e2c7eb4865872640e2421c65b202920de39c90128527084c149438786e20e1a137c37704dd091610882448493084412442478422091a271c2011f890f7626584e2874b0e2c1d243ab87160eaa174c37505d108861078220843f083c10f427186ee09c2135c37704d50e361c683dc868b0dcc1a2426d86ee09b214bc213052d20c61b88fa687070dc41c1438186e20e021bfc37106fd1fae01e8398884b0e3c21243a787160e9a1d4c38b07510eb61c583ac88430e3c2104423871e108a240c4cd09011216266848487eb13441fa47998fd61e623f4c7eb0fd11f6e3f587da8fa31fac3e847758fd61dd20e9c84303a51e4642187909023210c40847dd908620c23b9c8430ee51e26421878880231f74008476b8fba1daa3b0c7dd0ec11f0e3ee87c28ea320dc3a84769906e1da240dc8371035218e4328862901f219440747b990ca1ee23e4c8790f91208643c882090bb2224443482d911220b23eac8890fa91f1e44487c69093223c4244755911e1d52415c88f1055207e447881e901b223c40647d3911e1f4a3e5c88f0f95213642e886e906b217441a482790ba209a419c87310651d9e4398766904b220c41248479102211a3a2c8810e89205644088148e07224c381484b91221c0a424c88d0e0513ee42484fa908f211c27d479f909a13ea3cec84b09f5074e3ce81d28f371e6c0e947998f3e074a3cac79903a51d563ca81d280231d5400847518ea200423a6c74d00211d263a480108e8b1d14008478d83f2132c271883b11121e340bc81a7110e1aa436a8839111e1f4c15f834786e60d1a1a4c3730691120e266848288a7133c2294457899e115a22ac4cf08a90fde26883f687b70e341ed43df871a0f7a1ecc38d07b1109e1c7842689c3132c27044dd8996137226fc4cb09bd431610290c4a17b0de485e408389aa020a84bc215212d302e10b8c0aa1230de4848504d8a924132833c20320cd43c639b9022a0ef15f483b502f872640ba825c393209541563099054a05b0e4c8164ef787123bda80cc2092031407e1b9901ea0770e4c81d500f8716403a815c4d520551d4e1bc87529f8f12f47e3428186fa0a02202c4d90809125e26a849687df0e4c1f743e987260fa21f3c39307cd3f0610c8fc085ff0dec17f430386f60c0a182c37b06090d6e1bc835a86ab0de41aa435386f20d4a118c215046108b610a822c8467085411942a984320aa2156c219055910ce1ca84328457085411543c787220f1a233c4d708cd119626b846488c7135c23142fd86f60bf2180c37b06010ac610c82b08557086415542af84320aba12dc21704b50f261c883c8878b0e441e243c187220f021e1c39107850fae1c983ea87db0e4c1f6445f89ae117a230c4d708c113ae26984ea893f135424f449b89aa126a24cc4d50931127626a849c9f730e4c7dc50cd87224332553c4d7154d070e10c81c29fdb0dec7f6459d842a1672877c04121360502876c52b0c8d43ae0b690e9907a1e1643c8784a1cf3f0c118853f07a508be2a4822e8f2f1e5c0e950e5807a3ffa871d0731ffd4386083839ca1bf21ac31047a990f21ea23e7c8790f9d43761258352a1b7061c0dc50d98c42435e7ff90d58fea21c2869c105073943463be88708b53168c2d48518a19f015403083d2a19b01842a483c8a197086435a86af0561432606e80d9005d431e285802320794316265873709c13ede25f84ea965b063c7db4a41a18a29045058313165929061948a40a18b295c6018317167d430e0fb835f218305e40d345718a5215c285fc1f9108a069c3c9c7eb0f2542f635a835484af095c1aa44e58996139285dc53f0ae116f62df85bd0a3142e641e887790f221da85bd0b72172282418a8a04a1730cb418d8b2aa16f0cbc18c832b147d42d629f856ca167)) (q (ReplayFast.packedGroup 6 0x1da4561502581a2409294dc37b067135ae083812c866b35ac9338334a53300dc67f52978a1e096a71bc10706f20dec92782b10c1238da94acd73249e365a949c0371ffe414c03952918f5a3ffa19ac3351b5214846c34335866a35aa947c5070b5d4a36170923f05b14a260868744a47f0de41bd923b82260ac219ad23b066a361c91f928586f6221c19c8d7aa47f19b491a8cff250a00dc6b9863d1ffe36d43f985fd247d49ae31e8698a4770cd46c3928d24d648d49448cff1a7a36741e98163145d2c6691d8b18a51b36a46da923717de19d46ce528b809601d2941c50f0c8d0cd66c382b3250635cc9438d7b066a0acc9418d73251234f415d8d80a51336749358d8d246a33fc02580371b5214cc7ff87ed08721fe46cb844907554a1e15a8d80866b0dec19a528586f20dec1be822b003e0ac4284822ca5070de41bd837d05560aa4284801f04654a0604a825aa4ff1fe43f68ffea4fb1fd47ff527b8b1e028412d51cba396156a93cd2731962047453b52778efa04ba1c6c57d071949d61598332a4e7111c65a846908da29ea938c3ab09ee10924f4c8190ff92786236846f13c1278e4f1899108d627a2936c70d06f61c6c936526f89a203440e9526d86720ccc31e8696a4d70dec1be92698a920184119526786f60df47fc52658ad21a5a931c583205947e604591f9015d498603d925f803a030292ec16700e9496e29983a4a4b3121c816525780ae0f1a92ac08f0afa0f7a929c08b015d49461b38c1aa49f0de41bd90d1823e184c15850758b0616ba18cc5fd020a0c6414a87c10f7a1df4435907502590c6618b8319025a4344310524d8c120aaa925c35f1799492642d80ae958702240574ab98af6420a55bcab9156e0d84561524780960eaa922c53d078d490e300810d084949060b2812ca47f21343104335a46e0cd291ec5f5051148ee91d8311062e28b291dca0306262c7291cc37b066548de386871b0d2d48d61bd837d2467015411552318b72176a229c46d08a548be1b986a9109148b69168bcf06c22f12916c36506d63062915c735229708048a5517b8c2245ea914c6a90dad473e316863f210d45fe2a691cf07a545a6068917e8fa3128c353872903f245a41b787d0a00307bc08c9000a44f07fc0b68785107a1392912c1930d7e126a911c7390c6a1a6a910c7410d35487e06980d5005d4876260921b8e82444290cd125070d485e0bc92158d520d1a909c6670609484639484a307b9467e101919ea41f080c27244538296193c22947d78f9e1f5a906c83d107e21dc43186850dfa1752671c46f08d6338a7dfc5b70bb5324e5368fbf192544362ab910ca4170564233520983fe05c264ad207192a11bc534520788d211ac53852058c9e1a02901c183037104762378cb48233047408c81eea40310a422f51ff950212a44fc51fd880a10528fdc3d10ae530460a4814b1821456e39781ff08de456a8fcc4a707bd47de1bc818703dd46560c38358854b0a948ca51d5a1aa18720a7c14f23a947d615991d91f611f563ea87e0a37b46f47ff5049a09209ba891c205224544fe356913ea3e7061c848518da08e1f7c1c34575909246322b9c57309fa15d28f8cfcd01d946760c3919ca3df092c1ac50938e66080c8495191a32203b28f6c203099603bc3b687710eaa20fc0ae84e48f1f10a423141a383ea1e3c0d150d9899611ac0a590d909c91e563ca878502d147ae2968646a3d3012411051e7824e07cc0d351e583f245a28e6d1cd034d478e66184a915f94786020807aa3bf203c41f51dd84360a2c18251db851a407a381c14f0e05476608982a8a1f3056423247d1a1f21b52381c4cf06e6195c14682e70fa21c0a5d5c0cb01922eaa87dc72921f5475e0c381bca3ab195c17351d3803e05028e8c18d03dd473e03280eea39b1e443ec478d89521e328e5c85109f51e761fb83f50a661e741ef51c988522a9a8e3c17d068d471605591c38ed61fda8e0c249009246fe3a887b2a37b156c42887eea3771af41298358a2fb0de48be51b9a16e01e28dbc7850fc60e1a8dac545078d46ce0918617083e110a8d8c189096e06fa8d7c73d222946b6410883ca357218c2ec51a9a24a43c28d3c279060546960fd806f01dd468e1c281a923431e443f3519f819603b2849c5b70196424a8cec24b211545960bc9164a337060c0c2802ea2cb0d9c8b251998bee40628cbc189037d465617b82aca32707bc17b8280a3231dc43cd518f84360c0a8c6c85f0bb5462e0c181350379462627290e902e5461e383870f0dd9216e3b5885aa30b1cf435a86eca30716ac81951818cc21c828bfc5bb07e945f635c835722f7183439051798b7609ba8bbcfb908093f4e3f3884109c91e767e9879ca2eb015c03d51738d7a0d628b8c4bf0dd92f6639e8bd8a2df03242dc9092a26f0db489b516d819203b28b5c717050145a6254872907b9459e41f88630ee220e482380c90b7240c4446823901dd45061b69140a2cb1aa41a451638e560e1436b916190ba1f823b2c0af0ab621443b2515f840a43ca8aed1130bb5456e27290e902e1451e39a9146a2b31e143b75157a08e1db28aac24f0b21454e7e48302a2a303441fb508da11a03b28a0c1f7228102ee35f849e816b02ec05a802ea24316dc890514f8192452a8a6c0430181452e1c2912501d945262dc9147a252) (ReplayFast.packedGroup 6 0x37246e58ddb021a18042128011108e1124023853120c238323dacdad08721e8c6e180890422079438987b51c2e386c6f9852100763ffc3f687f7102a201c27c880b1bf6375a405c4391c2e0e3c70d84d709b2043421280110892011c70283c3219a36fc02483cd1a2d201e40a8ff1071e02241088dc91b96375c0868601084a00444238449008e14c48308e048f6b15f46e68df708fa34bc40588070f6a20643df8dd51b92372a6e6c57d0a4200ec7ff87ed1fe23fdc6978dc91b9637646f6833f20ed372e304811305a60aba6e4c33d2105370e38981e51b92372c6e68dcf0a4200ec23e8fff0fda20543df8dc31bf7182408982d306b20aba3d1c43909a6135c26a825f1c4a1e8c6fd8df71be64b9c6fe47a39b4e0e2483c87f110b21fdc3b587ed1fee00ec6d6851d0f463652712c4d309ae13547128e491c8638d4973c47d195e32e42358a78a5cb068405752e38fee1dac05752e19586470c1cf52df89aa136482552dd807e03e403c43a9809e14dc1d44cd188de334208ec4d309ae047296dc1ff0e5e138496cd0b90d09047608e8cb0a5af052c0ff846b0e5243ac27047a1865e1e8296ac3cd24f91d3e3a787f2a5a72fac55e84a517d14b462878432a59f10ec37452cd89aa1364050858f07dd033e30482ae819b03340678744a2c3458436952cb89ae135495052c9894a29e2963c63506754b16389870b2587190c37552c189462a0295fc13d037945e60689178996f135c26a8caf094632da95ed2b307b941262398825904a1fba811c737204603442dd9048a14b041c2fd90a4a5771d9c3ae52b98e6a16dc10092b7a23e0e1a95ac73320ce4ace88485dc8e9b1d9c3a652b18e6a0e0288fd11f0fc94abe8b086d490ab21543fa8396a55b015402092ab81fe01e2953c11508652fce2368bf2a5430e5482a528789aa1364940c58307cd49f602b83c2a4c71cf42619110a4a31afc0c98358a4170db41b38a4c800f149c43588710f7a1fd40038ffea3d315e48d1c525254d278e39f869e8d431cec35049e193c2278a832c04f043d3eb629f8d8c9c6f09cc81e4d2f811634ba6d7c53d0789368e2c783ec9b2f022c055410b871e042c04387449b1b0bac1184d738a6a47a26b7c2eb055934f638787071a4f19043744c018cd2482a5e6c01d07d52ede128818f06a521fe39b83dc90db0d9c311481ba26e1d543ef47c183ee468a3dfc10d0c02109a38ac16300e91616007829689e71fa443f412d89e6361c693812d0b0a48e46bd45859b0235ec6b982b30e2a34f416a8db50a4e17f43df8d6f0b0a4a046d7857710d91efe6bd82d51b6a17f429382b31b021efc002810d1b2e1f0486b86228f831b3421b8da28f7f0cfc2fe82970f821efc3de881b0f6221ac31186cb0d9a36bc6d190771b26498c23d8487084e365a38ac7151ae51e7e14b87c30f3d1a06398868110fe27c63f4838693031cc41c34715820a0acc38a84f909e24abc9288d808e2b36041598105130235bc19f803d052e1f0c38a49818b0a4a046d785770a4a494238ac7f7073e4aba0edc3f9012e121c1f441a3958a30141af8bfe825b35cc19a82e51a4e1c540f181a309e214942938daf1b6a4a1c0ed8981025a34f421c8d97087604346d1849b052a498c3e08d93103611f4213412d820a00f40969065052926062c28d6f066a0b941bc837b065a26045fe41db8b0a35bc0ed8981867e36020edc37906f62edc31e8c00834735cc5e68d3d250e068c183870d06f61c6c0ed869b05b228e20edc33505ca1c340ed837b087210ec6cb8d9d09d618040868167052a33fc3e0881b084a11242358d8d079a303a0d1cd3d066a0b94183870d06f61c6c0d1810d1b2e10e46da8d9d0d3619e452441a39a7a0cd41728d2701fa38dc7d68d97006e180414a87c11036109c1bd8a2906f20dec09e8a3d147e26044f8818106be068a7d6c33505ca38dc6cb8601052a49f43e04e37866a0b9421c8db50bfa0a543de886b0c4219e46ce4bcd9ae6041401e82b72556438c09647578eae1fda279c37906f613cc6c38d27179a0acc7d68db505a618249508d3d056238dc00b80251a7a35ec01e90e3025e04b40cb8161018203e467f5251807a0de47ff87f70fe21dfc42c812f0b3e48fe1b692509f5b349c957924f1b2e13cc6938bcd0566361c958923f1a7a4ab47d68d80a5634abc28792811ade15ec9278d970bf60acc6c0886d8d96188c43688591fcd2f36927837906f60aa48ec82ab020618245e65277879615aa5e6cdb51b2e361c69e8d8124ee2f34957c2611b5d49de38a870d04c21ba25e6c03d06f20b1c3658fad179a2f6c438835f24ed4ab643887f51ded13ce27985271b0d13ce927837906f6361c6da860905620aac16981031b2e34f401e85210a4a13c42798335041e0de41bd860925420ac4155801f056636a46938daf1af616146b792ad0eee20542128427088e11ec9318d93011e1d14024804f19fe363429e83cf078d4ab609692ab82ca3672930c03f24c14aa600b802501814a9e7ff8fef0b354a9687f84249c6f040c71b52a3899e1092950c37906f6182416882aa9f5b17ec7d6528186f20df4940529f802e009494ec0fd01813cde01f8f368b0b0de41be8585250147e62bd8fc49a5f11f41ef47a38f4615e48fc4d0d86fa0a2267bccf7006e00cc6974cf79a1a00ec67b47698f66))) (q (q (ReplayFast.packedGroup 6 0x3f1a6e4c52110f1370e044857b048d37062938ffe9b7f121c1f64db38cd243e26cac5390a761c826b8c53f1c6d33ce25d8cf29adf19441734d1d8496494267ac3dd23be0fda679c42914d7062424d4a6980be0f0a533c1df03ae06ea4f3c57f0a5214624f2c05b03dd263675d82bb1e0925d6198822c92cf45ec15748c189b2035c0f748bf83fa05b245ac2150722152481f4893917e230428c486f83ee08040fe897a901319b49398cb108de29da1f9c46907e51f464b3846b12e90b2e14682ca8f7f170c28c47a3819247c483346fb8e6e3eda33dc0cb0b6e0fda30ec7390d2d120626a91d088ef18f434e43f38e5e48121ebc2bf1aed0e2e26b84d50c3901fe26b8af4809b36842a6804d002234ac1eb854d009a350421c8d591b1635b41d0807f0f460f4a03fcd411ab235b41c5807f1aee366c1f984490c0204349524451902a1092227c44924850fce4498d0287af153402680111a5601346a08d6d1f7a0bac6bf8d590a9a01346a084391ada3ef417592df1b421c64385869f1b3636543df847d023b10ec6d3404d809a3682066c2d1055901c608381051bb101360668d6d00e201540328d8b1ab2148401e8fff0fe6209c3fb877f0fda1fe407f84510892013423c867d023a366c6b883d7020636fc1ce411d9bc601e400b83d6809b362c01e8d590a423ffc3fb877f019a112408e844f08d2013208ec12902060f5c6cd404d9b163564290803d1ffe1fbc4288cd90ab21ccc06680710fda1fe46b684d503f204740e6804d10de0fcc0658477095212944f3863513c911de1ee8477107220ac240411d83f20194264811d07ba20e441f882b0ee203bc23b817b09061bec3aa447789aa263208ec123094210fc08e83d688a3356466c84d709aa0eac23b8473001a013433d812903f2114430ec4a5195d114626b83dd107e1dc4077898a87af135c26a83a38c0e10ca066cd6d00e2135c26a80cd0c0e10cc08ec0170f1503366d080711b16148401e8fff0fde214466c80cd08da15642e784d309b236ca066c0711b16134c26b8cb10a4200f47ff87ef10a2336423785590b9e048c21f80cd01f2134c0ee81e509aa047431a861c819b134c26c841a80e301c46d081631a0501c66ac83a10a9a0f4c6c58521007a3ffc3fb87610efe1fb46b6870b09a6135c38c84d509b229a45358a6714da22d46e087d100e2040c08381051c56376490386090d3e18f46b7407187460e2c2648129019a1d140fc817b07ae202467a8d1d1c5601c422880a723212026264844f089233cc40484808fa3134c53684d514d6135c534803d1ffe1fdc3bf8617086a181c2198e3d0206481c1ce81290c6a1f445394dc18246135c26a84a1094a10fc0948607020610ca43ac6090c8d207e40f88749ae30b446b84dbf9aee0aec6c24d718e26079430482eb055a0aac00f8d709b7700047ff4db381fe106a6b8c22b1ad309cc1ac4d6386be04ba6acc4d709b235625f9c3cd17e5358608392409abb015496e4d4da19a0f4a6a4c01f04611de63ad87789a8b3f443ac4ce784be0a0266cc4d709b235825f9c4d709b249f2400c761100128ce5198bf3146928ce234846f14651efe26b84d50cfa112466c47a381ee42ca3a3cd5d254235220a6c7a316190046008928700221efc6d68db30e8e4b346a2857b011214740a68d508e8f1efc6d98011259a35141c984d709aa339c6ae90551a9235443a3833f1a99339e3df841f087d1efe6d98011259a36b46b88d631b4e362c6738db9007615ec044851d1fe63ffc3a387ed0fee0cf440a876b1b9602bc6bb84a70f7e10e46cd4d63a59a35c42bd80890a3a362c0a6c03b1fe61b0c0a64cf1a1ba41e2673c38923f23fbc83c486d804a05023d1cce7094a33aa3c5c055255515f6089814089ef0d8c436414d89a61354263819701574b8c7ff401189ee35046d68011029a14740558d950af215f46dc8d8b1fe61b2c6c2457d89ee11fe21d8d40843f14d40248239043d05366d6870b09a6135c38c843b1c9a1a5c3d18e42802336b405580110a42362a055c03b1b15004627b8d411ac61fdc2be87ed1b161fcc42688151b5a1dac21d8389086e12842648d771b72366c6788d950426043430087bf011611fc0088425015e02ac063814d03ea1d546d0878b0cea069c15e86209ac73ffc6c5457d9b5a4b2c21d825f09ae13646c58db91b3636546b883890a4200ec2fd8fff042215f43f688471ac314d42998d599ada43346c84d2f840a1cdc1c38d17a04e431265ac0ff07a51e8e33a8cb48c3b06e426344f7814a07740f287a309ee358c0dd8d691b5a1c2c26987191ac21a5c33a861d100f2bf42528cc28c3b135465e44f79b161e8c6d38dad1b7213dc33a8da089ef13dc403407f8082015403f44f78a4213dc29a85331a2e00ec26b84d91ffe1fcc426861d0d9a36ec8668de89a2f135c26c8dc1219a384a403c03b0a420e2426b84d5100e389c7ff87ed1fee345c21e839520aa377410988470af215f4726825f1ba1345e26b84d509f217e469792a71c71201e01d85211ffe1fcc42688070879202e08982ae900f148426b84d5022a10cc2fc861d0d9a36123dad1090bb51e8e6d687a31ac635640458d510a4200ec7ff87f70ed602bc0d08d4c8f4736b421c87a31b86022410887b51c7a38bc70f8dfd071e15f4290803b1ffe1fb43fb8ff1102a) (ReplayFast.packedGroup 6 0x12c0248f6ca72f00f483453958a4a4162320c6410a5d4de62c485cca6574de499551298e664aca88fc735223e44a28efd1df22d14e4e39981ff22b94cd60fe832d269d4cae99a932a8d071cc43418386a72308140fe8a6c919708140fe88c2916722cc465534f8e6a0e1a633cc6708da2972459d34f065a22ca9c7c7350bb5481638887092409442688485d89fa73f4c878538d827a0b829c5c73322b94e26102873709ca409c89153878e6a175a9c2c1631d954e0e3848717270318dc34c537f8c6e1a6a9bec46f14c92bae575846f13ed4dee1c883d2a6f34cd40fe81f713f52b3e9bc836106da2b3a9bccc3f06be2c22622c11f08852c3e12591948daf1aa40bc86d6927b092c15090bc8f271a9c0bd84a709051b5e3c986d68fb747943ed91648863063421848cb927a232a569cb0f06c20db45694b0f961e0d7c62253778a5a21d26a2c72f08d235141f949c9932e2722999c71f0e3a162412d9333013207ba1a3cd6f03960d1a9bac4b90dcd4dce1b28c1a8d0713cc3414221809e08824dcc13d0381265e4ca899706ce26e29b8c1d709d54dbe25f86eaa6db15042e6536b86c60d945725369896e44d29a6c73126992ea606580c917514d9e01f80c0a6134c2462f499586c20db44ca52c38e221c2425f92c2a6cb07f40f98996a6c715fc2d74c1f8d4e307a56ec4a315b94d8610284e4a62f16b428c46d190ba1b42058c72f0c9e11a40584cf5896a1b9a4dac299262e0d5a1d6c04f075901ee01f807a93431ca467a499393420dac1b68992934326841b489b4a6bf0ef4031535da0422a9a3dfc7170f7e171a5d8c46b17612ebe237846d175d4d6e08a843ca6b340846e5843ea6af006401380c0a6ab0ecc031525f8026497a9a9c29d0c294d4609981b8a69f22cc18a88aca69b1c9463a493d927a0c4c492534b86c630629a4c25101454d1e39a8382a68b033c9a1d02108854cce04e9332a6832b7c610836718e94cfe2528c5699bf337c57f91e386c22b2a66fce4306be30e261ec35f1879336e8f18cca95230d845644a8999be336c5448a9099b711bc2368cda951311a454444318862127a99ec60905592b065608bd718460d8c570533b8e5e1cc4638533981aa018a99bc42d08c54cd610281f903fe27d2999c58904b54cc66d98c92a65f03540aa8062a64f13f49934f7585763dd2996cc7915c20d9c6114c959f1a3b2c15f8f7298df2b942528c6e992732546494687a5d21a1a56ac35d06d20dac56a532b94ba07cc56f5329803a096a989c60926254206840854107a54c9e27f85cca64b129c65c4ac1a64a2b041af8bcaa64b0da41ae8ad0a6470da41b58b0ca643161c1f5531f812602440f7531d80260054071531b8a9a0f4a98cc28b203d424614c9091262f077c1805315a5ce10f2989d2e7088543661ca90d8a62305649738304a61f050c182530d82f6074a985c4a317d14c262538c56a60f0c1c17f491b89720652459c8b30636246a982c6430dd14c0e10c8304a60320443f352ff8a7215ba97ec5090a1e173297dc31f17dd48163219204a5f348bc3ef52f786020bfc0aa903c8107077c04152f5875e117a979c04302814bc614c8356a5df085410c82fea17342e434152ed8a7215b28e6cddb06ce05e48e647bf875e4b622e3c5c70f7d4bae30b8442a5d30e541c8845ea5cf08641ca86130a314b8e14e8300a5bf0f2402f83048de7058c75746879f961192341c6870de61a0a96cc42b08bd4b362158aa6a54b038c0f750eb83fe052487552878d4e05ec36a87938f26069a1a2c6a9068949f625e91348e9b1d340575117a22e05a2875d0eb09bd49ce14c8feca4df056418252418e121c5c34b50bfa17e0f725b6c46b16d948d614c82dea42f075424d5207840e2302721c4a906da390a902c4c50dd547e625f84448eb70a6484881df06091d263ad8748a1cf1cdc87351f18c9e11528e8c73309c9137639984dca37b146c0ad51b18e3e1c7438b830523130d2c0f7516d8c8a14ba8a7c6cf0d963e6a362c6c510910eb629b83aca293041c212513982b20c0a832c53720c944de0fb836d1101349e41687e0838b049c0b441738e221c24693416f82e607140b7478d8e521e3266fcce9152e11ac66f50f9865e297a879c05d046143968108304a1bb2c7c505812715452dae50b8b7908da2daa86cc42d005d4316030903c9fe701747f94e3d96e638f45a350838ca2052484e507980aa014c18250618e5e07fc23784e4a0ab3fbc1cf47ff8f4a1ffc8074ff385e208c27f0c46d22713f1e1028e3c9f6f00d47324e4d815a470c1cb4e4982260ab2721d0c5204e20c271ec7371fa620c271cc4c1083538de08c843281634b6427240ad8162000c05643cf879e015c6d74e3587a202026a2d0b909c9175641f88630ba9087e08b82ac80e700dc024821f1a8a01ca717c2070371389e1fd903a9b1b140427e82eb1b1a007c15846f1842a1bc2712c52123790c6616283189c3f07fc8c44e1783fe4362709c5251fe50a9602e82a49c1b1cd48a44e058402453a3c6c3650f1937f691a8fe09bf714941cb49e78a72279a3d1c2030f4537ce29090e48d430de43504ded80763ffa6f4c37724dd378e100916c9bbb080c8794d73847235ca6edc367242d375e0fb91369ba308248d842578d7a095a6e7c38920f121ce108887290631cdc4184dcd89aa)) (q (ReplayFast.packedGroup 6 0x496c70454459c6610dc6b343db89a213341ed5443886e34d2a20c4371c5150fe7ff90ff287b17ec26684cf084112ae26684cb095550ee04b802ea873133426785fb28720e7a255c6c9095550e687f8420a86f20544115435904e1ff2a19c4d1099e2d345ad83af16b90f6626884cd0af20f62a18c16308e5496e26884cf24b550be413847287b7022c1ed542d899a133c0838422a35b012c1d3408d9fe20234124817d0e890f7e2bc83de88ab47448d68454a1cf0814873542b8c4e18cc2e34faf86f6197c39047a183f601bc3d04da38142368a460c45b1181158e030942a8abb158c2ae851884673ebc11949ad945e01bc4d6542b8a920f12a14c66508c9509e551806f13ed5096307860b0e41508e33087210c1e119aa10c53f0461507e0f981f51311507653289cb00de2d32301c6050c061c82a0dc32928331cd490c5417826a04ec8645415826604e4864510581a244127e9c7371fa5504e294856a9fa708147e954118cb6196428c510f8652443a98bc5a7262d48261009208a81f080406587350b6e440aa06c64f08da1a12a05c65d0d2d502625086faa80f15a44f15219840201bc904d21901dd443e0379209221e43c28f8c14b08da47c2a02d10f269d500e2b09402a41f1ccc90754038ace40faa00c7390dcd4ffe2db80cb220545d61e69174a7fb1bf42ee53fb865a43c29fcc02707d94fde313861ca7eb1974232470386121c0a9f9c5450e41176e06885daa7e336542b553e5a45a4f929f7c5b70b722e629f6c74109d54fae10a8280a7d308049e2516ba2d60c121d1c445074610fa9f3c20107094f96628835d1855176e2dc85db0f6e09c29f1d21901d94f862db93c4a7bf155c95c468386561a0a9eec1d903c202f471793510272487a1f3c58b07cd4f6e382870f0d354f6631a93d7898a1bba2b2c55f0aca40fa9aed35d1fd943960ac8db3154e431487253d58c861bba9e9c6370ddd4f4631a861ca28b158c2ae903e809b01346d641318e6a45141c0412b8262001409553c78a52141c2c0905f0ad92a7e1b08a9ea7870ca41888a44983b2b6c60e836718c94d065508b4b06ce2cda586c36116192b3e567934099cb1ccc3948c78960f339467584a7160d42665bb84a715550a9608b82a484a3094484c53958b264e529a6c72f26994d960fd9364a6771cb499d52d98cc24b628a8c5bb22a14dee01b8dc0a4fb1acc93e51398cd244e2862c5492189389e2c38e26a0030e44800479f84261e7a8c9c37d232542069bd9080a777190c1705129a25247429d4c5e127514e8e9d18cc6a70f4eec9e1938718b94f0e195832f14b14eae39784e0a74b3fbc1cb53a3998211bc53e539b900e32f29c3c32914fd1f469c387d111914e1e9c388c308da258a9c3c46f08d2224a9c1c7a90fc54c469888aa4a6db316c61a835f15f54c4659c835f16814c162c383e6a5c74c445535205813a0d2c08d8194927b24f48434b6996ea2da42368a148a7314e42e6510b875e36ca2a1c0ff0a85435e0ef849a906720cc3f850c7813e124c0ca50358a4e00f486b86248a870a1c2a14a9386562a4a2a1d2c30a851ed60fb914689bb1ccc3da84dc96d70d7c619471da78639b22a1c7110e124c145b5871d275240d420a85cb0a86431c72d45438b5a396c2e58717042a4ecc2a185c700ba4b8a81acb6b060e164c38887090b62190c37584a127564e8c81a8c4b2722451a81ac1ff16a92dae5b587110e124c122a1c543045939569c3934e98d311ac6344c6794b211ac62a4c07980e0c5c52e4b6d98120c5c52f4b6b85062db42bf8717273a14e45b54b6d8afe39525abcc6718e52d56399910b0bb51c7638887090e3a4c1250ccb3f16ae0cb4505471d8e3a40d49d4938316a928465b68a1908d228425b6c46f16d9451e9e3934ea06b15fc38e939b1cab16b4976828326d91c763888709260a1c7438b93a9273a39524f8d38f0e6a07f44f888689cab1c745aac5930b622d5271ec29921791c7638887090e3a14e481a86e90afe0a0c5b5c40b0b991c7e09f80448bab1ccc2ea83dc8e3b1c4438493050e2e4e74141857f0e3e1c4438e870908164e4c2e69095240a190c2c987110e121bac25083070b621c5c19c932b0eb636cc71e8b6b1caa2d1455593a5228d395637d8a0908de2d2271ece3d274a4e2c6978b469ca3395411b8e50a79f28345a08313165d4f3678f8e71046a3bb29e5cb410df62d829e4d3b91ce14e4e2a083ff0b992d565a98b5514164e7c9c95387a2364e1a9e2d3c7224d38f69e28e3ca78f446c9c7438d811e0e329e2d3c527162aaa9e2d38b228e2d12750c2351ddd3a4e75082391d254f0e7ac82391dd14f0611183389dd73bac19c53bf8a4e3d829decb5d08d628329ddca0d16ca0cb45a04ee39e9608e477153b99dda08e47af4ee18092012c770536d87a6102c9b653b785c23bae17582de9cb73bac7378e5b046e3982775d3b7047608d477553b79db608e478e53b58a4a14847af53b38a8640f29d8c03720d105ce2d6817280e708e403953af9e7e3b7c11c8e64a75b398c79782391db94eae53686fb14ad1a0e2ab8682a75314e49d3c5290add4e965a28aab06be2cea95ec73325794e8e62686fb192d4e86623832914c94df69be8c86a73f2d5c5a9846f14154e7631b861c9daf3bec11c8ed6a7371c2438b937ea7333aec0b08f189edb) (q (ReplayFast.packedGroup 6 0x2574266817b0e4a1a9c4a084110826255444f88a10196420a9bfc4bf005a008c014801b117a53948abc95108de2562425c02d004600a400d895108d622f2416c1fb00de455a3cbc46d1189112e26681d30f2e212c416844aa13f427c87fc02d004600a400d88bca13f11ac4a4508f89822362490c391072a300449041a783ee05ec0d350778d4e1cac36a4ad583ea47324b9c65f24411f563ea8dda92df0794390490b8cbe0bfa483c10d067e0a5c7e790769203061c1a948fd8be216ba47bd0ff15a9191e90e8646918f10eca364537918e03fc29b48c7a13e14da451c29905fe0bf438794a88a6f14dc4a048a18b7216dc48394e31289225639c937e8a6f525c45185370826101c1c883d30a9a231c44a92b91289225639a88a1112a16dc0fe92b6918f423c47b48a387220f4c2fa89548a6f525c1c883d30bea14dc4b989010e6e4d8442287e921e20ca4463453787220f4c2a6853711460a0ca4b88fd12161cd481888690fd223144afc1fd12130ca49a748a38a6e24e4451839107a617d414488fd29c6257c065941b118914de399853726c2525a29bc73307220f4c2a685f5107e218c2ee85b90b6e14dc2058283121114de20d94e3120d088629b822091cf1c3c3744483840603b2225c44b0905237646e896f11cd53c62ab8beea2071cb406585b70aae440aa77c2f3046153b67e69066a9d74f2438e86cf2759539e28a8503072a10fca73843c92df25bc4bc4971805a006c1ca843f087a18f40a0496f894a25c23d0c72d0aae1e82495c96f12560d9c94348dd91ba129c254896e91bb238425188dca9d30a6416c54e7827a191aa72c65d25d1525e01680230052006ca4b54e38b960e441c980e1080953860ef81d703791d2e070874aa4e70a64a42510f88d6443a925c5692895390e7218b60a1ff0db455b4ad5956e2b549254427a1fe109a786c33124e52fee5fd8ec1057a3ac25fdc2bb058e3c325e5cbcb17ae2fec1b090e6a9bf1b8c36e87209c872a947218b66a6930a6419d5257831e4d2287dc4a903f243ea595c5450cba495a186c31f061a2caaa6ec57f0b021c82952d31f25494b8e33492e2a3130bdc8c454db8dbe1b8c222532d8cbe488a621c7390d3d2c3631d852e95a34cb45868ad106da310a586c35f16194a0e27f928298d3297c6348c70a9b349bc08f8aa6a9af054ca5d409b8132026c2c853378cba4cda9dac7170e121a7a7a0d3b51e82147479f54d58c4e18cc28c54d394c60d9452654d186de309aa67caab155a11bc4f54b69885a110a508ca1116d153365b08a0d08de2d92a65c15308c553262a2865d079147166e7803b2389531e24384c6a98b131c2438442886310c426354c387220ed49668518a9833c7433a8f20a97f05641e44585867e161412454bd8dca51aaa5dc65d08c552e61258280a96f07e425283dca96b20ac0e68482a96751bca0550e3a1c604aa937c66924dd1da63b48ab8a3b7094c35e835a8faf0d9414691db0fae053a945c16725154976024925ca9135224866525d846a4972a17c3a107a5105e20b8287082912362c5848d07d91ff6a1787fc87fb026c1fe83e8a61b12341f34fdb8bea15ca1fac0cb03ee0dc4268934f25721f9c98687e510c61f9c40887730e6a08047df85b7019614741fa80ed0af2029c2cf8fdb07bd449689280ea958f0c4c8a341a982f20d9c0d44ab7956e2b549b58ac6a5cb022c97245e98a5217a42d754b1812e4a728c0c4d7230152be8bd82b0927b14042d7417382e624f2a56c4451b7e110a0e3c279207903c622e83c881d703ac0e380f0a7fb1cb43f187e510ee218c9fe8684a9570dd40a48798a953077c1ab47c18e5605ec25387c0a457032c91554a78cc60c0c182829d06755296024852125254426884906685930d9416454a384c206faa50c32b21e1455e10e80c90b7222348ab80eea93f18dc34e549d8cbe1a7a959c5b90e664acc907549b8a0e143c15792f6a9330b3c19d5497927224d401748bd917a22e401742418aae09028dbd1b725f629fa8dbc321065a28c20b7c16f03fa46daa4ac72b0e62332a993d32726c5524e2c183eca37b46f40f740a9a38602a29dfc521277d5246294948f0b5d43e619590f8952f2a5c1948c76a91f141c27f856ca91b1434282856ca917144c28285aea7d7085c9f55489954e3f0aa43cdb3218a44e2a42c65f0601520e14d82fca903466c0dc547f8072066c057547d86f20dec16782a8a8f707f4100898ea8f34c5c37448798af6167a3e2c21101121d121a3c4d309b203e420d430fa38a21e2164c30f051a1aa430d83470f8a0b221a3c7cb0fa60d1a813d20f204e4d3aa3bc189041212dc0de54758cba117aa39c411169951c62fa869ea8df18e43148518a8db081c05e81be831b06440c6543b807e50ea419c833095951ae29685aea8d31adc28c83e10939519e0c986bf06ad222e44587e90709519632e905089e713cc33f5455872614b4a2a418d831a00ba8d0c5c125fd0e0e8d08382a7f34fe428c546383c2127a05dc1930175385621b8e148d6f1adc35d8518a8c310a465c545f8a4e37b2a1fc527287d517629d86610a31516e13990c4a8b30a0c86254578b02160c24b54558b061462a29c429194951461308d28a89f00ec1ed88031ffd513626884cd099e132c66b83af19a5512e39f940aa8931d04a0554478ff2) (ReplayFast.packedGroup 6 0xc5410e88f284cf08140fc88d48057197c9e84019929e006410c821711fa42f4493817911ad006649a831507e603240138217003200ac44b828722c62582015c3f322461f7c39b84cb042a237c18a826704323d94134926f042e23f485e837704ca00ac2868019124e251c1a188490c92193c97b89570662050445c8913024e3b0a4b0c20512c20c528d5c8fd062a099410c850d0942461c37792f712ef190c96343f38996086410a926f11fa0c541bb8935040a448c3f187e710ee074c0a182fd060a0c1c383870f0cbe457c25086eb0c2e0fca4b0c8e30b724f121f9c94707e6255a46fc935042e23f44bb894312c20d7c466835d119e009c10b801911c6237c8b1c593253a098a46fc3150b72237c39b8205228e457418887d111a1258610b8ef492b7085c4bb88fc925f086410a90f129420c1c485892e9287086410b88fd217a249a49dc4a723cd01f63f288630fce1dcc18a8217271e01f46f14905899e13344b048cb81fe4eb2458c8cb127607fc45848fd91fa0c5413291ab05120c544ad8927126a458c44e872b128638143f380a50ee6241403284e2a3570a1c18a82650a0a144c10b82890b5e45be07e8262804300842fa93aca2c7256c1b08926a2af04f419d48ab86520c444554905842a085c13185eb275a23ca47ec21711fa098c10c821706a6061c0138019253923f6282851311f901f62c980a504c50086010801900f90c56482828306293b9e11a8ee6a22f155c2ee490d8c7a512a3e8c5170432141428982150a1a49bc48683310fa1243610c821524de145c28285130a1a242c3e848c992162322474c8e90622243288ac30704320b6431b8886a2030e8498d50ff8c6a1a7245ec7330b6e44048cf4315862a241445e841b050a2412494c0cb2411226e46f835f1251226644d889906be225a87ac1fd065222fa874c0cb12a14306100934ea13f18f4199487ba35621ea847c32b0aae22fa749ce931c9d421606594189adf487419d46478a2e1414323494b84024f824a1c36127cd0c564828283120a0c5414288bd08310c5644e8905062a4d5c4a588d71ade256c48288bd128616dc0fa821712b224d4493835f278a164c1314d6f920a22f44a180cb126a23cc6eb87e70ee6469445c4315917a130418a49798652486218ac315129710444a948bd81c2172c9f54315913a009c28983eb128613442db80cb062a22f49f58709222122f610c821524de251c0158021004e085c00c81e103ce0c14324870f0cbe4da41ad8957117a252c493872d029607ec1b986ad0302427218ac9430b6e1344104889d0432085410b891f12f20a040f084eb24c6486c391870512b6255c49a835b0ca2080418a838725f2249a4bcc709203101f6208807c92ef16ac131828726ad25c6354916292d71acc3754969894e41da4b2c1fb00de05a24aec1f3222e0a324acc219042e42f24aac5c50501254639892088fb3155c4a6462191261a7432f833289c307cc6ed84a90fb24734420816509c105ce00d8172800f17f400386208c3b006c31a870f280618724a6c205129316dc45f494584723b9a40fd40d103e47c24a0c1b71273025c8a649318cb6152a495cbdf0df62f3a1c0c72b255e0e02492c36b15fd248626383a2920f12a437d48e180361ae435e855c91bb0d9c5ed48db8be2098a462c86f06fd22fe39a92b6916714a42d748af83fa501445f48ad840645ba454c733244d224e39f926490371ce488a47cd8e724e023e3c7110dd51e5e1b8817b10351d2632f830289c31ca427046d18d6a42aa29bc25d2329145638786ea8a231d2403a450383fa4d3a233c71708cd0e5618a90f0872720549214391a1d24eaa165c20321e90a361b390c0805b07541ac40238da220ea00dc537005a006c1c88393072a008c2818c0125d21184a7287070e1e075c2758497087a10fc091828d0282190c16a88dd11663c6a146c3950046140c21f94e5027a539c28194e507220e5460080230a2a00b4156843d23e6185c51c8391072a140c23092e902861924a728c010a2224945f78931051a0b2c17345118a220e441ca850308c2050c600846f115a22a4457828d1ade0b2e3e687c705960d7449c451187220e54281846103ae008c974870709d61c3c016801b087a10fc28889790c86050437682611f75144601183950a060e4423081d725d21c1c27588c529ca25dc21e8c01087e3ef4091861707261c3c24b81df0d861c94a7388dd11c207cc1ab892a8a170c7437d45038046427c3cb89650a06498c90d94e68a07008c84f8797292e144428585030a2a224c016801b072a236c21e843f12e205044b4864305aa0cb44b5836d1e1d1e5e011879712e243fc23689588f2f008c483879724c6539a483d21d12a11f061b687c091b3180448348a186da457a44fd0850892043430094370849212e20a841d01af035c20247978f2e25da225c72b241100a639a85dc804700a442580228053008c0148411128100a64a084a10826101c87f814b098212fc259895d11b2255444f941f129a251439386a702f62284065844b06e224e2011c94929ca2484847802d004600a400d9157117924861c892e907260e5423081df0e1e127c0cb937f1242131aa0dc5b70ba9248601680230052006c45e892103e60e44974871707260e5423081e7080a077c387849f06ea53944ac894d128a))))) (q (q (q (ReplayFast.packedGroup 6 0x386c23e8e2aa10f277c25189d6a107315c2518c5ea0df2d9c2518b5ea0cb20dc93c50638296489a81fd2c114f140ce0ff83271a89409e26984d520273ff46628cb9094e2be27fecfcb15fe128c57b4fcb894a12a465f4fc989a61354693cd2717e13b5e26984d525a50f5e6a083d71b7137de024804b1ab137560258ed6871717ec2fe8df72596375203fc38b00fd2a465488ad693e7482c4f9836113e93d9600a906e8c7700fc8dc462b8c7618ac28c4cd1a5c62a168628db2950733445428469150533462358cd09daf11240b1810708e6208c3fc881524e116162fe85230d9615ec311886b1fe21ef42c24ec3a4a20ac24a1c94302a6118269ec52b0d2621d2693d30b17d519c63f288630e4e16e48a092310ce2177268bc763158533ce35384a7070124ee0bd893a99cb502c3828cf294671ccc2ee4953894e254a3b2c42908c119c62cb85b90406032439984cb06ee1f9c3ef88410ee6411c90783dd01de03b483582710d8e00cc11c80890a6a21243388764844305240a5822093cb017c4f249e78ace158428c496f83261afc978442f8c5a10bc21e496d920606ea4b4c8450fd24fea310c5690c41258e79982bf1dfd258606f802e92b7249c1298d3d0a31255e05f80b7119d020e214878f0972020a4a9c17b21fa349c89b4947840643da4a1c45f1b66198415649358a1a14fc29e8063005d24be25984eb03ae1e3a3ffc0ef01da012c019808b00ea4aec05742218ffe0882461c53f042a230a38ac0350e2915062a093f2925b3ff4832401b80365352493c01b262d248e00d94b2923f006ca37491d803650ea48cc01b28f1245e00d94688d6f006c35b4913803651720c6c01b0319243e00d9480920b006ca0b49038036466a47fc01b27b923f600d940291f7006c8a248f980365042479c01b282923be00d915291db006ca154565803615922aec01b0ab91efe00d87be8b8f006c2e348eb8036279a474c01b239d239600d921e91c7006c84340b5803602d22d4c01b0b5116f600d85bc8de3006c37848838036220a46fc01b20c5235600d901291a7006c81f48d180363f22467c01b1f9500be00d802e8a33006c28c48cd8cbe4392465ca3317dd232630784890865230e00d87af0b1a51ba460ced71cb922c631e924a915b23046d748ab80760e62453c3351b5208dc6bd48a583c625ba1a0c501068122761b689688fb30cac3ec40298b7200a244dc6b326e922661029026912f0cc493947d18e6e4d82078c54501e11bd6102947a8daf0544a4145758cb24fda289c73719c9130e089947c897b006c132831521910fce1ba9082872b0d9c36b434383f242fa1a0c509262504c6253928680fb0d749b5402783064d42010c0df26a9006600c802711fa0c5410b82870b56098c0528021113a24d439b8e04804300641438027042a253c01088f2803301f44a1801911fa0c541bb8219042a085c09880bd072a098c93e859307e623bc47f88eb11f616e439a926f0682133435688f90686240a1f9c131123e009c03e8019017a08541a0948d11950d0600c88fd0432085432f8305098a3eea098c315004e0854098821d1db904c600c807d017a085c131859305c6009c18a88ef11fe16e40988309068223a21a1c64f0ae9009e1a18019004e02f447e821704c6164c1438219217a0c54493893512a60d742dc91470682244a1cac01b11fa006428b85050a2614347dc93f9097a51b21a1c01911fa498c4584341803223f410c8215060e0b6437291151f760bf2013c8fd062a0ddc10b807d128622740648027068208041a184cd030216ac13180a52322229c10c82150292052c475926f11f10d0e01388fd00fa1cec00c918311f50d064778027804e24d2134c4c5230d009e10c8215004e0c1c194832b119222aa013c89d062a01f410b802721e21f9c3b98de3014a236a013c89d062a23f403e8217004e09a410e85ab04c602946f182010eda1dc482387e5111a1bd41c342699246104448e402780fa250c1ae889d003223f4013851306820824261840d07d649f41348175030206f409e8916868323f439d80190b5640cc134818112d909a610c821524de24141008315019223f41bb82170b56098c05282692322086410a926f12c6052c4614269862a032400c88fd06ee086410a84c3230e4c3c8c842678e6622b200cc31504ca00644ad8288803323f48d7801880fb0c541328288803324d44ad82690032086410b88fd217a0c5444d826700fa098c2c9834111c616e456388a486830d7c493407d803201f41af894280fb03f400c8219042e23f485e88d306ba233c18a895b11c616e444d80a504d22264130807d0f460e5425093d311c909a649a801911be086410b88fd217a0c541bb82151136132c133873704d20d0c46988d111c60d041ae85b9119e1f448e88839108a21243f48649260e43c21a1c219042e23f485e8019113609a439b8267062a0d7c1b48919125a243c2dc87d10686164c8ae43438432085c47e90bd00320d7c1b4890f0fa2226c131834309424f521a1c0a5062a24b410c82150f4634bc44c830701ee242c476948d1cb509a610b88fd0b56006410c90bd042a09a446988d1119a0d748d588cf0fa234bc183832b12162392134c21711fa16ac00c8219217a0d7c1b4891911da243c8d5892f0fa2345a00cc019123e09a410a8edc84d3) (ReplayFast.packedGroup 6 0x27925f9c011237118ee008863a91870044461454180221502545c0112549274e00894dc92cf0044a6f48df80224622448c0112379214600894ae903f0044a1148018022259a3f7c01127e11ef6008931e8f5f0044a1246038022180a119c01104651e9e00893c68eef00447d7472180223652350c0110d411c66008917a8e270044800470b802247da08cc01102311bc600891928ce700448be451b802242da27bc0111121135e008909489ab00446fe44d380221bc223fc01120bd11f600888de88a300443d7444f80224072224c0110f4d0e76008851a8717004439041ef802207ba1c1c1f706be0e0c86143478022509471b429791f21a6a03fc01113ca0f12038c0391d6501362908ffe802336840388e350716362c038807f1b4e1c4c6d68011009a10d421b8d411be61fbc428844f21560d1a026c39d071611246cd4011873a0e2c224807f1b4e01346a08011086e34da026cd8b073a0e2c22484511b5a01346dc8675052d114603f8da7086a366a227cd8b007a148466c8071009a01fc6d384d309aa0d1c26385cf032e156423690e2873b01c45f98d9087271fe43f68dce8717134c26b9279009a135c5f380710e161c6431e8e350d2d079628485010add0776607821d173501c603f8da703ca350421d8d031b4201c40268db903ba19e44e941e59a06368403f8da70246079421a92cb1a2236e20f2cd0300e236840b381e51b5a362c01a8123009a366c6b5810721c211f43bb84f11ab2114214bc1dd272d0796026807f1b4e362c29090e11b3610d49658db9100235da038cda11a0635fc23f829707160794227847f09ae01c454581631a8101c623f838b009a01fc6d38cfd1b7235046c5843505a2058c03841e59afe0a5c23f838b072611b4227804d00fe369c67e8db91a82362c21a82d100e301c46cd8d591ad60e743bb85210ff207921c9c47f0716134c26b8393150e058c2278d40872711bc23f838b009a01fc6d3844f19fa36e421a82d11b3635ac6bb83930eed113e16a8db88717013426984d711950a5e6bf847f009a134c26b88cb1afe34ac167812307160134269813d189235dc6c58d85021a00dc9bd90690a4e1fb43f986750ce61ef440a884d052e113c92184f7103e11a44fd4d5584e6098a695d2eb0c2e01fc6d3843725960b7a688cd771a82362c0b188008e8f14042b6438b809a135c26a84f10bf217f42fd8d110e8e058c695843302060e741c54d2b9a224baa3a3c4d709aa1d1a688c07f1b4e10dc1678dd8989301fc6d38d9b086e350223fc66d08fe1a4c0268db903ba274e9d88d8a88ff1c2c38c869708fe058c03f8da7086a36b40268d8b1b3611fc29090e0938331242358a56932b17d485a447d809a49743ac875f0ff21dec2648d6108fa35524c8d0b5060904be082812e9003149c68846ad938226544e944d9a2760a1485a43d7a542110a0f2c6ad1b59047640084c8809b07944c8811d1b5a01341eb84d709b2366c23f8da11b1600f42908fff0fda1fe426492d51b2126466818da1023a36b40f2804d047237dc03f8da70876350438a87610fee37246c5411d83ca047434983cf85660cea0f2cdb91b0a2644159807f1b4e0b1c6bb8d41022607940088d2b036e4bca0f2cd8b058e35044c88d77023a35a43f687f9079e35b429f82eb212e07926b4c527132235dc159807f1b4e4dec68180410afa06dc6f68d2a879f368481384d903ca0f3c2648d9083cb340c8138d8b058e35044c88d77023a0acc38981e51b424dec3f687f90d5a35b41758ff91ad24762813cd9b07af01fc6d3841f086a10dc1eb411d823a35fa4c8cd85057a0aec23f8db8931f1a4c19d447f80fe11fc6d3498b931e262c2348990a03f004c8e94d599b3611246ac411d860e407c08e8db90586361208ec07f0239354686782309a230afc8694cfd9a2200f401b8cfc9a23354401a8d10a03f35fc6a082c11b0935ae6cd8d6b1a813f9e0b2839c9c6b03fc71a49e9889213244f492429f930a1c0404ed79dae0c8c18e8a569daf282c18f8b3e9c3701040a04cb78a7e15ba1f7d2d107dd2aa63498fda9523128c5544807807a438a381c281051104be01e812f20e60e62356c4c908fa3642264c449201d0f5e26a84d707ae4a846cd447d89ae136429e847c83bb17ec2fe81dd1b3511f61e583c086e719b47ed41eb8c4613e47f341dda59635da0e9ca9115e101fe26a81d300fe386c0f587130e16128437681dd03ca528a03fc4a103a607ac1b987130e161bac30b86ed09aa136494090c909a607740f28837099211f40de807f1dae40cc40344c989ae135465790bf17d10dce38984d309ae41920f5c1d3094207740f284d51ffa32dc0de8123207e11ac0ff814b03d605b43c2883d0fa2420a0f5c4d503a640fc8648fc9063e420a0e9c4a10e26134c0ee81e503a630cc0f590270a6e06fa0f5c7130e160794845825f0dd9074e26990c917d607ac0e989d883d7134c26a8cb90d5a136465384d7196207ac38c8287050633045d18c5916c216dc068835d0e6a0c7438192b118261f7c82387d304e2477480f41d389a6136465380cb09aa32e40c0837321922fac26b8cb1099231645b0835d04020c741bf87e703a6052c53d50c9894207740f292c5257e409a85fc6170c6a40cc65e4e2ba67e2b6270dd2c913f10c9e8db8c5d14b20c9c5e8447d8872)) (q (ReplayFast.packedGroup 6 0x86617e830304322782477d2ef11dd006e839801b1b410a9e00c82a706b14366508868708c60edc86c542b823607ba9bad37516a6439c59f4b3d967a2b3a8dbc2a106a9365e8db8b668fb729ec5278a810fb627e242dcd9710b6400aa0aca590622290a9a0c01911c945865518b5906da2cfa66fcb2106d62d9a59eccdf28292a7e59e8a9e981b30345314b35966a286a59ed34106da0d7c59e4a9f955e2a7c550498d931a3caa440c72b22c2220230dc7250c3619fa0eec1dd16a50a9e12982a706ad2f0e24884c691bb23745e1407d80fa5342a12c8cf08c530ae1af8c2aa847081c25d81bea4fb16f493e541983fe2962601c01911f61a4c8554b89967e2e2410e8c02a55f23ec9575417813a096aa0acc1b15b20d9c62f5411887e04641d148c991921112a02cabb179e0db45f154038912110a011c72900460f72974d2e914c950061458ddaa30346041c553f99b3a4fe29fdc73b0dd9135610a870f13c213529fcc8f923e21b641c553f7813e0fa205ccd2b207902ce05980b9005d47660c491d8a7e707dc1c353f1a18a396a2d4c5750c6a4f44387865b0b524aba9f5c3291fa54f8638886eca7bb0bbc16f53c7826604e401749459cd625147a953ab80aa24c28ecc1e3114a061c8ec53a59cc608d476e53999e1e3cbc11d8e62a72f3c3c76e82371e5d244e38789128b3714949d2859aa72b416c73d538f843608b426bc33509ad4bae53492eaa70b299c09d9368a7031a9c1c051cf8a82473a975d0c524260f02542ca8524dd295e9758a57065629c27b4cf69047239ea9bfd0730ae14dd65ac8b5309522a8a9b5c019037e07040208902a6d3077c05188d0815300ec05488aaa6c30d640c58da706a94d5e1bd88d1005e07bc08d8304a6ab0b7c86d82b0981b2d2c18b8c0ca6a3411c99f4b31942a2d141898b30a693319c62c5271a4e22d12841c51b21054cfe10e9104a63f1294641481f903e50a428c48558a422152747c03d1d1d49ce0a99272a31319948c4531b846e3b7a721ce4316814c5e1bc81eea627006400d86e8a61f18d4a00530b873a0464221530786064d2418252ff91a20ce2771cee31ccd215642a8558a5f30cbc1948ae2a5e30edc01752db88de4b6a975c32f0652313a974c46b18fd4b8e1bd851913c21c6497b52d597d634bc5e8502396822d845ad9023162533461bd866919a216341c54a93952629725a7cb3f1fa62d4a505cb53141611ac5a752cb96c24e245a052c99ea608ec73552c59906322457384a92583320c8af8c46a57f28345b08b6512d22d0295dc1590cd20a6418248c99192110a95bc9f314014ac60318902a55f1cec3744cd58c220b625daccd522d22ed2599cc471fa6320a18dc31b16654a964f08300982f27841824bff9826305c5ff87db15894a1e2c58404a4fb164428c5273885a1182938ca0908d62d0a5d9c6bd0d72279a511ca23175e2eca932c72d0d0945ee29393951ec50d6e1ad86b922f548c68258590a43f025c2024d918c061ebc2214b059b220e2a0a6c14d0952128c58252198e2e1c2434d520b8a7a50a28c9c3790716113c8c951f78e3607a423249138b22244a8f9c137005d477638791dca3e323e434b4add89522b728efc17b0d4e0fca8eec59113c147664e986c08a97152c28c51d38c0647aa8e7c011078d4736695822aa37b081c0dd423389ae08ca8dcc9e107153f1e59f8fc716a51f3632f83310f9946de55287db16712cd61898b34a36b135c11851ab841a0ce417881ee9287070c4a14c6d98da31d28cdc58123271ae428c5181a302199428c519189522af2636ca6308d631b28c4c3b50a95460e20490cca2fb07fc4c2517b8d7a146260ac37d0a82413a18dcc15063630121e2c5410789278633386630a31262e4f0898aa2c71adc24ec18d0939457613283150b92171448f9240a28b162c1c54fa58d161a441c54c4b8e323f024e0c9c11895396600c88d321c5058672c816702c135b602f8d6c9f4302640714677a28a19dc7d286791f4119de33b867d1f45454e47c8698a28b3e347c486751f0944de871870f0f993a162a394ee9cb339640b28e8482c3058476851159cf24e147c250f784360cd438c82f913a61462871c63721bf1ce437450c98462240c46881eea18707840ec81bca17f1c3c3828698a16f06d40d781ee9dd73bac19d5095853e00ba841c15b03dd0a9e1538518a0e723e423e50658dbe180a82fc2c51e6503ee4f1869d0a5a23e2079c0fb01e607ba2b5c0cf055605442b546e791a61b9a819c54308f9409e051802ea03b094c2c850019e9215e47aa4faf822e056a2b5c749060614ec2b547fb8ff60e3271bd0df084937f646784609bef50d42384dd9904e11c26dcc91f052d36b61a582629b4f1c641564da18e1a1c6c34d4d9b8bca4bfa6cac6b709390d461a8825a9b231adc1a34d8b86f223841c54d85a04244ac9504d7f850e15ca0c7c18f1aef062c0174d6d88ba46d26b5c52920e93056189832d182935a68ef91e492d325a4830496392c63ad26acc3e10d76518c2024d418e0e13aa69bc4bd050134ae02e805903dd34469098151086507761be837b03ba0cd2681c8cf0276299a67ec09d03dd33660f789030891312632e869e981f0f342324a339466303c0b381631d65303e73081651cad28ce9cc8e6a93cb032c101877110c645fc51940118022) (ReplayFast.packedGroup 6 0x9d42a5c2730a9551f631b94f721c512367b2803f28fa03021fdc28908361d2c1fd848d1f49557e07f909b1c6a010416a90b3097a4904140555d84f60c12a99cc89188e0db45734c4f989e155c62653e59872317c1af8afe95e30dac1b48af098eb110ca8d84c7286e54ca1b2cc2106ca31d2916d22d27ca2f8a0cacd590329556e54f8ad10aae2b4a61acc3518b60d84664525580f2015484d84bd0d2600644718fa5050216349d5510fa4aa443aaacc03f1aba34daaabc731231a45e2aaacc5918660d846625553a9aa550c7da92b92a95529e6ae828921363d9400c803f04ba234425e94a711c60a02aa8c2890672006485992e12a9e093c4f0454b91c60a0412789e10a95553e84d8f650032010485982cf11a212f48b5554da57229d25f9c041036606b45f955419a4e5502841c119218e420aaa5cc5514b211b462e554982961e5aaa3cf4d0c023c12aa2c6970f5e279a84bc507212e2552aa1ccab194611b453a4c3d86da30f255ac5b90b6e2ad2492c92517a22af41b68bf093ab26244ec846b13a92fee167834092c72fec4b14925924a317c1b78ad8924b0da4492554194622f9c5f5846b25a9443e4d78bd114622f9c5f5910f164154fe5698ae2825f3a6477f8eb51e4604bc796553da9523d4aa9dd46b2a731d0c4e955378c8a146252dca5b08d22982906c1df241954d693c8b3d967a3caa245c4450916110aa99c429210554c6a86825aaa3718f422246bf887e11141d18d8520421afca8d51dd8e2e4772a97c2af25fa2002a15c0d12265045e08b942aa3134624469552d9d5e067c774552b8db2135c46a549d8e825272a94c33b06661d04a93c65f0d2d281635a8720861328141848a08864706241915525824e0d0a4d8d50d123d0c8e25d91bc861b0c8c186412f833a04ba4bfc9b312fe11ac4d84bf597ee28dc2358bf4aa470894498551da5a253caa8ad5152a3951764e9945caa432c747e98b22aa3f2f7c7e98bceaa3b28c41948bd0aa3749b4a8483fb07d52cce9748b32a5a3110c22294ad090e4b42240c37b11a212040f78183098d546699e8609262f046c08b93170555545e5f78b1f0aae2f82245c48b08654a1e8a283ec9f6b29f4659846d198d184ea5e86e52505171e22284bf127a53421f0c04100f20144029909b1c3642cc00c833324da197c83c83e10c7218a42e393ab250e3e921f0d3f50a5e490434b8931080a3ed421e861308660f849734a3f8e6a24a2098d36502610c2e191831d061628fa2c3c5870b1611fca4746998e721a62a8ac323063a2962a2ec63528d545162c39144a1b74a0ca354ed7840e436a5c6d45d1dae2e345e752fb865a4beaa89c77723692e865d0846b17454ba69748c82aa23045470d4c45822631129ded3bd16c1543e3c28964aa1b16342c48fa4aa1749043a0869d29ee1ddc1995509a4da3e92098c1270261541e262843ca9070dec32f89d2a51f13f4947481f8d22520a2efc5df103d541626089b8aa0716b48a95501961a47c2a7fd4fd116529c639c915293e3327453889f1189d538e3a08696a6431ce437551b986f646e2525c3290622292a35dc575124d0fae99083eb07d21aec7d252978e82106a87cc5a713c22de62a18966966b2cd4606434b86964a5c1584b47849e538a54bcb3916820d845b34a17952e285c5bc8b46952f43e454b54fd8a0e13fc2b753a1a7422d32315c62b24313a3e01d8e8ea9f731347e98c96a9f3061ca0b54f78e1e1c1434b54afa95e2bea93dcda328ce49eaa59d00707514f3ea5994e68e8f14243a351d996262d045b18a0d04222cba0f1c207038206e40f1896723b130661b68c1896132c249e753ab803201e49d58518a9eb0064a2a94f38e96106aa77cb4d190e155c6424b79865a2de250cca571431539e57d855715f94c1e3879306a9cb07d488154e3844a1462a6fcccb18ba0db457e54dd95f633241b68c5a927b143c49e54d59312277423689d4a137005c84d54d1888a110c2598432a96752bc2ab8ccb18ba254c65e54af9992316c4a98cbaa95330dc9b685572621528e93c8f18a9431cac49454979e023adc15d8f22a4ab2f9c0a58a309fbf21cc7ef9254a9071a2c4e9891ea903110c16f811f1d8610ca99bc29906a94b867b2804100f223bca4c9078a41b075c0dc414d89b605326c5c73f1b15418e23590628b0b0af42c2479783ee1e5a108c1fd0421243e00c890e89ab1c1c26a442f897210ba0b9c95902e546de01d92e08683143c1a04d598d7246da2e1c5c31ab1033630480cc9a7b0b4469e415382a64cda078c05f01e1443600c851889af086c26b430f806e0c3a3cbc4cd0f2d2b1e396920c842316e4563408d84220232872c72d2219237e1bd88de8f4f19a4872457f8afe1e9aa3ec1b5035e18eaa3dcb8b168208746024ba7974e2acc1b38b86854f038c9ab418b83160a9aa3cd251254150ee868825325cd49f600c927ca82b434422150118886111425d84329b2f365c5b04b09a022505255fcb0928760dac1b68abe9e0f0af47834b8d865228ba058cb8d01622e4aa31cc5f09522b62549ca9328c551be60c836718a14a96952821505f951a61968aa09c874e1c7214c7386560ca45124a9395260ca41978c72a8c72d145ba832d1429517676b8b1ea8772f541b78ade96132c2463a836917f150de263848b088550d624f84371b29))) (q (q (ReplayFast.packedGroup 6 0x1b347cc4a3d947a0ca418b8bfc947b29341888a3ca7170d34a53512d9072090c89653698cb64e2a6c5c73f0032362c400535f82ae4d7a38fc1e70e3e4da266accd51819487e048921ea80b06dc8a6535f81be4d7a496c92d075109ae1359404aa4700ec8d14cdf99be2d02a8ec1e726d1542e0ec8905037538ae7e98e2a8f7745e43dd906087cf465492883e69d8b0af41638ec4aa1304d40d58011005d2a4601b8e608b4b12a454840fb8bd6169407d4a8d951a2a542348a9aa2a329d48a88a1ea12b317462c846f14b10946128909506a954061288355053e0d6401781df03c2018a5a8d5010bea2d441429509270d540678c85f516a20a14a848ee72a020a1c649840d2a96550c64389cb283a43a2a84c73f276a41fc3bb938eaa032d442fa83d329eb0a1486254cba5524bcaa39c2b121a2532a5a8d47316a21cfc2fa93b520fe1ddca56c30b0d3951ce5a885f51e32396ca39873f0bea1a7c32e93bca56f12fc9ea4b5196a217d42088e5b169949f605f80b711dd48ee5b08b41154a2d7c25286fa96b31ef40604b518bea2cfe72d92be9547242c18447c196a22a8c59f87c116b1265e4cb89de96332c64060478d96422ce45528b670f1a2d82606c2d924760b8259ac13309a52c6604b82550b2118966d98624885710ac221430b8c7a0c26185830916312b4e00c837923261c3c93e871906a9298e56789f308de0fea4f9c9f3256e298c1af8a5487f72b4c1fd4a4b981a292c59a54a78b1a1b02534c2310501158e2b18a68a93712fc37753ab8c860c9a59ecb3d1e314e2e387865924f9096612c8280a6fb433460a8954a6e7037c89d533b8e42146263acc751e314b264f0830294d344e41e08a690a8a0c0a751c5cb1d453a969648f189d4703841404e51a2e6146211acea31ca208ec11a8ea4a307460c1e950f7844a43da970d37d1905495603789d88cd70e2c2a0866aa3e7278417f51e9a5ee3fe28acc5fb27613e7629085251f39440e295856ca1e7279c2c4858d08a142c66d98f7a9d473ab472982391d45425e871870f1129420e0f082809bb301bc0fd910299db1fcc33a8dd899bb33b42368cdc8c4b43cc232461f8c4a13c430f4bb981d645644b247798ef204aa514c13f23e5280e2519211128e20e40e6882b21f90c365f78b2308de280a184c30d06110c2e1858bb9145a0c445144bb986520c5c5dc50799a5644ea800d13b003e526a7bdcfc321e64fd27a5c0690e89151e5538fc308be11842a390f29e03197c4f14ee7a90e08ac862822d02ae50a2674c5b92715339e29e856e98eb3b9c7354c3982360d6259ecf2b05863d5a586c117055d2bc6928902c8883369c0e181130881215642882b10a024d8a3dcca9f15a2556c2ab83fa8d7f4d3c1c3933b19d118569b98c5e8b372f241b08bf88a970d741b58c388a37131c222448d97660d521fdd53f184a0d9c63d426b95e231441b78ad684af04140838f7a81c7038c1bd8333067218f4071837b067203fc38d837d0102224c14440e381fe02041e680191c6a038c19c833b04d618c432283fb08220a24a53956107f6038c19d826b01fe0ce432280810822529ca828289080e190c16883cd1b6638d418380650b5e095c246953d1e551236aa1954b1f6a28fca6a43fb81c60cec13586430c8a18c416880ff01020f3419c8db307c20fec2e784090a96168424692792002146a2a5c0ff01020f346d9801904c600fc03c907913c215dc246851ba4f2166c7aa448da4f23cea1fdc0ff01020f3400c8e350512106ca53854a87c317c494794f5051109ae071833b01fe02041e683391b663d9400c8e35060e09ac85992e1027a553c38784110be242ac8a6916d04c62784129953484d7038c19d80ff01020f3419c8db3213609aca68834105bd09ae07f8081079a038c19c8db32136232419d8f6504d6179c2fb93dd071509aea8e828881c703fc04083cd2136006471a80e30e82104490e828922ba09ac345863d28ba0ccc70d952307c226c4131426b81fe020420882890e82426c00c8e352a16502c34b865929a2557c12f824f2a01038e07f8081079a426c71a80e30d161a4431e86290c720ccc13580412162495483c8289019e179c22793aa87d73ce476f8f0113d23cd2135c0e30d1618f419983e11c6a03fc0408f6521360f346d9826b0512179ca84840907d617c42e786390c6a18a4348866d00320c1c13189b12a1a54c429893ab202e0d340189541292e21547a591e91ebd0f8607f8081079a36cc84d8f651c6a00fc24680790d7e41e2135c63d066618e400c828522ba548c1fd95090d6e0e8a071c0ff01020f3484d8f651c6a490407183330c4236cc144841b2a3a03848598ce707c1038e71a80ff010253dc1e68f6500320c1c19880e3024642c409e914d00a608349fa851b051217c42fb90ab04c654041218253167a03fc040828908124cac03290230fb62ffc4ea8149174205a4064821d04d61ee43c3451b81fe42c402882cf00820cc471a808129ee49041e68019050a557c444841b04be093c3a58b0d11f24eac841861481c738d407f808129ee49041e6909b1eca425c14484090bee512c8558d91091640441068c750a36038a84bc0ff050a106ca8e80e10e96197490094ad1b46425aaa8c5a104c5152e070854b04c5553e19d833901fe38d414495512a9e097c297556184c6) (ReplayFast.packedGroup 6 0xc44928f23277e3ffc3f6838d9fee0e3217ac13d05e9125606d8404822b0ce419d837b092a045420e80f502020a0c058928f2142105449e80e3003209842c983070c1e04f471780451206182c09e837b261640449db935e8c1f131c8e48c93058a27c47a9855729f5125605881150676098424a460b85a254ec54282f32afd12564dc905488b324949d641e3953612a44ff411588b202c408a949108160a0c071826107a60cec19c90c5264e52440f18435154e55fa0f1c93d0e86125409e93dd03c51256a4884c7239255fa22cc0b1022a524449e828301c612548f582d107a6431422c4495822a02c4a4880e305060f4c22290c506760b3c22cc33924de55fa08ac0b12922045217ac02726a9077650d8a130946285206dc0db12c1045607183d30162097c3a1828906fa045464e90cf045e3f0c82682791d0a54ec1c5833b05be55c45e191aa822b0a241be80b10e86045429681dd0e1e54ea0eec28906fa038c1e9801904be327486791b91d0a274a08ac28901c60f4c12f843d088a04540ee871105ea34dc09f833a85eb183c08a828906fa006412f82610a9209e47f9841b075e10cc24a902703de04ec10641dd85120df4058874301c60f4c12f81dd0e2e182c22c866b182a0bbc17982f522d5077607183d305120df4058874307160ffc20d40b1803216b42d380b10c6a1ce40ee84bf26de111435a86af23e23ba4405955a8b9b0064a36813b1205077605885cd082a1074141810101ea431c2d385ad01c609841f880190e7218d48f891a119ce10140ee86dd0d66524c04f81bf19062b9c64084a50e3d077639c8307106e11fc3bb84a103b9431e00c85a70b5a23e49e8821b066a468429f937e99ef2f4456c836318351aee80f83c88b9b02c400c87390c6a210c35d861d106e169c2d688f904be173467b90bdaace327267bc019193a23e49338ff3217a41cc175955c8b9b006405887390c6a210c49385f90c3a1aec33685a70d86038c13082830816173423f8d8719ee47546da50bda4ce3fe413d907295930d7456440b18162190c19d4f4588d22d72058c0b106751f1e38487c6816302c4774c4bf0e7a2f648fc843d26de2efc0eb81370d661abc21990a928520eecaba40b181621b8c36e85a70b5a038c12f8ee91e8a417464e4f45883a0064ab74ee9803238ae87c8338816316b4071825f04c2164c28a8445027e04dc16790bd1c56153482e92ed0ae634dc0588c9c8e3f3cf47ae8ee91cda3d14a59937a8163111416789b900320c1c205932b06722a14182871f07aa02c48fe8f2a81632a242ec886710d220443f4934f16ae2a0ca1580b09c57097c22282cf026e04fc13089b90a2a10f42d680e300320c1c863841d08360f4c99b83af07660fe48b18e2aa3fb55dc7e98b6a9c5748ec93c957b1c563d42863d0bd13720064141810101ea150c19c926d150a47f486381ef05e255fe95f9279128947f638f8305218a0f4c8fe5479a8f24082abec11710a1336600c81c11f763ecc09d921304523362abdc9d9198229ec65887a1198555e6623836915cd55de62d8b8b19d2316228ac7070a295576199955d05113be677c8f2aaaeb106488c8414962b16e42db8b14aae7135c4934b89a29e118a0eec33503ba1bec5c451d59b82149c8ea4f099e123b6411c8e5e99cf14a4673557186f609e417881b3836606b40f7556f87a646e464e50f986f616b487c556d8146233a031c3cb00c555ae11c8cfe993b0a24751841a973b022c1878cfe93e32e7464e85b913e155a65308a9b06da27faab3c21b066a2de44b3827b0511559620d9027876610041fc9026a3733f0c11791b88f6b2a945a087b516c52eee39090a0945f28bc5be8be1179e08445dd4bbf803216b446986ea8c2318448ca4b8197aa2efc5c08a3504222fdaab1c1ef069e2c32aafc8d1060946263889188aab714a400c825f0e7a1bacaaf88832232234c19c955b0ac21062ab0c35506a61c140ea84eaaabf006412f85ad0e7a1bac88c88d320da0a22aadc40f1d460a22615cc2b18a126464f089908d5b27cc54f806f0d5930fe543828886cb556c1b2836b06ba30fa9bac70726e928ae5158a3b06c228b2aadc59b17a9553e2dc9146aa7f155c2ec553d88162bcaa9ac557206154c60c48498958f155c56354e585122a1c20d5337a66e0f4a9bac70f0e2e460299bc3b108354c5e0e0908910153c1e7838f2c9ddf39cc7b082391ddd3d264d78b2117da2f94a728abc9df33d3477c8f4911b23c126f6d3bf1bd90e36793838d1de906560ca84329d87006412f826105be110c222834121a252049aa8ec3098e249c84581df215115fe2bf88b287d70fac79d4f71958602bc0458f70a58b1a2ca2e51cf8886070c4b1479581921e52783cf071eb945867958f57057a3c128a7c70f0e2e1c6c8c04a8fa62e0ab2543cea31f861d2a522ca45150e2a5452887d7151d4156a9992c4814302841a6825a9f3f0cac4ff4b6b98b22dac57c4f798d7a4cda2c5c58b207506be0da81af15153d6611d8f589da72c6c54e835f1639127e35b849e83db07840f691ce9d8f12e46d142c5a2c24dd215cced3058a0ae47634ed39da60adc7bc407f802207bc03f80db005d026600881ef013200ba728d05509dd33f604c8cfc8ce719cc7284f99822620025e6c60912150f0e1e083c30a0e2f325fed14f1f3e)) (q (ReplayFast.packedGroup 6 0x2c449e928f0f5a0c9c80f84370966097c4418aa721de0f4c20383c8910739244418fb129262fbca608ef88f5b1104a4880b100321eb47b2909b008242cc017825f051234dc02987170606221c78c94c129be3c3a3d6c4a10882524409180b10b26101c12f826105b20a2c3d68299106e4e6433b8983130a2dec56a89a8906f2a7c3dc83fb13e62b442ec832f106d1eb6a4888870f5a3c3a560cb2d24a213ac0ec84072502495a510d51d05f927167cd8f930cea3e5a441cfb1176e220a4cec07d0ced25ee7d8888380fa19dc5f74441888202c42d6873d0032097c17082d902260a244ce92c326de04fc4e290ca888302c42d6873d0032097c193828906fa220c7d88bd9133a12fc0ec85c90502089422048838e7a00645f78bd9133a4dbc0f881d703b2101c2e486b521520a04441867715823b4c510872d0aae26ac4bd93fd070d28865188a211641339e9928cc498830ed422f4bbd89820702108ca31177a2f445bf821117d930ee82790cd050130ae9848ad8983b277c4cd84a713ad2c0639a838712f21f8c0e7950e83db07640f640a3830a028a571c61d264127161128d36937f2cb4017477982c61de24ded5390b5d267639e88d326dd261661d8c251882252c4df4983933e2b8c585894b1601125624a841a92f725ec236899d138a0d7c4de497b930626141af897a965f4efc7a1851f1e7d1f5e5b38b5f16ba2cbc59c87d7164130661bc82a8982b3ac49218eb8831b063424f4bc59d2a490c74e491d80324aa448e4a13942601f25d8c299260e0d525d7d26f25d5289621e8bad0865288e0d8950888d3288c5d7846914492ebe5118baf17611fbe36c86df0fdd2eb69ad844491e723cc43d47798ef201d2510c06f1e910af615e8fa31daa0aec7be42bf887a40848b042bd857a0b1c15f8f76857b3b2415e8ed0859330cc1648cc488d311a42378a20973b2f945f689af12962f4259ac2cf28cd2afe8e18dc8957706fc844941693a7139c4e985ae956f14249508d108c5f00643178ee8956b00dc01e8e5694ab02dc50dc0bf005d18be36c86df0c5e55ca50ac21b066a2cd2509c04325e615f4088835293e34bcca65810f022203ca4e4cbc5179e0d7c55d4961976e557a47bc4c50381183e1d9860e90f707840ec81b88f6b10041e9457fa6ee070c221412fa042372ca83857c822b311418240b1816204542bf812e8e4b0bb4177866baac622940f7457fa9fe15fc2098d0c83a7074c6158725183104be0978115016219ac3a0921d0f6a18f4962837900f91ed608a866b243a1d0409780b101c6097c34b940b2482196432f87b5290204dc09f887b0512104ca99487b9a6e182ca9947b58e821a5c32f924129ee48dc90e936100f919ae13080e30cd6097c0588115025e436c16895050b2651ac3a987b48cff1cb42ab887b0cfd1ed618388f68e4b0cf41b381d283eb2d945ad8aa52866269c5b38b5f16c6283459780cb0b6e07d439291de8cd704542c9825f01c602c4097866b04c254144b083072a661eb625995050b26101c20983d325020a2413289c929be1eb45ad94dd0b6e1ed23d6c9451dde3b8c33a8e6f1df63cfc43987ad26f527267e19489086e4eda4b0c307088a0b3cab088f795a227cc41b87b90bb123762db85b9183a2ad41b68bac906f219c43488110fd2140c41b946f03a520de203841307a630744e4881f874219ea3c6c78d1e5d04be6c080b10afe0454097881f0d161d046c0945c903f045409787410cda038c12f94f724821a5ca0587770cb219ac1599481059e1d5e7318f331dfe17f417a466baa520452097c0b1292202c40718261127a19ac8f582d105aa0acc797812f086a3cac7918e631d6a3ca4290816321c119ae19d8261022a02c40718f2f0eae19ac17183388cd719ac74c4757867254141838f2f1e5653bc20383d30c1652248e4841f279e1d5c5b2478d9e561d5e33a8f328cd73b747918e631ae61d5c6f6460b880e353220ad4d306ba0dac52a407d906e2adc47b807c85eb4ec479141158c1602c4a7f860b022a02c4071825f04c224f420e82830202105431e833105ea415220ac41d01ea040420a928f00321e3418394f7248248dc33586bb232a0ccc466922d275a282c7e346bb858a09ac9d6466ba61608b481e90c51b66004c00e8d2b080a4b442c18fb90891182e08a80b101c6097c305863d066219ac294857f20ea361ca7280e51b6a364c0968527173919ae08a860b0662038c1e98fc30c7a48dca7b80b104be09842c98307127a3274141810101ea4c2c17a8ec326560b3c1aa866b159e2b445d385b916aa451ca31466b87a63f0c2c993ad23b1182e08a80b101c60064305866b251e24f435d869513ce520c19946bb88160a0c00c825f07a61aec3c6d26d103d1aee07a810129ee48dc98586bb232a0ccc46682af0cbe4b7a35dc3070d761e3455f883724a23ff422c86fb163920de47b88dd156d1e369d6878d163a502459146bba46e0c1c19986bb161a494422c923a8d7749bc35d89628f1b4eb47968b27164612a454e471fa75a1e32335c60b04be3272305c0b101c6086c19a860b050643142bf83d28c17045405880e304be0984144827904360cd400c8307251e24f42bf841b103e3fcc1e990cf07e251941fc904d0c16183c222896309765502307c13b026a240c813460b841a4c2c0f7848b0892) (q (ReplayFast.packedGroup 6 0xdf4a35858108a2098412f859314d20d940e089090e82527420393611739242613084418382083449e928f05120df4296826104be00641f0841b193a0f3403083af209e0114220941086cb04bc296936305120df4a35858120ea097c1b2948306124d8461f8e390ea50d96144812f28d614b49b1837d0b02114453487410e0e1c8c0978435094214b483a893d05120df430b826104be164c00c8c9d07c2539413c8547219e0f34022896b0f6a2c341b281f107ba21143f48d491d4a2fd45aa86f900462f6c4848a3a9a932c9458e8bf9224d29a6097852d28d641d412f843b14d2520c18494e5243624947874a69825e24f43a083e108360ebc887475380fa3c3a097c5f1025d0aae78d8f2d05863d72097c12f00320aac2d385ad0e720a5a155c2ab088a04bc00c893d0d3a279c90c82ab251e0a2412f87530e82486c2759483203e07645344753825e1a742b39075051213561e594f2855724f4947812f04be164c00c869d27b6159c4f38d6b1a9213549288b2d0ea6131c4b982aa89ab259c6a6869d2432197c910934309aa52126a4c69d1ad6006449e89e70ace4f6c90c928f05120df42c98d4924a22cb41ac8753098e407c0ef82ab0e82544c3a44d4990163ec46a48d4d987e38e45cec07d1739352690c869d0cbe521491084d583ce13525fccb1b164e0d8458e49bf95aa11823dac2a3137d183ea8e874880631ed41f883d3003210e43079457041a112401889251e5a339c1c6ce991ee20e343b14bc9946610524d9c62d0db21b7cab949718b4e1b8ca814365936628d40fd8bf917aa2f241b289709a2347d44b3491da4be2472479c01911e5339e7e58ce68d731ae41ab43e78b420f9a1a5c09d069531060c494228b1f199462040a18b1e028212cc7411891036606c8258992b02f476b4c75a1b24e7a4f2c5b713c931ce39c93f898735334721456b8c1215aa5e9c21521912f2e35b943492b7079c9c248ad915a4912489c717122525664ac895a800f149c0034919803224625e0c739262516a600c85a8972716cc2da884696f7259c7248fb0965b466c8ca4ad583be079cab64ac3933a06840cf8e90958302245618bc1048d21b600a886c935704ec09a802e85570ab461c82aa935306f40c18189086526767658f87033a3a9a4c2c27b21ed25aea8e83008de34c445a08b5b16c6252c4d3466b8e7a4dba25ac73d096a25aa016c0b1005918367d98fbb256206fa269c5090cc64bda016c4d3025e04f401644d385c204be058812e83eb086c19a84d2825f07d4193812f29222fbc5f68b210aae3c720fac02d025e24f43068fb11016061c724825f232a45cc387871111660a240fa82090de2079c8d341f584c2097c0168fb102263274859813b03e918360168261038213040979491064e00b413081c10942097c4b38bef0b2608bc33b841b193a18341b286fb179619ac4d5460da32a24043068c451191260e5f88bd106c22f1a4b3c9671306417c75a498385860b0476049679e1e3c841638eb2825f02c4016926312ce0c9c2d6825f025e08bc64e8bef216642d4a608ea4825f0a244b3802d233a3ec409d812e92f71c1c8a74967805a098447b466b8aae44222e3d3f107a5135620d842f879610120b9cc73172500b601680b102e6135420d8fb1085e1d0c94782e104be0a24751837d0b96171c6a48da68b8f0df47d8874305f20e2c2229403098d135621780b102e60b845f794910162249433b442f851200b40b985ad0b4e0df412f842f0836172c75184d512ce1112217c5ad04c2097c1be802d016205cc170820d003210bc7d8841b01c2045c02291cf0682171a306d10b0386151a217c2e1045e10bc75290b518e910be1708bef064e530485a8c9c845f0c9c186952082e70a243358173005a02c4217893d0e8652443068d1d098e10f45d69511086608341e98fed045e44e2306c80b12f510be12f89830cd605cc01680b10032169c2d689e1203e43bc2178927044a3272217c37b0e8e10bc966908112ce183421e92a11f61260e0b983268cd705cc016825f203e43bc8048c9c8c1b2fbc3a3898482e70a240168173270e02c416c82990c1a3c645318f0e8c1b05cc05882d9053a044c00c813f0b8f16b449388e3044a097c69b41738512221c01680b102e624f4a488c0d1a3a131c78c94c119b63c6a128d07529c905ce09f80b105b2044c00c90cb04be171c6ac817304a2249c1138d368b8f0b6460690d10c1a42f421e457fa8362f4a220d28f20ea458a0fac0192aca0f4a016c57f1306110401680b103ea426c144866b1fda171a335c93d055e34741eb83cd1b6507d64c183270882524401680b1133a110401689830afe02c41449491127a0f4c22284e709d208bc89c81f4845f0dec11782f705f209e4335457f93060c9c2209491005a02c42bf899d92c62fbc4c2d4c11e31260e01680b105c10ae615c8c9491070bfc17e87ad8e0e4dc20fac4b307ad00b6058844129221eb401688830226386c49281f4910702c47d8825f17de55844ce402d8162110412f828905b2044c016829911063d9402090b311de1c5c69b4883a922164c41b81f5a73219dc5b2402d81620b64089828904be1eb4220893d181a07d402090b31a6e1c24388802d09d507d612f8441127a02c460692510f5a09845609493187e52441e98fc31cb607d23d6c4412922) (ReplayFast.packedGroup 6 0x193c1968680980f1ccc88990e4872311bc0ff839102d92ffe1e58dae87270e4c8074bf78c7a4e1a5f9d2ef05fe182428c4bdb86f6221a5bbd5151682283418f8b20967723f486f42498af60922551caa3064d2b6e90c92ec952b18f46d040ab807602aa528d41b15b527ee19489fb152a1f545284aab96ee2cec55587d58faa375a5ebc0292236448a5eacbd518b207f453d4bd5840a50625e4c64311352c5e38493e095df12dc888492f896610a449784eb0e1e485a575c0fd083925ae2d580b08e87015c8f043bb87761192394c2f304591bce11c86f287df2bac577409d813a081c14380bd0506070464a8e2f241a0ce416f82ef04c64ccc1a884e7098a1d0a04ec28700321ca420980fd06720a0c07a810105be0a6417582ed05de098c02281ef266602741a8896b0e862c5c1f7472985060a1c3944bafa18a2eba517c287145d08461438210978710a48094a2d945a28d40fe8bd4974f00644d547b5840e06fc09981390f692e768ee8304962f0edc58b4b739cde058c75e4a2d83fe08145164b4f994e45e45d14ae995de2ba423689f6962f233c99c4add850e31a256bc44508864c2c25d90b7119e10ca564c71927160e2a534c25504c529768af8bd08f6b4d040d947118f6a2d3a374c7090e221ba2510c6b50e7a1ba24e9c73d22310f1e2a083c6939349bc90983c88e531ca45a649439392250c1b48ac8938f15849bc847e92e335145a448a58dca25c2394cc87172e53bc6238c8515ce16e4195872886a30274452858d06a11436abc8bdc8a0b1434282856e937b45ec82c49b3842a0184017418d831a3c6a4c2c01911a64c824b5d30326ad250e9a58ad68b3f148c2cf8fef1ded24265f8919117d51b16362915f16811e563ca8b5291d3329462989531959123e24793f691934b04573931f190121ee30e90de90df01f49d6474f96ca4b2c7a28b608c171c1c38792cf230d124e293874e87df190c16f860b0889027e04f849307dd215642a8f5f0a463d8242ac51f0a3a3d8a41bcbd70df62fda3edccc321ca329a362caab162e2d143628b728f6b1e547e98c4e8f2b32642ab8c968e5307dc45f46f183de045c1a546c58b72447a2e8c5d10d8918be37a862e835f1bd40d781fb138d1a7e58e915f164518865f990ee8c2b405c1779466805b00b4310833a8a97152c30a45f38be645120d7c6f50c5e297208ac72909c903c656e8c6e805b00b409f813d059e104420482850bea0834071926d07a653d408a8b5901e2224c0d78338822b00b416785f501c60f4ca7a82850822045419881af950a55fa08ac01b005a0a1413182430bea038c1e994f524da14bc09e8411041a17dc2048123060e006419c947d2496224c47c88430792094c00881750bc64cac3ed8d9717fe30449d68375132e2e9c06c8794805b006c2fa852f0bce17dc2048411050a111400c80e324da0f4c6c894f5005a097416f869f05de0bb41c5811523121bc41db81ae8de3083492f8bc315151a7e19c924b290100b600d85f50a5e179c2fb828508861bc4906802d05be098c950869f21523342378c0e3008a17d41e994f50bee179c936801b0a5e104422184450032083413182df188a1a7c17782ed0716045404c918917851a7e19c8843287519fe012842d284919ce6d98942822b0dec1c588c902a20452317c20322f9184e60c8da68c17110c25c8bfb188a10ca2f7c86f13e9178e26584cf09a2333a2afc4a913bd135633e8e2488831aa43538c3087f7157c2a483d287c310d4090438d86a62edc6bb427fa10e2762128cbd121ce2faa0fac13503e903ee13f8fa081b327cc03789968037006c018c5f1016100b625d89b8803717c4130803101f6541412f801b005a14b432185af0b0252449478019051218c4471859304a2354444380d912aa3c3c0f080dd06b228a441b82d721360ac2128c4072a0a190ca48852d0b5e41d4144837d0c2e164c00c8f7904a20b5c1c684e713a6261432486f1272e0fec56889f3065e19fa1c6c6f1270e3c74a7387b91339094600c813f05a628847f690b30c1503ee12f82610062006c016852d0c860064144863111c652441be89bd04a216bc83a80fb29ca3de495f939914c63a92128c289027a21ec16b825105f20a020cac5a720e5006e018863d05c2097c09f9219026e11dc2f582891a6e42cc00c85670ac2006c09e8da127b60b6433682b30796135485887410c5e1ddc8da8855071a0074928819516123c847888f1722b2398200dc583003641d21c6d3630ce621521b2d3c3180d06367ac8e6c825f23e434f85611b7103ee1e683e0806304bc01880fb0bde16ac2f1928523a503ee018812f04be006430990db05121b7c07d84eb03b226cc474828081f700c409790db04be00644d98c9c8063006407d812f0c6a0a241be812f0a5a097ca35893d26c641d42c0845100623124a41830926c23c3c61f807d26fa48741f04031806204bc130874108821d04383803106ca04bc296936305120df4a35858108a241d449e928f04c2097c00c8435193a0f84a72841b219e0f341f88045031a25ac26387b5032e3eac5e4838c806304bc296936305120df4a35858108a241d412f843b00623124a418c3f29ca4df490d90ef07a500c6097852d26c60a241be946b0b02114421d9075127a098412f874107c2106c1e6803086cb04bc29693630512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4db403787a10cd6315489c821b04821eac4209067256e3162076cc47186e104c0764acb98522b2c6ac93e50dde12844e98c37178e26ec9888c1b065a1cc447681f300de0e1c3f388410ee6300c9b6828509c62e1a601cdd920ce30b42038c32978f0a1c14189d329524c449b68c3718360cb439888ed03e62e1c1c387e30fbe1f3c43b90471fae50340d19487185d2b2e4e98c3718360cb461488ed03e635649f285930b564db45638b870b7252a472a4ac78506006a4e9c8ed10be35649f280190c9a0d7c614894d0b5a169c5e3494d8c6e24d489b48ed91da266c4fc894d15ea35649f289d315fa206c5b5846b10be18dc2a18ae71b3a1ce400c887b0c3a210c2d685a718e611fc6dc494d9ab24f94476899b13a62bf440d8b6b0e72217c31b828726da2b6432e940b112a1534183894d2a7a2b9a4e9cad911da266c4fc8d5927ca25a48d78af891db2b6442f8d5927ca274c4768af9256e2b64565936d13a630dc4768af9158e08042c9914706564c424e9c85f1ab24f9400c89d30b5a169c0188bc791f222524e9cad9178e35649f2885f2622274c84b4bc79ab24f9442f863700322f1c9e988e7180644da5e3c7390c6e16b42d3803122a52b2e56c885f1ab24f942d58bc715fa18dc86f93d31596239c85f8c038942538c18386fb16d52f1e56c8731050a2acc98880c916f325e44fc4acb803218dc95749d395b203942a6830710be35649f2803115964db495c8af313a62dac20e8caf11d92b2e56c83071ab24f946018c3713f21cc4037892912d22bcc4e98af8958f16dc55ecaf313a7101c57348ed986e21864b489f890bf33dc42f8acb06ba2af242fc35f06d22f1a1b1cd5927ca16ac56c864d186e306c1b18bd1256e03b2335cad918360d8c5e88d5927ca175c95b81a30bae193461b85cf0ca2221c56c8c1b06c62f446ac93e516d64f5425094a925b5175e2eb801b188d175e476864d270e19ac6ac93e50b5652a456c8a5903e630dc9b6872d0b26306c0bc82831716103c2dc8c530bae1344068886110be21a443b90472956503488281a318aa086c89c48ed8c9a2b6460d836317a235649f28019067243e44e9866b8c9a03b461b464d95b2306c1b18bd11ab24f9400c86370cd62dac32690e321564c849b68593094216b42d388f9273a15344769109138523b687c8b7906fa51ec19a466b983635649f28ad906c62f4431b949b0cd600c49ed464d988e35649f285bb80321872076c64d16d60a1c4e18d5927ca16ac56c8285171603b46298409188d03b6064872f03f216ec07680a50342098c89683dc81db03240768771107e418452c464da6da2dac3368933183624dc6ac93e5262252a4476861714b242549c39061158e20f441c85930a4621dc41586ef24ca1284326864b200a15e489f84b918ad23b633694a916d619b452c938711d9356691f91e315b1354683f93b52a2535369ba845e99a30acc8104c43850e02c258ec58108a12ae60cf812a95432d442b94a9d80364e9a43cc53d1fa90c3e949800b061d1ec60b188068ecf02243d8876710b22ae4057836710f126a64d4836f06da2c724d4ca9d06d62a82216c6a906ce43ea134c9a91e321fec9318cd1017a02fc05b8269098a00648c38687284a10b40178057076e2d4420e42698ff609a46214d4984ba1642621c49524c6310c93c4d45a24a4302668cccf0ff6125493184c5230e3eec0e08c430872118c93c4ccf8ff64f5a15cc2b9193b3b147ba8ece96770fe41e949a993521fec9eb8635064d2cbe93e8fbb060526a626289a895c700644ab920c93534f543fdc7fb00ee441a4c2c7392a5629c23fdd2630b5601dc20e8985027a01dc05e926304be16ac24a80b10b4e16b400c84c528da3ee420b83f10ff623de47c8c428ff70c9ca778f971f223ab47c48e811ede3f743fd92e480ef006c05e88f7003602f410389a900ee13149b549a9803602f410385ab092a02c42d385ad0b260a0c4d486e50dbe1b647dd90891b964a949c78e5b23b126a600d80bd01ca16ac24a80b10032065c26289b9165e2b8c1938f111c9a3a5a4c2c0bd11ed25c67e9820312e123f672d8b2091db418423790b88deb03b424181ae8b9b1a1c33f92f08acb1bd41c344958b9a09842e680bf017a159400c926327ae14ac47681b7162e18d4a47856d0a7a04d421c8dcd205a1252476c5650b9a02f49eb8d0d24c6261400c86890e72107420d88fd11da0e2a4c2c5650b9a02f49eb8d0d0a560064a47874725da15b485a8c9d0a7614f405f8019016e1a1c4c289a9087d261605e81d90e07097438148e78e0e239a49ac019167517362e685290a564f5a2e6c565098a23dc7d98fbb027604d466780ff0b9a007449a856d206e2612667c4c5199e18d49eb851512d6488a667c8f7098a04d409d8fbb1f6615942b9856d0036098c144824d23f624d2657c01911fa438a64ec6e10db6180c99d48fb850a44ea2b2c4c50ac91bb62d593d68acb16ac39d80190dda23ec2b28fda830707840c18934992f02045a84c6f899e13346574c69837e06145d3460d80321832079c10f01e5313e16a8336951f412c9fb81ba8abb1574a7b472586761786a938332827304e402245a38e4a2a3a213c73b0a561b642d185e120ca4cea001c5fb001e000c2138ffe805b0a1c0164c31882e466420c4c1986520e1a608c1fd08da) (ReplayFast.packedGroup 6 0x3e403c461381fa497a088d4d7154e0ab2079c11101e64aa2261c4c318950e3e00c861284270e3c10941958b120652039c6e500e5000e2938002934700dc92e46b383fa306233fc0170cfd18be331935286971cf435941a38e2e068a0e3c059038d06be0d784db0c5d03ee02c80fa8237046c1a54647a4c6191a4cec9b919b1261600c95008903005c240413186de04c235fd0f10d7d260e8008ff88ad714ac2b549618086288a4a6c215237124fe00c89608133085c04c437986f24d822efd1f70bbd22b600888ac85fb0bf44f84927977e1bba246c0190919245e10b8b4691ef104c00d454b8a96260a476c95714cd1e6641c9047108a0ddc3cc82710286463a470c331290d217e10587ef89664fb2359c6b319e91f5e9d28f0e8f9b26a45a58b2706d22aba2d5cac3133a3aac0cd8ecc858b2e3416240778b5602c403b45a781da4eb203bc5a700ee006c3e6828304c21fec07f90ff08261f5c5a08aa516c253346978f8503423aa23ebce5b1d4a3b9c93c47cd96ee4e1c3e68b0880ef169c00d85ab00ee1b6436f86430c6a2eec5bb8d7a8b4f25ac5a68c470b561fbc2868c870ae60cac78e450d92d61f5c49f85ab0b5a169c39c885f14e212542b781e501da14349468a0490bf25ac3eb863704d214323f7c5ab12d624fc2d685a70a9a23dca7747d7988e09a457381f70b5632142c993c50fae097c62385ab190a1cd41348ae703ee0e143f28863127e16b42d385931c1a17645cb854d1d462614a7747d78b6e31f22b1c5631b651eae31c85670d391e8e3d187350e5633223d1cc5b0e4e317a394c03928fe066c0078128861f14841874725a056245a38dc03f22e917ce2f985868e1b1054515407b80f649840288053216d1bae10d833524be016402e90b6829b0534583421384264a22371d0cd05fd1b7685a948f23e51aaea348aac8cd73e147b98f671f0627a47c042fd814a04b203cd25f00f10ae607f82b90032010404080791eca006c0298263036e06c40d5863b0e1a3434275871b1c6a229c4f18c751b390ae612e843b01fe3eec04090b3079a0ae43a482fd1b662cbc1698707064e4064a5142b99f7a097421d80ff010242cc7b283cd0cd63eec00c86ab0512096c208818706ae10e415c84610db91aae12e843b01fe42cc3358269050a092c07f8f6504b609dc21d8fbb2166372c17e8081079a3ecc71a86ab080e10146d1843914d6118483f86dd910e528a355c43b1f7603fc8598dcb05fa020471a841b243644446e88b090e0e3c74607813d0fae4e5c61a854b29e119ae12e8fbb04be15dc12782530512372c2e782fd16123a5c78895231e3d19365fe8f8d1f0e1b247c540c38472030c6b942918d560a448e344278a5a109c3f7438188820e0229cca5d17d510ae8378b6087233224623836b17b90c36801808b24910ae6470907e83d34c6c788419584ee14e204fce611e3a3c44a528eda80ef098414380b103d21ce41438529032a1d1c2b6873d0e1a01dc039840b020203d4a6d8bad087a482c0f7809f254e44ac93c821181da3caa0cac25f032a01dc0ef908b01da3c3a0f4c0730b262efc37585090a7e1ad4359828303d244e451241e99a223354108419580ee169c294801903d2104c097819483d301dc2d387390e7a065699580190a5215342c982870506097c82e8a93110e0c9c50b913925920b8409f951d0bb2102c1ea8867108220448e8846922d22a0a039cc430dc60654294807300320a1c2d3812f2169065600c86dd0dc601cc26b89270b5a169c0ca828708160a0c26b938f25fa4b8a039c6e30b5a00642d38c43025e01cc36e80ff050e0a0c12f82b905c204dc09f90f905b254040f4874705610ae62c98287196a2eec3a3837b16f608420cac5ad0b4e0064371872523e238aa039cc43003203fc0ca90ff00e60b840f4c5430dc6006436e84bf01ca10dc2d385ad21f2221c0f48e5b142239fc7ca8f6b294a3e3a0f4cb8903d24602039cc430032065487f86e3098a12fc25080ff064e01cc09184371cb6169c2d68f191e1e284418694cf17120da40a18b4514120e445a44073988600640ca90ff064e131407f828701ca110c0398379066a37946848ddf249e08e464e8ed280e716b42d3844300321b8c36e84bf0a82249c9738d9108560ae49c988cb04ca39fc7ca8f6b00e63e3a0cac2870a5214f456d90a11b4206522d1c7190b45184e0c7908a8baf175c194832f1849175e529832b14990d8e387870709ae1ca2120c9a316462c943d18b1083471c1c177861281db23b40d1835f01da29620d1c0ed149d05be00d894c81db0904476885f1ab24f9400c931101da068c19c86370e7219341af8c2910f6210c2d685a7003623e4819837d066a08745c340eda622217c1208331186e03b41b1816f16d635649f285d700364ada2ebd31110be09041988c3701da0d8c0b7841316d505be476835f0cd60904183846f02de26ec143936d0fb2102c616416f80de05bc0cf8d2e86c723b4076835f185103b642f836304820cc4076436386c64db442f8241066230dc98889c30f42376462a8c530cd205648288c46848309042eb8d5927ca23b41af885f0c862b2a120c85f1ab24f9432182408cd71cb4398836326d909064e9824101da19ac476424191da0904335c35f159509064e99387262235649f286ef094230dc42f83631386)) (q (ReplayFast.packedGroup 6 0x5946db8527007639040d0944f1c96388c4bd8e11078250fc719497b82ca36dc6e087ed0ff230cc27ad1071a450f0626884cd0a7a0fe41e084291919002e0b2800b1c0200ec52e8e111c8205946db81a11b82392c3f683d10ff2312a005cd89193a0f2c6db8523099a132c01d897b073e513c3f988350016380c62184ab080e382c2438cb8801700ec1cf87f110b21fb43fc8db70a46513c4bd8c9d07a2134426783a7074a30cc00584f51a2a02ac7098fc5032e1b0c68f8c43080e531a64ecdb70a46134426684cf099632746ff803b12f629741cf944f1c1e1fb43f88e210ff221641d284f51f8a39142438c43080e32e264ecdb71b1200ec52e839f0342511c3f64c739c7e133c26594311ac93146161839e989730cc6914c4389a213342679453194529764bd8db70a4e513c01d816509a213341e58dc118861fcc7258e21106a12ac1fc8a5d1c89310e6db8527289e00ec0b284d1099a37040d087f31c82386441a84ab07f238ec52ec487194925ee6db803b287e0594719839f0fda1fe44148e07079638c40d08e289053496c6198e3107a23462000c4d1099e34d4a1f943d000200dc40b8cf91fca0f341d38d328d9b334c2f1c4290bc512be33a8df724b5068626784cb034111d64bd92008587401c92d41a199da37020b2d4511b6e068426784cb1b0617c40588d9f1afa0b0c33c81651a7e11c44118815287a10dc6cc4165899e132c0cd816508ea20a409541a184c236dc6d2825f095e360c0d09450895f12bc6f38d2d1b8a149c52e44af899a132c36684af106a1fcc694945f1b1130de1e88fe29867134426791ac985f102c00d4c2d89a2314c2658c591853101c6234c1f8d52307a612c309290a0c9a60cc307270e2c2432f940696db0c1c9c384d52a2929ce539832918a1291e1438b6d050e0ca41888a46981f0974a7c81b898074304980867a97fb08049f14bdb9eda01d25e9c7390c3a0e2a5e3c0111b5d2dd639884f31445109e00c842696932d247e98b7483d307a479f4a099ebe08dc776412d825a282204ec12d01390ff609683fc81e704b40794bbf825a481a2f9c12d0be5109e096842680f704b403d4bbb825a35325d6c12d1aa11ed609687b4878f04b41e345a3825a168a564c12d1591271e09689c6936304b44d84621825a188205cc12d01712d660968b5892c304b44b0499d825a26720d9c12d03652e26096957c970f04b485b4099825a026203fc12d00fd2c360968b0c96d704b49434117825a045a2c3c12d0b0d2d2e096950c968f04b4a974b2f825a40ca593c12d22892c960969512964704b4aa24b1d825a5042582c12d16090f1609683c4846704b41194b11825a46d2583c12d1f492bc60968d2a95b704b45e94347825a0d1a008c12d002118ee096863a918704b44614541825a1502456c12d11592a2e0968a8a912304b44484851825a2142400c12d10011ef609687bc8f5f04b43d74603825a180a390c12d0e411c6609687188e2704b43894119825a046227bc12d09ed11fe096847e88fb04b423e4451825a1142224c12d08910e76096839c871704b41c541ef825a07ba56bc01b04c509d613a931c929b03fc87748b5916a2532566c78f0852435a565c0571e6d07e6096821721e506a625481f923ca41140d44abb825a4bf43d74a95825a33f412d49b7a2be2b72315c5c50c551bc60aa8c0c898729640378b4088073d949b341a3a932044c16781a3159a1a54565840302020a22201c12d04be526434984c30dd2044c16781a3159a06542c485b10d2a2b2c12e854d2726100c3398ad71f82079420584070de20b3c09183071f5e407c55d84a115e226dc56d92b516c126de4c489b713b22a548754af194fa330466492d719652b6e95a8c1314f620b45d144c3825a1a54167847f1f321ad42614ad785da0bac8d89332898704b416781130346130c7cc861515912b3609685e51b152b2e096824b04ee3e620ffc1ff03e62be2164ccc30592304a418d34710623302164c2c917d52b0e80c841a952b275490e94d49437082426090ad2316286c0e04a3f91a22c2251dc65d0f1d1f163e28d1693df2f445f68be5147e26ba453d269154e4332442c5eb0a6b04b4372852b0a6921ce92a8b608cd7149494888728bdf09ec89d4535a97a52449b18b1c89ab18f49c642b5856a0b04758439594760db44f742dda4520e5444281230fa6500416e40c38a6a030a031c3d100c50df613180fd05110dee5788262866b01f4335430fa83e4d942f7412d86f636a426a8d87066a0df409688a716a20a24072830f19fd229e26a929b1b0e4a6419a85350cda55ac71244d581c60dec6d4837b114e361c096803b066a14d46ce84d51af50c3e11c830e86f72b0c6bd837b06122b2c5618a9495972b0c5ed8d7a9587361c096803b06f648e419c82b30cda1a4c6da90690bf617f494a4aada4ce41e23bcc0350ef12a0e29f91e894e31cd49f94a6b8ce651e252ec089015513e61fc903a8927124c27c8e12949b105c016841a87fb06d404b848724b20ff42878ad694572c0c1b08acc944707dc4c041eb8d96148c0f5459f8c4613e42cf4493892637024ccd4271331188e291862321aa373a504c2f12399281631a887a93e30ed41e949d38e6605e4a9249bb8032131c30e863500e6437a138c5b904e126a63969116859b049c1b482cc80f3) (ReplayFast.packedGroup 6 0x1fa02ac4cf09960674239400b80aa001426784cb1b56363c6cc83cb0a7a05946808037033a11cc23881670cda002c2b888191b621fcc1cf419d899a133c4118827102a1fcc0ce842080ab01540b2c005009a03e46c783cd0e8501566808521099e132c01b8fff0fda1fcc40a882708e6059c005c001099a133c6cc8d7d0846076c0818d751b96161c0664005800a36640058001087234fa005cd89001605946d5400d884e1b64228400b800200343038055001617ac03dc01911d601ec283853b251e16bc36c838a80f723ac295941300f61462005c0550015011e07e804c8017011c27a80471c82002c0064055801a011c1e880551c82348c005c3c10016359a02ac00d09a21334265801b185e104c366400d808e0014006404780aa0f442a6804680ab1534002800100aa37d46fc8d0f0872002c6a74055800a149402383970fda1fe4414897b080e310a023c04d014a1bfc26881c903a21bdc2658c8318fa10342078c85139642342ee400d809a09847194005801a00146fc400d800a013400688171fca0eb40238d4f1b7a002c687925b007e03e402a900d1bfd011e40b8fe5000a496c0238dfe801b0014a1681db001a353a0d0cd731a8500360008dd31f7a161c6e5400589a2133426781a108461084002800c83431344267881710323f943f983a5074e13b46dd419d89e23ffa006c00d09e249fc1d3404d809a087c25982c9009b01340ce859e809b0b1c026819d07b636246948001058635940d08d671b9e1fb43fc83c31aa630cc71a8cfa87870f6c1fc83c285870b1c026819d07b6087c26884cf0586354c29183f91915013610f83c3081a103c02643c3858e310c21f404d833a087c1ed841907f20f0c0ce804d043e30b416384cf18de32cc25584af15e90f0e2668523190106761ed821f09a2133c2038c430bda328a026c3db043e36240008475009a160c2d7819d1c8a059470583f9078624bc940419d843e00041ed85830b5e444469484cd099e067457b852315e901366948d89007613342658e471c96125c419804c88eb0f6c6c48001099a132c0d08e47092e121a0d0c5eb00320682161cd890a4234a401d82c31ffd0f6e694847507b63fdc3f688ab1b1111d623a82c71b1234a426684cb1c3a355c0ce8487895a20d43f987ea88eb087c25982c9843e13442668ca5080e121a10fc4cd099632e425b80010a4e10d426784cb1962134465383af1802170c4a7800109724b64a3a84750eca191410f94670591149e2658c82896f25ec163843e895f34a437f819d0336382c293911e892f0b1c6948d67033a391a163c4b7095e0b1c00084cf099610ec21c849709321c3c0ef878f196112de25784cd099632e2257c001099a10ec25784071902133c2918c7e895f000421d84d1099e12bc2918ca2895f13442668ca4858f0b1c00084cd099610e425785ed096e0fe422f84610e1e077c24d8cb8896f0b1c0008439095e12dc2f6c4d1099a17a41fc8ca50a4724bc38385228bd3117c3d68460895f134426784af1946101c63f45af8a5a1b7c2f685ae8b0f000426884cd099e132c21d8439244a2a9c66b8ccd080e3242293cd291b1200ec62841a18a56160c0d090750d1e235436c87208a471c1456644b789a2132c65344af899e132c65844ab896e062410481ba890f13342598c8087fb14ac43c404789a2133c61983a71a1e011c0208c36878310e400042c7887600020edc601021a4a8a0d0c583084e17a20b2c2c31be501ee2c084508017133c26581630ffa30ca000cd89000236940b28db11b6e149c25588350fe60e5a000cd89000236dc00581a11a3600dc0ed8d5f00f650fc77b8e290fda121c3fc904b18660fe470441db9a3600dc6db943f2881068600580011b6e076c0d084371a0200dca1f8d9883430b1c6db83d9034234541e08d5687b300dc01e8cfa83430a1c6db84cf09960684a1f8dc10fe6209c238867907b20f046398d5b1a96161c92c41db8016000416381db1a2a25041ecccfb1b6e00f40d08d21099e132c77b943f0fda1fcc68c87f9104e121c92c8471209613fc336867907f2342c68983ad1a0a42ec204858683b736dc01b937b07821fb4a1f87f918660f641fe8d5703b6356a1fec9411c290b1e6db81651a0200dc1e082c7287e51121ecce031282354a03dc1651c82357c70c803d058d002e6cf800101f236dc00581b724c20f441e68d8f095e36aa005c00b02ca359c03d8d5707b2200c6fd407b800203e400c803f123a0ff4221400b9b6e000407c8019007e0594091803d287e068403d83d11c9638c41638e2107fa2472000c00b1b6e34c40008d25007a34e40d08d3b078238d467c43c1899e132c9bd816320910b1e1ec8803073d00060059443001636dc20f8001287a20643f9937b220e33e2005cdb700160f042918d89007650e47ff87f3106a12ac1638e2d0996167c2598c828b3f133464042c79b1236dc1e08523289e002c163859f14ba10dc6ab459f8076148c7ff87f3106a12ac6d242c79b6e0f046c4803b0a463ffc3f98835095636946db83c10016362416386cb0a46513c52e8dea858f00ec2918fff0fe620d425584cd09960b1c6d28487197e12fc65c42c78a46513c2cf82c71bd529762668487190125ee26684cf0996518465843ad89a2133c1d643c182ca0f0470044af899e132c25743c18016))) (q (q (ReplayFast.packedGroup 6 0x2b62189c3fb15b227e41df8afb05460fcc56283130a061f9c4208ae709b607fc3998afd11ae11ac57a865d0f56488c1ee84018942404c56684290b1e1ada1fdc3fb15b10fce56c83f307f727e41518fd306522a921f9c2a309b627e40ff83bf15f62bf42358af515ce36cc55391c922164cb41d0841f15ee2bcc57f90130d4e16dc90889a1296a20e21dfcae7077e102457943bf850e266c06582a315b21cdc5bc8aa485472be41518af913f22b645528329077e266c0378ae7080e0f1e4cd8afb0e6a24a457943bf88262b9a1dccafd065e173ca7386fd0b6e4994579846f080e2be2153caa515fa376455e42a388222b9a115c4d71fe508a650383131651056e2d8854d050e32145a68a6521ea311a02fd03f1489016671383f280171cfc02f85f5054e178415385f50016016407183d280b30a9c2f38b070d4617d431a8617060e0974130805f0cda0a1c2e78f4100b214c40ad8c3104d63cbc77a8559061e214c42c8c4719123fd4440415b8bea002c15385e700b224c402f8285081a056c114833282b70c1c1158db316650166153868b0bea18d418385e7050a017c005873f0032056c206921f00b20ee479b86bb169a02fc52a8333275a557c151922c8773487c345801901be101431c83f280b3487c3458019207a08b431c805882b70a1414384170772056c81e43b98bea0a1c04084170c6a017c90e94cb04d63ad49d690dc854f09742fa89e320fe017c32f85e70e7e0de434e8635061207b62a58f0e83a70a1c64b415b8dd6486c92f4141880a1d2c9b9405f8bea18f434e805f0bea1cfc31e940b0662097416f814124a20f5a0a0d2410e7e3114428405f8bea1cfc31e940b04c20a140718331050e00640528043027a0b3c09b925f12724534115815b176e2d64106947d29ee1044274849d0f82074c9d6405b887a1ebc512405980b208a41f98404805b002c14383cd07961024208805f028200b495494f506760ce402d86431499016e61c8945275a298c4b792bb124100b605f80b7079a0a1c0a0801b060e017c20884090796002c00c80a503da0ce419d92ff04ba53d41428945005a0b7c93789c913160744234805b22da190c0648de3170e2e745fe876d29d60f5439b880d176900b60058141005a0cea0f6c141017e02dc208800b003207b419c92ff142219a463a41ed82820a9c01681ec854f0504005833a83db104414381af017e02dc0a0830700be002c00c82df0c2e53d41428b4906722a14aaf86490d022d0c4d28971168900b6168802c82830f345a8405f879a2d440da828729960b54016400b850e002c021805f081207b492f92a92992224ca0382d5028107b600581b5836206ac0088019016e26aa02fc5f50e7e0a1c005805f00321a5c4f182d50876532c0d881ab2436004420b8401073a295202fc0190cb60f1c02f925e801706d42fa873f050e109c153870f0cba1a2c1e38d6d03da002c22242a784ba179c2fa85a9050e06d4a7a842715961cfc00c86970c7a18e41dc9193077e249415343bf803230c448083bf06660a8c52a43b98bea1cfc34b863d0b520a1c0da94f5084e2b2c00c83b9186202dc05f84010666557c4688b8726b10ee603e82a7a75a2d320dad4f5036a11c439f85e7082210241e6828700322d44526868b0c7a18e48c98285016e02fc19988cd2abe0f2400f8800836b11c439f8409079a006427e850707f6210c1da83b9025e13e431e81b5087e3614a7089c9066506d632d81b5050e006414280b7017e0a9c1994471882210241e685e70bea098439f828724be4aa412e94f5299216a4211838b112618f431c8471076a2484928807d0e3d11c600c8ad30d6e01f426383a5a0263cb2030c06100ae0edc1d2442793c62cac5a84423964e13e21e3c70f0cba0f1a210cee71cb50f961fc83e50d0d0fce1c586b716d50f869a6868487b70f8416f43d9954e51ca1e1c0bf00890f064cd855f13b10eb65e592a6874f080c397806f08de0cbc894915b1c3e1c040e781cb23d90e969af841686e70b4496342e58e7a45c2164c0ff07a6040407a840b002252fc0f742c79cb6027a161c52b0e4215ba14acfcd241d087e19d826883b7099418a88e283a32d5c52d846b08de31aa000c0010f31072600085d08343000484e419d80023fea0b2c0012955043600083f28207000491740f980021e6a079c0010ea903360008848812b207c4f24055a17e4c82026c40103dd011e916890104d5002e5c3925e800b14ac30185188003367c6c48001007a001426784cb02c611cc41387f31ffe149402682611b610016680804d001600146c7400b81f21c6a000c00b1a9e002c0268047016e013404a8097000210e443682b305a637d46f88dc71ba623646f3404780aa000421c80cd1bea0acc16982d51ba63784023804d0086043430081db103a1f0c14a82e501e626cc6de40cd85fa013202ac047009a00644b04047800a37ba005c001001610e40238055080e310c0054055808e00146a9944d0016178c0028d53099e132c1d78cb0808f133c63f84cd190210a4005c005009a002c6a980470e36002c6ad80051aa6133c26583d900aa35940ce83cb06e611c202ac00b19f60f646ad8055019a059c6a540cd800213342678dc90fda3f4440a842303b6040c6a380cd05c60bac0d0407f8a5614f493b405f80be007c02181ab0362) (ReplayFast.packedGroup 6 0x487426090190c8e1c1c33f822f0c0e43b41e983b714aa0f0c4b6422f898210fa098c111082204c2088c435154e0c2421a858f154e12840d6892503fe185c05c82ad045e0b7409381910c7218a4a5d8111003214640ef91da85bb2f445f8938117d108be49281ff1d6a049c5e8838117e104c60d687a3124a07fc30b80b9080e08bc20993ed0cba075c232846307420edc5ff841f04b20c1c15694af11d20b743f38a7118be315c0988bd085bb16dc0ff879110220fdc33d81cd183a479c4d7422f835a24940ff861701720c9c156822f06763aca156ca59150233cc53c422f8f46111c09380bb17a204745f8422d94b22a044a98a7883670c9c4f7812714b229fc4c490e914e906b60d981ad11ee4ada0d6cbd903ae42a400c926311ee407c0d68bd903ae42a400c84bf0e7a101c47b86e7215e11945ff852e83672f640eb90a9003223dc8fc81ad8c7e234c172419194720cdc759411d865a288c3f0885d0fce1f743c8836d023a129c3c9889d2366069a08ec36d065a288c3f288630fce20443b9873103e602e42238cbb1902101c65285b70826451c2ee89d70a9e48ac81c91210cf6029c923880507bd02ee0cb8c5d1996537c6eb87e70fc21e443ee885d197a24ec25381a70f26227435381250bf6406c71b40b98966148a059d0710e4102c639c889a809f013c08e8714813f03dc31d4073855218441564061a18a1c72013c073013e02c426a801b00e6027c0588077251e522c49e825f01fe30bc01388f70b260984563810101ea4c9c05d839d0166197c47092f705160b4c14c869d0d3614a41e5872320ea04fc307951d144a086c556819102ea01840768f2b1e1e06b405c8aab24e106b68ff81671cc502e64fd8c6118e2176c5c740618d3a15349ed932b00c206b47c340b3817601dc039809f01624a3ca45893d027e02e405940bb80e6027c013951a8173006c12f80ff08ee18f414183cb176653a41168984816718f4606409f80e602c400d8077251e522c49e825f01fe009c47b809f01661a74296946b28aa02e4809945724a2365403e902103be309478740b9831a1f3479640b3804e01dc49e928f016201cc04f948b04be23dc1e588b311d6160422880b314d610f2059c48d1f6201f44848f2c813f006c07f8207017a0a0c7d993171f763094a42822d013e018c059409f81ca0b1a039c0b1003601dc49e80ff004e23dc2c9809f21b602e41308ac7020201cca36931703123ec4693818d045d01ce193932b01762cf45bd948700e502ee5f78909138902e603b9490813f01dca4880b100ee006c12f80ff004e23dc05c818d1d4a4e6404f8a6324a2404a05cc8f7257d027e05e89b880e711a40e8954f1511009e00d8073017202c4013801b0816097c25088f70b26131c21d8437013e35ac05d932b03663c3c14180608367006c05880ff017223dc013843704be131c947843b2916027c2948d6b093e0f2c0ef8765032205d405d86b7086224f4475854d081612842c990a1035b10049958123035a06cc6068a2905b21ddc111828b0e460184795834313f631b461082dd15bd0d0e1a1915f14a22b82200ca9f1e1e06b40d98c0d1452088c36241b3855e30920d6d3390e9228a4184409f8d3a039407f83d30816522472d809f110e49445538a9f0e9d02e605880270036102c12f88f701721b942639251110a10d407f83d301ca522472d809f153e058450640b9803623dc013840b01624cac12f84a10b262b1c08080f505c206b4263893d251e49445868061286e3c3c05c8aa2835b01cc00d40a38e4215041e94061959e2b4446e85d50a9a1a743dc4027804e006c0588269251e522c49e8283017a081c205825f11ee164c07a806127b61a748ca854d079635ac05181ad241a480c9fa9010835b12840d681b3017210045868aa31f62242c41b8a2d17021bec2bf44018de24f1a030c01b01ea009c0588269251e522c49e8283017a102c12f852d0a6a2cb421d820701fe0394906843508ee52ec1e985c7161a4334551809e804f006c058826901fe0a0c05e82070816039425088f70b26100486d88850876009c85683c30b8e0f4c4d9890f013e018450b8a9314222c5426e440191ee02c400d826905064a3c25090a1080232544b382e117de0c9c5e886770df6166a200c20701fe03940d682c90b8e02e4443809e87f7244c22f43f383c2542a1e4c46308be055c5ff43c78912124422f801117fd0efe127828880f701ec316893c85d315dc8d1421d843a223437e82e887731a245938004807700ec01b8e4e86cb3fb41e485450dc50c4e1b28b30854f1b6c370838a8167081c8c58019016631a40e042a39012442c97041ff95ce07fc1518af910c22b62151c9f908222bec151899b03fe19b415342a383fe0a1c57d89f90cda0a8c2098af920c220f443b8aa5077226a2151c9f903fe219c420906108262be20ffc2a3077e2bec39989f9154a07fc43487e90d662b620ffc1ff15fa0a8c26d83bf06260fcc4fc846b15ea2b9c1e388d70cba0c1c57d87330bba15349e884010df62b620ffc1ff15ce0efc57d85b72a790f1e2b38639016214ba0ffcaa5077e266c4fc8313060e01bc0ff83c715b107fe4fc806f05460efc57d8afd07e611ac57a865d15ce136c0ff88d722164bd4562841f085220b457b8ab31406172c5e98afe87e70c4c18382a31fa6)) (q (ReplayFast.packedGroup 6 0x28c41b4873513123f4c6ee94b724f2128453c90af01050f6653283b5270e0e8c53e8a0d14fe155c52c84131312101caa643c594b20e8c53e83b5270e09a40ff8a710fca218c53f8a0d0b2654fa1dec24320d6287a1dac3b514c906762db819c876b18d403b88b910f50e8e1d18c1914c90e8e2fa839914f6299452c90f10fce204439b82871312102453a892900ca0a14a179150873b1974925873f0c3a15d431985bd07150e662088a64870b01bc494438198ba296462987bb17150206143841101010d6e3d18bd514fa29ec540898914b2287c1b5867107090d0e0ed93b280230fe420b848f261a13a42738011078903de07b8402866f098c56b857085f7368c13142dd82ca211216dc5890b1a11fa15bcdb32aa50ab631481f8853f4e1c4b98b08845328f41148b3684eb2a0c48542578816229c1e942338e4a0e8a118c07d0496098a117c73f252d00ee01d8e9b1cc908b66058262845718f471a869c80e301c474b4131840204c20dfc65f0532228c4da8283150641fa0dec887060e52b20dcd1ef0496420a0d9c8950e7218dc387853b1231064632f88ee831f324c78c41318e56222c83b402f919e00bc06d83bd08ce1012090ceb51e1e0adc77f411d9cb64e7a088c74906110436383870f0e2e465440040558c6a015207dc105237d00b601683d280bb17c401340058b3a001429f805d04620bec07d9221021a0bdc16d913b05060a146b881d703be085420e856702224cb41ad88d1215a1d4a088c0fb021a1674002853f00ba08c417b82db1ae2077c10a8567265a0d6c3a98e35078503ee08680050a7e0174118815102b244ec142874729a2167402e80fb0a7e08c40ac82f7021a001416d810f91963c62002c05d284201742f7852b00ba001434784d8800b044417d838b0a7e0854002858d164e0544086805d14aa043ca8e41118a56085429f82fb0716234c00281df05ee476c086859d05ae1d4a087ce350089043629f805d227635c408781e703ae08541418285153a043488182630086295431e8448821b01746b8853f22760a0c1428a9d042a075c0f3859d021e08c417b82630086295416c844881f7085429f805d04620bdc0ef913b04e616740a882b301f63ec4295835b021a40dc52a8752821b017447d40fb8b3a017489d8e9704e63bcc132853f05060a1454e8f1f1b861ecc3fa8dcf1e2102ee817820928ee412c0dc4099817602649f6863d08760f340984099813203ec08684391d69043607d8099021a10ec75a410d954e10fc6278099154e221c787410794b229f44c4922b14e903ee09180bb079a047204dc03d1f6d026604d83390131026e553843509d60264117833a813302ec1db8407079a104c00c83b511ee02640ac92cd154e44e421c843509d61c143848a1b013607bc07d826304f22a2a04dc0b9080e23dc9fb81110261026605d83cd00320edc04c84c120321c1c04d81df030a061c23189ab21a20b5c098409ba31629540df40998826006405d83b5076e06b447b8099087610e47de84eb0e0e1c14384846303be0d5c03e86450c6204fc5148519163229a204cc0bb079a00641da80b9080e23dc04c8607086a116c27587050e1204c432282d725ce434404d81112375026605d83cd076e101c00c83b5035a02e447b843f09ce041c38787170cc202640f093f7021a063c022811104ba0de2088c64505ae14649028590821b2e2408840998176041c22e87170e1e10fc27383cd076e101c5ff8413035a0264090810d053e3f0c72d8a9e81330264428811185ae01f204cc1ef06b209d404c4107887e139c05d8019076a06b4231867f020e077c08886050d7a1464322810c82230e2c1ab83590c124cf42c49536820f01f431883d905ad026e43293f707d24c1404d81ee817702ec00c81110c8a2eec19b81df1b664b64939810723760ac2083c0bb0826006408886451776117c38b870f0bd210ec26083371b6602e420388f7055a07fc00c8bbb08be1c5c38785e909ce077c47b84470322164408383eb04e608ca083c2b31d1e0e643f687f9102a2f140838eb903363ca2083d2431e163c0c7588f050a4a403c0838fe71db208ac77e4191880e23dc26d84470b420fa400a81911d1e0e643f68815182a0e643f688150366095caa384251e9906ce1cc87f3104e1fb440a87f108e6058c0d98f651cd106ce8a4924309e23c2c7788e950ece3bfa0c8ceb71e6a3ce41f58f3b1baa1e2c7324111817617a4086c43b0982044205dc337082600646d992d9082206b42038439086a4fb405d90ed03220f4c03281b311da07fa05dc439086a0cdc0ef81bd27da104c6d9888703fe02ec31d80e30b5502ee21a84eb0e464fb422381ad08720cdc0ef81bd03fe02e420f8db3110e08b405d8411295e101c47485b708260c3c1e9854d05ba22fc8dd89c318be315c60280cb088205ec086433788c2119421a8d4085bb00643228bbb08720472156d04b1a91047600c8411026218c432280b9080e23dc209811d0982406454794e10e0a1c248548519077e164208ec1ad026218f420881ff023a19141568aa70b1e151c19c856d1cb504765a08b65141a04745b342ad826218f49c381ad0172107c21a822d09d608bc88a8eb3033e3c6a117c7090e0a006431e86310c8a02e420388f705a20ce49378db3150a245ca61923104c504c60d681310412) (q (ReplayFast.packedGroup 6 0x9e143802683ab0dbc49d41cb8aae0e9a0e4c72d2a6904b60ef812c81ab077c06a419580322812058c63501610616209815a830717940ca417f85660afa098c025090104bea4686dc8213174c0e4410783fa2c0207dc2031405039e5048f1e81ab06140c140d3860e2a8a057c7b51c5d025600c838c80db085c4d84069a12238f4333866312b1008e4d68b1e801304bc53d82a3001247fc52c8a81114207fa004ca5900d200241218a5906e204bc53d83a314fa0a8c5408727094240fc01183f10b6e168489a953122561a8c2148a4f14ee0d8489193890fce1f7c40887d3019a0d2422681cd07ed008e1518a81025e29ec81f84a10012090c0cb8bd514b20e8c45b88bb00461b3c36391230fce1f7c3b987d300da02944dc8a31012a26241ad8d1d149e0d240e6817f02fa03bc01980af141a3d2c3b14095854604bc53d903f03121284a36406d85462a0401186c70d9e04bc53d903f03121284a368a59025e29ec89187df0fa61f9c3b9800904860a8c54083a314fa262437a8671039a01b450f402394ea002452c812f14f60a8c54083a314fa008c4c480d306c2025452780a50496099c50f40d3825e0e8c53a802313120a8c5408a7b207e06242508a5914fa1c9c89193e927121f843f286710df221744318a1f0da6176430b86750a9a29fca7b8ce5093629dc20f80d3014a147c52c812f14f6448c3ef87d30fc620841d18a7d0b6616d437c86fd05462a0481f84a10012090c0cb88b7117626e468e8a31149e18641a48b9309f6072c0bf87631fca115c7f480ae81a729640978a7b05462a041d18a7d224619c450f87df0fa64fa437c800904861c9c8a581cd00db0d2468e8a4e804729640978a7b05462a041a591230fca218c3f0885d207e2f541d18a7d0e4e4f149c485d90df2153436986170cea29fc672840b25d100260978a7b0546008c004820700da12848cb903e801300240978bd514b229ec1518a81074629f44c480d31bba2d5437d836b0b7228c450f83b51611034e09783a3131200240118a5914f629f41518a810e4e128481f809522464fa49c4894b0fc21f9437c8a7510ba218c36985d90c2e19d42a68a7f0d3a53dc67280e3226a2cec974409585462a042508a5906d626e4518400994b204bc5ea8a7b074629f41518a81001229d42db80d31312032c06a86cf22461f9c3f28773102240e404a941c81ab04bc5ea8a5914f60e8c53e86fb257a251c11d8a0c81a704bc1518a810046296453d88b901ce078406980d511fe28c41b5915f094226ac8de40e7840e0e8c097800914ea0a8c53e802314b229ec45c8283143e28348128b6d148643c437d87e7094240fc408818922d207bc1ea895a80130a8c540802314b204bc53d88b9001201b4250903f0d9e06249c48bbf237a04ec20592e91a060f8c56a406d94b201a60978a7b141a2db437d400985462a0452c812f14f600241b583610d9e28c452786fb030e0d4c14c8b08801304bc1d1898905462a0453e85950046065c5ea8a5914f61c9c45b88bb224637743f187e70fbe19c4250903f0d8e1ea43b987d3143e34747518a4f043628344dc8a3116ee002407380ef00da01a45608345069204240bf874c81cf039c11e4009a29603ac0e680c7018a00241a49215048e0a3c8df402394b204bc53d83a314fa0a8c5408727116e22ec05280230b2a02f44c481070262448c7028ddd22961f9c3ef8a1f207e1b1c0e680c7018a1dcc3e98ea31a3a03ac0fa8a4f00123ad41a4921501f6091a098c0a500460a8c54083a3017a041c05b8a5906d60d845188a4f030e49448dd835307da0a6461f4107931204bc53d82a315020e8c53e8a75020e467c36794ec804702940978bd514b229ec1d18a7d004629d42db9093278a0d2c4c44023814a04bc53d83a314fa008c50f8267017a2622011c0fd025e3a8c0708a5914f622e405b80bf03ea008c2508b87147e1bea011c261026228c40ea812f17aa296453d82a3150229e481f86a70df6008c183861705c1075652c82a31502347452783611e6104c609783a31312296453d8a7d05462a04393836b22464fa43f086f910ba415c369412f85462a041ec81ff14b2375c3f0885d0fbe411c1b681d5131204bc1ef8307074629f4393829f0c2e04c436a8a790d520ef452741d588262992097ca6503aa104c097898883ab4e1c1ef412f85462a041ec81ff14ca128452c8dd70fce20442538a7907be0c1c1d18a7d11721d043d5840727da04bc53a81d50a0e44841ea8d94877b0e8c53e92511a3a0ef21efc3df080e29921efc2a315020f640ff8a591bae1f9c408877314ca104ca0f8989074629f453a80cb257219ec1d0917e87b329941d18a7d141a296490e8413080e29fc9c3898927be29d21e2c307053d0ed61518a8106c20db452781ff0707061c14c8fa686970a8c540836b06c20db45188a4f03fe04f464a42a394b20e8c53e8a0d076a29fc9c385570696185c321833b07b209a453d8bd503fe1f643418b7514ea19441518a4286970f141da938714b21bbc250834b0df629ea1a5c3df078a1bbc25083b5270e0e8c53e8a590e6a498c1a58a2103fe29e452780ed14e20e0c3ef81230fa64c6416f43c592d60f121efc3a314fa28341da8a7f14b229941ec8a7b0fb229d420583d914f60ed419d83c514b20e8c53e938704d207fc53887e71082) (ReplayFast.packedGroup 6 0x35e2dc892c816b008478c852b001a035c0ce80b481af0084295800d0bea42d478c801901ae047c4518058823f14ac010800d1e3200642fa90b501ae38d416b843f023e434489c92a1035626e4a709477031203f496485070466106a0d5ca3313e5062e20981e08133082404c40dfa0a64a2a06bc875250606aa05ac5f5001a0084295812f110d02ce1268d3680f700347ed401f803a0054955400d8bea1a240109223001a007c31e802103d9007e00f830a801b003414480ff003e1a2434780210a5601ec6cd856f058653f480b853d0d6a18f408080f52a322edc1f680d72aea00241c8843b02c101ee00c800d0512007c29585611766062c228807b0c7a4cf203dc3550816060a00fc00d0d121a3c01092ef003e158497b860903f2279c31e82890826102c03d8bb3232a49444dd8635124a0e9203dcb4713060544181401f8c7a1a24010852b196e0c0c0a8815512161a3c16192ef001a15ac1a68289016a01ec131400d8d120084295800d01be007c65b890b0606079c140824b0165007e2958021001a007c06fc1db04f62f3200fc00d0422008434481b10a56099418a856101be007c14180e10c7a1144010834525ba1a3c0fb40e181c210ba0fbcac305fa07da108c00d0422017430481f904c50846010805d0d120bfc13d88c304c507de03e81610011007e13283150d121a3c010852b07722c9c13d8bf2801b099418a8021001a007c5d981f6803f38d400f41f783ee114200fc52b0d12099418a800d0ac2037c141868f042209ec46194211ef61144301801f0d6e0ac421994211f860084336863d06123c6473082151d66058c3868f831f02227c7b94215a03e07d456b4211801a0084295868904ca0c542b080df05061a3c31e82ad123e07dc184924d1d46255478c8e6103b2079c1088c3b042a0adc4828334856f3acc157c1630011085621a84eb083508461e593f4801b14ac1418cb7001a0a7c20c40b38c7a15aa006c0210d1e1a2452092230042441c006852b0ade0a0c059841d15de1ab4787419d85a621d206fc62703b611f2010c2150032037c349852b055e0a1c07f819d216a15b429d853d06760b5419c8021265e054405a8045127e0842157c5f5131e0b5416880190d2614ac85a856d25da14ec0718339051200840f3870305020934022955e842b2aa41e58aa90d260c1c2a682150822104c20382b70671085634992791b660ce20f0d4d51f6a552c95c84072a85037e4c786931fb60b5406f920d00320b44349852b0bea085206fc5f505aa037c1049477098202648618b1c81bf03f4349948f0a564bb41e5801905aa0b4420d81e1055e12ec816840503ce037c1ed8a54855f0064a70821580420ce20d5d1f3147105062db81408137026c75b419d86e634f20a0c72d0bb903068db8e76801b341c295854d1cf63c6403d8e830a4a17d465b8e7515421a3c1fe82c31cfa1a8c64283970c6a1fb464487f90e4e403c1d4844d0339001629486ef0dd20504280853f092a071c00281ab05b2303417082f70bea03041418273001a098c49c804316b210bc274841a818317d4294814109fe03020d5c0050a521bbc0a084ff092a363416f859d0bea0304141827304c6010c10a8b58818344ec994837c800b14a40a084ff000a06ac89d801d0bea096c1be40058a02050424a800501820aba002c52911ce1254541828304e6098c002925f284106ae29482830dde12540d5821589d208320d5c59d0a5209cc13181410a7e071c24a80c10f7a07bc48d86ee800b140427f8215060200145c689e7064d03062948017004a007c89d8d710506030413141418a7e071c35a852909fe2f04368857311ce1ba451085010d860f2c31281410356098c14181011ae23fe455688df003e064c541843306760acc93c8f571d3e3cec7aa95470c45050629484ff01fa097420d837b028100360068572868b2ecc83f43378192112a02ac9e11592305a006c00d27b6437a006c73900aa4e9c9d4865b001a1a6a02ac019114a015215fc7fb27b10a8e31a86ec853f092c751428fa3ca07fa13fd14103fd07860f0917680f717ac03d426f9d66395c75789a31d7509064fa8f9f13d507de2e292190b92247a0dac1f7094a21fa0b7c6590a2e1404284869908fa2cbc72c816f275106c6009801d044623ba07cc0ef0ee203e20d0c1790d5206820b0c161222906ae29f828904e60cda0bfc32b0aae423c1c386fd09e504ce44691c104dd044627b86b50d4216fc5e0409f8cbe18f4198922080bf1dc40754059910e0ce478c404d82220c9a010d48f1321006e07e9157003606c40d5809f036a0f4c0db921b0016107200dc0b7003206ac0d8804302661a3400d8687119e0f2c0268bc68037008409986950d2602dc0db81ab027a10f400d817f22c2070c6c292a11c4e185200dc6950d1a1a4c005921b0032107400d85670ac224d402c8d951a4e3d42010c043016e0064099868d036e486c005841d07961a1c00d8693126a15842b386950a9a06c40d5809f014a048c183813d231610f44d58af108360164010874b0e4a036c1d68d85028623441a386b90b62017c78382411cda25fc5fa806f256a28d202fcd27085609fc02f806f177104ce05b81b103560064021833b25fe04cc0f784bd2479099e20d910b083908f61eb82de847700c413141078652041a10bc6bd2039))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc108414d850e1bec62d411b8356102c013801901fa07b414381af0a2602bc04e932b060e0cc408d81e1029a0f7437d883918122e449a88c62829b15842b3814d0d6e271c1be41e181fe00ec14380e527923a4c42d81e121e21f9c420828f1991078663c8b9115c235a463141ab835e03fca2c83d3015e027499581ed050e15847fc90b112ea197c97b81bf05162b4410881ab03c22b72108cad10a2613949c4883918f22b8461187d31bb5082e1438c9f15da29bc6268329120d06be1438229081607b40578a170416084410a81ae845307b414380af142e082c108821518ee11bc78c80af03da0a1c50b820b042a31dc8308839208e318c0188b9122f2090c1be4215920e25a4585421198f225a4677420b850e27f454c890714bd081e5a787b70fb507b60f6809d18b107b604e8cc5013a07b45b041f78a9a11da0f6c09d03da102c64141ed83da02bc004895f0fbe411c19481f7013a4cac07f81ff194e0db42db88bf05062e8c99f9105182608e41988e7883ef027462c80af03da0274549932b050e4d3c3f2886303ee22fc3ca840b0fb62d820fbc5b703ee07e604e905483ef02742058ca683db02741438cc083c3457c25481fe81833a0c73d80c11ca5062634a868d05b62c8a0baca4b06c208a205ec0ff1cb502be05780bd027a07042508c95013a05d42628a972aaa2db437d8c4682eb02bc05e813d1c5e06240ba81c1040e42b464a801901fe04e4141840b013a2f5400484a1050e13143d18a97186a55545b686fb07ba317c5c58c53183e315c41c83770b72034441580cd1c2e43f43248c55083e5092057c0bd027a38bc0c480ff0272081c48790ad241a325400c80f50506078400680af0796018c004823d02c20d8c34341e1817a03fc0cb80e503c103567c48e791d4e03547bf41e19d323cbc7918e6301ab2afc05640af850e53f407f80bd0272081c14180af152a03549d3837c825f242c09740b5850e1e8c004809d244e555405a41b788f642642d284a5155d06be1438c4c83570a1c54c8ce108d633aa0cfca8d19c633720cecba1169e45e42358ca283331bec662418b813a0a1c0048c5b19821bec23584a119664c3ca3a842920f9061609381fe82db02749744167a2c2547a095c09d050e1c447a940c398b62e946548cc703fa555a04ec09d050603f4209840f01fe0a1c0048b9718fa311c64280d103fa2d3408f93a112be155c2a6855529de1f8c3f387df04b21e14408904718fe44cc8829179267e052c10d80c3011e37a47b4823502d20664055411b937a00347a0409d8506082c209840f013a04ac0b3818508fe046c19987a71b662ebc1a78bc68237082c04e93ed050e104c0b381e50256197420783c9030a11fc1e3850529fa0084018833117b2082c07e843701fe0114207930d05061b045b488e524ae0b7c131868702361c4a0b3c09d04164fb40959449086a2a9c84f412b813a217c90e881b0506104c207800903fe2e5c63e8c4718fe322464080d12a91047e1438009169a2e5c6238c8501bf16e487a409d86760ce414180df023e02741678a85235e104c141840f02550276207841305060cec08f80df067202741688a85235e04ae57482871f6a552ca77953327de447a08fc413050e15cca778f5281bf03f4a82833a813b03fc018809d067502d6143800917aa05b43c287e3106231644548c5a813302248df8dc280ff03b475a407b9d423c82027c5f5280a2bac20d83cb243d00d676e8f251e5227a477f400d813200d400685f500fe10e496c80b5009e026403d805d0a56163c11640b5806a10e405a8015002601ec02e80350a5600342fa8099003201fc5dd845f01ae182c94140d7803228a205ac04f006a14ac00685f50132006403f8439137e37f412a8bba809f0264027803500f6017400c800d0bea01fc29580fd04ba24e421c83fa8133003403d80b50a9a17d400492790316104c20381672a86552ca6a940f1f69013e0048035016a01ec71a800d0bea01fc29590b50042153402780d701be026421d813b0202183206fc0d7006a01ec02e800d0bea01fc29590b50042111c06f8f111db63c7c78983931d2d037e010852b001a17d485a913901bd035e2a6852b004200342fa90b500fe38d403d80b5006a002402780fd0132111c89c80d701bf04f451c40d780f6017471a800d0bea01fc29590b5004239847888edb1e3e3c4c01b900f200e0e7a04cc1af0246262c0e88a89027a041c97d8edb1e2622fc95c80d6809f498c04c819d009e06dc441831b0315013e104843b0276183201ac0211c6a013c7308eb3006a02d40b1807b00ba00342fa807f0a5642d42a68f111db63c7c7898f0f1dc214941cd8fff0fda1fdc3f987f90efe1dac41a84c907523c5c21a8f1b0d9e067c39484b1117a3942027c0b500f6017471a800d0bea01fc29590b50042037c08f8e651d6e3cd476f8ee120b60b0402787791e72067c21a8f3c823f28cc08f8e571ce20b04292880721c2067c73484351cd9047e55a8a33023e1fdc7ff8525279a2f6c75f8eed1e8e013c3af82c11e9e1dec55c84351eb5047e55a8a330efe1d8492e826f058235840958ee5086a54b206fcf231e4a3cc49d28e63006e149406f8ffe816b01ec02e8e3500423c6405a8f2b1e763d54292843b14663aec16090e1086a3d3205acf2b00423c6400693ab0169) (ReplayFast.packedGroup 6 0xd434e8001008e01dc78c4047860e1a7419340358506000414380350ae6011c02683070612034c32f8a82809b00041418047009a2a141998287006a1534013809d1f6228bc5f0892b17be2f3c5f18b7d0d9e2f5a026c047006a000404e8167013a00d49744047850e00d40f28573000200a4141810101ea03f4008809d01fe03947248b0d0cbe36b40f78aad02860564176869b0e46011c78c89c114160dc49c88387272a4f3474b87df238a021c04280f2808f00045c68035800200a4008840b079600d4339916f0486068c5bb8283004e02741438f1900122f543d19349231a067201ac0010a9a00d4199830908160a0c0088001013a0a1c7d8916f048600248118bed17a2037c5bf403587960004141809d1b6600d47d880470cbe09d2023c327021d00d61e58db30022000419d86950cbe011c1c585610ace0c1c01481230506040407a8027003245bc5828bb306a2163454a8aad028602d401380010a9600d2023c40b01fa00440c1826280530a0c08080f5004e000404e82870886046422284a100520c1c19d8333009a1a5403e840b07962aec0548db32022011c219407d800200a419d804d0d2a0ccc141810101ea056c04785a3150901360548283000200a41998a85009a0c1c22284a1013a05b415e92d4809b03fc000802906760ccc32f8307088a128407a8101088604641418027013a0f4ca2c80a9150a0c140ef82c90a122adc8088047a8ce01fc03e804d008d02a6000802906661114221810101ea009c04e902105da3254a1b81ee8053110c0148429013a111401384c7192a000407f80090a960582014c00101520c247598f1901ea04042218119050603f400880ff0052065c808850f181e0abc06040a981ea04042218119050603f4a4380290646404495084d2805311142508027000202740548f191d6600a49a48047124a142c12840a980022dda047c44501ea04042218119004e027414381e502b6122c80888ad298a212a014d3bd1e31009e000802700520cea013c029004e0004193809d01fe4afc78c8077050600342104077813a49e2014c635004f000401383270052009c183932c80532c24013c0270052102c6234027804e0044a0486ee809b000404e8287001207fc37d853918b6274c60d4029800200a4008833b013a065420b4029813a09a49958417004e004414380190dde21ec25092bf0df6316c6298c5d212a301a013c09d005200440008287001231645f58cc103fe140c1b487e70f22009c3774047801206145f5402980224f5a013c4a117d600240ff8127034e12e465c4011802214a4013825f0062000407f82871542079465b8029009a034c0ef81d703ce2c3400693db06b100a6013825f0002039407e80311e1e3bcc74b8f11011201dc054819704d50046000810101ea097c013803101fe039414180291e1e004416340298002009c5c6401180ee011c135922d054a1c2a000c0010c8603f4000802900621bbc25083070032027414382630506090c008840b10f64f2c004808f040e030a008c001005200c407e826300221bbc25088e7060e150c057809d01fe0a1c425945b01624f2c9d680ed0d6a1d6c871833881631534141811e802303f4000802900621bbc0788011023602c417d411b813a00a41838d7f06724cc409540f1805200c420595508053000401480fd050603c408d86ef04c6000476382870ae600042a1809d01fe212c8628b3e823701dc00040f1850603f40148001004e1bbc13184a10486102c9c3809d050e3c6495f93a3011e081a014c00102de06cc01440d18b5a1902047c6fb070100a6a4f8001815e07fc0008b6703da12a44508b4100030a0c0f680af013a0a1c08d8733000200a4995808f0d7e1bec3f2886301a225a40bf953f03921b2451340d1813a336a047c733013a4caca3183dd107a20fc43b886301a2027462e846f0aae0f8437e89a8805300040f680af0052518c05781ed02360004014809d26561ccc07f83dd107e218c06892f9065e05cc63d808f0316175a068ca1d03922982014c32b065255a40f1915e800307b4057802900020ca40688a27228227b2068c02900020ca408d8307015e027499581ed0b7247fc0fb92bc800300a4057809d2656046c0f680ff029a03c40008c1b03fe023c00440018b720c1c04e932b0e66292c5728c270cbe05e4539840b18ca518c068800107b903c60a68029060e046c0f680af013a03fc0d48a4b0cbe25bc14c88a301e22a0c53989bb031906a604e932b28c6062e2dc833d0e660f7495e8839046e411c4158271220a09b40e68243111e49448978c56829b00a418380af013a4cac08d81ed01fe2ac45ca8a1d062e2e0c04781bf1709023e8f2883b10ba410c2548367085a06a435484e1051a41ec2cb80a51f520c62014c1ed00521bec5c581ed023600a437d8733015e027499583dd107e218c41c9047029a102c07f80e50b7240c45aa80fd0a9a07fc62f8c531ad24cfc8829179180a086c04783311ed2471411a4029829a02bc04e811b03da03fc250946323fe404c31e90f11fa6111421e87e51786218c5d080290a9a11dc1e98331166a3f0c2d3414d815e07e208dc1ed015e082c0d781ed015e009c08d814d28c647fc194863d08ee3f4c9ed83cb0315053608d81ab015e02740d7932b03da0a1c0a68a47121644e4145829915a2)) (q (ReplayFast.packedGroup 6 0x8ce2f8936881c3172c070419580ba06520f9c897176107160f981c4845f130c061422d863e0b32114cba90895089614a8482842b3a8c0804211844a0402106c2cb241d082e2f8805d015100662e480188223197408842078c0a1af48864205801a1112058c3250aae26a437e861a81372ad404d4019803218aa000c001016101b6000806c831300640c441f980321732027c001009d008e000802280ab006402a41f7800208320f7c00104cd07b600c839c805f006401741e9800208ba0f1c019052d078600c83f283a300041df41c980320f920dfc00110e506de00c8a54836b000456b41b380020c3a0d7c00113dd06ae00c8c16835300044cc41a780021c0a0c9c0192abd063e00c855c831700042b241878002188206cc00101b1061600083c0830700045ac40db8032036a0bfc001187d05ce00c902682df0004a02416d800224e20b3c0011631058e000941c82c30004853415b8002265a0acc00113a90536000909a828f006497f414380322eca098c01913cd04b600c89568257000446241278032530a090c0191245047e00c8902823b006447c411b8002264a08cc0190f7d044600c8686821f0064469410180020a2207fc001134d03f600089ce81eb00044ec40f180022772073c00112f9039600089ae81bf00044cf40d58002276a069c0010835030e00089c2818300044ef40bd836e2dc42d28b6e800b003400240b58002006ca6540b3871233c2050c263014249ea058c273051102be18e832116c901362f886b527f500ae623802b19060134183840d00fa02cc03e840d000202bc187804d060e02d432f8331017a0dfc3f38773283a02c205ec5f10222250a05ac5f1009a4adc19d40af805646645a98001139e29b4037804d060e02d419d82a3193602bc22540b5805646645a98001139e29b4037804d060e0cc464c80af12a102ce000941d010731f4a508c88809b00ac0418731009a46640008b53139e29b44bc80af819202ba026c0830cda28640158001061e26043f38773009a2d4c4e78a6d00de138c05740b1a07231f2026c40d010619b450c80011e32158c14280b3283a0132041cc8701061cfca3840838cbe2864334818f081a020c0588f1918fe11b41cc40b3930e11b44e640b180022d944e88ca1214e528464740838cbe286432f8669031e1c3c2f882e48057136c05a8fd3005602cc6498669016200ac0598269010500ae05880bd0bea00aa05ec0b50df6128405e80b08107081439b80b5070e1f9c4208fd30162136c64983ef010606d464040bd8be24f5419d40b5860e2864059c5f51e0102c626d80b114324b847e940b18e7e197c0588307171a17d493540b199121bec2518c8109b6472459940af850a2e6a054c001083902760008418811f052432a80cd0bfe0b9a03ec001139501de0b18eb480db330c03689d880e3023c1348fc900ee0204143806507a2027478c807100124254142807d199627745d5844a80fb4d344b4807d13b101c603b8fc907a2027478c8081003217c42e7873f18920a144f1869d0016196c89e82b900e24ef448f80e705d207a204ec5e70bee0c9c184907f0eed023e2048fc880ff080c8d4903880fb24a4653407780ee0a1c2f892ad050a35747b282d7227a48cc13185070532096a03bc13d05c2003423b828504d201dc89c8081050e019403e407785c20b5c304800d050a0a1c84d82691f92020400c85f100ca221c1588187237601fc38383cd00ee2b8c8b685de80ff221c14282691f9202041438065079a01dc571846480fb4e1c03bcf19131607440cf833708d101b65d48950809b1cc44a8892901922e62023c6cb0c4500d612092f90d5500a609082b51d660aec77e40278a9624044924015804a00540594011828a051c3a84001800200d407e8c40800300d4014800d020203d400080ff004e0f4ca2c801101a618240268b0c802303fc014800d004e0f4ca2c8011017a011a013c011006a065c014800d01fa009c00080ff01ca2e34026922d01a9013664a8187118d00460008333006a00a408080f501fa009c04e80190022013421a813108763254067920d00020ccc553833b00521a2c183800d0506027407f830504ae2cca026d0890a963cb2008c00106660cec01a8029020203f400884a10c524c5c4ce806d22dd011e013809d08564f2a01ac001004e24940238029001a03fc141810101ea03f40138011000202748b793ad048600d4162807708160c2481140478052003407f80470506009c0088001013a51641e982c522de4e6419d8b4b282e064c464404780520034141810101ea009c000809d01fe07bc0239459025a0f4c162826b2731011e08080f503de00a40068283004e000407f804702b20ccc18484210f9a3c3a023c029001a009c00080ff08b200d60138001013a1f349de8f2a805300a40268001066651646d980ff006a0f4c023809d166500a603e8001009a0ccc01a80110676549c39180470052048c141810101ea03f403b809d16c228348318b5c80fb004407f8001009a0cec199865f006a040407a80fd004e01f40f783051b5a152c9d6407d80020134199803501fe0ceca7b802703be0bb49d683570a9501de54281590f4e36b40f7404d800200d40238283013a03fc78c869d009a3b9c08e80350002011c34e8f1900ee0274a66407781fe0a0c01a85c6809b) (ReplayFast.packedGroup 6 0x1f4206804d060e17c40178c7d12524adca4a406182c61044017828502c61024004804d0056014c2fa8307014217c40df805521e21cfc3ef863d22da411ca258697033a090c1194055801206fc23794cd00de03c2015c285009a0ccc015804d06660cec32f873f00e2113c2fa95270c6a038c00583d30822179ca7a901701020184263843b047618e49068054810327c40904061801602842f88009009a0cec39f83330cbe01c402985f501c6179c80b83d329ea104401d8f412a4e18d42e793bd02b24f24749806100de339c1868e6680e3013419987a700e2013419d873f00a617d419995270c6a038c8c184110a964eb49de4071809a0cec39f85f50666549c31a80e30a960652036c44b198901a611c8b2080a70024026830701c600bc7e98e6b02c610440df404d96a201c4040910708120f440328285005e013487f8c1900a603d41148cc480a701a40ff404d80e207fc0178285220e10240408065009a014c03680698df6241c0c2807f1959014e60c9106809b00bc142910708120f34038808100ca01a4250804d01da02c444383271b66014c195874e816301c40328081220e0f34204828500d2128402680ed0d860f442f885cf1e223e741cb87f110b213bc7c54069805e01a437d806c80d300bc44383271b6601a4076874f22be02c2029c053273502c61958cc2814f058c73040a1814202c420481d28143029c058840d060e1024050865d1665028605382850e7e02c42e0800b0be202841c540a78162102405340b18016168446d40538be21cec5e4400b8016014c071800b8bea002a016c01b0afa0902005cb51005a002c053c02b0671023e3e6869e811b0d947e140899a3a0402028ce6100a2014e03880f680a3014473080d31aba097410a40519cc2007c96e8d5d2016014c0288209170e069c38484ea80bf19d49bd882508f100be0048039188e023402f80390186311c5a0802f18aa31743d08088811b00bc62a80c3168200e4046808f18ba1e848cc8c5a811f487401c408d8072094c0ff80c3014e314c5a0806f03f640e46238c5f0186029c62980cb005e31540a58b4100de07ec01c89370ede1db43b987850f9e203443389651fc207140928c5d17a2104404f8c5b0f46035460285b722423efc2a8855506ea195c047814f0af206843cf405f80ba12fc128402f988e00bc01c8aa7083e36cc1d0840718a6017c0ff80c3017206b462b8c5f0f2620bc407867b0113104462d405f8072487462e80390012030c8cc8c5b16823764059402f980a00e40618b41017200241178b0903f60524044802f011a02c45c580c50eda2ef43e98c5f18ae07fc02f82430496459460d40c5818600e4117800903f640e4059cc2918a502c606480ef0ede1db43e790470439023601c80b9045e030c00481fb014a02343b68c0516822c24044802f0292315c1ba80a718a6032c079817b030207fc60d82090982475a053cc290071023607580c280bf05ec6028375018620ac079913101960f545438c52805f317c0a480c303f600e405c8375024605a43c087830f0e411c3e590430ee208745c5802f00be02945e880e9027a07340ff8c2b0349022601c81ad188d00be06181fb024605a43c0882b007202e462b8c5f00be2f4409e813f026e07fc61584bd02f625743c9913101e6306c20f83d50196495c0178c5280bf1e2443e878710c61e0c82180390172315c0ea81ff2332487462d80b118b900e6623822f0012030c62c82030072314c81c8771107e418462e805f18ce034c00480c320c2317432e82031126501c0f6863d18be0ccc90891c918ad017e0618c590406082c08a84df18be1284128403980be31640618b410012102462d81cb18ba02245c5822f0406082c4998937011a4744106883d107e073c06380c50f0a1dc40b8816b01d60c1c5bb822b00723a347438dcf0a4a1fb405581250e8902363a580c3168200242048c5b039631741178c6727ea1974885947502ae107c9008c571b4603ec7518c5f28424f4202fc40918b6030c62c822f16820024101820b12660e841e583af07f20f3462a8c671d0e3a2c7468e89029611548e885250aa215e4329883f0166017a044c08918b2002406189371266316c0088c4718ce029c409867b18a60ebc0bb40898012030c0648775234a2d02008c5b901920ddc10191d1041a33a4959822510722114033806b208e41ac446857b0112004404681331a2d00460b280f31ae600443d24133819204ca053c3a118b616e406180c906ee31643998203126e0024053817723a2083467482251072459c033806b208e41ac44687690f8a08840be80f282ef002462d80c318b2319c6d98c05105a2d02053c0090742030c0648c5918b61ccc1018933126e029c84a8c670cba36cc9008c0518ae52dc0bd82dc814f16e406483770e66080c8e8820d19d2089441c916700d6029c823906b111a15ec11080f3026705e40bb813280eb15ec044803300ea14443ac875d1fe2211c3b38291049103560618c5b1682376406a8c5d031e1e8a06ac00901aa030c11793ff18b503564a480d5070a2d8a129cb7717ee0f12128c5bb261d09064368192832b058c731418f832a063a11cc06f01c9063e31a850d21be1abc3588239031e02a211cc6350a1a526a11bc77707160de4129811c827302fc09c41ed8ad207b211ac05d1269))) (q (q (ReplayFast.packedGroup 6 0x3dec1e981df03ae04b4283801f255a36fc0dd40d796ca11bc06b408d8a8e10a4017808d16ca11bc0738a0f0196035c6d983a1180619f482040d789b600bc19c888704d2077437d408d804602347bd8fc3044e0f4c07181e91759023615f85470852008c13d84db041600bc6d980c3044610ac37d8307011a1eac23b935d25ce0f9c10b40d582a205540db920c800b00144ca40d38496008a068d4b90045033e2db8fd8819b159c09881db22a902b677582e08157355401140a78c7a00ca050c2d91f6200ca043c13d006501e606b803280e30b5c014803280cb0b7c019404592ce0b84019403f81ba06dc479403397a2019401f873501ca0024019804500824f9c4af87cc80cb1f9c004807125f62fbc3f288631022039401f8bdd00f22f94050867b028201948804079808a101c5ee4071808a01045f8803f17ba0114203807917c901a633780cc80672f740228407008a01045f88be500e22fbc3958069032e03941008371019600fc2db894b24564f9c84787e70fbe1f943b9881110c640e4899867b028200cc02587ff24a614cc3b187f90756193c0848c1080e31cac0728be5019601e40388979016101e63368b7700f101a65f2804500822fc41b0872b01ca032c022804100d21c344bc8b1a80f3039439590c1257224a44888915001201bc0334069808a082480c84c10e0a01a2033c0cb0b6e1cd410083710fce1f7c3f287731022218c81c83f71f7e019c29985970b2a472c2ad86a5109e03343fc8653075501a629b9088808b03940118079031e0114693804512122f4403c803f008a2fac101873316ee43047e987e30f0a01a49048d45039e029400484a117d611ac0b4812314ce28ec5f3406980d2002203ccbd117d62fbc4b48008808b00fc5f59067108a1fa45e890c1064e2fac01f8bd11bba419c42287e900f2430418380871a3a0264587804512be0e5204cd07f001a4f6a043cbd1007e2fe44af870c80f32fac01f9067108a1fa45e880792181015e32e878f08522b3402b8fbb25ea162a03ad0c10fce2044890857900664ae460185330096147406587df0fa602645608fdf00ea05143cb83f4810b00f4730405b9cc200f48834057885228ec0ef849880a7079c0e3830280a316dc5ad404180a2190c31a832700ae2f640f881ad080e014431a86430c2e498c36181ff005e002402087e30f92014c1168be680a730440a5805301e20fd4655405780a2015c88386430c6a0c9c053405792ee014625f949b0e7a017403684b5124e14543e384eb00b6075c1dd404193024d3c029403d80ca00f40288e96807b3c440208eb300ba3c7c78c8d7900ae00f42928fff0fee1dac3bf8065015602b40078087010a04a40af815d01f1015e759819b1e1d010678c8f1100ba01040678525255a4aac02b8edb1e260e5c3f687f30fe21fe4426883510b213240688f1708723c840f58f0e81a301049558057003e4ab478c82b3129a061c0cb82b9199e3ec4326843d0556070c33984b10322136c0cf40cf80ba3c7a03fc2db00fd03261278954818f099401140c589b60182060c32d08da052c6088453214a22ba044c009018201bc5b3400b80160222061c00b042100060058000817b002c64240b3801604ba058c00b16c502a600581ee8147002c0e840a1801606ba04ec00b034d024e005817e8123002c3dc408f80160792041c00b26450206005874680ff002ca47407d80162b42038c00b146d01b6005809c80a7002c663403f80162fb2012c00b0429008e0058100802f008c01f80170416063c01284b927aa0cec0294061801602a2012c023008600fc00b80252776063c029c3271cc2015478c40258046010c00b800b031e0cec19c864303de08f2011c06d04ba00942628613071e4a7ca588061002e01c421d86430c7e18b400680cf0052008c1a188fc80471b8436d820b031e0a9c02986650146008a038c06d004a1314030807105fa01e47308eb3055e3c6203cc18f064d01c6005801704161ba40368025098a4a74048825d29620b8421b80a901a6487c1d8842f01a2043c029862f02fd01b60058025098a4a7404980910c26005c105806d0876182c21b86e903ee060c038889108be02a41d7804c80e3002c17881a680db00942628017031e01b419d864305bd01b60c781f703060bb419c4025802e082c0c793d506760092011c00b1926263401195171d1500960308269002e082c377800d27aa0974036801d004a024c04b886d071e4474067802925a60634590406d84d24a72030c25d002e0184262807880c3002c080820b162e357400a8d37034e4a740ec918a802f098425f818f29364adc8c2806d002e00fc02180cf067601840ec8bd880db526c25f9185256e498c0c7929f253a0bf40678091003e0cec030c00b2936003417286b10c7e12fc58b92b70e7a063c0148327034e398445a83d30045014e08785912219013600580d2805700ac9e44045817a023a015c6cb1ddd002e026802b00a617d400585f100e201849709279050a45b407183390cd236cc5428127059e098c12a804503f10186015807100a617d40308409121a4ba2030c5f100a617d4015947d050a0134017807100c20c1c20b806d11620562036c06d173e0cdc656406d819601fc036407180c200ac2fa804d060e17c4206841100e200bca3e808300f901c6208802b00c2) (ReplayFast.packedGroup 6 0x28048428b0280a302ac12e80010566008c132802b031e0ccc175865f07a60bf415989630d22026ca4b8423124a01067988ef50cd63c9a015c3cf0001003e14c824b03e6077c7d3400180020042005c0511e5500060718000800f505416f40018066002c16782d5000e097400093c91d263c240158eef0bfa188c9d740078066002c16a82cf000e4f249d688c11e1216147774007801600cc131801b014a0b5416783070046001c336818f29ee22243ab8041005d001e005803304c6010c00d82d5059e0ce403882e3012a001c00b800e800f1e347918f33000e3bfa005c05f0066002c12e80010046028c125863d0066190c01982d1275a003c322920d03560ce202fc00b04ba00049e48fab00563bbc24993ae808303640ad8d4500f9003e06c80911cdd002e019800b0c7a00cc00582d1004609947a0800f06720b8c0208e711cbe395c72e8105067e15ec1228fcf0525010616882630c860ce40118041027202dc480805f005e01d419c405f8046099404d820900be4ebc9dc88c11d4619ac05d8ee280bf0ce4011827900e2030c56d404181b22224836916d040d003e7918f2b1d6a3bfc02890d28017002c0078e628017098c00b803300460b7c131800b032e017c198804080bf215401980ad00ee4ebc4a28ebd16e6201a005c023005e00cc297861300f6017c06c800b0a35017e3c68f231e623ad4799805f206a1b248af407b85be136c02f80d9246a0a8419c81db29ee1d0458881b880bf3c8c7958f2f1e66014402f400f9ce239bc7358e571ce6397433a86cb0c3e21ac4388ff10efa031c2bd8247048a3fac0078d63005d01de056894500563bbc3798675153500760118ea3003901d60049555015249e49f54071a782008a00ec0d9003901ae0ad92b900f501a6038815b020e27ca033c0850021015ea4a838680a301dc731404b86520cac0644041a9ee490416782d1188a110c1a090d11a3a47bc059843303be41349fa401f8102004c047401d805e056c03e807b0122503a00cc307005e008c04e832b06520c4438b801903622922008c011003a48740208b67005e002400e80ff009607fc008866d169a23c4058840700a2007a025c02f00960db40ff404b80822d9a00fc0b111ea07f4893840700ce2d6a00ec0ff003a0044260801100122d9400e8b4d008244443828407004609945878b67005e02c499a87e510c61f9c40887730fbe0cb40fe87d3016200bc39a88f511e22d6c54b8b39019616dc8909039019e3efc9158103011615e42a980750c96450c3ce401d969a01045b38009005e00445b281ff01624cd43f288630fce20443b987e3104207f439a836d11ea23c400f8b5b0b6e448433d9039019e3efc915801d011615e4299804b00d6154c5af80c101722d7200fc407002100763f0885d0fbe0dc43538069113900460178041003e00cc5b092bf16ce00748a08b0903fe004454b938922be4ef406284a100ae10aa008c00907063c349de8010803f0024017831f003b00bc02080b101fe2d9c5b0889904fe4ef45a6801f003900465b088f500210106020818f257d03460c7821e8113441c53680fd16a601bc1948e6080cf019c88f405388ee00ca027c3af07a5004e006856700ba008c06d80992432014c027874103c62c9406b801302cd013e011805304e6036c06885610ace017402780d70045013e04c800d243205b402780a10b224c5203dcc3d1455014e00683d1031e0174029807b011102ce0dc802281132c24044407b801a486400a802301a205bc06b4053801a486401185610ace197c02980b3013a01ea06dc0dd01a2008c006809924322c3c00a80a10226036c154865f027623ba06ec0d1004601740fa8d5481b704f406840d7801a028403dc3d1001a486404c80d10ac2159c03d805d01c203340f4871880f7063c01792190132017403d80331aaa098c00a80a3049616846d1811d25ce344420381b10432077c24d84a1174e08c43eb915f16c101ee90c809900ba355413181b90146302c2d092e70bf20a7420382b3031e00bc336843d094201ec189817522bd01ee73093cb272a4ec403d40d1801a0112064ca6113fe2a6c3ea8a528127024c0364015802a008a023ce731c9e011c738402b80564eb2046c55702c101ce12e81b700e604340d840899cc219340444011816223c407f8011162502161398e5a80e3092c03e40599432015601780af006604f4183888701aa008c02a86d7007e0324022864504310156011813d01aa017402a82f900e101561118301053606dc6aa401d803a034401787d1108a1fa439b84db00b244e4183818a803b007402a813d011a1284102405581a2136c19d832700aa0212068c08d0942034401984a1031e00bc06b8fd327120c7466f40d7803a035c09d820481af00742b381530cba136c1e5804d25b2036c08c842f039204c2068c13d2a35023601786fb060e44e4584401d805e02340de86fb0046128400e865d22ba034400a801303f1007604681bd067200f472d808d01ba004c00e83b702ae04443b280d681bb136c25094cd01a3008c0a9915d036e00545d381c0811b008c01791391b664b34a6c8307076e1bec0db84a103c226e4064833b205204c48ae80d0803f008c2a38429003e14fc046910b1b66088c5ff408d9ef6035a00fc5470852008c139808d22160ebc04980d728ca)) (q (ReplayFast.packedGroup 5 0x8c12e8017003a02547318f23028e00dc02040238012014400c8075012e002c02e826300b2014403c814700c5002e00c802f060e153410d80050366004402b9383047d002600c80210012258c1e78695004d002600580190042002403283c30672020403d80d505de00fc02e844520222e1c0fc805904c5002600c802100461a540048963004f00642b38341188a02dc05681430169008e1e780098012002e00c802100ca019c2b385610d1a01742218007013a4b9c0a185f30171002619c80190042026c076800b00110066011805d000200f4015805d0002014c00c4023803201740c780010022396c04293990156008c0fa80a300a5008e02e800100224e640178019031e0264519802306d60da420a80911401008e02e8001008a029c00cc02300aa0174000803d1e320064026804f24f1006602e8001007a00640118209004e004472d805f03ea00a408b8072804f017401c402380ba0064000802700ba00640008011005e031c00a9399010a0d747308f1f1e3a0da41b58ef30a3a15ec1228ff110ae16642ab80df00de27fa00cc0190065003e011800f0065001e003803280d301a40114085810a008a05cc0cd004501ce1598073004500fe019803f004500b6159802c816f0acc9a240b5856608da059c29f0045027e04f80328163008c1598230815f0acc05a40ad83b6008a054c4d500650296a74803281470acc509409d97f600ca04dd2350065025e25e8022812b45ac0114091961e008a041c2b3101501ee14d803280ef09dc0114075826e00ca038c2cf0065019e198803280bf09e40114059849a008a028c13f00650066000802f00460044028803d00b200d400c827304964e5c1af85d6803305340088023036a55646ae92dd04fa0062028c0010046004404282b31cb606d47528051032e016450a8e611e3a3c7c759851d0f623c42028c011273200bc0288035110e0ca4195835f2ad238f45294051802206d472d82651de63c7c1e990cf1e221524548866b1e2a2cec80a904b01720132020c097008100e60008023007a019c0da402b805e0c740084027807a0056057802e8003038c00a806100564874015818f002a0004159826b03290056071801504ba009c0288001056635bc012804c804f014400a801b00020acc12e80230666034405f80b704ca0bac06182f3044607e404d9497202a009c020401580a20f4c02f803900e201341d983ff002a2e9a038c13b026a433ca2d811f02e6013201cc00100be014418380390012070400584a1098a0dac0cc405f80a200041598d6e80a3008c017805100020acc183802b031e00449d6886f06d60da4041811b053e) (q (ReplayFast.packedGroup 4 0x63c071826301a60044017800300d20652002c00300c200c400080031fb61a5480c80310002003403280031fb6019c0028007001302cc03640058062000405586131f59000e00183d10031000e001800b001d000e0028019001a000c009805d001200bc0088055110e00d419487d7065602948514005801e0064006800300260174002802f00220284055828b03ea002444380a5009500267888a910011003e00c800d00060112005c00300320034050801300ba00bc00a801f1e3e3c3c788808306d62a440698e130af63bca004cf0f1e3e3c843658492800700641e8801900ba0024001801b047602ac0d1805900161a3404392750276064a005c00322ae0022001c0190012002c346800f002e000c021802d24e9000e00b800f0032008400582350cda00bc004830700ba098c01d80b1034601dc7318f311e663c8c76e812b1d323bfc0c4847f26f6083c02487e70bfa3ca435187ed0fba4754109810b0d92000c0458484802f003c004805d015e02aa007c0190042002c11a866d005e0024183854d00ba01c4007801704ba0094246875700d601f200bc00b0022006401082350cda017413180d300fe04c42fc801701b2011c73240179cc60bd4799400f80ce02ac309900880170f3c063800b00120ce4007801100e2017403a8051012e) (ReplayFast.packedGroup 3 0x18001000a00ac00340058022000c000800514ae02f47ed801100b6023478e4005831e0004001802f19120014004805b1e1e0db490e81a880130014001809f14810016001802f000202240038003031e32240548004800f058c02d4005805e0044194914113ed00060038009000a02bc00480310002000c7ed818f000a49d4346808f0156098c0d1807701a60c1423f81d70fde529a004c0310002000c0029275001a258c175844300123342003c00300c100160028087000a001c12e80310002000c7ed806702da024a003c005024600c400080031fb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31347 : (runProg 6 (evenMask 217) (s31347,get4 s31347 0) p31347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h76 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z4920 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2010 104),Z5596,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R Z6563 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3866,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1181,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1181,Z1181⟩,⟨Z2317,(R (R (R Z5756 u36 36) u38 38) u102 102),Z2317,Z2317⟩,⟨Z3094,Z6826,Z3094,Z3094⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4244 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1390,Z5170,Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3245 63),(R (R (R Z7217 u18 18) u82 82) u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4738 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z5427,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3432,(R Z7634 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R Z4960 u76 76),Z941,Z941⟩,⟨(R Z2104 u42 42),(R Z5659 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2989 u42 42),Z6619,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,(R (R Z5062 u84 84) u96 96),Z1268,Z1268⟩,⟨Z2348,(R Z5788 u36 36),Z2348,Z2348⟩,⟨(R Z3123 u108 108),(R (R Z6914 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z455,(R (R Z4436 u38 38) u102 102),Z455,Z455⟩,⟨Z1407,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2544 49),Z6019,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,Z4767,Z691,Z691⟩,⟨Z1765,(R (R Z5475 u38 38) u102 102),Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6216 u18 18) u82 82) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3498,(R (R Z7724 u94 94) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z995 u24 24),(R (R Z4981 u36 36) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5705,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3009,(R Z6683 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R Z295 u102 102),(R Z4100 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1300,Z5112,Z1300,Z1300⟩,⟨(R u106 Z2387 106),(R (R Z5811 u38 38) u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3175,(R (R Z7052 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4556 u36 36) u38 38) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1456,(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2632 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7255 u18 18) u82 82) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4849 u36 36) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1812,Z5519,Z1812,Z1812⟩,⟨(R u127 Z2840 127),Z6292,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5010 u76 76) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2237 u108 108),(R Z5728 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4176,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5145 u96 96),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2477,Z5861,Z2477,Z2477⟩,⟨Z3215,(R (R Z7179 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z579,Z4674,Z579,Z579⟩,⟨Z1504,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1504,Z1504⟩,⟨Z2681,(R Z6152 u108 108),Z2681,Z2681⟩,⟨Z3359,(R (R Z7291 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),Z4890,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z5548 u36 36),Z1911,Z1911⟩,⟨Z2886,(R Z6455 u98 98),Z2886,Z2886⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2062 104),(R Z5605 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2947 113),(R Z6583 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5044 u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2327,(R (R (R Z5760 u36 36) u38 38) u102 102),Z2327,Z2327⟩,⟨Z3099,(R Z6858 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z423 1),Z4340,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1395,Z5189,Z1395,Z1395⟩,⟨(R u113 Z2531 113),Z5982,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5454 u36 36) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R (R (R Z6195 u18 18) u82 82) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3437,(R Z7640 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z963,(R Z4966 u76 76),Z963,Z963⟩,⟨(R u106 Z2110 106),(R (R (R Z5663 u36 36) u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2994 106),(R Z6655 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4068 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1282,(R Z5068 u84 84),Z1282,Z1282⟩,⟨Z2364,(R (R Z5793 u38 38) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3128 63),(R Z6977 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4498,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1411,(R Z5235 u84 84),Z1411,Z1411⟩,⟨(R u113 Z2568 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,(R Z4782 u84 84),Z695,Z695⟩,⟨(R Z1788 u36 36),Z5484,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,(R (R Z6222 u18 18) u82 82),Z2790,Z2790⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),(R Z4989 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2191,(R (R Z5711 u36 36) u96 96),Z2191,Z2191⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4114 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1310 u18 18),(R Z5128 u36 36),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2401,(R (R Z5815 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3194,(R Z7102 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4600 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R (R Z5266 u84 84) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z730 15),(R Z4858 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z5528,Z1817,Z1817⟩,⟨(R u127 Z2850 127),(R Z6312 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3566⟩⟩,⟨⟨⟨Z147,Z3832,Z147,Z147⟩,⟨Z1145,(R (R Z5015 u36 36) u76 76),Z1145,Z1145⟩,⟨Z2248,(R Z5740 u96 96),Z2248,Z2248⟩,⟨(R u127 Z3063 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4198 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,(R Z5151 u36 36),Z1366,Z1366⟩,⟨(R u104 Z2495 104),Z5869,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3225 u94 94),(R (R Z7184 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z586,Z4688,Z586,Z586⟩,⟨Z1512,(R Z5299 u84 84),Z1512,Z1512⟩,⟨Z2690,Z6168,Z2690,Z2690⟩,⟨Z3378,(R Z7333 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),Z4899,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),(R (R Z5554 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2897 104),(R Z6500 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4931 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2073 104),(R (R Z5619 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2956 113),Z6595,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z5051 u76 76),Z1254,Z1254⟩,⟨Z2331,(R Z5774 u36 36),Z2331,Z2331⟩,⟨Z3110,Z6889,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4385 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z5208 u84 84),Z1399,Z1399⟩,⟨(R u113 Z2535 113),(R Z5992 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7228 u18 18) u82 82) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4749 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5461 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R (R Z6200 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3456,Z7664,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R Z967 u84 84),(R (R (R Z4970 u38 38) u76 76) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2116 106),(R (R Z5675 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3001 106),Z6663,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4078 u76 76) u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1287,(R Z5091 u96 96),Z1287,Z1287⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5803 u38 38) u102 102),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4508,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1424,(R Z5243 u84 84),Z1424,Z1424⟩,⟨Z2594,(R Z6063 u98 98),Z2594,Z2594⟩,⟨(R u63 Z3271 63),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,Z4820,Z708,Z708⟩,⟨Z1797,Z5497,Z1797,Z1797⟩,⟨Z2806,(R (R Z6227 u18 18) u82 82),Z2806,Z2806⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),(R Z4998 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2204,(R (R Z5716 u36 36) u96 96),Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6715,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4138,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,Z5135,Z1318,Z1318⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5826,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,(R (R Z7123 u94 94) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4608 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5272 u36 36) u84 84),Z1493,Z1493⟩,⟨Z2654,(R Z6132 u98 98),Z2654,Z2654⟩,⟨Z3325,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),(R Z4866 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1863 104),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2860,Z6348,Z2860,Z2860⟩,Z3579⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3848,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5019 u36 36) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5747 u96 96),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3079,(R (R Z6762 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4217 u38 38) u84 84) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R Z5156 u36 36),Z1375,Z1375⟩,⟨(R u49 Z2511 49),(R (R Z5886 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u94 94),(R (R Z7189 u18 18) u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z590,Z4708,Z590,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2697 u84 84),(R (R Z6176 u18 18) u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3395,(R Z7436 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z758,(R Z4908 u76 76),Z758,Z758⟩,⟨Z1977,(R (R Z5558 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6539 u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4935 u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5653 u36 36) u96 96),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2972,(R Z6611 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R Z5055 u76 76),Z1262,Z1262⟩,⟨Z2343,(R Z5784 u36 36),Z2343,Z2343⟩,⟨Z3119,(R (R (R Z6906 u18 18) u82 82) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z5222 u84 84),Z1403,Z1403⟩,⟨(R u113 Z2540 113),Z6007,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,(R Z4758 u36 36),Z676,Z676⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5465 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2775 u22 22),(R (R Z6211 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3463,Z7683,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z4977 u76 76),Z980,Z980⟩,⟨(R u106 Z2172 106),(R (R Z5679 u38 38) u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3005 106),Z6672,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z284,(R (R (R Z4086 u38 38) u76 76) u102 102),Z284,Z284⟩,⟨Z1292,(R Z5104 u96 96),Z1292,Z1292⟩,⟨(R u106 Z2380 106),(R (R Z5807 u38 38) u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3163 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,(R (R (R Z4520 u38 38) u96 96) u102 102),Z502,Z502⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5249 u38 38) u84 84) u102 102),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6083 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7251 u18 18) u82 82) u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4838 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1801,(R Z5510 u96 96),Z1801,Z1801⟩,⟨(R u63 Z2815 63),(R (R Z6232 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z1065,Z1065⟩,⟨Z2229,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z6737 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4156 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5139 u38 38) u96 96) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5855,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R (R Z7175 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4616 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R (R Z5276 u36 36) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2668 u36 36),Z6140,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3351,(R (R Z7287 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4872 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z5540 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6428,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3861,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5751 u96 96),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3087,(R Z6818 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u104 Z392 104),(R Z4230 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1382,(R (R Z5161 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z5955,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4720,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z6185 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3413,(R Z7587 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),Z5583,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R (R Z6551 u98 98) u108 108),Z2912,Z2912⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z4923 u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2013 104),(R (R Z5598 u36 36) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2940 113),Z6571,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3868,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5030 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2318,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2318,Z2318⟩,⟨Z3095,Z6827,Z3095,Z3095⟩⟩,⟨⟨Z406,(R Z4246 u84 84),Z406,Z406⟩,⟨Z1392,Z5171,Z1392,Z1392⟩,⟨(R u113 Z2528 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4739 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z5432 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2732 113),(R (R (R Z6191 u18 18) u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3433,(R Z7637 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z4962 u76 76),Z960,Z960⟩,⟨(R Z2105 u42 42),(R Z5660 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2990 u42 42),Z6623,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z244,Z4036,Z244,Z244⟩,⟨Z1273,(R (R Z5063 u36 36) u84 84),Z1273,Z1273⟩,⟨Z2351,(R (R Z5790 u38 38) u102 102),Z2351,Z2351⟩,⟨Z3124,Z6920,Z3124,Z3124⟩⟩,⟨⟨Z459,Z4454,Z459,Z459⟩,⟨Z1408,(R Z5231 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2546 49),Z6023,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,(R (R (R (R Z7238 u18 18) u82 82) u94 94) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4770 u84 84),Z692,Z692⟩,⟨Z1783,(R (R Z5477 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2781,(R (R Z6218 u18 18) u82 82),Z2781,Z2781⟩,⟨Z3500,(R (R Z7726 u94 94) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1023,Z1023⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5706,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u106 Z3010 106),(R Z6684 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z300,(R Z4106 u76 76),Z300,Z300⟩,⟨Z1301,Z5114,Z1301,Z1301⟩,⟨Z2390,(R (R Z5812 u38 38) u102 102),Z2390,Z2390⟩,⟨Z3177,(R Z7057 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z512,(R (R Z4590 u38 38) u102 102),Z512,Z512⟩,⟨Z1465,(R (R Z5262 u84 84) u96 96),Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6107,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R Z3316 u96 96),(R (R (R Z7256 u18 18) u82 82) u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z4850 u38 38) u96 96) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1813,(R Z5521 u96 96),Z1813,Z1813⟩,⟨(R u127 Z2846 127),Z6300,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3561⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5011 u76 76) u96 96),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2238 u108 108),(R Z5729 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4178,Z349,Z349⟩,⟨Z1341,(R Z5146 u96 96),Z1341,Z1341⟩,⟨(R Z2478 u40 40),Z5862,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3217,(R (R Z7180 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨Z580,Z4678,Z580,Z580⟩,⟨Z1506,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1506,Z1506⟩,⟨Z2684,Z6156,Z2684,Z2684⟩,⟨Z3372,(R (R Z7292 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),Z4892,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,(R Z5550 u36 36),Z1912,Z1912⟩,⟨(R u88 Z2889 88),Z6472,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2063 104),(R Z5606 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2952 113),Z6587,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z5045 u76 76),Z1235,Z1235⟩,⟨Z2328,(R Z5762 u36 36),Z2328,Z2328⟩,⟨Z3101,(R Z6875 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z424 1),Z4356,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1396,Z5190,Z1396,Z1396⟩,⟨(R u113 Z2532 113),Z5983,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4745 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R (R (R Z6196 u18 18) u82 82) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,(R Z7641 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z4967 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2112 106),(R Z5671 u36 36),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2995,(R Z6656 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4070 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1283,(R Z5069 u84 84),Z1283,Z1283⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5794 u38 38) u102 102),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3137 63),Z6978,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4500,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1412,(R (R Z5236 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u113 Z2569 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z702,(R Z4815 u96 96),Z702,Z702⟩,⟨(R Z1789 u36 36),Z5486,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2794 86),(R (R Z6223 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),(R Z4990 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2192,(R (R Z5713 u36 36) u96 96),Z2192,Z2192⟩,⟨(R u63 Z3019 63),Z6703,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4116 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1311,(R (R Z5129 u38 38) u102 102),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5816 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,(R Z7107 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4602 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5267 u84 84) u96 96),Z1490,Z1490⟩,⟨Z2645,Z6123,Z2645,Z2645⟩,⟨Z3320,(R (R Z7269 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4859 u36 36) u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1850 104),Z5529,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2852 127),Z6320,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3572⟩⟩,⟨⟨⟨Z152,Z3842,Z152,Z152⟩,⟨(R Z1150 u24 24),(R (R Z5016 u36 36) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2249,(R Z5741 u96 96),Z2249,Z2249⟩,⟨Z3068,(R (R (R Z6759 u18 18) u82 82) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4202 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,(R Z5153 u36 36),Z1369,Z1369⟩,⟨(R Z2503 u108 108),Z5870,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3226 u94 94),(R (R Z7185 u18 18) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z587,Z4692,Z587,Z587⟩,⟨Z1513,(R Z5300 u84 84),Z1513,Z1513⟩,⟨Z2694,(R (R Z6170 u18 18) u82 82),Z2694,Z2694⟩,⟨Z3380,(R Z7338 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4904 u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),(R (R Z5555 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2898 88),(R Z6503 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4932 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2074 104),(R (R Z5621 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2958 113),Z6600,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1256,(R Z5052 u76 76),Z1256,Z1256⟩,⟨Z2339,(R Z5775 u36 36),Z2339,Z2339⟩,⟨Z3112,(R (R Z6901 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4386 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1400,Z1400⟩,⟨(R u113 Z2536 113),Z5995,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4754,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5462 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R (R Z6202 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3458,(R Z7678 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z4973 u76 76),Z969,Z969⟩,⟨Z2135,(R (R Z5676 u38 38) u102 102),Z2135,Z2135⟩,⟨Z3002,Z6667,Z3002,Z3002⟩⟩,⟨⟨Z275,(R (R Z4080 u76 76) u96 96),Z275,Z275⟩,⟨Z1288,(R (R Z5093 u38 38) u102 102),Z1288,Z1288⟩,⟨(R u106 Z2375 106),(R (R Z5804 u38 38) u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3153 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z491,(R (R (R Z4517 u38 38) u96 96) u102 102),Z491,Z491⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5245 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2597 49),Z6067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z710,Z4822,Z710,Z710⟩,⟨Z1798,Z5504,Z1798,Z1798⟩,⟨(R u63 Z2808 63),(R (R Z6228 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R Z5000 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2212,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2212,Z2212⟩,⟨(R u63 Z3030 63),Z6719,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4142,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1324,Z5136,Z1324,Z1324⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5828,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3199,(R Z7127 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4610 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R (R Z5273 u36 36) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2658,Z6135,Z2658,Z2658⟩,⟨Z3326,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),(R Z4867 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5534 u96 96),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2870,(R Z6411 u98 98),Z2870,Z2870⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3854,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1156 88),(R (R Z5020 u36 36) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5748 u96 96),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3083,(R (R Z6763 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4218 u38 38) u84 84) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1376,(R (R Z5157 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u49 Z2512 49),Z5930,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3233 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z591,Z4712,Z591,Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2698 u84 84),(R (R Z6182 u18 18) u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3397,(R Z7567 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z759 15),(R Z4909 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,Z5573,Z1990,Z1990⟩,⟨(R u88 Z2903 88),(R Z6540 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4936 u76 76) u84 84),Z917,Z917⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2978,(R Z6612 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R Z4006 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,(R Z5056 u76 76),Z1264,Z1264⟩,⟨Z2344,(R Z5785 u36 36),Z2344,Z2344⟩,⟨(R Z3120 u108 108),(R (R (R Z6907 u18 18) u82 82) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4428 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5223 u84 84),Z1404,Z1404⟩,⟨Z2541,(R Z6011 u108 108),Z2541,Z2541⟩,⟨(R u127 Z3259 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R (R Z4759 u38 38) u102 102),Z688,Z688⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5469 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6212 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3464,Z7684,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z4978 u76 76),Z990,Z990⟩,⟨(R u106 Z2181 106),Z5685,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3006,(R Z6675 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1294,(R Z5105 u36 36),Z1294,Z1294⟩,⟨(R u106 Z2381 106),(R (R Z5808 u38 38) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3164 127),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4538 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5254 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2622 113),Z6091,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R (R (R (R Z7252 u18 18) u82 82) u98 98) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z719,(R (R Z4840 u38 38) u102 102),Z719,Z719⟩,⟨Z1808,(R Z5511 u36 36),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z6252 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5006 u76 76) u96 96),Z1075,Z1075⟩,⟨Z2230,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R (R Z6748 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4168,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),(R Z5140 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2454,Z5857,Z2454,Z2454⟩,⟨Z3209,(R (R Z7176 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4618 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1499,Z1499⟩,⟨(R Z2671 u36 36),Z6147,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3352,(R (R Z7288 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4873 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),(R Z5541 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6436,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3596⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3862,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1162 88),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2295,(R Z5752 u96 96),Z2295,Z2295⟩,⟨Z3088,(R Z6819 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z393 88),(R Z4234 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1387,(R (R Z5162 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u49 Z2524 49),Z5959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3240 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4733 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3417,(R Z7618 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z763 15),(R Z4917 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),Z5585,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),(R (R Z6552 u98 98) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R Z4924 u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6572,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5034 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2319,(R (R (R Z5758 u36 36) u38 38) u102 102),Z2319,Z2319⟩,⟨Z3096,(R (R Z6834 u94 94) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4334 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z5184,Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z5967,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4740 u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5443 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3434,(R (R Z7638 u94 94) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R Z4964 u76 76),Z961,Z961⟩,⟨(R Z2107 u42 42),(R Z5661 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2991 u42 42),Z6624,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z247,(R Z4050 u76 76),Z247,Z247⟩,⟨Z1274,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1274,Z1274⟩,⟨Z2352,(R (R Z5791 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6929,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z460,Z4464,Z460,Z460⟩,⟨Z1409,(R Z5232 u84 84),Z1409,Z1409⟩,⟨(R u49 Z2547 49),Z6031,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R (R Z4773 u84 84) u96 96),Z693,Z693⟩,⟨(R Z1786 u36 36),(R (R Z5478 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2783 86),(R (R Z6219 u18 18) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3505,(R Z7731 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3764,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z1045 u22 22),(R Z4987 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5707,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u106 Z3011 106),Z6691,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4108 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1304,(R (R Z5118 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u106 Z2393 106),(R (R Z5813 u38 38) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3182,Z7095,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4592 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1469,(R (R Z5264 u84 84) u96 96),Z1469,Z1469⟩,⟨(R u113 Z2634 113),Z6112,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R (R Z7261 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z4853 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,(R Z5522 u36 36),Z1814,Z1814⟩,⟨(R u127 Z2847 127),(R Z6307 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1129,(R (R (R (R Z5012 u36 36) u38 38) u76 76) u102 102),Z1129,Z1129⟩,⟨(R Z2240 u108 108),(R Z5731 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z6754 u18 18) u82 82) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4182,Z353,Z353⟩,⟨Z1343,(R Z5147 u96 96),Z1343,Z1343⟩,⟨(R Z2479 u40 40),Z5863,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3220,(R (R Z7182 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z581,Z4680,Z581,Z581⟩,⟨Z1507,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1507,Z1507⟩,⟨Z2685,Z6159,Z2685,Z2685⟩,⟨Z3373,(R Z7321 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),Z4896,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,(R (R Z5551 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u88 Z2892 88),Z6482,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2064 104),(R Z5607 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2953 113),Z6588,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1236,(R Z5046 u76 76),Z1236,Z1236⟩,⟨Z2329,(R Z5763 u36 36),Z2329,Z2329⟩,⟨Z3106,(R Z6876 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z426 1),Z4370,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,Z5191,Z1397,Z1397⟩,⟨(R u113 Z2533 113),(R Z5990 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4746 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5458 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R Z7642 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R (R Z4968 u76 76) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2113 106),(R (R Z5672 u38 38) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2997 106),Z6659,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4072 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1285,(R Z5071 u84 84),Z1285,Z1285⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5795 u38 38) u102 102),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4502,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,(R (R Z5237 u36 36) u84 84),Z1413,Z1413⟩,⟨(R u113 Z2572 113),(R Z6059 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z704,(R Z4816 u36 36),Z704,Z704⟩,⟨Z1791,Z5487,Z1791,Z1791⟩,⟨(R u86 Z2797 86),(R (R Z6224 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1052 86),(R (R Z4991 u76 76) u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2197,(R (R Z5714 u36 36) u96 96),Z2197,Z2197⟩,⟨(R u63 Z3023 63),Z6712,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4122 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1314 u18 18),Z5130,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5823,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z7114,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4604 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1491,(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),Z1491,Z1491⟩,⟨Z2647,(R Z6128 u94 94),Z2647,Z2647⟩,⟨Z3321,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z732 15),(R Z4862 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),Z5531,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,Z6328,Z2855,Z2855⟩,Z3574⟩⟩,⟨⟨⟨Z153,Z3845,Z153,Z153⟩,⟨(R Z1151 u24 24),(R (R Z5017 u36 36) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2252,(R Z5742 u96 96),Z2252,Z2252⟩,⟨Z3071,(R (R Z6760 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4206 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,(R Z5154 u36 36),Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z5871,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u94 94),(R (R Z7186 u18 18) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z588,Z4694,Z588,Z588⟩,⟨Z1516,(R Z5301 u84 84),Z1516,Z1516⟩,⟨(R Z2695 u84 84),(R (R Z6172 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3392,Z7368,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),(R Z4906 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),(R (R Z5556 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2899 104),(R Z6512 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4933 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5623 u38 38) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2961,Z6607,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,(R Z5053 u76 76),Z1259,Z1259⟩,⟨Z2340,(R Z5777 u36 36),Z2340,Z2340⟩,⟨Z3115,(R (R Z6904 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4387 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z5214 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2537 113),Z5999,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,Z4756,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5463 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,(R (R Z6204 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3460,(R Z7679 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R Z4975 u76 76),Z978,Z978⟩,⟨(R u106 Z2168 106),(R (R Z5677 u38 38) u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3003 106),Z6668,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4081 u36 36) u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1289,Z5094,Z1289,Z1289⟩,⟨Z2377,(R (R Z5805 u38 38) u102 102),Z2377,Z2377⟩,⟨(R u127 Z3154 127),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5246 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2598 49),Z6079,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7248 u18 18) u82 82) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z712,Z4825,Z712,Z712⟩,⟨Z1799,Z5505,Z1799,Z1799⟩,⟨(R u63 Z2811 63),(R (R Z6230 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),(R Z5001 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2214,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2214,Z2214⟩,⟨(R u63 Z3031 63),Z6728,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4146 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5834,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,(R Z7166 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4612 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R (R Z5274 u36 36) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2660,Z6136,Z2660,Z2660⟩,⟨Z3327,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4870 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5538 u96 96),Z1871,Z1871⟩,⟨(R Z2880 u40 40),(R Z6412 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3591⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3858,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1158 88),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2265 u42 42),(R Z5749 u96 96),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3085,Z6767,Z3085,Z3085⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z4219 u38 38) u84 84) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1377,(R (R Z5159 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u49 Z2514 49),(R Z5934 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,Z4714,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2699 u84 84),(R (R Z6183 u18 18) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3399,Z7577,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4910 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),Z5574,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6547 u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R (R Z4955 u76 76) u96 96),Z922,Z922⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5655 u96 96),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2986 u42 42),Z6615,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4014 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1265,(R Z5059 u84 84),Z1265,Z1265⟩,⟨Z2345,(R Z5786 u36 36),Z2345,Z2345⟩,⟨(R Z3121 u108 108),(R (R Z6911 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4430 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,(R (R Z5224 u84 84) u96 96),Z1405,Z1405⟩,⟨(R u49 Z2542 49),(R Z6012 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,Z4762,Z689,Z689⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5471 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6214 u18 18) u82 82) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3465,Z7685,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4979 u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5686,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u106 Z3007 106),(R Z6676 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1295,(R (R Z5106 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2384,(R (R Z5809 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4548 u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1447,(R Z5257 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R (R Z6102 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7253 u18 18) u82 82) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4843,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1809,(R (R Z5512 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R Z6255 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5008 u76 76) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2235,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4172,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1338 u82 82),(R Z5143 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2475 u40 40),Z5859,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3211,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z569,(R (R Z4620 u38 38) u102 102),Z569,Z569⟩,⟨Z1501,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1501,Z1501⟩,⟨Z2678,Z6148,Z2678,Z2678⟩,⟨Z3353,(R (R Z7289 u18 18) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4874 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5542 u36 36) u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6448,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3613⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3863,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1165 88),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2300,(R (R (R Z5753 u36 36) u38 38) u102 102),Z2300,Z2300⟩,⟨Z3091,Z6820,Z3091,Z3091⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4240 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1388,(R (R Z5163 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z5960,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4734 u76 76) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5421 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,(R Z7626 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z764 15),(R Z4918 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),(R Z5587 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),(R Z6556 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),(R (R Z4925 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2061 104),(R Z5604 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2946 113),Z6579,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5043 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2326,(R (R (R Z5759 u36 36) u38 38) u102 102),Z2326,Z2326⟩,⟨Z3097,(R (R Z6843 u98 98) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4336 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z5187,Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z5981,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4741 u36 36) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R (R Z5445 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R (R (R Z6194 u18 18) u82 82) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3436,(R Z7639 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,(R Z4965 u76 76),Z962,Z962⟩,⟨(R Z2108 u42 42),(R Z5662 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,Z6628,Z2992,Z2992⟩⟩,⟨⟨Z249,(R (R Z4054 u76 76) u84 84),Z249,Z249⟩,⟨Z1280,(R Z5065 u84 84),Z1280,Z1280⟩,⟨Z2358,(R (R Z5792 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R Z6971 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R (R Z4478 u38 38) u102 102),Z471,Z471⟩,⟨Z1410,(R Z5234 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2549 49),(R (R Z6034 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R (R (R Z4775 u38 38) u84 84) u102 102),Z694,Z694⟩,⟨(R Z1787 u36 36),(R (R Z5480 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2788 86),(R (R Z6220 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R Z1046 u22 22),(R Z4988 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),Z2189,Z2189⟩,⟨Z3013,Z6695,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z305 15),(R Z4112 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1307,(R Z5127 u96 96),Z1307,Z1307⟩,⟨(R Z2398 u102 102),(R (R Z5814 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3185,(R Z7096 u94 94),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4598 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1470,(R (R Z5265 u84 84) u96 96),Z1470,Z1470⟩,⟨(R u113 Z2635 113),Z6119,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R (R Z7263 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z4855 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R (R Z5523 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u127 Z2849 127),(R Z6311 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3564⟩⟩,⟨⟨⟨Z146,Z3831,Z146,Z146⟩,⟨Z1141,(R (R Z5013 u36 36) u76 76),Z1141,Z1141⟩,⟨Z2241,(R Z5739 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,Z4188,Z354,Z354⟩,⟨Z1364,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1364,Z1364⟩,⟨(R u104 Z2494 104),Z5867,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3224,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z585,Z4686,Z585,Z585⟩,⟨Z1510,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1510,Z1510⟩,⟨Z2687,Z6163,Z2687,Z2687⟩,⟨Z3375,(R Z7332 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),(R (R Z5553 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6495 u94 94) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4929 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2065 104),(R Z5613 u36 36),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2955 113),Z6591,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1241,(R Z5047 u76 76),Z1241,Z1241⟩,⟨Z2330,(R Z5766 u36 36),Z2330,Z2330⟩,⟨Z3108,(R (R Z6884 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z434 65),Z4374,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z5192,Z1398,Z1398⟩,⟨(R u113 Z2534 113),(R Z5991 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4747 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5460 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3455,(R (R Z7647 u98 98) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z4969 u36 36) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2115 106),(R (R Z5674 u38 38) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2998,Z6660,Z2998,Z2998⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4076 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1286,(R Z5072 u84 84),Z1286,Z1286⟩,⟨(R Z2371 u42 42),(R (R Z5802 u38 38) u102 102),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4506,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1414,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1414,Z1414⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6062 u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u63 Z3270 63),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z706,(R (R Z4817 u38 38) u102 102),Z706,Z706⟩,⟨Z1796,Z5495,Z1796,Z1796⟩,⟨(R Z2800 u102 102),(R (R Z6226 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2198,(R (R Z5715 u36 36) u96 96),Z2198,Z2198⟩,⟨(R u63 Z3024 63),(R (R Z6714 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4134,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1317,Z5134,Z1317,Z1317⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5824,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z7117,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4606 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5271 u36 36) u84 84),Z1492,Z1492⟩,⟨Z2652,(R Z6131 u98 98),Z2652,Z2652⟩,⟨Z3324,(R (R Z7281 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),(R Z4864 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1854,(R (R Z5532 u36 36) u96 96),Z1854,Z1854⟩,⟨Z2859,Z6336,Z2859,Z2859⟩,Z3575⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨(R Z1153 u24 24),(R (R Z5018 u36 36) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2261,(R Z5746 u96 96),Z2261,Z2261⟩,⟨Z3073,(R (R Z6761 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4210 u84 84) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R Z5155 u36 36),Z1371,Z1371⟩,⟨(R u49 Z2510 49),Z5872,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3228 u94 94),(R (R Z7187 u18 18) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z589,Z4696,Z589,Z589⟩,⟨Z1519,(R Z5303 u84 84),Z1519,Z1519⟩,⟨(R Z2696 u84 84),(R (R Z6174 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3394,Z7431,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z757 79),(R Z4907 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R (R Z5557 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u88 Z2900 88),(R Z6535 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4934 u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5624 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R Z5054 u76 76),Z1260,Z1260⟩,⟨Z2342,(R Z5783 u36 36),Z2342,Z2342⟩,⟨(R Z3118 u108 108),(R (R Z6905 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4402,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R Z5218 u84 84),Z1402,Z1402⟩,⟨(R u113 Z2538 113),Z6000,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R Z4757 u96 96),Z671,Z671⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5464 u36 36) u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2764,(R (R Z6210 u18 18) u82 82),Z2764,Z2764⟩,⟨Z3462,Z7682,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R Z4976 u76 76),Z979,Z979⟩,⟨(R u106 Z2169 106),(R (R Z5678 u38 38) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3004,Z6670,Z3004,Z3004⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1291,Z5103,Z1291,Z1291⟩,⟨Z2378,(R (R Z5806 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u127 Z3162 127),(R (R (R Z7043 u18 18) u82 82) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5247 u84 84) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2610 49),Z6080,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7249 u18 18) u82 82) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z715,(R (R Z4829 u38 38) u102 102),Z715,Z715⟩,⟨Z1800,Z5509,Z1800,Z1800⟩,⟨(R u63 Z2814 63),(R (R Z6231 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R (R (R Z5002 u36 36) u76 76) u96 96),Z1064,Z1064⟩,⟨Z2215,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R (R Z6731 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4154 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5138 u36 36) u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5853,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,(R (R Z7173 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4614 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R (R Z5275 u36 36) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2665,Z6139,Z2665,Z2665⟩,⟨Z3328,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4871 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1886,(R Z5539 u96 96),Z1886,Z1886⟩,⟨(R Z2881 u24 24),Z6420,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3593⟩⟩,⟨⟨⟨Z174,Z3860,Z174,Z174⟩,⟨(R u88 Z1159 88),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5750 u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3086,Z6781,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4220 u38 38) u84 84) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1381,(R (R Z5160 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z5954,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),(R (R (R Z7192 u18 18) u82 82) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4716,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5309 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R (R Z6184 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3412,(R (R Z7583 u94 94) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4911 u36 36) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),Z5581,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6548 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z4957 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨Z2083,(R Z5658 u96 96),Z2083,Z2083⟩,⟨(R Z2988 u42 42),Z6616,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4016 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R Z5061 u84 84),Z1267,Z1267⟩,⟨Z2347,(R Z5787 u36 36),Z2347,Z2347⟩,⟨(R Z3122 u108 108),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4434 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R (R Z5225 u36 36) u84 84),Z1406,Z1406⟩,⟨(R u49 Z2543 49),Z6015,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z4766,Z690,Z690⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5473 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z6215 u18 18) u82 82) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3467,Z7687,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4980 u76 76) u96 96),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5704,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u106 Z3008 106),(R Z6679 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4098 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1298,Z5111,Z1298,Z1298⟩,⟨(R u106 Z2386 106),(R (R Z5810 u38 38) u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3166 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4554 u36 36) u38 38) u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1452,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7254 u18 18) u82 82) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4847,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1810,Z5517,Z1810,Z1810⟩,⟨(R u127 Z2837 127),Z6264,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5009 u76 76) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z6751 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4174,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5144 u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2476 u40 40),Z5860,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3214,(R (R (R Z7178 u18 18) u82 82) u98 98),Z3214,Z3214⟩⟩,⟨⟨Z578,Z4636,Z578,Z578⟩,⟨Z1503,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1503,Z1503⟩,⟨Z2679,(R Z6151 u108 108),Z2679,Z2679⟩,⟨Z3355,(R (R Z7290 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4875 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R Z5547 u36 36),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6450 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3864,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1167,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1167,Z1167⟩,⟨Z2313,(R (R (R Z5755 u36 36) u38 38) u102 102),Z2313,Z2313⟩,⟨Z3093,(R Z6824 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4242 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1389,(R (R Z5164 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4737 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1627 u24 24),(R (R Z5422 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3420,(R (R Z7633 u94 94) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z765 15),(R Z4919 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2009 104),(R (R Z5589 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2930 49),(R Z6559 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31347 ok31347)
