import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s19273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469676) (lf 90117) (lf 90117)) (node (lf 33538930286613) (lf 8707628905994274553894) (lf 33538930286613) (lf 33538930286613)) (lf 1925351) (lf 3342701)) (node (node (lf 13892706439) (lf 138554572243056) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897460) (lf 1769670) (lf 105565532897460) (lf 105565532897460)) (lf 7584210991) (lf 138549404860460)) (node (node (lf 51129237020685) (lf 16375677044) (lf 51129237020685) (lf 51129237020685)) (lf 1035945575395639430) (lf 136905775325369) (lf 360472)) (node (node (lf 162731479343140) (lf 97866467393556) (lf 162731479343140) (lf 162731479343140)) (lf 12618104422856248672278) (lf 17249050873) (lf 105557411594280))) (node (node (node (lf 1409392645) (lf 119858847760436) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025317) (lf 1062942977796046890) (lf 134702591025317) (lf 134702591025317)) (lf 15906676901) (lf 3391869)) (node (node (lf 12013756563) (lf 990902981514461258) (lf 12013756563) (lf 12013756563)) (lf 1126004372998013082) (lf 140753663541484) (lf 1135009371618508858)) (node (node (lf 1319067) (lf 1098968476816801804) (lf 1319067) (lf 1319067)) (lf 6241755211) (lf 16980599019) (lf 1116998268757737496)) (node (node (lf 59926403964941) (lf 972892978165727252) (lf 59926403964941) (lf 59926403964941)) (lf 16644776150) (lf 3424537) (lf 1135009369000722472))) (node (node (node (lf 13355901063) (lf 9150449853951027707962) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418983) (lf 990893079265771576) (lf 135801968418983) (lf 135801968418983)) (lf 15906726091) (lf 136352529055768)) (node (node (lf 98966516703364) (lf 9933226004) (lf 98966516703364) (lf 98966516703364)) (lf 68723839311917) (lf 68727597867093) (lf 9664004112)) (node (node (lf 4362346521) (lf 12348489740) (lf 4362346521) (lf 4362346521)) (lf 1695823) (lf 141304224719085) (lf 819740897712635932)) (node (node (lf 16174669969) (lf 765702100633337892) (lf 16174669969) (lf 16174669969)) (lf 9224371956933029675210) (lf 3359031) (lf 16643981352))) (node (node (node (lf 13624500363) (lf 13690896460) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 1622076) (lf 66524279136297) (lf 66524279136297)) (lf 110016824881924623227781164) (lf 10939433000)) (node (node (lf 1261038684137005076) (lf 12349145144) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 11806492703664705601592) (lf 7986798647) (lf 10469212184)) (node (node (lf 88255274414894044026257412) (lf 6567779561946705330196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7583932433) (lf 2105535) (lf 9297996768450533867548)) (node (node (lf 8929061901273753084066) (lf 8707691955289546227748) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 121510666272924) (lf 3260741) (lf 1135007169977434156)))) (node (node (node (node (lf 1204357) (lf 11677630510) (lf 1204357) (lf 1204357)) (node (lf 64325255864341) (lf 13288914982) (lf 64325255864341) (lf 64325255864341)) (lf 1990891) (lf 3539313)) (node (node (lf 9731956873) (lf 13289119756) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487979) (lf 1062968273408983122) (lf 33539064487979) (lf 33539064487979)) (lf 16175194287) (lf 12080930868)) (node (node (lf 85837127663781805736280076) (lf 909808493555515404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 120410416455883) (lf 141303956054201) (lf 864790088797028376)) (node (node (lf 102816082649227) (lf 8117396136133673811988) (lf 102816082649227) (lf 102816082649227)) (lf 135804250415303) (lf 17249018049) (lf 138546786959400))) (node (node (node (lf 303109) (lf 7527136373262611120182) (lf 303109) (lf 303109)) (node (lf 1098979476296319140) (lf 1062968270724628522) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16040911047) (lf 3408255)) (node (node (lf 29139004497941) (lf 90169080578060) (lf 29139004497941) (lf 29139004497941)) (lf 35738222026781) (lf 7718199347) (lf 12886237248)) (node (node (lf 1269911) (lf 828755793682972684) (lf 1269911) (lf 1269911)) (lf 761933) (lf 16846250171) (lf 1117004865827602456)) (node (node (lf 59927477723149) (lf 990910675210174484) (lf 59927477723149) (lf 59927477723149)) (lf 51133398278219) (lf 3490077) (lf 1135012667535654952))) (node (node (node (lf 79174032212100) (lf 138550948364346) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 118760544862264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16846250187) (lf 819744752848519196)) (node (node (lf 5838921751) (lf 90169080774692) (lf 5838921751) (lf 5838921751)) (lf 68723570810909) (lf 136905641320629) (lf 105562780467216)) (node (node (lf 105563922071696) (lf 129749620326412) (lf 105563922071696) (lf 105563922071696)) (lf 999912930287337614) (lf 9445872513900345131228) (lf 10469343260)) (node (node (lf 16107552912) (lf 972870989006585892) (lf 16107552912) (lf 16107552912)) (lf 1810525) (lf 3359035) (lf 11677319212))) (node (node (node (lf 81000834017446539126980612) (lf 13825114190) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524816023605) (lf 118761349333052) (lf 66524816023605) (lf 66524816023605)) (lf 139104396091621) (lf 131952334995496)) (node (node (lf 10537361547) (lf 129751499767868) (lf 10537361547) (lf 10537361547)) (lf 12953526433) (lf 16712130775) (lf 98959536488472)) (node (node (lf 1026919682161262724) (lf 90169885884436) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12470512453668838203410) (lf 2023663) (lf 9150449837458353291292)) (node (node (lf 1482805) (lf 1062939679261163556) (lf 1482805) (lf 1482805)) (lf 778327) (lf 3162451) (lf 1116994970222805036)))) (node (node (node (node (lf 1204359) (lf 7527136372163099492404) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 14496874534) (lf 64324987297813) (lf 64324987297813)) (lf 8929278100447367282850) (lf 3309941)) (node (node (lf 5570207763) (lf 12819136548) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 134154512400466) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040911023) (lf 100066497560630)) (node (node (lf 990879889489084564) (lf 747687700647411724) (lf 990879889489084564) (lf 990879889489084564)) (lf 8634058124478226456770) (lf 1121531563521802424) (lf 918834384642424856)) (node (node (lf 1053937981793255562) (lf 945837291111677972) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9076798002144061571270) (lf 3285391) (lf 12080021544))) (node (node (node (lf 90169886703749) (lf 112162400469046) (lf 90169886703749) (lf 90169886703749)) (node (lf 1499191) (lf 9002839868166017318962) (lf 1499191) (lf 1499191)) (lf 15503777959) (lf 918823943845543952)) (node (node (lf 83418980840614172431630340) (lf 111059801817100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 68723570860085) (lf 16443662515) (lf 13825761358)) (node (node (lf 1237135) (lf 118758664650764) (lf 1237135) (lf 1237135)) (lf 7315628109) (lf 68727732084845) (lf 16643981336)) (node (node (lf 11745452175) (lf 120956211920916) (lf 11745452175) (lf 11745452175)) (lf 121510733439131) (lf 3309861) (lf 1117004865827602472))) (node (node (node (lf 1006739467) (lf 9298077853035035983936) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558581) (lf 115461069619256) (lf 35737953558581) (lf 35737953558581)) (lf 1941613) (lf 1080953531236483100)) (node (node (lf 14429642887) (lf 91268592402470) (lf 14429642887) (lf 14429642887)) (lf 516151) (lf 136905641205941) (lf 119856431841296)) (node (node (lf 417827) (lf 990902974870536204) (lf 417827) (lf 417827)) (lf 647245) (lf 1139548161054703836) (lf 7084360458003596869660)) (node (node (lf 32439284441139) (lf 6789203550022498926628) (lf 32439284441139) (lf 32439284441139)) (lf 68725718605853) (lf 3350935) (lf 918833285130780716))) (node (node (node (lf 3154239495) (lf 138552290541646) (lf 3154239495) (lf 3154239495)) (node (lf 35737953443865) (lf 1769532) (lf 35737953443865) (lf 35737953443865)) (lf 1135039063399416036) (lf 100066497314860)) (node (node (lf 14698111123) (lf 134153707257972) (lf 14698111123) (lf 14698111123)) (lf 1663171) (lf 16577781975) (lf 327704)) (node (node (lf 56628540137479) (lf 91269397528596) (lf 56628540137479) (lf 56628540137479)) (lf 1089990970752647314) (lf 9445859000902036996286) (lf 10469670940)) (node (node (lf 64325255864371) (lf 972892979239469092) (lf 64325255864371) (lf 64325255864371)) (lf 876645) (lf 3391835) (lf 13690830892)))) (node (node (node (node (lf 1335435) (lf 9298077846437966217268) (lf 1335435) (lf 1335435)) (node (lf 134702591025331) (lf 101166478721066) (lf 134702591025331) (lf 134702591025331)) (lf 958565) (lf 3449251)) (node (node (lf 12013707411) (lf 108864470335530) (lf 12013707411) (lf 12013707411)) (node (lf 138001260044443) (lf 134155183489116) (lf 138001260044443) (lf 138001260044443)) (lf 8657969261) (lf 1135007172595253302)) (node (node (lf 120957017759892) (lf 108862657298444) (lf 120957017759892) (lf 120957017759892)) (lf 8634058124478159274122) (lf 8389615707) (lf 864793387331960856)) (node (node (lf 24741897609229) (lf 1098959680723976212) (lf 24741897609229) (lf 24741897609229)) (lf 9076798001593970114710) (lf 3326221) (lf 1116992771199516712))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957911) (lf 1098976173398392882) (lf 101717107957911) (lf 101717107957911)) (lf 7315742763) (lf 10939105304)) (node (node (lf 810733704834072708) (lf 134149546344460) (lf 810733704834072708) (lf 810733704834072708)) (lf 35738221977645) (lf 16846315699) (lf 16912769148)) (node (node (lf 1318945) (lf 101159096745996) (lf 1318945) (lf 1318945)) (lf 14765629642) (lf 114852675792889672121417788) (lf 10469310492)) (node (node (lf 131403384971407) (lf 6272640672762163413028) (lf 131403384971407) (lf 131403384971407)) (lf 138003407855819) (lf 3457327) (lf 688168))) (node (node (node (lf 11476787339) (lf 131954281152576) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558569) (lf 1098997068683182136) (lf 35737953558569) (lf 35737953558569)) (lf 68726792233005) (lf 98966985670696)) (node (node (lf 1261025489527685140) (lf 11409621034) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1564855) (lf 1117027414004498612) (lf 85764591550488)) (node (node (lf 1466531) (lf 1769484) (lf 1466531) (lf 1466531)) (lf 647185) (lf 115457138689183988937637950) (lf 7527109337371195686940)) (node (node (lf 133602945179827) (lf 9002812838871671652388) (lf 133602945179827) (lf 133602945179827)) (lf 121510733389981) (lf 3522881) (lf 864791188308672556))) (node (node (node (lf 13892722831) (lf 16912449620) (lf 13892722831) (lf 13892722831)) (node (lf 106115288719541) (lf 1062970465587003452) (lf 106115288719541) (lf 106115288719541)) (lf 1135039063399366860) (lf 1335340)) (node (node (lf 8043618171440365453450) (lf 1769608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 118211393151111) (lf 1693423836756623416) (lf 100059182366744)) (node (node (lf 1035923583015338118) (lf 891810592686751764) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 64327135158293) (lf 8658067521) (lf 9298275991627431346204)) (node (node (lf 29140480991253) (lf 120957285662756) (lf 29140480991253) (lf 29140480991253)) (lf 1925349) (lf 3514795) (lf 13825065004))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 16107044908) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 64325524332597) (lf 801731997163995174) (lf 64325524332597) (lf 64325524332597)) (lf 1990887) (lf 3285391)) (node (node (lf 13892968591) (lf 9127321660) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475188) (lf 15839314028) (lf 136351858475188) (lf 136351858475188)) (lf 16175194347) (lf 11678277678)) (node (node (lf 51131384569877) (lf 1099008060578234476) (lf 51131384569877) (lf 51131384569877)) (lf 8486466157489704943750) (lf 141303956283609) (lf 136347495268376)) (node (node (lf 1400875) (lf 9002812830075578630164) (lf 1400875) (lf 1400875)) (lf 1540295950055694358) (lf 17249050865) (lf 112155286667304))) (node (node (node (lf 2483134469) (lf 131953475846196) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025301) (lf 13288947754) (lf 134702591025301) (lf 134702591025301)) (lf 16443547813) (lf 3416479)) (node (node (lf 14161240211) (lf 1769663) (lf 14161240211) (lf 14161240211)) (lf 9224227823600260169882) (lf 1990771) (lf 918839888039215168)) (node (node (lf 1319063) (lf 765703198936973324) (lf 1319063) (lf 1319063)) (lf 7315497035) (lf 16980599003) (lf 1135012667535654936)) (node (node (lf 33538124849165) (lf 8117513229723985657876) (lf 33538124849165) (lf 33538124849165)) (lf 16644776150) (lf 3490073) (lf 918839882200645672))) (node (node (node (lf 13356032135) (lf 9298023806540972556346) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418967) (lf 12348522552) (lf 135801968418967) (lf 135801968418967)) (lf 15906726059) (lf 89620666974236)) (node (node (lf 1237015) (lf 1098959682066612244) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 112434528969722038816768052) (lf 837748699420786704)) (node (node (lf 10805813393) (lf 1062950674377408524) (lf 10805813393) (lf 10805813393)) (lf 131405532717255) (lf 141304224719069) (lf 837755296490553372)) (node (node (lf 16174817425) (lf 891806195713916964) (lf 16174817425) (lf 16174817425)) (lf 9224371956933029675162) (lf 3424567) (lf 16912449576))) (node (node (node (lf 909820593553129611) (lf 131955086458956) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 66524279136281) (lf 118760812396604) (lf 66524279136281) (lf 66524279136281)) (lf 139104396091627) (lf 119857706909736)) (node (node (lf 3959660571) (lf 1062950676256882744) (lf 3959660571) (lf 3959660571)) (lf 96718788228421268288241696) (lf 7986667575) (lf 1116978477548142616)) (node (node (lf 98967120789636) (lf 6789140490831622602772) (lf 98967120789636) (lf 98967120789636)) (lf 925713) (lf 2056439) (lf 7527136358968959959068)) (node (node (lf 8929043885775664726162) (lf 9002839860469435924516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 138553297944732) (lf 3293509) (lf 918836583665713196)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (node (lf 33538661720085) (lf 111061815083046) (lf 33538661720085) (lf 33538661720085)) (lf 1925315) (lf 3178869)) (node (node (lf 10805715081) (lf 1564684) (lf 10805715081) (lf 10805715081)) (node (lf 32439015923739) (lf 1098997070428012626) (lf 32439015923739) (lf 32439015923739)) (lf 16040943823) (lf 1135006073083625524)) (node (node (lf 121506572230805) (lf 118757188075532) (lf 121506572230805) (lf 121506572230805)) (lf 129206509478091) (lf 1153058410315284696) (lf 918833285130780696)) (node (node (lf 129205167055019) (lf 101165002326036) (lf 129205167055019) (lf 129205167055019)) (lf 119311441649815) (lf 17248952513) (lf 819754091852234792))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (node (lf 1098979476296319124) (lf 129753781469226) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16040911015) (lf 3441023)) (node (node (lf 46731190542357) (lf 91268592222220) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311931) (lf 16577896691) (lf 1116999922857476160)) (node (node (lf 1269903) (lf 93462515236876) (lf 1269903) (lf 1269903)) (lf 893005) (lf 16846119099) (lf 13825064984)) (node (node (lf 1433647) (lf 14496727060) (lf 1433647) (lf 1433647)) (lf 104576584825608357357961242) (lf 3490079) (lf 927853678659469352))) (node (node (node (lf 9195012228) (lf 9298276008120105762874) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651826838) (lf 13289062456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16846250155) (lf 837759151358033948)) (node (node (lf 12282159251) (lf 11006967844) (lf 12282159251) (lf 12282159251)) (lf 68723570745373) (lf 139104664576181) (lf 112159850332176)) (node (node (lf 303139) (lf 1622028) (lf 303139) (lf 303139)) (lf 1071978770998050958) (lf 1153060609606975724) (lf 1080949679992438812)) (node (node (lf 131954281660560) (lf 93469494558756) (lf 131954281660560) (lf 131954281660560)) (lf 51133398294605) (lf 3391803) (lf 819754091852234796))) (node (node (node (lf 81000834017453136398098442) (lf 117661569302606) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339638497305) (lf 14093533244) (lf 31339638497305) (lf 31339638497305)) (lf 132507057823949) (lf 136352529055784)) (node (node (lf 12550643867) (lf 134149546344508) (lf 12550643867) (lf 12550643867)) (lf 17248559289) (lf 16712130743) (lf 100059182333976)) (node (node (lf 1026919682161262724) (lf 9002749779680795328532) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1089990970954113218) (lf 2023615) (lf 9298023790048298139676)) (node (node (lf 33538930286643) (lf 1098968476816998436) (lf 33538930286643) (lf 33538930286643)) (lf 1827035) (lf 3227987) (lf 918839882200645676)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593222676) (lf 120957419880486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7852630117) (lf 3252619)) (node (node (lf 5570453523) (lf 12819152934) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 14765719644) (lf 102816351084699) (lf 102816351084699)) (lf 16040714415) (lf 981884785264377910)) (node (node (lf 990879889489084564) (lf 765702099425329164) (lf 990879889489084564) (lf 990879889489084564)) (lf 8043708269824413548682) (lf 1153058410315055288) (lf 12214255640)) (node (node (lf 1053944578863022218) (lf 118757188403220) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8191327264458147414166) (lf 3178765) (lf 864791188308672552))) (node (node (node (lf 9597689991) (lf 9150503894947532996662) (lf 9597689991) (lf 9597689991)) (node (lf 65424633258023) (lf 118759201669170) (lf 65424633258023) (lf 65424633258023)) (lf 1108016365720617126) (lf 10939924496)) (node (node (lf 83418980840616371454885892) (lf 115457848393740) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33539064438813) (lf 16577880275) (lf 1335380)) (node (node (lf 1564823) (lf 11408850956) (lf 1564823) (lf 1564823)) (lf 6241755149) (lf 70926889558125) (lf 1135043453861691416)) (node (node (lf 16040452267) (lf 9003001981259928535060) (lf 16040452267) (lf 16040452267)) (lf 138003542139083) (lf 3326245) (lf 1135019264605519912))) (node (node (node (lf 2885787659) (lf 113262583201856) (lf 2885787659) (lf 2885787659)) (node (lf 31339772813353) (lf 990910677626093624) (lf 31339772813353) (lf 31339772813353)) (lf 68727060930637) (lf 1116982328255512604)) (node (node (lf 14429905047) (lf 11141185574) (lf 14429905047) (lf 14429905047)) (lf 516143) (lf 139104664461493) (lf 131951059927056)) (node (node (lf 1351843) (lf 13556596748) (lf 1351843) (lf 1351843)) (lf 7583948877) (lf 1153060609204256988) (lf 98966515908636)) (node (node (lf 92487031301390908245950482) (lf 801730897652367396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68725718556701) (lf 3408193) (lf 98961684070444))) (node (node (node (lf 9731956875) (lf 14362001492) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023593) (lf 129756868476988) (lf 66524816023593) (lf 66524816023593)) (lf 1080994218402152652) (lf 102265520603180)) (node (node (lf 12550627467) (lf 13557104714) (lf 12550627467) (lf 12550627467)) (lf 1728707) (lf 16577781943) (lf 136347495235608)) (node (node (lf 127005875364007) (lf 9002758786880050085908) (lf 127005875364007) (lf 127005875364007)) (lf 6241820755) (lf 2105473) (lf 1134992876326518812)) (node (node (lf 33538661834789) (lf 14496858148) (lf 33538661834789) (lf 33538661834789)) (lf 942187) (lf 3490139) (lf 1117004865827602476)))) (node (node (node (node (lf 1335443) (lf 113261777895476) (lf 1335443) (lf 1335443)) (node (lf 134702322573477) (lf 8707691958588081111082) (lf 134702322573477) (lf 134702322573477)) (lf 7852564517) (lf 3506553)) (node (node (lf 14161191059) (lf 12819185706) (lf 14161191059) (lf 14161191059)) (lf 855786745484361882) (lf 1657395039200723052) (lf 864793393975787578)) (node (node (lf 270359) (lf 945846087204503564) (lf 270359) (lf 270359)) (lf 1679437) (lf 8389615675) (lf 1116994970222805016)) (node (node (lf 59926403964965) (lf 13288767508) (lf 59926403964965) (lf 59926403964965)) (lf 16644776150) (lf 3293461) (lf 1135007169977434152))) (node (node (node (lf 11208351879) (lf 9298276005921082507318) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669491) (lf 1098997068280528946) (lf 135802102669491) (lf 135802102669491)) (lf 7181262891) (lf 13086588952)) (node (node (lf 85771907383428) (lf 81372987752468) (lf 85771907383428) (lf 85771907383428)) (lf 35738221977629) (lf 16309182643) (lf 1135039058432458864)) (node (node (lf 2214830105) (lf 909828284765110284) (lf 2214830105) (lf 2214830105)) (lf 15839371466) (lf 139105067245805) (lf 1116978477548240924)) (node (node (lf 8781505959233624260750) (lf 747687702123823140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 120410684874907) (lf 3162419) (lf 14362001448))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558553) (lf 120958627840056) (lf 35737953558553) (lf 35737953558553)) (lf 110016382146554406048989228) (lf 102265520603176)) (node (node (lf 10330428900450345598996) (lf 1098971776694517802) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1564847) (lf 1135041812513980596) (lf 85764859985944)) (node (node (lf 1351717) (lf 129756868476940) (lf 1351717) (lf 1351717)) (lf 7583948817) (lf 2105595) (lf 102265050841116)) (node (node (lf 102816485367955) (lf 828752495416639524) (lf 102816485367955) (lf 102816485367955)) (lf 139103053766813) (lf 3547567) (lf 918834384642424876))) (node (node (node (lf 11745222795) (lf 131955757547606) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 15838576700) (lf 136901614297269) (lf 136901614297269)) (lf 1957999) (lf 1597484)) (node (node (lf 1286173) (lf 14765064284) (lf 1286173) (lf 1286173)) (lf 1035945575865442498) (lf 1693423836756607032) (lf 102258474057752)) (node (node (lf 1035927981061849222) (lf 7748434233061047418900) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7852499029) (lf 8658034801) (lf 98959536521256)) (node (node (lf 64324987412517) (lf 129753378816036) (lf 64324987412517) (lf 64324987412517)) (lf 1990885) (lf 3162467) (lf 688172))))) (node (node (node (node (node (lf 1106053) (lf 16643981356) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 11140562982) (lf 31339638464533) (lf 31339638464533)) (lf 1892547) (lf 3408241)) (node (node (lf 7600842263877932630150) (lf 9127583804) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136352328261814) (lf 16376184948) (lf 136352328261814) (lf 136352328261814)) (lf 16175194343) (lf 819754099167117364)) (node (node (lf 51131384569869) (lf 801722100888010764) (lf 51131384569869) (lf 51131384569869)) (lf 50033081294923) (lf 141303956283577) (lf 138546786959384)) (node (node (lf 32438747504683) (lf 828743699323617300) (lf 32438747504683) (lf 32438747504683)) (lf 119311441748167) (lf 17249050817) (lf 360488))) (node (node (node (lf 106501) (lf 136351522422836) (lf 106501) (lf 106501)) (node (lf 134702322458773) (lf 1062958375119978538) (lf 134702322458773) (lf 134702322458773)) (lf 134156258156708) (lf 3359103)) (node (node (lf 14161436819) (lf 1827032) (lf 14161436819) (lf 14161436819)) (lf 35738222026805) (lf 7852679251) (lf 927847087293972544)) (node (node (lf 1319055) (lf 91263491948556) (lf 1319055) (lf 1319055)) (lf 5167996941) (lf 16980598971) (lf 112155823800344)) (node (node (lf 59927477723173) (lf 115458653700116) (lf 59927477723173) (lf 59927477723173)) (lf 2031833) (lf 3375389) (lf 12885426216))) (node (node (node (lf 7305658333200028598407) (lf 9298077849736501100602) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 1062950674377441336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040943819) (lf 89620667007004)) (node (node (lf 3691192343) (lf 765702105733611556) (lf 3691192343) (lf 3691192343)) (lf 33538661785629) (lf 112434676543674628493180980) (lf 9664036880)) (node (node (lf 12953329821) (lf 14496006156) (lf 12953329821) (lf 12953329821)) (lf 113813078204559) (lf 141304224653533) (lf 918820090991181852)) (node (node (lf 12886327440) (lf 7453250307880231714852) (lf 12886327440) (lf 12886327440)) (lf 9224371956933029609626) (lf 3473719) (lf 1135039055815114792))) (node (node (node (lf 24740957921293) (lf 136353133035596) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953542185) (lf 990902974870536252) (lf 35737953542185) (lf 35737953542185)) (lf 132507057873101) (lf 1335336)) (node (node (lf 6107144219) (lf 120955406614588) (lf 6107144219) (lf 6107144219)) (lf 11806492703664705601568) (lf 16712130803) (lf 1134992876326060056)) (node (node (lf 125356406513826) (lf 738671706776043540) (lf 125356406513826) (lf 125356406513826)) (lf 1728595) (lf 2056431) (lf 864776895999770652)) (node (node (lf 8929061900174174208146) (lf 118758262145060) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 138553297830044) (lf 3342661) (lf 12482723884)))) (node (node (node (node (lf 1597573) (lf 7084387492795500675124) (lf 1597573) (lf 1597573)) (node (lf 64325524299813) (lf 115459861659686) (lf 64325524299813) (lf 64325524299813)) (lf 1925283) (lf 3228021)) (node (node (lf 87970662170760) (lf 860288694903832612) (lf 87970662170760) (lf 87970662170760)) (node (lf 67623924949035) (lf 120960372670546) (lf 67623924949035) (lf 67623924949035)) (lf 16040943791) (lf 837769597188259894)) (node (node (lf 121506840682645) (lf 9932275724) (lf 121506840682645) (lf 121506840682645)) (lf 113813212455051) (lf 1153058410315284664) (lf 12080021528)) (node (node (lf 837765199679471754) (lf 9002839851673342902292) (lf 837765199679471754) (lf 837765199679471754)) (lf 135804250415255) (lf 1157563659344281792) (lf 864790088797028392))) (node (node (node (lf 11074084997) (lf 9150449851752004452406) (lf 11074084997) (lf 11074084997)) (node (lf 1098977826827436180) (lf 828760191998033970) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16577781959) (lf 3506559)) (node (node (lf 46732801155093) (lf 93467615510540) (lf 46732801155093) (lf 46732801155093)) (lf 33539064504365) (lf 16846332147) (lf 1135012670153392192)) (node (node (lf 1564827) (lf 108863060000780) (lf 1564827) (lf 1564827)) (lf 630797) (lf 9298289549712696230074) (lf 688152)) (node (node (lf 11142328850567594852390) (lf 1062968269248233492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 104576584825608357357895706) (lf 3178789) (lf 13690830888))) (node (node (node (lf 9664798854) (lf 112163071557696) (lf 9664798854) (lf 9664798854)) (node (lf 9076653868811560468630) (lf 111063023042616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772246187) (lf 864780749122306076)) (node (node (lf 14429642899) (lf 1062939681140604964) (lf 14429642899) (lf 14429642899)) (lf 532543) (lf 139104933028069) (lf 113259361976336)) (node (node (lf 319523) (lf 129755660517388) (lf 319523) (lf 319523)) (lf 1071978770998018190) (lf 1153060609606975708) (lf 1116978477548273692)) (node (node (lf 16107700368) (lf 8707628904894762926116) (lf 16107700368) (lf 16107700368)) (lf 68725718605909) (lf 3440955) (lf 837768490630152236))) (node (node (node (lf 81000834017453136196747268) (lf 131955220676686) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524279119913) (lf 1098993765584617532) (lf 66524279119913) (lf 66524279119913)) (lf 139104396091597) (lf 138549404860456)) (node (node (lf 14698127515) (lf 14497136776) (lf 14698127515) (lf 14698127515)) (lf 1153027620231119008) (lf 16577880279) (lf 105557411561496)) (node (node (lf 1368103) (lf 747678906030800916) (lf 1368103) (lf 1368103)) (lf 981902380672499858) (lf 1958111) (lf 112160655638556)) (node (node (lf 31339638579237) (lf 13288898596) (lf 31339638579237) (lf 31339638579237)) (lf 1827031) (lf 3359063) (lf 12885426220)))) (node (node (node (node (lf 1597575) (lf 918833285667848244) (lf 1597575) (lf 1597575)) (node (lf 101716973740197) (lf 129753513033766) (lf 101716973740197) (lf 101716973740197)) (lf 893029) (lf 3375481)) (node (node (lf 10134659219) (lf 11140849702) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 1098999269853921372) (lf 138001260109995) (lf 138001260109995)) (lf 8855513644349823500462) (lf 12215148598)) (node (node (lf 120957017759898) (lf 828752495148040204) (lf 120957017759898) (lf 120957017759898)) (lf 8634004080183119200394) (lf 1153058410180837560) (lf 1116992771199516696)) (node (node (lf 8633913991695749628042) (lf 9932603412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 9076798002144061571222) (lf 3244301) (lf 918834384642424872))) (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407757334) (lf 11945869362) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449976939) (lf 89620666875928)) (node (node (lf 99516339626131) (lf 120955406614540) (lf 99516339626131) (lf 99516339626131)) (lf 68723570860077) (lf 16577880243) (lf 14631067738)) (node (node (lf 1564815) (lf 1062942977795899404) (lf 1564815) (lf 1564815)) (lf 7315496973) (lf 68727329366109) (lf 837755296490520604)) (node (node (lf 11745419407) (lf 129752305074196) (lf 11745419407) (lf 11745419407)) (lf 121510733373595) (lf 3424553) (lf 13825065000))) (node (node (node (lf 5033271307) (lf 12885590080) (lf 5033271307) (lf 5033271307)) (node (lf 31339772813337) (lf 14497022008) (lf 31339772813337) (lf 31339772813337)) (lf 68727060930605) (lf 1134996726765027356)) (node (node (lf 963870385950048390) (lf 1062940780652232742) (lf 963870385950048390) (lf 963870385950048390)) (lf 1581247) (lf 1135043461982863588) (lf 136349106503696)) (node (node (lf 1368227) (lf 1062960569982205964) (lf 1368227) (lf 1368227)) (lf 5302231057) (lf 1056887) (lf 7084369465202851627036)) (node (node (lf 92487031319405306755432466) (lf 972875387053162532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 105181121517887267174711324) (lf 3440961) (lf 12080021548))) (node (node (node (lf 9731956871) (lf 16107044948) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023577) (lf 134154915053628) (lf 66524816023577) (lf 66524816023577)) (lf 1135039063399416012) (lf 105564055535660)) (node (node (lf 14698111115) (lf 1098989368880562250) (lf 14698111115) (lf 14698111115)) (lf 1459221260487196676) (lf 16577650871) (lf 138546786926616)) (node (node (lf 819750800901554310) (lf 93468420816916) (lf 819750800901554310) (lf 819750800901554310)) (lf 7852433491) (lf 8658067577) (lf 131951865233436)) (node (node (lf 33538661834773) (lf 1062968270321975332) (lf 33538661834773) (lf 33538661834773)) (lf 13060808272824844976162) (lf 3244381) (lf 1135019264605519916)))) (node (node (node (node (lf 7158066364012550996100) (lf 12080283700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 118758664798250) (lf 134702322573461) (lf 134702322573461)) (lf 827429) (lf 3187075)) (node (node (lf 12013723795) (lf 12819300408) (lf 12013723795) (lf 12013723795)) (lf 1126004372998078634) (lf 16175194349) (lf 12483584058)) (node (node (lf 221207) (lf 118758261948428) (lf 221207) (lf 221207)) (lf 630859) (lf 8255135803) (lf 918839882200645656)) (node (node (lf 33538124898317) (lf 111060607123476) (lf 33538124898317) (lf 33538124898317)) (lf 1777878) (lf 3326229) (lf 864793387331960872))) (node (node (node (lf 13355835527) (lf 7527136375461634375738) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 945857082320977976) (lf 101717107859607) (lf 101717107859607)) (lf 16040960235) (lf 107215269134360)) (node (node (lf 98966516703378) (lf 945837294735736852) (lf 98966516703378) (lf 98966516703378)) (lf 68723839311925) (lf 9224480056519836713138) (lf 9663873040)) (node (node (lf 2214830097) (lf 118759604289548) (lf 2214830097) (lf 2214830097)) (lf 129757137707210) (lf 139105067245789) (lf 1134992876326158364)) (node (node (lf 12953444497) (lf 91270471270436) (lf 12953444497) (lf 12953444497)) (lf 138003407855771) (lf 3309875) (lf 14630469672))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 129754720993336) (lf 66524816023607) (lf 66524816023607)) (lf 110016824881924623630434348) (lf 105564055535656)) (node (node (lf 1261038683667218452) (lf 11946491954) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 1581121) (lf 8121147479) (lf 864776894657298456)) (node (node (lf 29140078370853) (lf 1062970465587003404) (lf 29140078370853) (lf 29140078370853)) (lf 925773) (lf 2105591) (lf 8855274910680699322396)) (node (node (lf 133603213615283) (lf 972878685588095012) (lf 133603213615283) (lf 133603213615283)) (lf 139103053652125) (lf 3178821) (lf 12214255660))) (node (node (node (lf 13892706443) (lf 131956025983066) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184567) (lf 16375513148) (lf 136902151184567) (lf 136902151184567)) (lf 7584211051) (lf 131952334995500)) (node (node (lf 15944730714125) (lf 1098999264485212252) (lf 15944730714125) (lf 15944730714125)) (lf 963883583311200390) (lf 136905775554777) (lf 105557411594264)) (node (node (lf 31338833174565) (lf 972875385979420692) (lf 31338833174565) (lf 31338833174565)) (lf 6241820693) (lf 8658034753) (lf 100059182366760)) (node (node (lf 64324987412501) (lf 765703200144965670) (lf 64324987412501) (lf 64324987412501)) (lf 1876163) (lf 3244397) (lf 131948912214060))))) (node (node (node (node (node (lf 1138821) (lf 16912449580) (lf 1138821) (lf 1138821)) (node (lf 64325255864357) (lf 1062940778772791334) (lf 64325255864357) (lf 64325255864357)) (lf 1892515) (lf 3482023)) (node (node (lf 1187857) (lf 12818284556) (lf 1187857) (lf 1187857)) (node (lf 136352328261812) (lf 990910678834053194) (lf 136352328261812) (lf 136352328261812)) (lf 16175194319) (lf 837768497676632116)) (node (node (lf 85837127663781805736280084) (lf 828743699054886924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12175328513094859710474) (lf 136905641107641) (lf 819754091852234776)) (node (node (lf 90068884478223274941366282) (lf 972878684514353172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 119311441748119) (lf 17249018097) (lf 131948911886376))) (node (node (node (lf 172037) (lf 138550545711156) (lf 172037) (lf 172037)) (node (lf 828761849185206420) (lf 14496907306) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449927719) (lf 3383707)) (node (node (lf 1220629) (lf 81372987424780) (lf 1220629) (lf 1220629)) (lf 35738222026797) (lf 7852679219) (lf 981890282822516800)) (node (node (lf 1564833) (lf 11140382732) (lf 1564833) (lf 1564833)) (lf 59928551710733) (lf 16846315707) (lf 13690830872)) (node (node (lf 59926403915789) (lf 9002956945263654748180) (lf 59926403915789) (lf 59926403915789)) (lf 1794139) (lf 3440925) (lf 1116998268757737512))) (node (node (node (lf 79174032212100) (lf 12482936890) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 1098979471933276216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040943787) (lf 810737553593761820)) (node (node (lf 5838675991) (lf 801730902752641060) (lf 5838675991) (lf 5838675991)) (lf 68723570810925) (lf 139104933028083) (lf 98965710602256)) (node (node (lf 12953329809) (lf 491532) (lf 12953329809) (lf 12953329809)) (lf 1071978770998051014) (lf 139104664527069) (lf 85767544471580)) (node (node (lf 16107700398) (lf 7748398213060121411620) (lf 16107700398) (lf 16107700398)) (lf 9224371956382669815962) (lf 3522871) (lf 918829986595848236))) (node (node (node (lf 42334217805837) (lf 138552156323916) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542169) (lf 13556596796) (lf 35737953542169) (lf 35737953542169)) (lf 139104127639757) (lf 1597480)) (node (node (lf 10537361555) (lf 1114172) (lf 10537361555) (lf 10537361555)) (lf 11806492703664705568800) (lf 16712130791) (lf 2953117720)) (node (node (lf 125355399856260) (lf 972867689397911572) (lf 125355399856260) (lf 125355399856260)) (lf 50033618231379) (lf 2056383) (lf 105563585773596)) (node (node (lf 8929061901273685835922) (lf 11006345252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 778331) (lf 3162443) (lf 1080966172666970156)))) (node (node (node (node (lf 1138823) (lf 102266661453876) (lf 1138823) (lf 1138823)) (node (lf 64325524299797) (lf 9002956955159259398182) (lf 64325524299797) (lf 64325524299797)) (lf 1990819) (lf 3277173)) (node (node (lf 3422724115) (lf 105014366797860) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 9003002015344788996178) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911055) (lf 864791194952532022)) (node (node (lf 87971467575444) (lf 1062930883167813644) (lf 87971467575444) (lf 87971467575444)) (lf 129207314784459) (lf 9445854497302812229816) (lf 864791188308672536)) (node (node (lf 1053944579064422562) (lf 108861583753236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211661586583) (lf 3162371) (lf 918833285130780712))) (node (node (node (lf 11074183301) (lf 9298023804341949300790) (lf 11074183301) (lf 11074183301)) (node (lf 1098979476296204436) (lf 101167015591986) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16577781927) (lf 3539327)) (node (node (lf 46732801187861) (lf 9127297036) (lf 46732801187861) (lf 46732801187861)) (lf 33539064504349) (lf 16443662547) (lf 13691543628)) (node (node (lf 1826971) (lf 945849385739436044) (lf 1826971) (lf 1826971)) (lf 7315496973) (lf 2072701) (lf 16107044888)) (node (node (lf 11745452199) (lf 1098997066267262996) (lf 11745452199) (lf 11745452199)) (lf 121510733439179) (lf 3227941) (lf 1080976068271767592))) (node (node (node (lf 9664798852) (lf 9150503900445091135552) (lf 9664798852) (lf 9664798852)) (node (lf 1515577) (lf 972892980581646392) (lf 1515577) (lf 1515577)) (lf 9224444023324234301610) (lf 10940022812)) (node (node (lf 12282159239) (lf 1098968478159634468) (lf 12282159239) (lf 12282159239)) (lf 516155) (lf 139104933028021) (lf 9664364560)) (node (node (lf 352291) (lf 118760812396556) (lf 352291) (lf 352291)) (lf 8781650092016033906830) (lf 1153060609606910172) (lf 6862999529118679597084)) (node (node (lf 1466419) (lf 9002776810074652622884) (lf 1466419) (lf 1466419)) (lf 51133398294557) (lf 3506491) (lf 864790088797028396))) (node (node (node (lf 81000834017453136398098436) (lf 136353267253326) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 66524279119897) (lf 120960775323708) (lf 66524279119897) (lf 66524279119897)) (lf 139104127590605) (lf 98966985670700)) (node (node (lf 12550627475) (lf 1622152) (lf 12550627475) (lf 12550627475)) (lf 1630403) (lf 16577880247) (lf 112155286634520)) (node (node (lf 30239724216359) (lf 7748380189865518874644) (lf 30239724216359) (lf 30239724216359)) (lf 1089988771729391762) (lf 1958079) (lf 113260167282716)) (node (node (lf 31339638579221) (lf 1062958374717325348) (lf 31339638579221) (lf 31339638579221)) (lf 1827023) (lf 3424599) (lf 1116998268757737516)))) (node (node (node (node (lf 1204363) (lf 112162266251316) (lf 1204363) (lf 1204363)) (node (lf 101716973740181) (lf 828755793951522858) (lf 101716973740181) (lf 101716973740181)) (lf 7315693605) (lf 3424633)) (node (node (lf 10403094675) (lf 105014769451050) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109979) (lf 15839461484) (lf 138001260109979) (lf 138001260109979)) (lf 1974385) (lf 1080963977066709046)) (node (node (lf 120956816408724) (lf 90163980304396) (lf 120956816408724) (lf 120956816408724)) (lf 8634058123378647646346) (lf 2056315) (lf 1135007169977434136)) (node (node (lf 33538124898341) (lf 1062930883168141332) (lf 33538124898341) (lf 33538124898341)) (lf 9076798002144061472918) (lf 3293453) (lf 12214255656))) (node (node (node (lf 11208302727) (lf 12214501430) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957927) (lf 1062947375842558002) (lf 101717107957927) (lf 101717107957927)) (lf 7315742795) (lf 13086556184)) (node (node (lf 99516339626117) (lf 1114124) (lf 99516339626117) (lf 99516339626117)) (lf 68723570860061) (lf 16846315731) (lf 16107462768)) (node (node (lf 8191210140627507527822) (lf 1098971775351734284) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 130306960629963) (lf 68727329366077) (lf 864776894657396764)) (node (node (lf 16040452263) (lf 134150351650836) (lf 16040452263) (lf 16040452263)) (lf 138003542139035) (lf 3162411) (lf 1080977167783411752))) (node (node (node (lf 5033517067) (lf 1135012667535818816) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136309) (lf 1062968271664152632) (lf 66524279136309) (lf 66524279136309)) (lf 62129722466349) (lf 10939105320)) (node (node (lf 31338296188949) (lf 93467615658026) (lf 31338296188949) (lf 31338296188949)) (lf 1564859) (lf 9298276040563618513076) (lf 138548129792016)) (node (node (lf 1400995) (lf 120960775323660) (lf 1400995) (lf 1400995)) (lf 925775) (lf 1007735) (lf 7084387479601361141788)) (node (node (lf 102816619602099) (lf 97867541135396) (lf 102816619602099) (lf 102816619602099)) (lf 139103053766861) (lf 3506497) (lf 837769590141796396))) (node (node (node (lf 11745239183) (lf 16643981396) (lf 11745239183) (lf 11745239183)) (node (lf 66524279021593) (lf 14764703804) (lf 66524279021593) (lf 66524279021593)) (lf 1135037413930598604) (lf 117658683621420)) (node (node (lf 14698373275) (lf 1098993766927073362) (lf 14698373275) (lf 14698373275)) (lf 127008023109831) (lf 2039929) (lf 98959536521240)) (node (node (lf 1035927981531652258) (lf 801722101559345172) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5704933397) (lf 8658067569) (lf 138548935098396)) (node (node (lf 64325524299827) (lf 1098997067341004836) (lf 64325524299827) (lf 64325524299827)) (lf 1892581) (lf 3318163) (lf 113255335444524)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 11408998442) (lf 101716973625493) (lf 101716973625493)) (lf 16443613413) (lf 3375485)) (node (node (lf 14161207443) (lf 129749620613180) (lf 14161207443) (lf 14161207443)) (lf 1126004372998078618) (lf 17248952557) (lf 1080966176089964602)) (node (node (lf 86441664369572614215221262) (lf 11006148620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7315497035) (lf 16980599027) (lf 12885426200)) (node (node (lf 59927477723179) (lf 8707773011286746021908) (lf 59927477723179) (lf 59927477723179)) (lf 16644776150) (lf 3375385) (lf 12482723880))) (node (node (node (lf 11208417415) (lf 105565599039546) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 118759604322360) (lf 135802102669479) (lf 135802102669479)) (lf 16846266603) (lf 1335320)) (node (node (lf 98966046916740) (lf 990873291009523732) (lf 98966046916740) (lf 98966046916740)) (lf 35738221912093) (lf 2007157) (lf 85771570872336)) (node (node (lf 4362346525) (lf 990893079265738764) (lf 4362346525) (lf 4362346525)) (lf 15839494349) (lf 139105067180253) (lf 810733698323677212)) (node (node (lf 16174817455) (lf 8707610890496253411364) (lf 16174817455) (lf 16174817455)) (lf 138003407790235) (lf 3424565) (lf 16107044904))) (node (node (node (lf 13624369291) (lf 113263388508236) (lf 13624369291) (lf 13624369291)) (node (lf 31339772715033) (lf 134152767569976) (lf 31339772715033) (lf 31339772715033)) (lf 110016824868412175078228012) (lf 107215269134376)) (node (node (lf 1261038684137005078) (lf 1098976174741028914) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 11806208975238779568160) (lf 8121147447) (lf 918820090991050776)) (node (node (lf 88255274378863047984037892) (lf 15838576652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 630801) (lf 2105583) (lf 9150422815860589019164)) (node (node (lf 6863008549520194945170) (lf 101166076067876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 138553297944780) (lf 3227973) (lf 1116992771199516716))) (node (node (node (lf 11745222791) (lf 136355548954736) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184565) (lf 1099008059235991612) (lf 136902151184565) (lf 136902151184565)) (lf 7584211047) (lf 136350381572140)) (node (node (lf 33537050976269) (lf 15838806124) (lf 33537050976269) (lf 33537050976269)) (lf 1035941177349128326) (lf 136905775554745) (lf 5637505048)) (node (node (lf 162731479343142) (lf 8117369114535909539860) (lf 162731479343142) (lf 162731479343142)) (lf 7852433429) (lf 8657969217) (lf 102258474057768)) (node (node (lf 33538930286629) (lf 93469628776486) (lf 33538930286629) (lf 33538930286629)) (lf 1876131) (lf 3309933) (lf 14362001452))))))
set_option maxRecDepth 524288 in
private def p19273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ec0f2461382aa19aa303c2d915d517e60aa8b008183098c06045f7866a2b7a2f9c5211589176e31b8640859b18f43f44225859a08921f3c02715b50b9e0138ac0846b0b341734187829e061a0d6c2d10469058616981ac8297052c0b041d582a20752171c2cd05c50b8616682e085bf0b3416f43ad87ce0eb22ecc5db0bb1171e2ed85c6823f17e408f45a98bf216a22e8c5f90be5168e2fc85a28b6717442d945998ba216622cbc5f70b2d16e630385b88b7f18642df45ef8c3217ba307c6230c4117c631185f08b97188c2e543f58c4e0fd22f6c6270bd9180e301860e8beb184c2fa45958c261652167c61d059d000e30e80028bd318742f445598c5e15622fdc6290ab116ae31685588b1f18ac2ac43f58c4a1562167c5fb07e9047e2d5811e8007163c001428f859e0a3a148c2cf05210eae1f383aa87030fa41c0438387d20e0a54ec35d15392bfe0ab8b06817b0fac05e479385ae1e4a579c2d515e52be60aa8afe95eb055c57c4acd85ae2bd204dc2f301352aee2188acc826b0bc409a4aab882e2aea2a9c2d70aa52a9e1ed8aaa82c700bc0b141bb85b606ea0b2c15302c906360ab818c8323055c0c8418f82ae063a1e0c3eb07810c66178831886270bc4189431185e20c421f7c159154d0d261f78348868f0fbc1a3434d87de0d32123c2d9048d092e16c824a849b0b64126436b85e60daa151c2d705450a7616b829c85370b5c14d417b82aa05ea0bbc15502ed064e0ab819283bf05640ef41e382b2078a1b6c2f306d905d60aa817486030bbc180439987da0e621cbc3ed072d0e561f68394848b0b64122424985b209220f3c15903cd07860ac81e083cb05640f2419582ae0652181c2ef06050bfe17782fe85f70bbc17d42fd85de0bf218ac2f106290c5e178831686e30bcc1b8439187da0e421c9c3ed07250bb616a82ec878f0fac1e343c387d60f0a1e2c3eb078928c61788a30960b0bbc5824afd85e62bf2571c15715c505a621181688b830fb42e04ac382b22b0a49ec2d91279168630c85a082f310c40bc45b58c3216d22e1c6190b852c26075810e92e7178c30848bf917e25ca583c1b100b206422cdc59b0c2103d62318469082102f607a80bc960b010c218830280ff0564292851f03cd01ee03f807b00392c0e00683fd02cd2a3e2028015159129b61b7839f12dd283e32f84a092df0dd41bf89a091cb148c1ed854c86df0bcc1b748bf86ea0dfc4b747938a4a0a72387c9ab06fa2a4a32fc4850906104230bc6190c2d18f631e865f0dda0974375465f84ea098c3c9463d84ee0984139870e8c6f18f431b82750cbd18f613b82730c7922d647388b701fe2302453c8e5116a040c08288a6916b22fc07f88b491cb22ec457810111c920b64d98377151d0dbe25d836e8fd320b4581474d8fd21da43af82a70e9925ce4b98377141d1aae4cc837714d90dbe052836e8cd7160c5628afb0821190633586ab04e2190257cc2f1089a10423f4caf90fde0aa43f4429f85ae0a7a416c82d04e2096c3cc482d8f4e097c4164b038e2a1bcc12c87208137026c1b84b0195f62bfe01b817a95fb0fac1f6836a95f710bc215857083a705440e94af985660afc4204af785e6026c1b74af58a4a0a7a562c58315892bce2c282ec95e30bcc1b74aef8842059a576c02b00952bae12580cf00952ba60a183dd15c90a8616b82a095cf0b5c29282a095cb03ac08a4ae3889a01840c94ae1892212342084adf804a2b7620a82f48bc717dc2f1459b8bee166a56dc3330202179c5608ad98bca16762e8859c955310c45544ad7815e041a2b3c5670aca158c0b9824d026206ea56ac5850a9d181631086230c0908962bc82e282d3054c112816895a72b2c2c085708b7718742dd4ad182a6087c0b4c02f02d12b3e03c808c82f3055402181b702f12b3611b8aa8826b03b40748312824f049c09a808c9597148428f8410959305540bc4aa982aa2aa2563c52307b6153a1a5c3ef01060d2a294c2d70a522b162418570958712ec05281e2823312ac20884e709b1045e08b812102312b060fe837f011e02ca55fc27104be20a230ac61513b9145629285708a2314542ae8510957b160c2a44abb8296008c0d38160957310e40d0845a8bfb184c2fe4497892e072255ac3ff07f206422c8c5910c1e131249ec4f501a6092230ac1a71279179e20c802706fe0bd22e0c4f501a60e52230c5e70c3a164a060c2d1018a137c11a84f90b82189c30a40bd8a460f0a027c0c1001202f2026c04f000a013222ec2f115690fc623083f108b92ade04a80b8956b113403083148aa714a414e4095812e025409b434b89260d2a1a7c3ef09260d3a2a8c5510ab6154a550c159043a2a82559c3ef06952ac630e85e68b6f18742db416382a6087c0b14aaf82a6058a0b3c15302cd05ae0a9816a88f30334068801c88eb11e41fc8474955b033c065801c9557148c07683c29553010c0bd45c98b92189c30f42e5859a0b92553c2170132078a552caa505720a943f24aa5907e0ab43f64aa386e6293a550c0990962078a54fc12302520452518c0e901da0c5a0f8c125025604520afc14b02bd07b65188a9f03e227ac0f68a38946328c410181eb03fe27620f8c1f1040e274a54fca9f146328c40fb820d13a128c64f181f314612a7e4ed8a2d03f6291a54ec35710bd2a6e1af83510d99) (ReplayFast.packedGroup 6 0x75c49e457581a60932070c57501c11d1e3e987470e7d1f4e05480ab0fa530c613e850c985f00e41a440cd819a0dc2616c01701d22fba615c1d715990f160eb8acd078304a412640f1878a0f040788af0805300a417a4c29812a03525ecc35710a52e760a080a905762f6406e461b814204da2f8c3570ff103be07b80ef06e1168e069824a8b2b17c42e944fb81460dc20afc023170616540af411b8aca157c5ce40e189f6186c2d180dd81c2046c06e411d823a041a613c21106fe12a2612c03f02f5308e01a8398982b010c56447b3807e305222bc45508ae1eca610c04107160c0260fc191183b001c007804a8b57137c06285aa9837141c2124c19806e00d41264c1784ce1e0260ac23d02f5304e1c381369823098c13b877c8e8f02b43a3406f8a0e0e92035c4df09f10006037800100d5303e10b810e981b02740f147c58286043a22cc7870f5e11643e24c0b80720bfa0eac4a7011e07525dcc08f03a52da6007819095fb01740c845ad95fa2ee218fc31f0b59024e1b980928bf32da42fc4beb81422faa254c41d0951145616b8514978b00945e24b97882a2e5a0c3c1a1030d302615f863681c70adc0714adb827e2b6a311c0790c452a9e1f58aa6980f03ac1514c058016003432f4c03883a0df4254418780a610e40c34c01875e0c5a2e3c4f50b8d1366258821909b112f62b48565097a197a5ffc04105f90446094812302212ff65fe835906c621b25fec6cd06ae1b4a5fdc44506312fe61ec837097ef10a417f4bf5807a04da54dca9b0d960d6442f4bf397e61b4c1ae86ca97e70d8c1af886297e32fc44be81f312cd2fc610581f513a92fbe05f811097db050c03a8136913b224c0be889c97d704bc09685f5896a07922f5c14101b50f560aa82ef08622b2a049c3210752024c1ea85f50bd52fa615282a90ea52f9e245841097cb017c1da8316895300a42544be38b02142a5f0c143159d2f7e0a282ec83a7129c0e94b8f88462e3a5eec42317b700b40b34bc3842e2f0a5ecc62b05c52f5e00b800701752f560178aae97a7110c0c94bd1805e2bba568c42115a12f3e0158bcd806e012a5e5c44308e1024e1d48092843b12c404c821d03c92e3e1108164914b0fb41ce88a48b2316442f04b0d87ee2e3a254c2f5161a12a2058c0b10bc92f26030844d06312f1e25881e496cb00a45b282f4978b0ccc17a4bc3813202fa2cdc59b09890b862bf82e095fb12bc57e4bc1805a2bba58cc42116312efe2208310977b00e417e4bbb8a5603dc1504b0f8af2146458747e980861fa228ac5830a292ee60518af08cd7048433545ad80aa10dc2d64bb78812064a5dac56909412ece10681a302952ec62218472975f06bc5a44bad88820c525d5c44d062d2ea60038190974f0e945d185870ae12e961ef80ed07c92e8e1d284e907392e862c083a4860f015421b8306973f14942a54307864e0c1a058c59d01612e76269854a9737017c03082a096b313d45ac44a98052052a049c09309520da25ccc41f09b52e5e191843708bd2e561fc8b9388121352308c6110bc60cac2f34b7f87f6102423b489391262da40938b7e972312bc5784b8f880211da5c6c00502cd2e2e1fb840108e52e2604c81e6970f0ebc1b544d78812135a5c2c005002202fa5c1c05300d12e0622680610329116e18f845a887710ec1834b7f85b60b540e245af8072012a2d6c5ad0b6216bc55885970bfa0c1c034835b08b513de27b83a496fb165c0364b7b80720c025bcc0a50976079a5bbc59500d12dd60c7818d07f2001c0b34b738ac215ac2864b7185ae0b6c5894b6f896207822cac5950b5d2bde1c28af682d700240b544c3894e130a5b6c4af01352dae016842302d52da616c82db16cf00dc0ba4b65961a057a25ac4b909692d8e28d853896c3050c08a43c381ee14ac1e1428f80e601d400e40e381c6146c1474b5f89e609325aec263018a137c0d64b5b820604144854b5981a60e62073c0e7021d028e051809f026d2d5e08a8ae501d2064a5aac02b01752d4e36a835510dd2d4616b80eb026d2d3e07582a0966f06442458b36969b124c041834c9697172c2e94b49888606425a3c0eb15992b5e07283cf15ad2d16098824c9687146429c45c781a60e5a2acc5c70ab12cd62c18b34968300e45764b0b961608d259fc095017d2cf6015862500392cee53a837f13252ce62d085d504692cde2268ab2966b121c599c46d09412cc601580be965f0fe420484d8965b108c0b24b2b955e05940038ab48523038c1484b2981ce03a400e4291856e0a42593c0c501bd2c962578af6964703ac5734b218aba158c2a74b1f88be16643004b1d89da15c225ac4b50ae12c6e0a28ae4963300bc0b54adb85862b6a58bc56903750a4628d8290962b2b0c14f4b138886063a588c579161f0b9429c860f0ba52c362d985e4961718ac06f44e38a560f1a064c4e301920e0a583c3fb03c52c0649881a714512bae01b8ac895bf031c06f4adb8af20b92562c42102c92b0607683c48fd310c4180466b825602321d6c0e507a214641d6430d861a018a320c309069518f607b852b078918de09f862f8afe0b92316c489094118261a581c88bb31764304462b8b46175a314c33f06760c241f1462780b201845594625806600d409b45ab823e16aa311c4870699188624384a08c3b00b45574619814a)) (q (ReplayFast.packedGroup 6 0x124c5d685650abe15342488c0b00ee10f42b7856d0ad211cc1fd83fd07fe022c6098c0f07b60e941ce84fb04f60e6430d8c8d02522cf41164351953a0d4443640df81be18ac16f492188520d0c605491b806e32da488c66709511aae35589c7033a246c1ba89208d57068c0cb892f06ea24da202c4050d551d36488819d1371199e0d181971265184e5488377136d10ae1ba837f134910161ba837f132104e6580874c823704e42028c910aca1274244855f0c2610ac08d854b0996301433381671971184e2b4849d091230fc125811b0c251cc61398730880b04e40e1849d0aca157c547840505092a3e09c8489093a070c6488c8702aa2a3c6554c8784f6323a333c6670cca32aa215c42b02ed1ec6415825f0e3d1d2e10c874a8f5f075c3c9474b850a15d41cf413982721d2c62087b08e971ebc3a58ca519711ebe3c2874b198a2354456874b198a2354643474b8e961eba49ac1a312691ebe09c87af194a324409c8c8f8aca157c2b482850a9608641264b0384e2096438947958dde1e8c12d87948f6333145818153134109763d887a304ba1e5246ac1b3038d233646688e302fa2352643c139194a321c624cc4913c1321e2b48cc5192e32c2624c9430332286a620c5650abe3102462c5650abe231261dc1a103522702462c44718b2321c62a48ad918a22b2580cb011392068448e48c58342069c462474d9452256c0cc89f4880b133c2a541398ad2324c6538405027112562b2855f191d10160a18c910cd6023456787c5022a01dc2028495189104e609c874b828e324c0468acf00ea2fdc47646e1993630ea09cc4510aca11ec33581c703660a842498077011a04e4473874d17b21d2c37085d9193133263d28739057e1e12658cc911961324e6498cc7992e0e92649cc93197b09fc1d24c93838e06cc03b84930aca19ac04682a10286239c21dcbd90e960d5c649876e80af015c21d49238346065c49149cf928a27940cc8a1c938f273c1ba89c6817b02f45d643e18aca157c2a6822d197a0f8247bc37b06e623da662c14715e5330e2b2855f0a99330666088a9033a2312660c8b703322362652c42b194a06dc0a381c6997f1bbc3d882750f4532f65dd861a997708bc11b822c9973232c470817d11a532de2158ac8996b15942a54cb38926071a461c42b036e2b2245eccb3117a0dd44614cb386fe0ddc47b4cb184960b32657c3570f6932b626783a4934326840e34ca989a632a2309c56f0aca15b42b48a8f0c2532ae2b2855f0a96046c654c4cb0cbd1ede357835d0d6d1ebe2678c4a8f571ebc1ae83570f551ebe3d783510f6d329e2678be2994b06dc0e3817704f22bca456c8ad033622a2651c19914552c060cd8b008a1f157c2b4850e990f08642a54c6f8976321a58fc41d02bd01a621c81a100a62c7c0344c3b994a1d9a4d0c5650abe152c08d89a0982715bc2b68569073a0f846518c13187521264248c6e8a9f15942af854e90b321641ae884c994b20fc15987ec994704a41ce83e107620e62624c0b5189132864a381a713cd28864a48a21033227a23f3c2a9057e1f8a3aec2b310791d2e3f3874b054e1d7264fc1410c7d13ee2b7856d09f5268e1ba89a297b32f6442c4c9d8afe08d206cc14101b116e641c825b0e5d077662a81dd02b22f9a0eec1dd18a905860d685b902c1323e2a68223022d1b862be823505ca09d464786e09937324c3ad82a70e9132662bf849a992f157c2b48c95899e1432287c4cf0a1d1f9e15f82a90fcd324e15f82a90fc9057e0cc815e98ab1e4c62a8acc9923048c098808c991f0afc15486fa94cb0ca418e8a64991b15bc2b6861b012a08b2424c141027e1b8228cc51905560b0c3ad451990920aa43bb43ab8a3203941e883aa8c37186c0f349a189962b82437c87f06ae21ba2e4c5c905211716265822c8b7316e42e2436786ce2682645c35510d932264c28a2d03f2276a643c0a506e1317e0eb8c5f053d30ee2b285691875321639583510e4d320e1ab872a981f03ac607829e8c3715bc2b6809d0c3532061d28a54892b101c206849498f30bbc63c4c7f8ece20fc15b885c98fb10a41814c7b8962078a63cc2f1080a31de03c834898eb15f442c4c73802e0792638c42905f5102e1fb840a98df1c7c09d876688170fe424a4405880a102a636c445062931ae0028007010931a601e82fe98cf111c0c84c6580ba04da631c6e1015e1c32630c1d7159a317e094824886cb0d941e14c5d90a60d444264b6384ea08922e4c5c916c5316e00782fe98b3111c0c747cd874a0e5a171c4030812125206dc0a9057604ec06d82e2844b02ac0a082c307a6089406dc5d50bae16842d480da8e87099c412473f8e861cfc15487cc8e870aec152874298af0a7457ecafd053d3156079819098a72fec19d440b88161252628c43d08e1313e0758c4d83ae0a7a08ec15502b2091a06dc11d01b5312e2b2855f0a9531262b7856d021602dc1478136988f10f42394be7891e2f9a622c1dd053d310e2b7856d012a02ea620c2210a950bce0ac82f30976104231dc6390c76104233dc6790cf6104261fc1d9049101ae12e806a93ab083c4fb474783fa275237fc7470dee1bfc05786da819b0e5c0668390987b01640c843c795e20f1a61dc3c7187304a41cc4c378ff20d443f84c3585861d22619c3dd0a9d2b061ed8ac08fa7) (ReplayFast.packedGroup 6 0xc62679c42d09d22dea450c333064a2282678c48709f510f621e843f0ae11e36137878c83f726bc4b381fb12f933be10381ff14e933b62c0851299d70ebc1f14ce989a2109226bc3f909ad27c64f8837712cd339e257837099cb15a42af851299c7131c2668410882f162420b4b9f8b0a2e7a670c191031a337e225829e98fb0cb4195895e93af13a41ca485383ea275a1aac35510a530ce1aa87b4978b121c63e460580f2324a24dc605093515d627a857494730ebc637406180c211340c844b389660dc24c1c4af075e0dc24bbc1fb041a08444bb4381870207e41058a38870326640f9898286cb0d941c04b818b0a30ca0e9c18d00fa2e020b8c3f90812136a0a6c37b1789000e2dd814d094e023c167800302e2074a58ec40906e128b60e88a2c87db0fb458e4bb3896a079a20dc41b1765044e0a1811299bb04a414f4cdb866e0d2a622c52718892b562928ad499b3162466bc14705d933565da850c99a70fdc20184da96d305dc0ba840116d133462c48bde87b703b41ed8114999f0f742a84c65831a0164632441784fa13ac289431f882e0c7a060c16f018133360ee83fc9997037459cc1411671331e2b4891b0495326e2208316985330a409b493b865a0c7449d4a498672292419f4a4f993608a24aec32b12b924560d48914908b21143fa82ab0fc5211616082a71089261e5278377130d0c7e01181a7063d25560ab895480db13ac1244021804203fc036495d865a0ca44ae4c41812a2cc2544c9ad06ee2a220a7c14f00a6000a1bcc35b0ff10da60078c40812302441bc84a506d132fe16d84910ae132d643a83630d9d32ce3ba83630d7d32c6054881c994b03dc295829e9947048c0874c9b87fe103c26a4c97891e0bdc1a64c7f821602ea178c2f1083e31fa18fc31f1555138e07b84e29927121c5594c8f80f20d32646c00b003602ea600c385075e3004204836a990f06bc08e4c7f8882104263cc49d0ae131d61c2839c98db121c629c587094131262c384e90a15310e00880ba8b5f00b42d74c41800e011a61fc495017530ee016804a8c4f121c3138b48970331645c08ab29873131c2668be698470b642758570975701845d54c138086304a60ac4e90a19304e21882fe981f12d40f044b3896e12cc2b84c05895a12ac2b84b9d816a02dc03d4b9389ce13942084b178b1209fc5ef4b018b0e03d427284c70a1913e626e84f88aab155411a4ac18b06121c59980790c462f8401c84871566160c250846314622bb43e24a9d82860232548c4c717c5223616c8285059a22744464a8f8b061282543c38f00820c021cbc4e9072d166e20c82e7094e166a542c267173929b605b81169493110418c49c785f631c44d0c42d0ae126461b9837b152125560aa81ba926f2b8c0dd4913962e0932488c03d05f9235620f8b9308e12316257836a90fb0fdc20084708093012401980390699213e0c981ba906710fc23848298aca156c250473585561cd23f5cba50f8a0f923cec7370f520adc3ce45198a3231fa3a5c87d11020f443ba425d84ba292a2bdc57b18e9168e2918ac08a1f13d42d1411d8862305208dc0391845033608d80cd023a33142878c1d067e0cec1eb87e717f5143e08d8c1d019a1d2c287811d198a1f9c63683e109a629523f3c493090e071a12ec25d0fd61f9c42747eb84b209cc41947e784c220a208ec74b019a046c662849d038e32942498c970fce047423783508fcf124c2488c0b14911d2e0668cc68e8b151c117472993e605f450843e186560f82269ccbf0e52134c427472984e609dc38e467b83ba312230dc957064a2a1a2edc0ed16c104762b482cd0bb6047412381d915c1134e1388728892b0024008804a819b03342448495188223143a2861b09a6132c09c8485090619ea3a2c0cd0912046c48d81c30ad2186c267874a8e1f0774510461b9896125624e80cd819a124c08d8613092a134c2658c7917cd033624a811b019a31042a78c1d0c361c3c0de88c5027230dc1eb8c528e1f133c10c8569050a3064025800b001a268230dccad092b157c0668cb485e70d4c358417f82fe16d42ea41dd85e6077221dc7eb0fce1d121fec9fb1946257a1f0c32d063a2552179c1a9033e069448941dd83ba245c0cd892a83bb069c61d40cd85e6046c2b2855f07c211bc24a80cd092601e463c83fd028e2f0421d81dd18ee0cdc2a684cb17ce184e0058013009507762378a71092610f40ee8c59063607a401c892100960ce4005854717ce08b425d842b122227ca1feccb3019b046c27d83e1092a0c6c2b482f3194e07a460e83fd037a051c1718b4901122f0421d86130a8e0f5c11680cd150a27cc5388a6d1221184e18d81e913e629c4333870f095112561ee849487fb15a41798ca707fa0a1227dc03917ed0ff646a8a710f5e1b821f0c2f3087a046c2b2855f0ad2311c1fd83fd07fe134c2108937037a051c13c840b183a02245a483e111ca303c18b84fb0c36184c1ca822d016e11e21f0c11b08760f8249bccb306a124be4f3894710db066450f462b95c60ce2179ccad02362f041794613891e2dec63b4351953a0d44431456d86ba1efa215c42b0c250bce17983a504fe071a21dc02b18850bce08d84910926302c0de85650abe153421e856d08de0f741ce81b305e610ec53042f38aca15a43c982a105e630e22b6c11b183a))) (q (q (ReplayFast.packedGroup 6 0x5640ab81d10f26070c3268d3b143d0196032864e80cf054c0ab8935139901960e8813f0356054c0ab82b30e1e24ac03280670c6211b40e441d187d219e409f815302ae07440c289c110da24aa0e8c69d0cf20744172815902ae0a6c14e851701d60a8c1f4815303ba15e411985d30c1e193c29c83d10d6907460e883c10d1e0fa433c81d1027e054c0aa865d02de0b4a1f4c2e50cf207440ac815705820b2c69c861b0c990b9633c81d102b2055c35682e5054e0afc350861b0ca90b9633c813f02ae19b4172816f0d320f043508185143d0b9633c815302aa0b4e0ab89bb13fa066449242a5854a094451642b1991e2922119cc9f05c908c609f81ab038d074609f8159003605540ab800b0c760fa411886570d0205bc2bb81d10c360a7432285170466101c33782c9015202e44b641d18c7608c43408577027e0fa432b816f02b20554339851b04660ac433781d1140508ce09f865702de1204169815508f619fc31c84df16ba22542ac423187d218ec1ff840d092e070c238813f02a605540ab823108aa34ac2df816f093508c611883e907fe103424b81c308e204fc0a9815502ae19b4350816f030a27f450081a5137108c61f4863b07fe103424b81c308e204fc0a9815502ae08c4336816f0c7e04fc1f4849707fe10340e184710c7608c4336816f02ae054c0aa874c846305640ab829d0a2e186c1518231027e12040a981550aee115411985d9093726fc0cb8a00846704fc169815902aa227c5038a3702de08cc331864307ea0f4430f8b4287d304fc31d848102b2055c1f482a30c360f0434986490d3219c41e882cb0aee115424d43e987fe103424b81c308e20fa433885db1a550fa609f863b09020b4c0ac81550aea191c32b86810c7219cc33b85770a360fa4319867f09ba163c30b827709f118ce0ac81550c65192e0ab8a1e8c8f0ffc2068497038611c40ac81531a560ac423d8279149d18ee1ff840d092e070c238813f02a6055c33486bb0cfa18ec0b7869707821a7c15a870e878305640aa8157053a0a6c2b183c08c7705640a9815502ae18ec34f861b0ca20b2c31fc9fd1376066c503463b827e05540ab8185056a27f224dc49b168518ce13e894e8bb71a6415a868c8bb304fc2df82cb02de1922203c40f07fe1034203863a8b7f05640ab865705960ad432d861b0c8514760ac81571a59125e35c84970cf205640ab82cb056a1a7430d864e892f19e4332863302a6125c35b858b0a3a193c0328d2f122d147609f815902a605540ab861b0d3a06144fe89c102de057434a8d270d11125e09f81ab092d11ee58b847a897f15d41cf447b82b2054c13f8c8d044d0c16182847b0ce60b14325447b855a0abc32243058cde1a1c159864685630ac43378687056a1a2a158c30505620b1c33943058d020ab435042f38d4e0c14351413f8cca055c09f867902a60b8666088e6827f04fc34181c11a69084e2c18b32827f04fc35786b70d0634c4179413f827e1adc31986831a620d6c358413f87fe103409f821308e21adc3418d3f00ee255423d81bd05c21a6c1ec85da85c3054c0aa815713d2281c0be85d9144219d2109c13f0d0601dc4aa85650abe06f406683d70a3a153425f86a90d0601dc4aa856902b2055435b8213049e099412c82470d09084e34181bd0d360b842ea85bf0c7e19e4344815d042518fe3278689015218fa28ec3d70d0601dc4aa80cd0a39176664c85d905c114760a180ed12ed04fe34181bd0d521a0c03b89550aca06f469f813f0d660064698851d079229224bbc01b00162fba359c15902ae301a28ec6831a7e06f409f86b30d6a1a7428e89770d72327c58849778d0634c400c89768d671a0c69b8679054e1a7209fc6830d361aa469e864f0d6e04fc341807712aa18dc2eb85a90d6a2c3c35c80cd0d122b5c3594d3d8d6a34f43274d3f82a6055c0ee86789a7b0f3c359469b9a6e34ec33a864d05661a6a69dcd3b0c8a0aa43394d3b854e0afc3254d398cea1ab415a869a9a6f05640ab829b053a04ac2b289549a6b004c00580469a6704c40dd4d318106124c4aa4d2f928e21b60ab886c9a5b236414488dc854703dc1514d2b82a6055c3874d29891a06ea693c27917bd344e2b1855d1a260a7a692c3850fd1283e0068587141d348e0d781c68a0713f428185709a4315a42af850a9517139c219496f92de2a2a09ec13f027a1b22151c15902ae14ac1514d1b874a171a177c1c305090056335810e801b005400682ef1a3532562c08c949a3f048c1764d1d89d6092a491c5630a991d36491874c9a37012c4774d1984d609dc4124b658b162f7a5a5c1210541041e14d829d0242156c17640e5827e039408340e39696038a097c12f0ae126be0d389e4929f13ac123461b81d60a6a22dc41d16c90cce106820b135d0c8630d83210666253a21bc43708b533760eb8247048a158c66e4a8b935e0ddc5454d178ac6152a4bbc3dd14910e064bb83809a2b08fc0bd4d1382420bb2688c14515e5343e5468377136134362438346869f020c1a74d0b83ae01b2684c11701f1341e13d87d29a0b107c23949d993b208341c049d993b225ac0fb896093b307d410789d89a0715c41dc84b29a03151429f857099ff0cdc55945c9856e1722528c98b06ee294267eccf9049533ee0eb828699f310b427a8b7a99ef0e742894cf580be) (ReplayFast.packedGroup 6 0x11c24f4c137013a1a624e6c43d0a59271e0698136861f0cec19f830f07c5135e20f84d708e127162378467124913b623d830109da03d24e1c93d0fd119962c48664938300ec0ba49bf924a15c24ddc27b0aee14324dcc40315e126ce6908ce50aee0a024d3c4eb04f632524d1c5810c99268624481ab027e0b6c2c384110ae11e6e12d879a933f19140bd49778ae21914492817a92db08fc2b8467186fa19c2416c67106fe20b2307c8130c1e1c7a3a3c43f0a4f149c151468787da13c415141fb83f61a1c3a389f692ab0e9460a839c929b2e8c259896e926b11a4353490f801a1202484c3af17910c96192899e8647243c1918908925b0f94675833a925711ec17f492589e613bc151491987122c1248bc4490ae1229627f85050ae1227e22182a2913b14042848570897312e4296489585961c8a43dc0cd18a121b628783a28eab0b2c3aa486b88ee147c15148578b0e15dc415c4110a191fe621e865f08ed1dce22e83e08ecb1adc2b18c948e9b003c633470f88422f2a35dc42f1a291ae63538470848305b444984b5048210f415146b7899e1ad62c0854a8d67158c2ad850c8d631ac416082bf0ee51ac642b82cb0ec91abe06a81368d5b291c10889848d530e9459d46a788220b92352c5410ca11a8e1c582fc8d4308244f54033806630ba34ec69d0d891a7e15683988d3b0d643fc4633834e18ca34dc21114e91a6625a81e28d2f0d5c440469586ae1dba342c81b06ae208a0cdc685033625340cc8a248337066c0d3892c8d27112418c43bd877a04ba348c87106b21b5a347c0550c651a362018037006a004414082d916be1934312829703c91a2e0d286898346256a343c1fb042207e451d4685923227bc0d089c28d071b041ac87b489f32eec6374381870213e44b2468181162f24025862501ee2b8a33fc7bf06ae1b0464787b48b7f075c2df4029883a00a203dc07b037500fe0d78060807700fc01d81368cfb04ac09a8a3109160d3233cc08b026d19de14981368ceb07f45dc46738056190a338c67106e60dec4d34671934626ca337c5250a9919b62438ab3069630f2334c05d026d19962758c30895b05145844171883e2e640b884ab095a16ac238451b914a146a23dc8a508f516ae45285aa8a0722942814663914a303a21ec8a5087919864528d0289672294259465f914a340232ec8a51851196e4528b3e8cb322946324657914a2eca32ac8a5197d194e4528c408beb22942fa4651914a3012327c8a5138d19364528c228c9722945f64515914a1452324c8a5174d12d645284b48c8f22945a840a3914a028a182c8a50609189645286248be722942f94645914a2bea2fcc8a50bf10b9645282e48a5322942944643914a2ada04ac8a5012915c64528570826f229409b463f86962cda31dc8a502aa14ec2a0846715f60a8a31ccb5310c918d643d835710d518ce555802316ed18c600b81928c3f0014564416b82d6078a307c255105502e601580b88b3707f42cd40b18bce009c058458f8b1e21a22edc007002e02fa2ecc40907f611ca2e9c89d112116fe13c8d1318be09242ad8d1e8b5b162468f806c8b57127c63c454988ca11ac15143eb87d6033426785810a4615242b8859188ce11bc208458f86b621d22bbc4d109920a8a2acc1c3059914d620c837b066214d42c88adc8a732eec0f3451d860223ba089c3d901da044a28dc04117e9145e07b852b07860dbc14f4019989e075c168801889f327ac0fe89d289bb020400e44bd823a0d2c609449b86b61b0224bc5230a9512062b4855f0a1911ee21489a0801b00346714479801a2ca220dc00d160110460068b92881f00345ce440d801a30e2203c00d19510ffe0068caa87d300345f343c1801a12f2147c00d051d0cf60068ae0860b003459e40f5801a03d2179c00d0cbd0b960068ad28233003408c42d3801a2b2a168c00d15590ab60068478803b003400e42a3801a1042119c0cd0425037e0a080de8027004c19d423182fa249c0cc89fe825f04b409741d180f233fa0c2c27b1a150586011841a829b10640a640db89ca2a4203dc00d035604fc03d406785a216aa032c26701b5006e25785ac8033158c1264013867e0f6418c400b827e002c0b08679030a192a005c67902a6055c0ee81d1002605643c9813f07fe10340058019038611cc033869c803319e4005806503a2004c0ac81570f260064206823115820c542d1869d0cce103400c8315027e054c0ab8185054e271417986a4801701940e88013027e06ac00d8019081a002c1ee8b61022e03b41198319067a11b405f81c70b0a349c33281550cf2055c0a9874d027e05bc34a423380ca07441ee81550cf2055c0a9874d027e06ac59a81c71a220a8c0b7823300ca004c0e883dd16c203b408b867902b2055c3c9840f0036054c34682ad0d0a088c1b886ab0d210a8e032801303a20f745b080ed022e19e40ac81570f26103c00d81530cb60ab432c822306e21aac330423383a2161403281170036002c69380be808f01e4559401382c2004c00580470a3905860ac815703a21e4c34e4067830a019a032c67900ca05640ab81d10f2604fc0c2869c80cb19e40ac815703a21e4c34e80650566192a032c06502b2055c0e88793027e08cc32884810c960a9c182864d08f6331413c86350ca6093c321864902de031426f81608467)) (q (ReplayFast.packedGroup 6 0xe1c3a686ab0d6114b600582f1193614e411643fd845e091620f8708826b0b5c5b88757111e221c0cc8896817f0914093846908c614b4044808b093e12740e1800b0e420a1c09a802b017e04545728a9f17d611e44fe803907f902fe01582870a8e02fc3298099111a22260f68790826b14b40e18127093a127c122846308d22b04390828700161f1408b8135025203ac5f5854703da27f42ac893b102d1c86390802b00960e943a2c03915011c863e28117025a151c3a2865f045a08ec14242458e4214b40458495140630740e18287024e07045868aeb093e127409480eb17d603b41228c9b0c0a302c21147f9802e2eb2390c52d0e4200ac02580390ff2108a390c127183a12545bf8b0d0a5a022c0e187c5161203b43908c9b0c0a302c3fccaad15011c8614281e7044d1a3618e89528a5b022c093849f093a070c005852d08c611a456084110e421a0414082d913fe1fe43468aed022d1a0660e8bad19da14342a3853b0d02140a390c127093e022c2968463038212740058469082214540c78ac1194e269c26788e5092a0e7444484030d4e302c390488993760dc408d8aec8a5b049c5bf808b093e127424a899711120b64275864d087a14b40758a039662043a296c2d90bea14b460c80ed15da043a444c9970382049c5868c1d16922dfc24f849d0386002c1408a03083e0bc444484769407143467988e391c627b24cbc127161a127c0058997024e2c3460e8b7f093a002c50182f10aee2226302843f18162224511c5031501280e0938c1d092a2dfc044808b093e12744dd802b009600e444480350c4a191c0768657096608a4540850102360e72444c12703822d24390c721111126ee1168b0903cd265e16c882f89d610f44dd47a98f52097c417494b992206124a4c2f70c45238e4a58199144522b60b8882a81bf031406f40c98bde0322450c43d0aed226637887a504b61e5a05dc09501751d3664280df18b91abe31286ae8e4327b40cc88988607189c5a4800f06051c2632884d48d03222c2e988a10f59193e50c89410332277a325cd190ac2099413687208ac31584412461589e210ca2b0c27704e61c22211c1c3050a0ff62ac8a4a87cf0f8c524430d85ae04da177c00b156d0776473819f11b1074e310864e833715842b784a0824f066c0e98587094233c40e98587094212142418621024e2b4c0e0819b038620f41fe84230a1a2fdc3358c910ade00143258aaf042a033414d875714f5074e0938ad30382066c08e81c303a6054c0ee861502c60bbc1438215044228b412681290262324402080cb0f8a0a6c5ed802d178a00741fb84a10606160c186875707ca252453f8997146e0f9c53c461583ba074c0938ad30382066c08e81c315220b341258c91008230ea0eec1d3024e2b4c0e0819b023a070c0308b750c2a0cec1f08c9109a627d414288e283a7049c1fe81c303ba0a143408c91038607040cd811d15a627d40e98a0283bb049c1fe81c1024e070c030833b07c2134c52e41278336070c0ee8a2b0e9a22b42c38621094212142b2866b024e324417f80050c962abc06682a10eae239a211c153084615dc0b248ad945632440ee8ad30382066c08e81c3159622b2569c55d17692b2e125824d042a0a1a456c74d038622b255ac005001e2ad40b34a2587ee10045d481668e9b07740e0806107c20cec3028b2b1456049c0cd811d038628945168acb0b0e20a4250874d12552b2e269828511c128ae0ee85af033522b61428559142e24a230acbdb07ee066c0e080610c0a302a0eec1dd0c2a121c0cd81c1107b319c0078bf68c2b20f44568c910942161c2b0855b0aba07040cd811d038601843028a0313ea156414286490c2927d61258cfb049920f60ee86818336070403086051816100460f425d92be28ac0ce8a7a833723bc54181c10d021284241856f0aca15a431181c303362f7430e80cd04ba120410a89f51079066e0e086810942120c0cd425d8336056c12e4ab7801a152a0cdcc1f03352ab668d83a29557247434589448c0f2f3430346818382070c311855d0ab615842c185870d012a4650b89428c3f059455783f70c3d27d657e8b74925324a40cf893890870fdc20184d48ed70c641da833e8d031dac12eca8311de27b45ed802d07ee0fe4575825d0d0220f64a581a114450976016861d06760f8412e821514c2315c41e425d8c0e09723b5c76b12be068c530476b834a29823b4c27704e21da23b0c2d105091126224852c8eaf210c3b08757056a1daa344ca730d1227d2398c7310e3d29d60d1894294af06940d3893893d313ac13d8cf691370b5c14989e8912322440cc889a949f0a5444e46a38a361a8c09b4a3b8d663054327486d850e21b2516c4f501a628b209ac1350f8928b612582150ae924ce0d4819f1265289617d82fd14370fdc5c64a17942e06a40ce8a1a942f29140d08a168ddb059455783f9000e0c5233bc2d90ced09a637486ed04d21bca33bc0d30cee24f230ac61514ad288647388ff034a22a60d488a8940f0a64097485181a613d40eb824c8ec30a9c1608760907b211441e82b510a1210e15f82cb0566210a501c18f031a100462d4a018b06152a4ffc46308d20b4c4df49fd924a0922058c37f016114a602e81928a4f0b5c2b885290a4d27be208850a89db160c276857092a30c744a849eb887a) (q (ReplayFast.packedGroup 6 0x7b425043b78ad607b456942338b0e084405f83b704e2099412c82330dee1be468389e8876f084405f8143072d0aae20d87648193070c05f80c90fd908ce38282ab0df5032606481c3050a0edc16c8287042202fc00586050b06033411984a113fe252461b4605849e18142bc4623986a201a302c08b072d15e61d288f8872f1c041cb880687fb02d405b801c876f03241278133817e201438087ff0afa05040638b0a8193070c05f87ed049e084405f80c90c4604cc47685070e020edc4148a831402201c29b88f082670ff427480c90b0e093c10880bf0016070c0e0808b0266141c3e487010fde0e5c4038751093a16ac23485150cbe0b4c3708479006e2a2a1cbc2c30af20aac3a48ccb072e1f921fec0c9070f0e74540419b8e0a0b0c36d412d825a04bc07589cc8193161c1278211038202fc064819b11f2141c1c287c90e021fbc1c383b710521284500883d100e0b0c1558749169e1f921dbc211017e127461b8213100e0b0c2bc82ab0e92332c3f28143072f029c5844387817e1fec2838587049e002c30284870c42252422088bd014e332c2bc8935100d066e06481c1023a161c05f808b0112125401c8cf1009600ac0cd850707160e143fd88bf0f9205bc3f787dd113a04dc13d81d30ae9066e2c384a109d2084405f88a3189215c429d880705860aac3a48b090fc903262c38211038602fc0cd849d070e23e4280839705fa01d41fe8a9d04261ffc42480c9100d0e5e24e8211038602fc38087ff02820324403851515821b821c3c5870336127410881c1017e30746798bbd0c0a0e5c3e487010ffe1fbc0a080c9070e084c4034397893a161c10880bf1146142c38087ff0ae20504064853b100d074e14b85f48337066c41481d2826731241cb85c702660eda3a8c8290a95032612782bd0af21f5411a827b0baa03243ee43b796ce1d4430a858705021d441db84a08fdf0b64449816f0fb908463a78211017e070c3f78709148520be464817d11a11fbe4738211038220bc3f78800905f161c5e08bdd19a920064f38a4302fa2812108c21108470e94538421191ce29c4283842304f608423f7c11d14c1084653e8a611682187405f87d513ce08444ca43fd817e30da1c3c38707fa2c32211c24f038602fc21187ec8eb316ac21e841f0a7611da3a8c483090a26ca3a7c0bf0f091d36232846b11591c86648824a8e131c243f782710e051c2613982770df91aae0158c3e8d531e04373825b0ef9106e20d84e719291a0624184850aee1202331c16d02ee1916449864488471c0406f87dc87bf12843108bfa879b0ecc1ef4153900e1c0440287fb16c61d22093c3cd100102fe05f812715de00bc0038bc10382070c5a4866b02a61f1457386e10845054e09380bf178219ac577800703822d2424f81c308420594017815308461f143ab829b0542085410d81d7087e238441582cc8847049c05f8bc111cd02fe05f84230cc502fe09380bf08ca070460f86630cce272c0ce891e8cc7198c47344798016045408b802b08f1198e05f812708ca070460f892e8c9f11e432e456185661d42153c2a7057e1d62296c52d197115660eb829a8a5b047447740bf817e135647384239196068c45b43b789fe2282122c2a7057e1d3a0f6c46908c6127c208882b0a7616aa09ac2a10cc6222207cc41f09a902fe05f80890116049c24f849d0386002c09a824505b2307424a83b7050e108c231846913fe249420185ab0a2a14ec29180f903ca0c5c09b893d03da18145ff87910ac2292a211c13503860edc1438127038230745a48245161a2bac2878b7b11c50ede24a8c1d048a0b6405f80890116049c24f849d001613ac326843d076e27fc28a853b0a4603e42868317026e18140698bff047a2a2a1dbc24505b2049c24f84eb087a070460e8b49161a11dc20f850b070e0eda122c135024e07040e18281183a2d2412285590c9d0ff624f8bad19360e1c311852308f50e1e044808b175a326c3118b7b18420e2409b83bf0b55091612281c3026a0a040448127093e1274005838708c611a420d8411073a325c34043878382049c60e8b49038604d4140800b161a2dfc1c383b78c0a302c4714387893e2eb4178862319e61432122c127038230745a481c3026a0a0424f83870a2633cc5404135817e02240458127093a002c09a846308d2091416c89250a2a16ac29d8523183a125407c8137060a08bc11c822c832f273c1db8931032e24721dbc19d03462722122c127048a2dc4448888a848b0704093813508d2118c05f808b093e127460e8495169209141c3c55903860a1432742458016133c4f784111056227428a852300fe03e4182822c826b02fc044808b024e070c09a8245012a2d52122c127038602fc09a8b0d093e12740058387105e0ff4093800b093e2c340e180bf026a0e1c417849d048a049c005849f161a070c05f8135070e20bc24a8c1d0112022c11682390476075c09b85ab0eae03e41db83bf14ca1aa44304387824e070460e8b49092a2dfc586852d0c0a302c2118127161a2dfc60e849503822d2429686051816070c05f8135093a002c1c3822f0aee10fc5114387824e070c05f8135161a127400583870aee10fc4524387849e049c5868b7f183a12540e08b490a5a181460581c3017e04d4044808b093a08b40f38a81113a0a5c09b86af0186) (ReplayFast.packedGroup 6 0x14944d141d3809a02fc3cd847510fa125403f8b310502071c0458089061e00e41808c0b01a6124c32081d1026e0dc44eb867103a60e0440e430f809a02fc3cd8475092a01fc59881c7183a2d3418783e707da1e745e943ed977607941c3c3810d090c3e14084951662045c5fc8b59070d01fe03f804d017e071c0458495183a184c187822d00560c14355801d021600e419f83b5969a0d42187c07f04f6013405f81c7092a307410b86b7061e1fac4ae87f1199a06cc1f6889d0d110c3e0268c1d092a022404580bf038e09ec03f82170d6e1ff419f833b125a0f8c18483b5061e1a8c4b786b0861f013405f81c704f601fc60e84950112022c10b86b70ffa0cfc49686a906760f8c1da86af09d20c3c30983910a12306c32a82a314c2311437047fd961226ec3e28117080610243f58af90326186424981ba80ff013405f81c700fe222a3fbc7f706ae1ff203fc27b009a022c0448495183a184c066807f045a0c145e786ab037603ac5e9407f8b0201fc32b85f90ae206ec27482930d5d222e02680bf038e022c24a8c1d0c2611d4445822d00560c14355801d01da042c01c8b4d1491222e02680bf0f3611d413d887d15f2071c0458089092a307410b89bb03ce1e74605834b0926190419b81bb18de19c41f6889d0d631fec3588a708f3b11d40e38b4d07ce14ac5dd81b3113a2a023cdc4090f3507ee19f879d07c625bc1da8137103a08e40fd46df8f4e02a434a41d38a12074c44e46898d121b7c555488987c21fc206dc43d01b5221e1b08c8a86ab0d54364487b88da073236fc1a9135d02be05780ad0dbd218e5e284a090bf071431681cc90b7283c0e646a987c61aa43f54853817e071a41dc381102d036e0e380db13d50e064ec83808d1b0cb434641d9884a08b40ec8af48b8b07642e2482d8a8214ec1f2482597560d2a1efc3df06751f7e5e981ba825304a4651478b97a6244a374c349191e122c5f24325904a0c94412878b04c61ba22fac1e505c617d237acc1104be1f7a04ec09d0de9204605f87b508e91c1e12f883a8ce319c4416432584ee1c1a0fcc98b13be07e4517432386460cd41924661883e10f429d8470877b198440843b7877a0eda41fc7cf0dee09c43bd48118e1609c4408480598f612c4186c0a1013a0c340f04799888a0c5a38ac2530e291bf668c82550f31099613582650df91c762c0850c8e1b1c34402826f04da1b9a386c8250f2209dc386466184d6099438e40c18b0a0302222c445122d0c6658e831885bf141428384eb05b2248445286510cc217043f48b7b049a0fdc5e3852509b50aee3498bfb0c9903765ec86850632044c424869505760b7c2ea85a101ba1e9e641872e81bb02a406e478d9236323a1b6c3af06d918ee31d885313cd1d0e60b86e68c972ef45bd848f008d09a632582690f1a09d43a1478d8f1a1e9a0e1c9a30501036e06d833d038520f626682e4904f112c22388a48e0f098438348138a8e135a407c2d909d610f2405c4750b021cfc28547ff8b0220aa3f7c5810a990f9616c89be84b309c412c871686530c6c1f283288f93255c07f89a88f6b033432f46238c461a1a354c3b30675032606486a88f4324f451c8b58819303243ec825f0df90fb622583ed03251b2e365885f06b6218a156c0eb05591ade03f86b68f3b24b419f47958676242419f46958d2a1dd2161c2c30f29070e2c081c28f370fec238477385e20ce224dc7bf09361ed23b5c3e906991d6e61d83a309ea306214fc1d7053e158c4fa473f883e150421e84728c7718ec10581f3130118ee51a81f913290ae6237863a848b1cfc15c82448ea302fc43d459b86fe166a3a7c5850cdd16b613e85ac8a93002c2a4473d88d2118c00582a28c8b05b4322406b8afe01aa1ffc00b07fd1cde0ec82268e13082c106898c8d1f0c6c3b946198ed60cea161cabf0d1d0af630c8709057a0b0c3a9473584d6204a391c7110e3e204c13587a48e231c4413382650de11c4638682710f210e5e391871086530ca41cb473184ea1cda391c73104e209dc42d47118f4a1f0413a86f08e13204c16487668c331ddc42e82bb104d183e25d80ef0c31094630787090e1a0944389470984b6099c40546f5814204da347c71d04b21c422bec00b051d0aa6154857c8d0f1ea439146238f361bd2112c89904491816302862310260abc41f462397d20aec40746058ece2fa43ad42a98f3a0b0c15487a08afb1cf439a8736844b1f0c37887b90f4a089439c441b97e2264c4f281f914650fb614a822c864f0c9c34742ad80ba0652022c2ad070a01121dbc0a309650e5e1968950846713a467640f588d2160c07a82d307d9084e380880504ea1fb2108c6870ae105de31187ec82eb05dc50d8174838710444f7853b0ae100ee01d8ac8838312bc116415382a61fb20cdc19b0df904b6076812c82671f740b787c8819309c412c86f8817f02fc3a740c18a4615c205fc0bf03861fb406482110386070405f823304260e5c0998701100a1f2437087490afa030415d87dd0faa13d46304397842602fc3118210842708cc05f81c30e1203240e08133072e2b0438088050f9215f406087dd11c2034c61b8cc704250e5e0a18233017e070c3848397042104ce11980bf03861c2409942338192084405f800b076e08cc31143b78b0e0aac1db850d098e133459682f30ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d44a78d1d09d6032c2868bc7096217045cc8579026a161c68e80cf0a1e218c47741ed8b0e02fc42f4135826a041c5628135020e15e42c38b2d19a904d647081070af2161c0058cb904a20b540df88f905da2f7c0908253093a07b42e383030d6604d403083290f59171e005825105aa07b42c3874c84a7041c4708cb904a2094c0df85790b0e333465c86210b8d094e129877a8b830aac28a43038b0e13f43ac42ab8016120c242890e820f041c2bc858709d6144c287839c820f0714083425985ee0e72083c57900160aac08388e11132239c12c80c905821ec215bc2c10dc9041e2bc800b0d02161c0df82ed0242188c0838c150a1a1acc27284e7056e1b04150830311dd0ade3598aef08422f44004882b0b8208aa083c6230af22c5c47c81bf00160aac340841f0a0610fc42b88e1020e15e405f800b0d02107c47c8503087e215c545839d05ee1a0a083ccb90436289408382b68c4715e42cbc00b0d02314a15bc8e70d5a188c2cb825f0e820adc3eb45978db60adc37d40018b2e0002356c8b711ce067446c45278d4a14ec23d873c886710cc293458d8b1a1e12347c6ad0de1171e030868f0676171c3c1432585da068a15ac2b3109509b616582b50ebd095e12b826d06491a1e34387ac8b8f171c3d646f5929e0942360c229171208ba12bc25706490d561aa884c8d0f30cc36044538f0e1e2422987828c471c143c4825f0fc1096634382590c450bee60982fa876b02740f142a58f021df43bd82a50efd0ec61da83b08de7162c31046eb8cc215c22e3c5c7070d163637a858d0e050bee28782fb17fe10b412546e79692065a358c4930d611ade35b86e71452067453946e78352068450e46b79262256c0cf89448d63020c0dd46ad8f2e098c3e0458d84ee1632354c1af16d11a8e0028c428d2733640d145c7919a20bc2e388a88c1f068c0e680770375171e0be81a7115517165a681c88b83110c2c482ed101e2d2c32b4567942e24a44a143878ace0e1c53a89e08b1b09843894567870e295c48a4517837e0472284c1cd0a0b068c137c14300ee023212bc26f0de6095c375426f84de1bf20c5c18b0345136e3cd8b9889a306ec0e444c98366319a257c7110e6a1c7a22cc3e9008d115e19e81a287a30f4436843c58fd20e462e08aa907220e4c2178c24838b0b540e243b78b120eda12ac3c504a7095413582530df1095637382550ef90fb603b8c3c87b3028415043c58dee1dec12f87ca876f161c0e643b599de279410189f687671ab44ed43b193ba28fc1068a58872b02740f24265907e09943a143879272276c0d38a44861f115c22c42df99721e12136cd1904da1c520ecc1d900320aee3a28c3a83b3076414280190c3a08543ad41d9803216bc5e0850903b2068c31683b483b3142400c85af03460b6c5ed83f91782217c5a6808b183a30ec0e3c6190c49006600c81c585b6068e42981c481b72b8c1a5407f8346257a00cc04d0116022424a807f050a0a1c00c821901b6132c1d281c709ea034c2e383950aea04dc15d84bc838f013405f81c70112076206dc04d0116022424a8843074a036c27a80d30b8e0e542ba8137097a12bc15dc3bb06e1036e5bd8a80803301fc1438285009a02fc0e3808b0112125406d83a500320aec0ec84f501a6171c1ca813705be0d2c1dd85c506e107660ec8a80857701340458495183a184c18286ab021615420ecc0cd19f2192c3f483c5126d00660268287019a0a1405f81c70112307400c8cbb045a06ec0eb8bd280330a1c142804d017e071c0448c1d0c26006206dc07f050e0a1402680bf0116022406d8cf90c1e076415d80d3072a04dc2c683b6857700e4025802b0c1e013405f81c70112192c3f481bb15c6075c11641d981b600e4025802b0c1e01fc1428287009a02fc0e3808907420e2c15d82df0696325c65d81d903750b7e3078cf9009a02fc0e38089183a302c609840113ea213a15dc039009600ac3078cf9009a02fc0e38089183a32ec4fa87de8447328453d41fb81a62d6409b837103a70ec41dd833881b701fc1d28a80803300ac10b8bcf0d561d8400c878a80ff013405f81c70112125460e807f0a0a036c14081d30c1e229432881fb07ee10040b984db037614940c941fb80720c0460580d305be0d2a0e9c5071501036e026807f0a0e141427f80bf038e022c0448495183a184c13d84d10446133c26480db067a22940e98aa90376209c2bb819316120a6435486af067e325c1a841d3817e2d341a880dd867e0cec1d9869280ff125403f8b310502013405f81c70112307430981d301ba07ec01c860f1346147c29085230a4a0dc40f281930ace06ec3538301047a306c4eb41fb969a16042a584970a3e149415d81e506760f8441d40dd83a6125403f8b310502013405f81c70116022460e80dd0c1e07ec05f830f0fd60d441a58ae31756145c07b89c6861f0cfc19d8ae3089a0c3c32083e301d61f12187cbbd0c32271a0fdc1bb157633341c087d481bb2cc405f8b4d01ba0d4419f833b0f2a2f245ac83d9073a07ea06ecb4d199a30dc05f824f06760c3c69480dc861f08dc1c341d380fe0a0427584951662013405f81c70116022460e81d3061e0fb430789a30cbe06ec2918525047a342409b460f8fce13ea1f6c58109d62f8c1ce80d316b204dc30783b7036e0932187cbd30366) (ReplayFast.packedGroup 6 0x13ac38e474184fa068a090c00702422d2233cc0890cf10efe10883be8e7f162c143473d8f32005c25941198ae2140c59781188e6b157468b4715850e30ac142471384d2320237ac39f14a90d3e37d834e888f064c0c68401088e0b6c172456f8ad215bc661873f0a9d1bbe17d8b588dcf065c08046e383322862321c2d5005e190a073cd2701cd1af62af8bde861b04ac0758712841b08341864101822e04043a446a98c8e1c5234fc16d1126055441e46618912314232dcbdd11f116e605f804c8b1f09c411a456d8cd60a82280c0bf17b21e9c43786950d0a15ec542443388823412216c02f028e0b5432d81f1009d03a6017814705aa196a06ecaed197a2e12060c2ff05aa10042168429032233345c5887d0cbe0302017c02b037a00bc003850101d200142c782ff08020fdc5fb82eb05aa24ac01580bf086615b41c28389000e051c37c80dd0cc211c43fd865f096d163e0158147159d15b621980e9000a0bf412c830081d300ac64880e88a2b1b9c3444501916e239c17081a9169223fa074c0e9086700ac47c40e9873a00ac0de802f000e0e9413f827d0a02141c1cc88e7158615b407487d4877b09f40ec4349877a1e8c37782670f1d0ca62918a4885af1bd413440e381c62b6a12dc0bf17b202fc3d3825b0dc616e2160c4e90d3d0a665518a5283fb0ca43dc41d5809a23e2051c0a3130505260fe81d482430b6c005842108862b445628aef17820884003800917a6048405f84890692161c13f827b13de104416b89a10d521454219829915fe11dc0208137080600240a48a6d17f2096447388bd0d9e1a7442a8359058221c2020c38b00810d2609081af037e2f04562873511f10486577800700120014562821504422b442108349158a2bbc0038bd3042a10845e58acd025604845e0808c86932f4c5e58acd025614945d88ca508860b6c00581cd03660bac3a7857104220cdc35e83490b1d1cd61428a2d074503d61b580f488a70a1452781e6861f0c3c229472f926609720d0c8e9128e068450f472b87160e8a05ac143022a02d405b857c820304045ad87c88203264c4a2810114dd0d7640b835d10451b7e05f86de81ab0024583401582860052022c0d50fe10076022801c81ab0d744014041808203520edc01703b62f4a32cc1290cb21c7e094864680bb08e402e81368e2b0e54126457d8afa1532389c52903751c4661e8cdf0cb115b65108b4919810efe23d8300856f002c21282b6825f15b43d6405f80be0efc0974709949605f44f6470592e20ddc50640db81b6171a122c2bd070209121baca3d06ea291a122c79304891c0e2108bb0877f0efc18b46fd93be250452e8327149903060608a48813b06dc4b6405d80ba0a4c5db8394810b027404243b58e522952171c69b179502161da82e301091be605f86f88df71fa40dd86b118e11be656783508def158c2ad86608d331a6452d46e590721b8e1ab88348db7023403b81a28d9b06a448f469993f205f450942b580c23332136c26d056a1de2099c1330f090cc6200817316be064c69940f192060cc447e40bd81e202f2042c0850d3119560e2821086530ca43e1400d801a104432a43cb93220f2a365cb030f61016e02d876a812f025c63f4327834e0c9a1b5c48f06d5030616a80c08373111c0dc46c182ae227a35ec55d1299000e0fe8002808b0014022447f96e628ea120c15904810fae1eb83ea85df160417740df84b6037a23ec47d08fe0b3a1e1c4c90785163e2c786ce86f3200c1bc86c4820b1a840828103120d0f6665c849a83c3078c1ec81e08d4326145208101127110ee49e839e854f0a9c21d469b8886315458940e781ce26ea1e1c3c30ae1158641286b086c30d843f843b3800e2d22050c1e303c202845734245848a20342b087ce837306e461e429d853a20721b0c6c506c2200a101c3b30d36080c35089648407080c100896a87670ecc38489e3041e258a2b5c55d0ad51a6e10281ff040e2662199c69b066627544b340e983e6239a031c0e900c51a6e4c9869b13c90d265598349091e0c021a3c34b023a0d1a1a6c5e713350b5e16b8747113901f603e834c83bf208c1b186c6810b0b5c0ef403d807a0212356c2d9096a2d14559464f816e193a340c2171949065632381948cd320b414246318a9a1a8a1a3c349068e020465b435386a61b2a26ec12b024a043a106c23904760834097813683e707cc318435b8d7a1cac1ad872e86a7221c36683530da501f603e84dc8caf0d3403e8c9a8c2b157449140bd817a2efa1b5c2f70c2903c61b58af10ff203c211ec2d9036a08f42a6c10d021604da1f2c27d07490c76196831d116105e6554817907c90a5e169854c841b04dc14b839483e707cc10688de896f23dc47d43cb95320dd4546429d8796205a077cbbb18de0a7414d84b701dd12fe25f828487970f2c4104631919e07dc463401984fe0062311c7750d7e0d6c3b7456b8ac615a42b58210861b0c340f145c7969a2aa4358454b84f2076227cc4f916f1070663781c106e114ae690869907010f4e13986e28787112c14a86310cad0a9e153875d0ec50ca61e98738857f2eac1e18ae282ef05dc15f885d05961d9a15fc2c1057e1dda181cb790a5631ba15bc2d30a95094e5a68060826b0164334410786be1b12067c0cf056e1b72067c2bf1129032e08385790b0e)) (q (ReplayFast.packedGroup 6 0x2f4c00b83c70ac21eaa052c065003a091c0d982db113a149429f8ae30c56011c3d54065848e06f406880a50dc2019447340a583a6091c16d81b3035e00740328525014a110c0ab889d197210843ff40a5848e06f400e80650cd61c5429281af03660b6c068844302ae32e42108ac517a2313462282cd054608d432f810507460dac34a4065848e30745e984951782022c0de81d9003a06bc0d9807705b603440e98031045e019456680a51742226a052c74310d901960e98247183a2f4c00e8525035e06cc07b80c1008e158419b87ef074900c60ab80a50171007612381af037a0b6c06881d302ae1c3c01881d9183a022c24a8bd3003a200415e80a5045d00761238031092a022c60e801d0f361c3c0d781bd03660b6c06881d30306114406381fd00ca1efa063cbd303b2055c15e80c7014b08a414983048063007401888fa80cb02943dd87a50afe1f0c39c86f10b9201943cf879110a20892063c2bd04920aa2052c8490f4a15fc31787c30e721bc42ea8b0f0b922c4406385ef0f7a1e7c2ab8364806303440fe80d1048e007423a862b00621e6c38781af037a06cc16d81d31972239c0ed82bc806300c400e80d1048e1e6c23a870f035e18ac05281fd009e026c3408cb8814b11d4018831b0e1e074c4c888cb120222dc01485e50b660584473403191f6007623a879b0e1e091c0d781bd036601dc06881d3010e0cdc0e8819507c600740278bd717a6138c3408af7197219fa00ec1af037a00c403b815704b606242718ca5014a00741b7425b8dc2239a124c22f03b708b40ed81d708a5065619b8c1d17a6022c60e81d9032a0f9c1ce86ab0ab603dc2718677045e2c52123c7450886307a082c1050d4224fc07f8988846b15ac20883a281a3110c0ab814301a22dc411a82ad03222c4c61e87c5026e001c0078ae9168e2b942ed881103ae0e3425a4235846a050c2218b56846b074c06881bd0a8a09bc0cac1d912a903460688143088611d43cd887d16ae01dc0a18157011a0cdc1a58c1d092a0e941ce8c0b17a62fe4160802b0e3d03460a180d108862bfc04640d18766110c1ce804b0286003c03a80d1032907e60a1847883a7074c20f844302ae2bfc5b88bcb0a7615040fc86c108f608463b580c083f32dc435284b103661a6a0e9c41f0886055c5e581d303f208440d981bd0cd108460fc841f1796074c26c82e283f307e420f8bcb03a6150429d8b710886055c10881fb874223e20fcc41f1796150466b81b30345074e2678157083e1604221853b001a0b8c0c8801718f61d040e7ccc50345046e1a484d3134e0b0a06cc0c100f2307459b80c38186199c49740c3923e272c0ce892e818302fc1a8802303b2029c0de8c1d010a030c5a488e300720302061c2b5067502162f88802804703640428023038a046c66c80bf018613a43d38bd904b605040e785130ae62c2a0e7c38b1495046e0118085017e0d4433c84e9017e125460e8613039e0e6408d82ff17ee100430c887d0b021bac38e41cf83a60dc46738319080610241fd84810d720cea06cc085004613a405f835105b2034c12482fb0dde12ec052808b011207ea011c08500460bec68d4023817e21bc042835106361e9c04380d9037a029c5b386e504c6292c4a089df00720bfc20e804b080200ac60f8a1902be008c1da8599070a29442f2802881c71b8c4ef40d9817e21bc3d38bd9059a15ec0a082350baa168459386e4810b02141c1825b017e1e9c5ec827510de099c34289a7049e09c40fc86950c6a031c5de8087091e2b6c2ea85a101b202ac0718037118619fa071c4eb048e073c0eb80e3108d0e0e0428bbd07060e8c5404383849e33620fcc0bf070607e45ec4383817e0d44042824f177a1e9c04381bd1a22307405383830f0a19fc633840b18a233321c1c26b04ee1a1458b886e83f302fc3d3808504e2071e65780bf0f7d021605f87a70c6a02145ec814115be16842ea859f0bda031c2aa8382810b02141ce8a54814f051c16a8bdb178230ec60e83f9038d021605f80850d0a06f413f8279183a0e8c5b380a70a2a2f0461d8ab50d6d029e0998a10810b0b5405f81e90ce606f430e8495010a029c25681f905d617d431d41f98ce602fc04280a7095a1e9c0568c1d092a06f468887f7031a029c0f4861d017e19ec3cd81e503f102160448085131607a40a382d50ca502160f4820d010919ce0f4814705aa1b7c0448673010b1a5c0f4861d011206f42c481e9028e0b5405f8cd9077a021420d850707011a5e1d189aa891f1a5c4384461891e011c026405780ae118401147318f2a117238dc4870c9103d600580f48d8f09041d143598d8e0d6440d4241927a090428746fb8fd21ac448886fa8e331f4c3f482468e2f2f6c06547078e621cea130c2610e0e1cca130c27704c21c5a382c18d199a1fc217ac1c50609049e09388068207040c1be80b3804e02cc56c82f48d0f05f4382465788321312327c33b111112d632780ba82df0cec1f087db0f8e05bc3c1420d83b20b5404580890ca5066625a820c8047008c0cc8b8284e709cc1388277108109ce38d82730e31163e138872c82ff05042bf817f0b1d10fe20f843f0a0518e632b8bbe86ab18e41aa82730d0d10fe21f886a80f7005c003818900f51d1e07f874889af107c4198c51114a135a3a2c443187a02340a381a28e87) (q (ReplayFast.packedGroup 6 0x2da131c1c5072909760e2879884a7071437b4249838a209a123c1c5101508d60e28444845b07143da422b838a13b2112c1c5133d08860e288a4843f071444e4215838a27020fec1c50d4d05c60e2817083ef071415c41db838a0faa0e9c1c50a35073e0e2847a836f07142d541ad838a140a0cfc1c5087906760e284b2830f071432f4183838a19720a8c1c50ca1053e0e2864882930714312413b838a17ca09bc1c505c902560e28094824307142b8411f838a04da084cccd06f1040e0db891a81bb03740ec40fd838a25da05cc3d5017103c65ea800305d901c61be807081df0bb42838550816723740fa81f7136d02c65188c92815f0d4405f8a9a8153071409581b10e21025e07d80970e4a02bc3854097815202ac40a401b838a0e1400d4091838a135a047c22d000608aa038c37b136d01a60e781c8806b071401a406783fe07ac100896080b7000c5624055967217aa014c1bb0d6213ea010c941065a174c24a8c1d0c2602240458087005200741c38021067e0cec02a802b012d01564ef85d31316309c52f805501462944254402993be0cb40128a1901c62e0c2cc8a4b14aa17945a0802913160dfc5288a5f070a2e42010c087070e277c4a0832d149629545a0898b00aa12a437e8c0314a2008434c40559316277c105880080a304743c640278b0e18b2010c38503a5007e3f38046800701a40ed805b044207a41278215003e23ac4428883083200840c188af06fe009c253808f066a08942fb80b1016614cc29885dd0bc204ec07e85bb0c0619d40a484c3018a0a4426f85cd0b9e172c2e1811f0bf606b402884350005008602d801f042a08844758069004e07a40ed84a70a6a0dfc20c8883110a023c0a8824f11ae10e401085e7016202cc2ee85e10bbe04ec2db85bb059e180c2fe86750292131426180c5051a0a2c29980550212053c55c818700e211f4033405589c2169c2d285c307ea109c0d640218656085200fc2150656016c110821f00d206740ed8215003e00840f4808f11b60154144819f082a02cc45e80ef0fc5015601080ff117100860f484a70a6e0dfc3088656803f085403481db011e016c00f8221043e07a401080550a6e229c2cd405591fa03c420a8102804308540ce806903b6023c02d8221043e07a40488415117203fc19a80b3117a07f447a83350352015401085930b322ac4300830706ae0482048c21503b601a40f484a7082614dc048860b06fe1312048c215033a076c02d806903d216ec2f481490a6e129c1bf8657044a166c30682b30bfa2e5c4588bab03fa0e9c04888b2842b007c02d88fe83fb0ebc5d541dd98962a3a0edc21500b623720e9c36d002e30020cec19d0636016c034821503a6179c2f2859d05ce23720e9c22100b624020cec05b043e22d2087c145021d03461bf837d1529016e15d8cbd03b1007e2108069042a088410f8aef1782034400f805b03a6239c46c88b700a606743a4861b1202237414481490d8616f41af8b7c83a7087c5e088b480b7016c00a825b05d22b3c0bc4069843e01a4460414d85d22b3c0394069843e01a40168aef136901a6110821f136e074c19a81dd0a6e076c03483f10bfe178c1a685af118101a6110821f136e077429b81d3004a0cd4209836300d223040f48221043e26dc0ee8537029a074c11281fd08a216bc215897504a61cc2112c413098a25cc2fb414d87e6076c110821f136e104c0ee8537042a129c482832f08be17fc2f184a512f6128c0fe814d12fe25f45c3838512f107f610f899d043e2304110821f136e077429b81db172e17fc2f18451064616bc1a641dd843e0774016804b0072263a0eec21f1175076e10f89950352074e10f890c832b036c0e44073832a05e403980c1144101ce0bc81bd00e630ec2d78ab50e5e2982039c179037a051c03981dd04b901ce595808d0cd608540398ce08337137432c4195817e02120bcc0c102f1062606c87d482f3051c04680bf031221f40bc418991de06240a3808d00e601d417582d5125614fc1944189817e0d420bccc6911dd025e04b830481d3007405f82e1010902660058099005e0a3c07441618fa20b243fa4157999a30da01fc03f1999048620a8436820b020c1a7401d817e007207bc1e90a55033e0c2829e818f13bc35640b982aa05e205bc5830a4d029609586e880cb033c0cd405b817e00742a9879308e100d609a819080630c5c02d8310803b00740e98065016e144401a8bcb014a331460e8bc117a62ba4018826914a902de0638064806b019422180b9003a01940e9803503b2144438940358842019422183ed16e2074c07b814316ae076411780b70a9a00d402540f780ca074c210803196e2076460e8495011608bc0188bd281a3048457740a580ca0294063c1d9088602e60de8c1e814b11d4662801d03a601942888bb1084202e405280eb052603dc0d18d230452158428040b9983a2f4a052c01d03a601942888bb108422dc40ab808b183a1254182822f0e25019647c801d874a00740e9844302ae0294032846f0ffd0196052801d0b02019412381af037a01dc16d80d103a61c0c5c58c150e8602e4063856101ee22643dc8acd06de33241ba40c78e86160460a80c70116125460586af14960a4c11482d6818f11fc47740b983a6007405284430d66160460a85d900ca091c0d7852915c6) (ReplayFast.packedGroup 6 0x52629e8543024104fe1dc8290825310440c34119891a12440d5813f0902243c20f8660822f0e942c489548223143435984eb0cc5043e35f83d10dad028619a845a81331334263833d1345017610c805d100900d608782e9043216142588035022e01ca01ac0990222043c17481bd014208e410c8b2d07f200d46664099821e0ba40de80990141045e0ac83e900f20662088c10f05d206f4050823b0b0a12c40ac841f0a7605e41f48120813308dc04c40a1843212c460680a10506092401a409984320264258823b04720ba408884dd053d044637f811101ba26aa088c6ff1181043e10c8287043212c426684ff0b0205640878237034603ac03b864d037614946398446821f078c05080170519043615488f881531914564406383620632018c0310152151c03181f10ad210cc55983528153018c2a381f1022e00c42558569001627140fb8aa1168e02a457184d08153151c19c40638a8e02a42558569001614ec0a1811500c6119c0538c8f19ea0ce2031c5470286045c00e80a916da2a7c01885690016107c29d801f086611cc031810d021e32b40bf410f872600e437c410d886605a42a3839f032e0c843f840bd8c1e02740d140a98956002c2a385a3154e0bc42788b25022d018e0f88063022e002c1fe8b2e806312ac2b4800b083e118c05b856b0016118c236841f0a76151c018800b0b460f6c05e81250ed500c605f80310127343454d401f899a007c29d800b0126118c20881b68127007c005853b0a8e131c26684cf0b0214bc07d80a90442048408c864d1a2208cc27385910d820bc459181e10b462314549829d154a29a45318093146502a600f800b0a8e131c26684cf01d610340e48143188e2d8405480ed1491042e00582f281d706ac09f833c8153001c616406d8366316200fc4c7099a133c2c0800b003e1494591806d0a0e13f408c85c1067a13240e485db0286066a036c01f168e133c591852500da2a842ed84c9134501b600f84c701d6149400584cd021e1f140368221067a0bcc0e5406d803e03ac0878b2300161334676818b0821007e00f8111099a131c688800b10b5007e08581110b02133c2638d11015204a408b853d09ba050c131806d11f22dac00f85f900420e1c152410b8222160426784cd098e344405481170a7a002c22b8118815305a40548581158e002c26684cf0bb6111c666810b0a9e07c419f84cf0bb6160412e8ab3186d042e266800b0152133c2ed8447199a16041ee853d0242103461b40a9843a1604563800b099a133c2b1856909d2104459084eb07ba042c0868b850bb6060c09880a9199a113c1898ad300f20d8208dc28102e6183a088c4cf099a0594283800b0d1204440d1811b0aca10345c08c368237068c0a284cf0a0e13fc2c081210a7a045c0f8828b11f1044627f800b098e13342678581067a048409b853d022e08742ed8331050206f40df80f98d8a0d8c40140d1953611b45fe409d813a0a12038c0d100e226a2064c86106be1b3a053c41f0a82119c0e782a280eb094c014cc51035a2352011c547035a03e200fc25100da09a2009c075003e00a400981bd0286008c0258039029219f463b80ae80473074015802d095a31f438240138052007c0de80750026093c03a801f014e06f460e808900462cdc06440a7814e16bc35e8c8e80273074575805100250326014801f049e333439483a5073a2c5c2878254805301d400f824f1a2206f405f8bc110fa2bac0148728803f01d460e84950016050c00f80c902221a342208a3105ea1f12088c0bf023611d2064c01f017e31f4393827110b1007e1cb80c900ea093c36584eb0c0e00ac00f8111022d044e338806a8223093c2758607000a230c0e880c0803f13ac303802b1a3a04440118337003d032603a824f0d9613ac303802b0226002c19d84af09d6181c016802b000a12540448143134e2c2467480c9118608bc0e08737030211240d6418187221fa410840c98252347203ac181049e085445b8cb9049623fc03a80c90352239a03ac143049e0234648866b00ea074c12b8b2d02ca162460a83f70a39092e5e88014842b06040a186db037a19ac10a40138802004a0e9c0b5021d0606282824f037a14b40a1808d00ea324412788f90302143c12584f30a39060630f8b17074905fe20f81710a8204620b6c829157905760e982fc82831cb4658877080d71ee405f8875057205042c7806a82830504396406b8e5a0ae464e85d50c2e16d42d087fb05ba05fc1ab8adf030205b4404886910e6056c0ae86b100ee207400e806b10f20aec0ec802080d71ac464b834b15c61134428852500d60bbc43b42bb88aa23fa035c06b106d0ae642a81bd101103664d6890b034e259a014c0dd17820084044801d057200a40d18cd901b21cac67e858c85731c2450441898312250215ac9fb02fa28520c4c91f02fa249a06ec1d9197a076402681bd00e6307403c8b370c3a037406c818907ca01bc1c084f908561fea0e2c1c50e3502ee0e280ba81eb071407a4135838a04d208cc1c502310ab60e283be8553071433c429f838a1aa2149c1c5087d0a460e2873c833707140cd40b5838a02d202ec1c500b906660e2819881470714051428f838a15f204ec1c5013900ee0e2803a851b07141e1428b838a194a144c1c50c6109be0e2854c81ef071407b40b7838a)))) (q (q (ReplayFast.packedGroup 6 0x1954208839b03a901c60048007000a03245f98583015e121c0058c9b033a01141a38c93045602dc07a80810a7e12da008c01100e202fc00e801901d2183c0d1811b085e08b443e401180e202fc00e801901d2183c008818708ea074460981e2802302fc00e801901d2183c3d98071034601dc0ec855d0ac61aec11f80bd0442004414084e50cd60a840f38289011d01c600c81d901d202fc00e860f01360a140388c13046e039a038c0bf003a0064074860f01360a140828071013e1b84211409f846e007405f8bbb05361ebc07982b108e9026e08280bf003a006407481d90226026c3f7821f14e215b428c409b817e03a4089801d0032183c038827b020a016c0ec80bf034606ac005806b022e100c43e8b8b03b6068c0d5806b003a027c04d84b6822f05ec351808f060619c2089c253044101c605f801d003203a43078281047e01c405d84da80e300640d181ab022e01c408b801900b602fc00e80e90c1e0a0411b8105048a068c0d581131a4a298208bc105009d045630285250579041600c81a300ee076454e40e980321f9c02d81d901d101c6038806a81cf068c00e8be10b8e039c3c9825a81cf00745f0866b01a306ec47340b1823223e2006c581039a07240068443033e1104274810501cd003600581cd0392003408b8510801b14ec0064031803e160400580311a220ba413e819503ba11b424e846301a204a408a81f1016100c60e681e5001602bc243820502da11a4231803103e207f464b839c840b02bc243800b151e04a62348463025106565fe8bf307ba19bc0ca41f98696068a0fbc4c90941065e00585c50686065a0f7c6dd07a61b620f2c46d003e333a0f1c1a7009a23ba0d3c0bf11de01cc0d388ef191e157c5a6808b06490786544898713e21a1c18741cf8b1230520e1c55f19ad06ee28c8559057900ee0a381bd007506ce0058296814b185405287348317187430f80ca813f068c0d580bf019a183c04f8cbb0316044a0d4cadb0b2a0eb20b6c01f02d900c6018801f17c5068621d817482b3101c547415183521d1a09ac159151d00362c0800c813f150409a405f846a017a031c09f02a1016602c8062819f16fc0674199856a29720bec1d70e3102d605a87c4806f16e4011c17d039a00740d180230d620302011c17d039a00dc4618bcf02fa068c0d5802300a63494215806a82fb04640268cd9074901d64c5896902fa25c2011c41f0b7201d4011811983b2043e00c804c804716e40118069009a007404481190375027608783630e95008e08180230a8214ec09a81ad0139064e3cd847510fa1dca0c1c18313620dcc4d2418386fa343a011c0230206107c0c184410b7211c20c1c33902dd008e08185b90a8e1e6c1298022813b14ec01b8541044a02a43228547083e013405f81bd0ade0274363416f8016107c586847705262e520a8c38f13722a1a0a6c15105e100be0178a20820306cc0c985210241011e023876c812f1db40278096808f013c0234097812e262a07bc20503fe2652049c69f0e3902464e1894e801b1334006408181020d14230830080f7002c3b5407380320762029cc8f0181011e04b8994808b024c5f940338896060a017cb2b158a068200cc019000618740a64019829a00bc00c849500e601e417581c3028e1f5401980dd029900ce00c83bd041a106c40280f6805f00cc0398079037a053460e8b37092a070c0228279005e011c3ea83a314e227cc10589aa808b02fc043828303d20374513895913e6014c022831b0c6601ec54b4047829a06f4039805100f20bac0a382790aea034c27a819906861f32019c14d00e60bac0e18047006615a4025802b012205bc3468279017e1fc43ea833b0672204c06e83328123006432780bf01ba04042858547012105be0a68073037a01440e180bf010e0a0c0f4807b02de249c50a8a0b064e26f20e1c0c3037a01cc03080790c7e30740a6402f84f2002c0a3802f0c8610b4168828e83832f040c08a70834f03045fe41a58c4602ac1ad418181ba20020bcc995191208140f789d280ff088c0b4807f13f505a60d286cc8143069c050402d805a2f32073c0e717f9046608c83a4826b05440fb40e782f2331205dc53b030101ee026801d0006002c0ec808b0112307403d81790186011419b80e7006600ac1fe80ba81cf000c00e854b03b205e4175807b092a022c0e880cd0ea21e6c20f808f01ce14e41f1407b826a000c03d804d003a037435586e6826b23bc47c807b026a007465e81a303561bec1c2857904f6141c55485c700d6183c33886a317ed04d647788f9039a072413f827905d20bac1d1872b15520e2409a86b117f904d60cf8aff026a2f4c0d98a07023d01ee001807b003209fc284407b874a23e4540804d007207e200bc01700f60792086c0a50a8e043408b81d4821b11b40e680a58a8a151c4aa85470a220294220846708120fe40058459015d02960e08cc50a8e05a41fb846f084202941168268814b02fc16683b106ba08a427a824311f204345bd80a5015d05a60e08cc50016070c66281c10a8e05a20e1c925059905a61168168838329542a2854712a9066e37f804f131505a60b48268832f094c2a08151014d06360e18286824f049c3fd418b89f2023a0c1c295032506062a0812082ff1b2c44c41698e8609420acc49d07fd00c659080310c29) (ReplayFast.packedGroup 6 0x6c64881a7155219ac218803b016a061412d403f803619ac6488285019e004405a88ff116e239c197833b054d00f600d80bf0d2a0b2c473403980320a02010c021005b133c5964021814a1c7200dc073007e078c01c85af009600ac02880530042006c117802d070e080c3e8402d99b20d2200dc02100a200fc0f18cf30116006c00f8c95012e2bcc1a4401b80a20084430805303c600e4025802b0b5e02fc00d802d174a0aa403183c503c100b601f81e319e6144c2c481a30042014c0288495005a2e4432582bf0df500b667985130b12218424a802d00c6034c1618298805b0aa44eb8ce701da0eec31e82a700dd006e028802110c2078c01c804b0056022c044801b073a0e2c1548ba5030500860f1803d18ea00f40f180530676248401c804b005600fc679808b011200843f4843118262aa408e809307160c2c1848091035601ac3148647097206b42154021807a078c0298039009600ac2d7802d031206640108075002605440c0402d83c616bc02b802d0f09015e029833b00a6078c2d7803f19e61e14666806115c606f40bf817d0e4500f6029833f07920cec0f185af0072012c015803f19e6022c04480bf0a2233b428980a30b12030418483c514aa1ca43df87850de21f0c01e87a50f7a27cc34580d901ae2c3a029c03f03c633cc30980bf006e14446728ced048e064c43e808280a3078c01f8cf3017e0c6c63e8037048d00fe640803f198a0e5a01fc0c100f2307401f81bd00a22cdc02b850f00a6021c2c6868f0462333401b89f2810f00fc02980c1037a014401680210f09014e2d781c300a5015e01f86f50746030460e8079037a2cdc02880bf03c600e42d783010e5221f409c8784807f0e941cb8a54805b2504071801d070d009600f804e8047239c026800191ce00042d781e28003008c53d8415005a239c4a3832d0e4e01cc521808713ce01fc0478025132a03dc0a584a90b6202ac000402391ce02fc0118a70805b239c016831b010e251c01f801d1782070450f8b1f13cd00fe4a380730116022401f802d063629ec19f805713ce200403f80a1011e2654613837714fa028c53540578b5e298201fc03f13ce239c5e0833a807f239c20e815b005a0c6c0438073128e0cec400815f003a287a016c31b010e00fc53380c311ce00b460e89470676279c5d78057143d030e1a08c1314c100fe18d803f14f6007419b8a7711ce00445218bc1179e279c061899501ee300a01fc31b08a20cfc4738bcf0112022c0168073132a279c01f8a43184e03dc53e84a901460ddc535408f811e239a064c587013d031e0218134817b010c2cb40b999e202de0218c528163010c31080ae815b010c310409f817e010c42f409d8086077204ac0030e7d017e0f787690e0d010e0f180110086304c04f80ca8087025401b848700860254008849f015a10c43f48aa9097a145c6438389048211ac02f809d004e034204ec7e90862004424f8aa904821084235800b097a053465d8203013902b600880ca813b22dc19688168087002c00884690b06118c04e8487013e032c02183d501f9027e01b8094813b0254008809d006e032a04ec09508d224641ea81b6812b02fc0ea406782f2019c4c5820b03ea2742041c1d1181501be1f0806f03c61c9c05f87b710b202bc03c8ab3091610a404184810aee0d741338a4281071c9c432827511c21bd408180df0a1e20c2037c1d911cd0106027898b00b6050201ec78508aa1f0a013cb41004e050c36d8027008204ac09881d300f204ac0a1801902ba31a46888cd3039e0e92013cb4100de073401e80cb03462aa40b9848900160e741d284bd076e009c0a68c1480df00f45b28041007a002c5a081c9036a020c2078bd507b100f6008816300de0254020803d0392020c0d88108807b0bac00881bf013a2c5c2ed862100790276008800b073e0e143798425094231ac5e183c0812b058c0d181cd012a085c04f84bf050a08f404e409f8022009a04ec011097e321c666833f12ba1fc204ac011004e0a1a020c0410b120272020cb41028a023404a80f1074a2c5c04f801104fa176c020864704de0cfc05686210102055a056c1c901b60d4a04fccd1074902761d288f9011f00ac025803903c502062c581f680e30044636402984a6107c014405b98c602ac05687528093000c143404583520eac1d48b0e802300440268081008a016c02480110d3a00440268309066e11b409388fa80b70124022849f093a01c404783471a1a07e402d80c704fa152417b81fa80b701c4047834b068e016c09988d280b7023c024804508ca19b4038805b05c1023e008869d00e2020602d84d480e30044026404980222ff4304801101f22ff4022844106120cdc058804d00920fdc1fd846f00e2072417582e901062d34610811f0102027447d408189262c6c186812d047e036a038c0110399012619b8441002211c40cb887b00b61d3c31582e0808b00445f9849f00220114026809a808b011400881d4808b016c0088bf3015e01245bf80c9090e01340b783a5174607140388045069607e418e83850c4e0f9413f88bd05c2239c1f781f30fa101c609f83cd096d01260088bf3015e121c2c1846908c601c40248081011e03d404dc39d11f1023e1a380b90c710206291814f11f101c60088bf3015e121c2c1846908c6002c0388523036e)) (q (ReplayFast.packedGroup 6 0x1840df804d003e06bc065401f800601c41434019808601fa00bc0c90509005665c805c802301942c580b0801b003400c8011001a160413f8076801b005c018800d009e01ac0268014801b005c00681dc802f00ec01b84cf002e023c56a841716de0094016841b0052133c0354017807600dc26384cd09fa009c05d803d002e049400f825900f5007e012801f099e008401485070d0a1e9c041898b04d6015a01dc029006900de01b8021099e007c027805b132900de01b8027898e1334075810b004d00de29e8221035a295402083d7099e007c01b804f0b0214f402884cd035a1934263803b06b9010629e8581099e007c02784cd024213a40d6864d0042131c462803b1042016c1b3881e807708040ff81eb12fa05ac4b34037803e133c29e85810442193402084cf04a100962678024804300842c080868053131c266810b00750086028807c8037062c013401980121d9200bc58101dd005648088c1041e239a005c0b311cd00260478017006e23bc1c2800b005224040458043002200fc004836310ea2204260887f039e0f2c66d80208013004402180170016023c0228029006e240400a8069007e006400d801309820b2c00e81cf00110116021807480730e940364015802a022458b80370af1002e0458059002a022c01c853b001500e60088af3024a022c2c2846f021a005c0d98c9701210056045801500b2022c00b801508ce11bc048804b05ee00e417c80430b0a0114037404b81222d3404640458926009a00bc0370135002e265800b03c50056021806b006e05c400888e11202081c10488cb16322302004c08b008611441b18015002e004c02586370bae174402280090c820082048c043007d003602180110019023e47c8037806e01b2046c043004d022e02180648053010c0144089808600d2043c09f0069021639388610fe61fd426080e080bf017c3f8400180021a42041c001034901f60008cb4801b00040064031800200c203cc00106b1002e00580a680ef000442f4075800203e2039c00106a901be00582ac80db00040ea406b8002077a034c001196501960008bf280c7002c03e405f8002041a02ec0010d050166000887a80af000424d405580021a72025c001027900fe0008bfc807b002c09b403980160b4a01ac0010399009e00081c8804300040e5401d80021b5200dc0010da5006600086ce802f000435f401580021b22009c0010dad00263688001801200040f18027003600540004009803623e2000c001001200f40bb400980260044010801d002e012c0048b8f0a0e00e46668417009e1bfc30289948013012c2c08035003a00840098011092e1ad428f803f02c62abc30f8019001206ac3028371080a01aa01fc0130022312c0258035007e323c2188581056d00fe05f8021003a005c0098011199a021201ac01d0042005c01a803d8032004a01ac013002202fc0d182870c1e01dc694856509220bba00bc01b1922004c05f805900da02340a381a31a460a040c685630ab6147c12680170201007600e80128043006c3358013002214940108b9f0d6a1c52010c01b0cd6004c01a8acc803b000c01f40138026007439c86f10f0a006c05f87bf025e071c567814719921e940d18c090c82175c3de85a90042039405587b8804302fc009812f038e006c5678147034619043de801d0e720f3c3dc401d8036050c046801300f2071a009c01d0026015a00ec057003a0084380825f0fb90086010801d00ae006c01e81bd04ca269c011894b0a3100f63498021803a008402b8213037a04740f1401d804600840aa8057017e007466c817f09d600f415e81150e3a0264034403d8036269c4a58756803b008402b8397037a00f412b8175003900f602b8021072e051c176855f037a047464780bf007a34643d3403d80ae008401e8397028e0bb42af81bd023a323c05f85bf04da09dc3d3403d803623e46628269059a017c159843b03ae09ca010c0570036239c010803d198a084c13482cd00be33741598272807b008402b8397028e0bb42ae803d00aa163201ec057003600841cb814705da157402a8261159e00f2010c057003632e4473802119b20af4032851904e2097c66e87a90eaa1f6202bc01b11c1015600d8720809b006c0264053808620a2028c09d00aa06fc028818b17ba196c06584cf04360682028c1bf013a0154688804300a223e402984cf055613f42e0804f027605240c78ccd114e1d22029c09d0016010c0ac805500a223e40df8d11013a160c0218b2f073e014c1c38ccd04ae06440c7850f001e1494054405180aa2bcc09181bf1a2202fc005804306d22b4c5478081027612141ff890f198e014202ac09d008606fc02a8b8f05d23334547848300da06e402e8c5480ab010c547854f1052160c31080c7186e0f741eb8749009e1bfc4ca87d506760f7c1578b9b0fc9014e386819a80a3095c33d819a8077010c547401d817e006c01d803f00a2007465c87bf00a6068c3588cae80a702fc3df801b028e2b3c657405180a2006c5104051807e00ec00d82de807f004400d8a210036324433580b5007e004400d88ff017e200c00d849900461c0400c824f116e03140a880550fd900fe3ee80110076006c648866b016a09e413d80cf00fe0144571803e80a302fc13c827b0c1e03340a9403b8076012e00d85788077) (q (ReplayFast.packedGroup 4 0x8bc00b4007802a0b2c0098363000d00661b1801c8003000403a4017800201aa00ac00100d10046000803e801f000443f400780022202002c035000300e40648005037e161c056810f04fe0144021807900020154163802e800b03240df85b90b0e0014065800f022100162dc88f9002203240df8587000a001c0218053067e0cec1ce87a10cc500462c380ad0b720052003c0b90196145c0644005800a010c1f0801100a2219c00b800711ce037400c8010802f001c00880170fe2006c0018816802f0b1c3f84011800e010c00881ed050d00460038017109a0764008876d00a6031c627884511cd005e00b80068023007c0648010803f004407d800700a209fc023816105960b1440c401b808628846668c1d0101006600381bf0fe2010c34486b700062caa008c011000e0a1c0f4804903b2001402188ff116e23cc18f88ca8023013445b8007009a239c17480510b16093c02180ff118223fc07881690109003e0ba801b043616b2003c005000e0d1c0574007809a032a002c05f0032007c00886ed000a001c007816707ee307400180bd0086032c56481bf0041001600c80110dda007c18a840107f2059c00280030e2e2b240df8043017a00860398566802300642438011015a02dc04a4011809a121c00880b7072e238200fc01908ba) (ReplayFast.packedGroup 2 0x806d09ee003c004804d000e000c5c78163000a005c55781650cca03540054007801e0014668800d000e008a004c009144200243448009199a003c08c8c1d0992004c0158b41092a018c0084013802a004c01981ac801f00640074015844e019c00b40138406))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19273 : (runProg 6 (evenMask 217) (s19273,get4 s19273 0) p19273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u40 (R u36 (R u34 Z1819 34) 36) 40)
  have u44 := (R u40 (R u36 (R u34 Z1829 34) 36) 40)
  have u52 := (R u40 (R u36 (R u34 Z1830 34) 36) 40)
  have u4 := (R u40 (R u36 (R u34 Z1831 34) 36) 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s19273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1300,Z7305,Z1300,Z1300⟩,(R u113 Z2530 113),Z3817⟩,⟨⟨(R u79 Z344 79),(R (R Z5870 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R (R Z7788 u35 35) u44 44) u52 52) u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u63 Z2815 63),(R Z4310 u86 86)⟩,⟨⟨Z689,(R (R (R Z6882 u4 4) u52 52) u116 116),Z689,Z689⟩,(R Z1815 u100 100),Z3107,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112)⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u52 52),(R (R Z7104 u52 52) u116 116),(R (R (R Z996 u4 4) u24 24) u52 52),(R (R (R Z996 u4 4) u24 24) u52 52)⟩,(R Z2212 u44 44),(R u127 Z3291 127),(R (R Z5197 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5577 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1329,(R Z7442 u94 94),Z1329,Z1329⟩,(R u113 Z2574 113),Z3874⟩,⟨⟨(R u65 Z449 65),Z6614,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1497 u94 94),(R (R Z2906 u104 104) u116 116),Z4510⟩,⟨⟨(R u79 Z742 79),(R Z6916 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u34 Z1929 34),(R u127 Z3152 127),(R Z5010 u76 76)⟩,⟨⟨Z1086,(R Z7158 u44 44),Z1086,Z1086⟩,(R (R (R Z2292 u76 76) u100 100) u106 106),Z3434,(R Z5257 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1382,(R Z7639 u94 94),Z1382,Z1382⟩,(R u113 Z2732 113),(R Z4116 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z6745 u4 4) u52 52) u116 116),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1515,Z2977,(R (R (R Z4780 u48 48) u84 84) u112 112)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z6979 u52 52) u70 70) u116 116),(R u15 Z764 15),(R u15 Z764 15)⟩,Z1977,Z3214,(R Z5075 u86 86)⟩,⟨⟨(R u88 Z1218 88),(R Z7191 u94 94),(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2342,Z3572,(R (R (R Z5308 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,(R (R (R (R Z7702 u35 35) u52 52) u94 94) u116 116),Z1403,Z1403⟩,Z2779,(R (R Z4226 u84 84) u106 106)⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R (R Z6826 u4 4) u52 52) u116 116),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,(R Z1628 u24 24),(R u63 Z3036 63),(R (R (R Z4917 u48 48) u76 76) u112 112)⟩,⟨⟨Z889,Z7040,Z889,Z889⟩,(R u40 Z2046 40),(R u127 Z3252 127),Z5137⟩,⟨⟨Z1283,Z7236,Z1283,Z1283⟩,(R (R Z2396 u106 106) u112 112),Z3637,(R Z5351 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1304,(R (R (R Z7367 u35 35) u52 52) u116 116),Z1304,Z1304⟩,(R u113 Z2534 113),Z3832⟩,⟨⟨(R u88 Z385 88),(R (R Z6066 u35 35) u70 70),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1452,(R Z7835 u44 44),Z1452,Z1452⟩,(R u127 Z2841 127),(R (R Z4406 u48 48) u112 112)⟩,⟨⟨Z695,(R Z6893 u70 70),Z695,Z695⟩,Z1899,Z3116,(R Z4968 u76 76)⟩,⟨⟨Z1063,Z7114,Z1063,Z1063⟩,Z2223,(R u127 Z3297 127),(R (R Z5207 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5599,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1336 u94 94),(R Z7481 u44 44),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u113 Z2632 113),Z3882⟩,⟨⟨Z471,(R (R Z6714 u4 4) u70 70),Z471,Z471⟩,Z1503,(R u49 Z2932 49),(R (R Z4538 u48 48) u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z6934 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u40 (R u34 Z1935 34) 40),(R u127 Z3165 127),(R Z5027 u76 76)⟩,⟨⟨Z1096,(R Z7163 u44 44),Z1096,Z1096⟩,Z2300,Z3456,(R Z5267 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5704 u48 48) u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1390,(R (R Z7655 u35 35) u44 44),Z1390,Z1390⟩,(R u113 Z2743 113),Z4138⟩,⟨⟨(R u15 Z531 15),(R (R Z6753 u4 4) u94 94),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1519,Z2995,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z6990 u70 70) u94 94),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R Z2025 u104 104),Z3224,(R (R (R Z5084 u48 48) u86 86) u112 112)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z7197 u44 44),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2348,Z3589,(R (R (R Z5323 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5819 u48 48) u106 106) u112 112),Z270,Z270⟩,⟨Z1407,(R (R Z7718 u44 44) u94 94),Z1407,Z1407⟩,Z2790,(R Z4242 u84 84)⟩,⟨⟨(R u79 Z646 79),(R (R Z6837 u4 4) u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u88 Z1649 88),(R u127 Z3050 127),(R (R Z4923 u76 76) u84 84)⟩,⟨⟨(R Z914 u84 84),(R (R Z7050 u52 52) u116 116),(R Z914 u84 84),(R Z914 u84 84)⟩,(R Z2108 u33 33),(R u127 Z3257 127),Z5146⟩,⟨⟨Z1288,(R Z7246 u94 94),Z1288,Z1288⟩,(R u63 (R u15 Z2420 15) 63),Z3697,(R Z5361 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5533,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1308,(R (R (R Z7389 u44 44) u52 52) u116 116),Z1308,Z1308⟩,(R u113 Z2540 113),Z3848⟩,⟨⟨(R u1 Z415 1),(R (R Z6222 u52 52) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R (R Z7841 u52 52) u116 116),Z1471,Z1471⟩,(R u127 Z2850 127),(R Z4442 u106 106)⟩,⟨⟨(R Z719 u70 70),(R Z6901 u70 70),(R Z719 u70 70),(R Z719 u70 70)⟩,Z1918,(R Z3121 u116 116),(R Z4982 u76 76)⟩,⟨⟨(R Z1072 u86 86),(R Z7122 u94 94),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2236,Z3324,(R (R (R Z5231 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R Z5621 u48 48) u112 112),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1341,Z7577,Z1341,Z1341⟩,(R u113 Z2636 113),Z4014⟩,⟨⟨Z483,(R (R Z6723 u4 4) u70 70),Z483,Z483⟩,Z1507,(R u113 Z2947 113),(R (R Z4634 u48 48) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R Z6941 u44 44) u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u34 Z1941 34),Z3182,(R (R (R Z5052 u48 48) u76 76) u112 112)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7167 u52 52) u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2328,Z3495,(R Z5283 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5724,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,(R (R Z7675 u52 52) u116 116),Z1395,Z1395⟩,Z2753,Z4178⟩,⟨⟨(R u79 Z556 79),(R (R Z6768 u4 4) u94 94),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u63 (R u15 Z1572 15) 63),Z3006,(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7012 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u40 (R u36 Z2031 36) 40),(R Z3228 u94 94),Z5104⟩,⟨⟨Z1236,Z7215,Z1236,Z1236⟩,Z2358,Z3613,(R Z5331 u86 86)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z5834 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1411,(R (R (R (R Z7724 u44 44) u52 52) u94 94) u116 116),Z1411,Z1411⟩,(R Z2801 u86 86),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z6855 u4 4) u35 35),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3061 127),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112)⟩,⟨⟨Z937,(R (R Z7065 u52 52) u116 116),Z937,Z937⟩,(R Z2134 u106 106),(R u127 Z3263 127),(R (R (R Z5174 u48 48) u106 106) u112 112)⟩,⟨⟨Z1292,(R Z7278 u44 44),Z1292,Z1292⟩,(R u49 Z2510 49),Z3735,(R (R (R Z5386 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5558,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1318,(R (R Z7431 u52 52) u116 116),Z1318,Z1318⟩,(R u49 (R u34 Z2549 34) 49),Z3861⟩,⟨⟨(R u65 Z440 65),(R Z6314 u35 35),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R (R Z7850 u52 52) u116 116),Z1493,Z1493⟩,(R u40 Z2873 40),Z4466⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z6908 u35 35) u70 70),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,Z1923,(R u63 Z3127 63),(R Z4991 u76 76)⟩,⟨⟨Z1082,(R Z7127 u94 94),Z1082,Z1082⟩,Z2241,Z3380,(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5647 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R Z7587 u94 94),Z1370,Z1370⟩,(R u49 Z2707 49),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R Z506 u76 76),(R (R Z6730 u4 4) u70 70),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1511,(R u113 Z2956 113),(R (R Z4718 u48 48) u112 112)⟩,⟨⟨Z758,(R (R Z6971 u70 70) u94 94),Z758,Z758⟩,(R (R (R Z1972 u70 70) u98 98) u104 104),Z3201,(R (R (R Z5069 u48 48) u84 84) u112 112)⟩,⟨⟨Z1171,Z7173,Z1171,Z1171⟩,Z2338,Z3540,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5747 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1399,(R Z7681 u44 44),Z1399,Z1399⟩,Z2773,(R Z4198 u84 84)⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R (R Z6790 u4 4) u52 52) u116 116),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,(R u127 (R u79 Z1598 79) 127),(R Z3015 u106 106),(R (R Z4904 u76 76) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z7028 u44 44) u52 52) u70 70) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u40 (R u36 Z2037 36) 40),(R u63 Z3247 63),Z5129⟩,⟨⟨Z1265,Z7226,Z1265,Z1265⟩,Z2383,Z3619,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1421,(R Z7728 u94 94),Z1421,Z1421⟩,(R Z2805 u86 86),(R (R (R Z4298 u48 48) u86 86) u112 112)⟩,⟨⟨Z669,(R (R (R (R Z6875 u4 4) u44 44) u52 52) u116 116),Z669,Z669⟩,Z1809,(R (R Z3096 u44 44) u52 52),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R Z966 u84 84),(R Z7098 u35 35),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2146,(R u63 Z3268 63),Z5192⟩,⟨⟨Z1296,(R (R Z7287 u52 52) u116 116),Z1296,Z1296⟩,(R u113 Z2526 113),Z3763,(R (R (R Z5393 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R (R Z5412 u48 48) u86 86) u112 112),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1301,(R Z7321 u94 94),Z1301,Z1301⟩,(R u113 Z2531 113),Z3823⟩,⟨⟨(R u79 Z346 79),(R (R Z5985 u4 4) u94 94),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z7794 u35 35) u52 52) u116 116),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u127 Z2834 127),(R (R Z4354 u48 48) u112 112)⟩,⟨⟨Z690,(R Z6883 u4 4),Z690,Z690⟩,Z1817,Z3109,(R (R Z4950 u76 76) u86 86)⟩,⟨⟨Z1023,Z7106,Z1023,Z1023⟩,(R (R Z2214 u35 35) u44 44),(R u127 Z3292 127),(R (R Z5199 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5581 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,(R (R (R Z7458 u35 35) u52 52) u116 116),Z1330,Z1330⟩,(R u113 Z2576 113),Z3875⟩,⟨⟨(R u65 Z450 65),(R (R (R Z6678 u44 44) u52 52) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1499,Z2912,Z4518⟩,⟨⟨(R u79 Z743 79),(R Z6917 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u34 Z1930 34),(R u127 Z3153 127),(R Z5011 u76 76)⟩,⟨⟨Z1093,Z7159,Z1093,Z1093⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3437,(R Z5259 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5662,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,(R (R (R Z7640 u52 52) u94 94) u116 116),Z1383,Z1383⟩,(R u113 Z2733 113),(R Z4122 u84 84)⟩,⟨⟨Z512,(R Z6747 u4 4),Z512,Z512⟩,Z1516,Z2989,(R Z4787 u86 86)⟩,⟨⟨(R u79 Z786 79),(R Z6980 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2015,Z3215,(R Z5076 u86 86)⟩,⟨⟨(R u88 Z1228 88),(R Z7193 u35 35),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2344,Z3575,(R (R (R Z5309 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z5811 u48 48) u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1404,(R (R Z7707 u44 44) u94 94),Z1404,Z1404⟩,Z2781,(R Z4234 u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z6827 u4 4),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1629,(R u63 Z3037 63),(R Z4919 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z7041,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,(R u40 (R u36 Z2049 36) 40),(R u127 Z3253 127),Z5139⟩,⟨⟨Z1285,Z7237,Z1285,Z1285⟩,(R (R Z2397 u106 106) u112 112),Z3639,(R Z5354 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5517 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1305,(R (R Z7374 u52 52) u116 116),Z1305,Z1305⟩,(R u113 Z2535 113),Z3842⟩,⟨⟨(R u88 Z396 88),(R (R (R Z6090 u52 52) u70 70) u116 116),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1464,(R Z7836 u44 44),Z1464,Z1464⟩,(R u127 Z2846 127),Z4418⟩,⟨⟨Z704,(R (R Z6896 u44 44) u70 70),Z704,Z704⟩,Z1900,(R Z3118 u116 116),(R Z4970 u76 76)⟩,⟨⟨Z1064,(R (R Z7115 u52 52) u116 116),Z1064,Z1064⟩,Z2224,(R u127 Z3299 127),(R Z5222 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5604 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1337 u94 94),(R (R Z7486 u52 52) u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u113 Z2633 113),Z3883⟩,⟨⟨Z472,(R (R Z6715 u4 4) u70 70),Z472,Z472⟩,Z1504,(R u113 Z2940 113),Z4548⟩,⟨⟨(R u79 Z748 79),(R (R Z6935 u70 70) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u40 (R u34 Z1936 34) 40),(R u127 Z3166 127),(R (R (R Z5032 u48 48) u76 76) u112 112)⟩,⟨⟨Z1129,(R (R (R Z7164 u44 44) u52 52) u116 116),Z1129,Z1129⟩,Z2318,Z3465,(R Z5277 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5707,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1392,(R (R (R Z7657 u35 35) u52 52) u116 116),Z1392,Z1392⟩,(R u113 Z2744 113),Z4142⟩,⟨⟨(R u79 Z550 79),(R (R (R Z6761 u4 4) u52 52) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1520,Z2998,(R (R Z4872 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z7006 u35 35) u52 52) u70 70) u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2027 u104 104),(R Z3225 u94 94),(R Z5085 u86 86)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R (R Z7199 u52 52) u116 116),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,Z2353,Z3591,(R Z5327 u86 86)⟩⟩,⟨⟨⟨Z271,(R (R Z5824 u48 48) u112 112),Z271,Z271⟩,⟨Z1408,(R (R (R Z7720 u52 52) u94 94) u116 116),Z1408,Z1408⟩,Z2791,(R Z4248 u84 84)⟩,⟨⟨(R u79 Z647 79),(R (R Z6838 u4 4) u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u88 Z1650 88),(R u127 Z3051 127),(R (R Z4924 u76 76) u84 84)⟩,⟨⟨(R Z915 u86 86),Z7052,(R Z915 u86 86),(R Z915 u86 86)⟩,(R Z2130 u106 106),(R u127 Z3259 127),Z5147⟩,⟨⟨Z1289,(R Z7247 u94 94),Z1289,Z1289⟩,(R u127 (R u79 Z2443 79) 127),Z3701,(R Z5364 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5538 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1314,(R (R Z7392 u52 52) u116 116),Z1314,Z1314⟩,(R u49 Z2546 49),Z3854⟩,⟨⟨(R u1 Z426 1),(R (R Z6282 u52 52) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R (R (R Z7843 u44 44) u52 52) u116 116),Z1490,Z1490⟩,(R u127 Z2852 127),Z4450⟩,⟨⟨(R Z720 u94 94),(R Z6902 u70 70),(R Z720 u94 94),(R Z720 u94 94)⟩,Z1919,(R Z3122 u116 116),(R (R (R Z4987 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7123 u44 44) u94 94),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2237,Z3372,(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5623,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,(R (R Z7583 u44 44) u94 94),Z1356,Z1356⟩,(R Z2645 u116 116),(R (R Z4034 u48 48) u112 112)⟩,⟨⟨Z484,(R (R Z6725 u4 4) u70 70),Z484,Z484⟩,Z1508,(R u113 Z2952 113),(R (R (R Z4658 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z6943 u52 52) u70 70) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u34 Z1942 34),Z3188,(R Z5056 u76 76)⟩,⟨⟨(R u88 Z1159 88),Z7169,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2329,Z3496,(R Z5284 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5728 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1396,(R Z7678 u44 44),Z1396,Z1396⟩,Z2767,Z4182⟩,⟨⟨(R u79 Z557 79),(R (R (R Z6776 u4 4) u52 52) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u63 (R u15 Z1573 15) 63),Z3009,(R (R Z4898 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z7013 u52 52) u70 70) u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u40 Z2033 40),(R Z3229 u94 94),(R (R Z5111 u48 48) u112 112)⟩,⟨⟨Z1259,(R Z7216 u94 94),Z1259,Z1259⟩,Z2367,Z3615,(R (R Z5333 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1412,(R (R Z7725 u44 44) u94 94),Z1412,Z1412⟩,(R Z2802 u86 86),(R Z4266 u86 86)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z6860 u4 4) u52 52) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3062 127),(R (R Z4935 u76 76) u84 84)⟩,⟨⟨Z961,Z7067,Z961,Z961⟩,(R u34 Z2141 34),Z3264,(R Z5177 u106 106)⟩,⟨⟨Z1293,(R (R (R Z7284 u44 44) u52 52) u116 116),Z1293,Z1293⟩,(R u49 Z2518 49),Z3739,(R Z5388 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5562 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1323,Z7432,Z1323,Z1323⟩,(R u49 Z2550 49),Z3863⟩,⟨⟨(R u65 Z441 65),(R (R Z6338 u52 52) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1494 u94 94),(R (R Z2881 u24 24) u52 52),Z4470⟩,⟨⟨(R u15 Z727 15),(R Z6911 u70 70),(R u15 Z727 15),(R u15 Z727 15)⟩,Z1924,(R u63 Z3128 63),(R Z5000 u76 76)⟩,⟨⟨Z1083,(R (R (R Z7142 u35 35) u52 52) u116 116),Z1083,Z1083⟩,(R (R (R Z2289 u100 100) u106 106) u112 112),Z3418,(R Z5246 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5652,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1371,(R Z7626 u44 44),Z1371,Z1371⟩,(R u49 Z2719 49),(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z6737 u4 4) u94 94),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1512,(R u113 Z2958 113),Z4726⟩,⟨⟨(R u15 Z759 15),(R Z6974 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R (R Z1973 u70 70) u98 98) u104 104),Z3208,(R Z5071 u84 84)⟩,⟨⟨Z1181,(R Z7177 u94 94),Z1181,Z1181⟩,Z2339,Z3553,(R (R (R Z5299 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5748 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,(R (R Z7682 u52 52) u116 116),Z1400,Z1400⟩,Z2776,(R Z4206 u84 84)⟩,⟨⟨(R Z588 u44 44),(R Z6792 u4 4),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u127 (R u79 Z1599 79) 127),(R Z3016 u106 106),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨Z864,(R (R Z7029 u44 44) u70 70),Z864,Z864⟩,(R u40 Z2040 40),(R u127 Z3248 127),(R (R Z5134 u48 48) u112 112)⟩,⟨⟨Z1267,(R Z7227 u94 94),Z1267,Z1267⟩,Z2384,Z3620,(R Z5343 u86 86)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z5857 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1424,(R (R (R Z7730 u52 52) u94 94) u116 116),Z1424,Z1424⟩,Z2806,(R (R (R Z4300 u48 48) u86 86) u112 112)⟩,⟨⟨Z671,(R (R (R Z6878 u4 4) u52 52) u116 116),Z671,Z671⟩,(R Z1812 u100 100),(R (R Z3097 u44 44) u52 52),(R (R Z4940 u76 76) u86 86)⟩,⟨⟨(R Z967 u84 84),Z7101,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u34 Z2153 34),(R u63 Z3269 63),(R (R Z5194 u84 84) u86 86)⟩,⟨⟨Z1297,(R (R Z7290 u52 52) u116 116),Z1297,Z1297⟩,(R u113 Z2527 113),Z3765,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1302,(R (R (R Z7350 u52 52) u94 94) u116 116),Z1302,Z1302⟩,(R u113 Z2532 113),Z3827⟩,⟨⟨Z349,(R (R Z5987 u4 4) u94 94),Z349,Z349⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z7795 u35 35) u52 52) u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u127 Z2837 127),Z4370⟩,⟨⟨Z691,(R Z6888 u70 70),Z691,Z691⟩,Z1873,Z3110,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨Z1025,(R Z7107 u94 94),Z1025,Z1025⟩,Z2217,(R u127 Z3294 127),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z5582 u48 48) u112 112),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1334,(R Z7459 u35 35),Z1334,Z1334⟩,(R (R Z2593 u98 98) u116 116),Z3880⟩,⟨⟨(R u65 Z452 65),(R (R (R Z6680 u44 44) u52 52) u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1501,(R u49 Z2920 49),Z4522⟩,⟨⟨(R u79 Z744 79),(R (R Z6921 u70 70) u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u34 Z1931 34),(R u127 Z3154 127),(R (R Z5022 u76 76) u106 106)⟩,⟨⟨Z1094,(R (R Z7160 u52 52) u116 116),Z1094,Z1094⟩,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z3451,(R (R (R Z5264 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨Z139,Z5679,Z139,Z139⟩,⟨Z1388,(R Z7641 u94 94),Z1388,Z1388⟩,(R u113 Z2738 113),(R Z4126 u86 86)⟩,⟨⟨(R u15 Z518 15),(R Z6749 u4 4),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1517,Z2990,(R (R (R Z4795 u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z6987 u44 44) u70 70) u94 94),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2016,Z3217,(R Z5079 u86 86)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z7194,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,Z2345,Z3577,(R Z5311 u84 84)⟩⟩,⟨⟨⟨Z261,(R (R Z5812 u48 48) u112 112),Z261,Z261⟩,⟨Z1405,(R Z7708 u94 94),Z1405,Z1405⟩,Z2782,(R (R (R Z4238 u48 48) u84 84) u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R Z6835 u4 4) u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1630 u24 24),(R u127 Z3045 127),(R Z4920 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z7042 u94 94),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,Z2083,(R u127 Z3254 127),(R Z5141 u106 106)⟩,⟨⟨Z1286,(R (R Z7243 u44 44) u94 94),Z1286,Z1286⟩,(R (R Z2400 u106 106) u112 112),Z3641,(R (R (R Z5359 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1306,(R (R Z7385 u52 52) u116 116),Z1306,Z1306⟩,(R u113 Z2536 113),Z3845⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6186,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1465,(R (R Z7837 u52 52) u116 116),Z1465,Z1465⟩,(R u127 Z2847 127),Z4422⟩,⟨⟨Z710,(R (R (R Z6898 u52 52) u70 70) u116 116),Z710,Z710⟩,Z1901,(R Z3119 u116 116),(R (R (R Z4975 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1070 u86 86),Z7117,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2225,(R Z3316 u112 112),(R Z5224 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5606,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1339 u94 94),(R Z7567 u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u113 Z2634 113),Z3885⟩,⟨⟨Z475,(R (R Z6716 u4 4) u70 70),Z475,Z475⟩,Z1505,(R u113 Z2943 113),Z4550⟩,⟨⟨(R u79 Z749 79),(R (R Z6937 u35 35) u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u40 (R u34 Z1937 34) 40),Z3175,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112)⟩,⟨⟨(R Z1151 u24 24),(R Z7165 u44 44),(R Z1151 u24 24),(R Z1151 u24 24)⟩,Z2319,Z3488,(R (R (R Z5281 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5721 u48 48) u112 112),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1393,(R (R Z7664 u52 52) u116 116),Z1393,Z1393⟩,(R u113 Z2745 113),Z4146⟩,⟨⟨(R u79 Z551 79),(R Z6762 u4 4),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u63 (R u15 Z1563 15) 63),Z3002,(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7007 u35 35) u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2028 u104 104),(R Z3226 u94 94),(R Z5086 u86 86)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z7200,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2354,Z3593,(R Z5328 u86 86)⟩⟩,⟨⟨⟨Z272,(R (R Z5832 u48 48) u112 112),Z272,Z272⟩,⟨Z1409,(R Z7722 u94 94),Z1409,Z1409⟩,Z2793,(R Z4250 u84 84)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z6851 u4 4) u35 35) u44 44),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1655 u94 94),(R u127 Z3056 127),(R (R Z4926 u76 76) u84 84)⟩,⟨⟨Z917,(R Z7057 u94 94),Z917,Z917⟩,(R Z2131 u106 106),(R u127 Z3260 127),(R (R Z5161 u48 48) u112 112)⟩,⟨⟨Z1290,(R (R (R Z7262 u35 35) u52 52) u116 116),Z1290,Z1290⟩,(R u127 (R u79 Z2446 79) 127),Z3716,(R (R (R Z5369 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5552 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1316,(R (R Z7395 u52 52) u116 116),Z1316,Z1316⟩,(R u49 (R u34 Z2547 34) 49),Z3858⟩,⟨⟨(R u65 Z434 65),(R (R Z6283 u52 52) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R Z7845 u44 44),Z1491,Z1491⟩,Z2855,(R (R Z4454 u48 48) u112 112)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6905 u70 70),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,Z1920,(R Z3123 u116 116),(R Z4989 u76 76)⟩,⟨⟨Z1075,(R (R (R Z7125 u52 52) u94 94) u116 116),Z1075,Z1075⟩,Z2238,Z3375,(R Z5238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5628 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1366,(R (R (R Z7585 u52 52) u94 94) u116 116),Z1366,Z1366⟩,(R u49 Z2701 49),(R Z4050 u76 76)⟩,⟨⟨Z491,(R (R Z6727 u4 4) u70 70),Z491,Z491⟩,Z1509,(R u113 Z2953 113),(R (R Z4694 u48 48) u112 112)⟩,⟨⟨(R u79 Z754 79),(R Z6944 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u34 Z1943 34),Z3194,(R Z5061 u84 84)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7170 u52 52) u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2330,Z3510,(R (R (R Z5288 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1397,(R (R (R Z7679 u44 44) u52 52) u116 116),Z1397,Z1397⟩,Z2768,Z4186⟩,⟨⟨(R Z562 u76 76),(R Z6777 u4 4),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u127 (R u79 Z1589 79) 127),(R Z3012 u106 106),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7014 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u40 Z2034 40),(R u63 Z3233 63),Z5116⟩,⟨⟨Z1260,(R Z7222 u44 44),Z1260,Z1260⟩,Z2373,Z3616,(R (R (R Z5336 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1413,(R (R Z7726 u44 44) u94 94),Z1413,Z1413⟩,(R Z2803 u86 86),(R Z4270 u86 86)⟩,⟨⟨(R u79 Z659 79),(R Z6862 u4 4),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u34 (R Z1737 u33 33) 34),(R u127 Z3063 127),(R (R Z4936 u76 76) u84 84)⟩,⟨⟨(R Z964 u84 84),(R (R Z7079 u52 52) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u34 Z2144 34),(R u63 Z3265 63),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨Z1294,(R Z7285 u44 44),Z1294,Z1294⟩,(R u49 (R Z2524 u33 33) 49),Z3745,(R Z5389 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1324,(R (R Z7439 u44 44) u94 94),Z1324,Z1324⟩,(R u49 (R u34 Z2551 34) 49),Z3866⟩,⟨⟨(R u65 Z446 65),(R (R Z6482 u52 52) u116 116),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1495 u94 94),(R u88 Z2889 88),(R (R Z4498 u48 48) u112 112)⟩,⟨⟨(R u15 Z731 15),(R (R Z6912 u44 44) u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u40 (R u34 Z1925 34) 40),(R u63 Z3140 63),(R Z5003 u76 76)⟩,⟨⟨Z1084,(R (R Z7149 u52 52) u116 116),Z1084,Z1084⟩,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z3420,(R Z5247 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1375,(R Z7637 u94 94),Z1375,Z1375⟩,(R u113 Z2727 113),(R Z4080 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6742 u4 4),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1513,Z2961,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨(R u15 Z760 15),(R (R Z6977 u44 44) u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z1974 u70 70) u104 104),Z3209,(R Z5072 u84 84)⟩,⟨⟨(R u88 Z1216 88),(R (R Z7185 u52 52) u116 116),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2340,Z3560,(R (R (R Z5303 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5749 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1401,(R (R Z7685 u52 52) u116 116),Z1401,Z1401⟩,Z2777,(R Z4210 u84 84)⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R (R Z6815 u4 4) u52 52) u116 116),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,Z1606,(R u63 Z3024 63),(R Z4910 u76 76)⟩,⟨⟨Z875,(R Z7032 u70 70),Z875,Z875⟩,(R u40 (R u36 Z2042 36) 40),(R u127 Z3249 127),Z5135⟩,⟨⟨Z1268,(R Z7233 u44 44),Z1268,Z1268⟩,Z2394,Z3632,(R (R (R Z5348 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z5863 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1427,(R (R (R Z7731 u52 52) u94 94) u116 116),Z1427,Z1427⟩,(R u63 Z2808 63),(R Z4302 u86 86)⟩,⟨⟨Z676,(R Z6880 u4 4),Z676,Z676⟩,(R Z1813 u100 100),Z3100,(R (R Z4941 u76 76) u86 86)⟩,⟨⟨Z972,(R Z7102 u44 44),Z972,Z972⟩,(R u34 Z2154 34),(R u63 Z3271 63),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z1298,(R Z7296 u94 94),Z1298,Z1298⟩,(R u113 Z2528 113),Z3813,(R (R Z5400 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1303,(R Z7351 u94 94),Z1303,Z1303⟩,(R u113 Z2533 113),Z3830⟩,⟨⟨Z353,(R (R Z6058 u70 70) u94 94),Z353,Z353⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z7808 u44 44),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u127 Z2840 127),Z4374⟩,⟨⟨Z694,(R Z6889 u70 70),Z694,Z694⟩,(R Z1894 u33 33),Z3113,(R Z4966 u76 76)⟩,⟨⟨Z1046,(R Z7113 u44 44),Z1046,Z1046⟩,Z2219,(R u127 Z3295 127),(R (R Z5205 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z5583 u48 48) u112 112),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1335 u94 94),(R (R (R Z7480 u44 44) u52 52) u116 116),(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u49 Z2607 49),Z3881⟩,⟨⟨Z459,(R (R Z6713 u4 4) u70 70),Z459,Z459⟩,Z1502,(R u49 Z2921 49),Z4534⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6929 u52 52) u70 70) u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,Z1934,(R u127 Z3163 127),(R (R (R Z5025 u48 48) u76 76) u112 112)⟩,⟨⟨Z1095,Z7162,Z1095,Z1095⟩,Z2295,Z3454,(R Z5266 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5689 u48 48) u106 106) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1389,(R Z7642 u94 94),Z1389,Z1389⟩,(R u113 Z2739 113),Z4134⟩,⟨⟨(R u15 Z519 15),(R Z6751 u4 4),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1518,Z2992,(R (R Z4822 u48 48) u112 112)⟩,⟨⟨(R u79 Z792 79),(R (R (R (R Z6989 u52 52) u70 70) u94 94) u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2024 u104 104),Z3220,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z7196,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,Z2347,Z3579,(R Z5318 u86 86)⟩⟩,⟨⟨⟨Z267,(R (R Z5813 u48 48) u112 112),Z267,Z267⟩,⟨Z1406,(R (R (R Z7709 u52 52) u94 94) u116 116),Z1406,Z1406⟩,Z2787,(R (R (R Z4240 u48 48) u84 84) u112 112)⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z6836 u4 4) u52 52) u94 94) u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1631 u24 24),(R u127 Z3049 127),(R (R (R Z4921 u76 76) u84 84) u86 86)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z7048 u44 44),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2084,(R u127 Z3256 127),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨Z1287,(R (R (R Z7245 u52 52) u94 94) u116 116),Z1287,Z1287⟩,(R u63 (R u15 Z2417 15) 63),Z3661,(R Z5360 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5528 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z7387,Z1307,Z1307⟩,(R u113 Z2538 113),Z3847⟩,⟨⟨(R u1 Z414 1),(R Z6190 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,Z7839,Z1470,Z1470⟩,(R u127 Z2849 127),Z4426⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6899 u70 70),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,Z1905,Z3120,(R Z4980 u76 76)⟩,⟨⟨(R Z1071 u86 86),(R (R Z7119 u35 35) u94 94),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2230,Z3317,(R Z5226 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5607,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1340 u94 94),(R (R Z7575 u52 52) u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u113 Z2635 113),Z3886⟩,⟨⟨Z478,(R (R (R Z6720 u4 4) u70 70) u94 94),Z478,Z478⟩,Z1506,(R u113 Z2946 113),(R (R Z4606 u48 48) u112 112)⟩,⟨⟨(R u79 Z750 79),(R Z6940 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u40 Z1940 40),Z3177,(R (R (R Z5051 u48 48) u76 76) u112 112)⟩,⟨⟨(R u88 Z1156 88),(R Z7166 u44 44),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2326,Z3491,(R Z5282 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5723,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1394,(R Z7673 u44 44),Z1394,Z1394⟩,Z2750,(R (R Z4174 u48 48) u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z6763 u4 4),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u63 (R u15 Z1569 15) 63),Z3004,(R (R (R Z4885 u48 48) u106 106) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7011 u44 44) u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2029,(R Z3227 u94 94),Z5103⟩,⟨⟨Z1235,Z7201,Z1235,Z1235⟩,Z2355,Z3595,(R Z5329 u86 86)⟩⟩,⟨⟨⟨Z273,(R (R Z5833 u48 48) u112 112),Z273,Z273⟩,⟨Z1410,(R (R Z7723 u44 44) u94 94),Z1410,Z1410⟩,Z2796,(R Z4258 u86 86)⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z6853 u4 4) u35 35) u52 52) u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3057 127),(R (R Z4928 u76 76) u84 84)⟩,⟨⟨Z922,Z7062,Z922,Z922⟩,(R Z2133 u106 106),(R u127 Z3261 127),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨Z1291,(R Z7263 u35 35),Z1291,Z1291⟩,(R u127 (R u79 Z2447 79) 127),Z3719,(R Z5371 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5555 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1317,(R Z7423 u94 94),Z1317,Z1317⟩,(R u49 Z2548 49),Z3860⟩,⟨⟨(R u65 Z437 65),(R Z6306 u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1492,(R (R (R Z7846 u44 44) u52 52) u116 116),Z1492,Z1492⟩,Z2859,Z4458⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z6906 u70 70) u94 94),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,Z1922,Z3124,(R Z4990 u76 76)⟩,⟨⟨Z1081,(R Z7126 u94 94),Z1081,Z1081⟩,Z2240,Z3378,(R (R (R Z5243 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R Z7586 u94 94),Z1369,Z1369⟩,(R u49 Z2706 49),(R (R Z4056 u76 76) u84 84)⟩,⟨⟨Z502,(R (R (R (R Z6728 u4 4) u52 52) u70 70) u116 116),Z502,Z502⟩,Z1510,(R u113 Z2955 113),(R (R Z4710 u48 48) u112 112)⟩,⟨⟨(R u79 Z757 79),(R Z6945 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,Z1958,Z3195,(R Z5062 u84 84)⟩,⟨⟨(R u88 Z1162 88),(R (R Z7171 u52 52) u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2331,Z3517,(R Z5289 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5737 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1398,(R Z7680 u44 44),Z1398,Z1398⟩,Z2769,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨Z577,(R (R Z6782 u4 4) u94 94),Z577,Z577⟩,(R u127 (R u79 Z1595 79) 127),Z3013,(R (R Z4900 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7027 u44 44) u70 70),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u40 (R u36 Z2036 36) 40),(R u63 Z3237 63),Z5127⟩,⟨⟨Z1262,(R (R Z7224 u52 52) u116 116),Z1262,Z1262⟩,Z2382,Z3618,(R Z5340 u86 86)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1414,(R (R (R Z7727 u52 52) u94 94) u116 116),Z1414,Z1414⟩,(R Z2804 u86 86),(R Z4290 u86 86)⟩,⟨⟨(R u79 Z660 79),(R Z6873 u4 4),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1808,Z3071,(R (R Z4938 u76 76) u86 86)⟩,⟨⟨(R Z965 u84 84),(R Z7096 u94 94),(R Z965 u84 84),(R Z965 u84 84)⟩,(R u34 Z2145 34),(R u63 Z3266 63),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨Z1295,(R Z7286 u44 44),Z1295,Z1295⟩,(R u113 Z2525 113),Z3756,(R (R Z5390 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5573 u48 48) u112 112),Z35,Z35⟩,⟨Z1328,(R (R (R Z7441 u52 52) u94 94) u116 116),Z1328,Z1328⟩,(R u113 Z2572 113),Z3873⟩,⟨⟨(R u65 Z447 65),(R Z6527 u94 94),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1496 u94 94),(R u88 Z2900 88),Z4502⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6914 u52 52) u70 70) u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u40 Z1927 40),(R u127 Z3151 127),(R (R (R Z5008 u48 48) u76 76) u112 112)⟩,⟨⟨Z1085,Z7150,Z1085,Z1085⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3432,(R (R (R Z5254 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5659 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,(R (R Z7638 u44 44) u94 94),Z1376,Z1376⟩,(R u113 Z2731 113),(R (R (R Z4106 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6744 u4 4),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1514,Z2965,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z6978 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R (R Z1976 u70 70) u98 98) u104 104),Z3211,(R Z5074 u86 86)⟩,⟨⟨(R u88 Z1217 88),Z7186,(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2341,Z3566,(R (R (R Z5307 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5792 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1402,(R (R Z7686 u52 52) u116 116),Z1402,Z1402⟩,Z2778,(R Z4212 u84 84)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z6817 u4 4),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R Z1627 u24 24),(R u63 Z3025 63),(R Z4912 u76 76)⟩,⟨⟨Z887,(R (R (R Z7034 u52 52) u70 70) u116 116),Z887,Z887⟩,(R u40 (R u36 Z2043 36) 40),(R u127 Z3250 127),Z5136⟩,⟨⟨Z1282,(R (R Z7235 u52 52) u116 116),Z1282,Z1282⟩,(R (R Z2395 u106 106) u112 112),Z3635,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z5869 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1433,(R Z7732 u94 94),Z1433,Z1433⟩,(R u63 Z2811 63),(R Z4306 u86 86)⟩,⟨⟨Z688,(R (R (R Z6881 u4 4) u52 52) u116 116),Z688,Z688⟩,(R Z1814 u100 100),Z3101,(R (R (R Z4945 u76 76) u86 86) u106 106)⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u52 52),Z7103,(R (R (R Z995 u4 4) u24 24) u52 52),(R (R (R Z995 u4 4) u24 24) u52 52)⟩,(R u34 Z2156 34),(R u63 Z3273 63),(R (R Z5196 u84 84) u86 86)⟩,⟨⟨Z1299,(R (R Z7304 u52 52) u116 116),Z1299,Z1299⟩,(R u113 Z2529 113),Z3816,(R (R (R Z5404 u48 48) u86 86) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19273 ok19273)
