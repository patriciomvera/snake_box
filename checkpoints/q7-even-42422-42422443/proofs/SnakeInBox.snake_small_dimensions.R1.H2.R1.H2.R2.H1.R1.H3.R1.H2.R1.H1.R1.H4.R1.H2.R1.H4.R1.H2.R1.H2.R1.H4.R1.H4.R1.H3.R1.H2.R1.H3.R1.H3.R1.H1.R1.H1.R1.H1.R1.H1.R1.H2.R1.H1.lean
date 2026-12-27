import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 1008911880453062800) (lf 131953475846168) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933972369429) (lf 909832137485139980) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 972870983906426922) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 109964249595928) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 109962840309806) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509769) (lf 13288333382) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200477940) (lf 9002983988851651575868) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161436819) (lf 107214061666350) (lf 14161436819) (lf 14161436819)) (node (lf 105565801365684) (lf 14630469716) (lf 105565801365684) (lf 105565801365684)) (node (lf 1827035) (lf 8117477196528920117260) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 990907373722501202) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 95667175669776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745221) (lf 1008906378532257846) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 11408850980) (lf 62129454243913) (lf 62129454243913)) (lf 3522875))) (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 963880277192015896) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 945860935041040404) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 11946229810) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 86321394720901) (lf 107212853379100) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 15033860192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 15838576703) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 7969939303522319876164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85771907383428) (lf 1116999922186387510) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705601568) (lf 16644014200) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 990873288056274964) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 121506572181645) (lf 98965711192080) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314800843) (lf 9150666030031676768320) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 13153894436) (lf 15906726091) (lf 15906726091)) (lf 3293509))) (node (node (node (lf 1613957) (lf 3506553) (lf 1613957) (lf 1613957)) (node (lf 61026049810471) (lf 1117024657037197336) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 11409285162) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1062957271447273528) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 12886237248) (lf 13892722831) (lf 13892722831)) (node (lf 33539064487979) (lf 12482871354) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 81373255860236) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 129755660517446) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 13087244364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943860034904130) (lf 105565196550208) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 103364025614356) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 516119) (lf 1008885487811330064) (lf 516119) (lf 516119)) (node (lf 59929625468941) (lf 131948912214092) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 972892974139195428) (lf 131957302051044) (lf 131957302051044)) (lf 3440975))) (node (node (node (lf 1187973) (lf 10939924496) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 819754098697355292) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 134153237332024) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440393785) (lf 1062970465587003448) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10805715085) (lf 16107724912) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029098) (lf 123158724870216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 990868890009927692) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 120960372670546) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 119859854671962) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 12080611412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 129752305074196) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 2214830105) (lf 16107044888) (lf 2214830105) (lf 2214830105)) (node (lf 50033618231379) (lf 1008923970718318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 972885277557686310) (lf 16040943791) (lf 16040943791)) (lf 3539287)))) (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 417827) (lf 100061195714584) (lf 417827) (lf 417827)) (node (lf 64327135158341) (lf 972882532268441612) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 11409358890) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 117658683621400) (lf 1155085) (lf 1155085)) (node (lf 103366241173652) (lf 123156980039726) (lf 103366241173652) (lf 103366241173652)) (node (lf 1117015867454570696) (lf 13556768842) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140754200461528) (lf 108864805060676) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46730922074131) (lf 119859855130714) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565801316508) (lf 1015892) (lf 105565801316508) (lf 105565801316508)) (node (lf 12987084341976450695256) (lf 120955675049996) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 9003002018643323879512) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 105562780467216) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490512069) (lf 9150666024534118629430) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487820872) (lf 458788) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 117653516156952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102762974726248130400518164) (lf 1062954525352886292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724936103172250681428) (lf 8117540267814424346674) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85771571798154) (lf 1080971123422527516) (lf 85771571798154) (lf 85771571798154)) (node (lf 135252682399922) (lf 102266795671606) (lf 135252682399922) (lf 135252682399922)) (node (lf 138003542139083) (lf 16376127604) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 8117540277710028996676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966516703364) (lf 1080971125435793466) (lf 98966516703364) (lf 98966516703364)) (node (lf 565315) (lf 9150404811357684154414) (lf 565315) (lf 565315)) (node (lf 942183) (lf 945837291111497748) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 8117288054694580748428) (lf 9150404794865009737744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 1008916274136842312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 107759119400996) (lf 16846250187) (lf 16846250187)) (lf 3227975))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 102265050841116) (lf 16040452267) (lf 16040452267)) (node (lf 8191327264458147414166) (lf 891810589130145842) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 111057654333496) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 1335372) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 109964048269376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 882782497342259212) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 115462277578826) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598996) (lf 113262784905294) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681115943859833552900) (lf 109963242995784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 7969876226739257507860) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 1319063) (lf 11677319192) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339946054) (lf 1117010363385823308) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 1062968266563715108) (lf 1957999) (lf 1957999)) (lf 3162451))) (node (node (node (lf 1138699) (lf 878301992559493136) (lf 1138699) (lf 1138699)) (node (lf 102816619602099) (lf 963856087936237596) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769429) (lf 105015977771068) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 7969876248729490063420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1204243) (lf 1597564) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 13825065036) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 103363488743436) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 120960775323736) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 864791189114060854) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 945837292588253204) (lf 16443547845) (lf 16443547845)) (lf 3227955)) (node (node (lf 2214797329) (lf 864786790262095896) (lf 2214797329) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 136347764326484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 1098987168514752550) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 160535408844834) (lf 105558217064472) (lf 160535408844834) (lf 160535408844834)) (node (lf 64327672078421) (lf 1098983321835044876) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662515) (lf 9003001993354556440618) (lf 16443662515) (lf 16443662515))) (node (node (lf 42332338626565) (lf 131954482479128) (lf 42332338626565) (lf 42332338626565)) (node (lf 1098981675319574676) (lf 12215287862) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867454570696) (lf 14093639762) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255332411) (lf 8117477227315245695044) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182728842672787832836) (lf 900827140072210486) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516143) (lf 123159932829786) (lf 516143) (lf 516143)) (node (lf 12987084341976450662432) (lf 9002956940865608237068) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3244301)) (node (node (lf 121508719730843) (lf 9664364560) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 963875879145537600) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 6979780644) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715851) (lf 8322121752) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215151126) (lf 778276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 103361072824376) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140973579) (lf 11677491246) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023607) (lf 113261912113206) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 990910678095855704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 9003002007648207601732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691192343) (lf 109964249694280) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 837769598329110582) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 8117414157133615890572) (lf 8265006115321614434320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551710789) (lf 1117002666804412488) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 13556596772) (lf 68727060930667) (lf 68727060930667)) (lf 3424585))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 1433745) (lf 113260167282716) (lf 1433745) (lf 1433745)) (node (lf 1777753) (lf 1062954527366152242) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 14764703800) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784716) (lf 14362894422) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001394393267) (lf 123158187999296) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057749) (lf 1062926485121433612) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 129755928952906) (lf 2023663) (lf 2023663))) (node (node (lf 10330573028833030774806) (lf 131954482479188) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 125357547602052) (lf 12080283724) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 1269903) (lf 12885426200) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 123153624596556) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1099008059235991588) (lf 7584210991) (lf 7584210991)) (lf 3342675))) (node (node (node (lf 2885902347) (lf 981891930814890000) (lf 2885902347) (lf 2885902347)) (node (lf 133603213615283) (lf 1008892084881096732) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426865689) (lf 13154115652) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 111063291478076) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 927848737299611694) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 16107044940) (lf 68723839311901) (lf 68723839311901)) (node (lf 123160135155868) (lf 107761535320076) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249018081) (lf 14764802140) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 819734300642705424) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 864791192335286326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986815079) (lf 9002983966861419020308) (lf 7986815079) (lf 7986815079)) (lf 3506487)) (node (node (lf 6509830161) (lf 100067638165528) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 1117024657305698416) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657386792662171752) (lf 852006) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 1116998268757737496) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327403610133) (lf 882810540257738772) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315699) (lf 111062620389426) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461066) (lf 107214464581660) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 65424767508519) (lf 1474636) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033349713947) (lf 14967079004) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250203) (lf 120959433146436) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 963877534855512118) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 136354475212896) (lf 1564847) (lf 1564847)) (node (lf 1013431976714764448) (lf 882786895388770324) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440913)) (node (node (lf 103914654638221) (lf 131951059927056) (lf 103914654638221) (lf 103914654638221)) (node (lf 99739700883462732043010058) (lf 105561438388288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 12616957988) (lf 7315742763) (lf 7315742763)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 136347495596056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441748119) (lf 105014769418282) (lf 119311441748119) (lf 119311441748119)) (node (lf 136355885498548) (lf 945863679390810168) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 3154239495) (lf 12215148598) (lf 3154239495) (lf 3154239495)) (node (lf 1405189058732695606) (lf 136351656640566) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956382669815962) (lf 134153237332072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 115462009143366) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 13086916684) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 1008906384169500726) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9932570644) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 778273) (lf 963849490866470928) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 9150666034429723279432) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 14764703780) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293515))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 1581201) (lf 123155772080156) (lf 1581201) (lf 1581201)) (node (lf 48934106603545) (lf 1564728) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 990907372917112888) (lf 16577781943) (lf 16577781943))) (node (node (lf 149535729000460) (lf 15033720928) (lf 149535729000460) (lf 149535729000460)) (node (lf 102816351084699) (lf 13422395464) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 909804095509299212) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 9002983996548232970314) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 117659824472148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 115458653700116) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1564823) (lf 688152) (lf 1564823) (lf 1564823)) (node (lf 1071978770998050958) (lf 981897974504915022) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 12616957990) (lf 16175194343) (lf 16175194343)) (lf 3408215))) (node (node (node (lf 11476770955) (lf 1597464) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 12081020974) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426767385) (lf 107764958167108) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445145505848) (lf 129754989428796) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187765) (lf 131955220676686) (lf 106115557187765) (lf 106115557187765)) (node (lf 778331) (lf 9002893890470824935436) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 16375513192) (lf 17248821441) (lf 17248821441))) (node (node (lf 51131384569877) (lf 1008885487810838544) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646665) (lf 963870381587398710) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 311332) (lf 6912794663) (lf 6912794663)) (lf 3277113)) (node (node (lf 15100813469) (lf 113261777895448) (lf 15100813469) (lf 15100813469)) (node (lf 8929206034056095482002) (lf 105012756152332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 118754235842598) (lf 16175194349) (lf 16175194349)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 303139) (lf 136351522422808) (lf 303139) (lf 303139)) (node (lf 51132995625029) (lf 12818939916) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 107763548586026) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 13086851096) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460787) (lf 11677564974) (lf 134702859460787) (lf 134702859460787)) (node (lf 136904298930391) (lf 990900782491205702) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315284696) (lf 990895279094595644) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7748434236364146507923) (lf 107214598996022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864795044787683484) (lf 15033172052) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827031) (lf 8707773006888699510796) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 9003002015344788996178) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663780156267462668) (lf 12080775184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1477229061188665412) (lf 1116992771199762486) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 66527500755017) (lf 11945787428) (lf 66527500755017) (lf 66527500755017)) (lf 3178813))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 1008916274136809496) (lf 32438747488267) (lf 32438747488267)) (node (lf 102762974726248130400632900) (lf 972882532805312532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867093) (lf 129754318340146) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 16107602032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 15839256684) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084797) (lf 8117513256112264724548) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 98966516703378) (lf 107214866579514) (lf 98966516703378) (lf 98966516703378)) (node (lf 11806492703664705568800) (lf 98967724064814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 1098959680723779604) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 121508719730837) (lf 7084369458605781860368) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410416439435) (lf 1116998269026631744) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 945863679390810148) (lf 15906726059) (lf 15906726059)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 95667980976156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 945860936517435434) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147495) (lf 1098986069003108408) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222795) (lf 13087801408) (lf 11745222795) (lf 11745222795)) (node (lf 67624059232299) (lf 123157785346106) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 7748299120674179547148) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 134153707094086) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301653) (lf 963883583041880142) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926090784102505085681668) (lf 1008911881727639616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 9002857866071852417044) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 778263) (lf 10469212184) (lf 778263) (lf 778263)) (node (lf 12249124504285601153092) (lf 136347495596108) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16108069098) (lf 1098993765584617508) (lf 16108069098) (lf 16108069098)) (lf 3457359))) (node (node (node (lf 1646725) (lf 13087408144) (lf 1646725) (lf 1646725)) (node (lf 11289668611578869858322) (lf 1080962877085319196) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 48934106505241) (lf 891816086688284732) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528440295513) (lf 1098999263142838328) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187981) (lf 16644333688) (lf 1187981) (lf 1187981)) (node (lf 9224227824150620029082) (lf 131954818023496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983244) (lf 76972793724940) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658034801) (lf 14093713490) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 1080987068958376032) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 117659824783446) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 2214830097) (lf 16643981336) (lf 2214830097) (lf 2214830097)) (node (lf 47834460741651) (lf 1117010363385823316) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911055) (lf 1098986069003108390) (lf 16040911055) (lf 16040911055)) (lf 3178841)))) (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 1008906378532012056) (lf 1400995) (lf 1400995)) (node (lf 46734814781461) (lf 990896930777956364) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 129753781469226) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 117660831105048) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036538034) (lf 131953073193006) (lf 134153036538034) (lf 134153036538034)) (node (lf 123159866687688) (lf 111063493050442) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056315) (lf 7969885260326791331908) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496389) (lf 123158390014048) (lf 15944596496389) (lf 15944596496389)) (node (lf 532543) (lf 123159664394326) (lf 532543) (lf 532543)) (node (lf 12986944728738600517664) (lf 9396092940) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 1098997064119681112) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 109960827043856) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564270279) (lf 900825483691229248) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605860044900) (lf 115454224302116) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375425))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 123151745384472) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 97862910623780) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316500) (lf 9003001997752602951730) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85771370446980) (lf 107212853706780) (lf 85771370446980) (lf 85771370446980)) (node (lf 1107989974220161174) (lf 105565330604086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733373595) (lf 16375513183) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 972885278631592004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 107214866972730) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 8855274920576303972398) (lf 581699) (lf 581699)) (node (lf 942187) (lf 972858889278373908) (lf 942187) (lf 942187)) (lf 3473689)) (node (node (lf 8117414157133615939732) (lf 837748700628860944) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053955576127045770) (lf 1117002666804346952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 1062957271447273508) (lf 16846250155) (lf 16846250155)) (lf 3260743))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 12819251250) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 1062960569982206008) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1597516) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 12885524544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 909804095509135372) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 118760812511306) (lf 2056439) (lf 2056439))) (node (node (lf 10330573015638421454868) (lf 117660831105108) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 125357748953282) (lf 109963243061320) (lf 125357748953282) (lf 125357748953282)) (node (lf 1990819) (lf 8117450179329202356244) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 1319055) (lf 1474584) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339945998) (lf 1008926169741606988) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 1098997064119549988) (lf 7584211051) (lf 7584211051)) (lf 3195219))) (node (node (node (lf 2885787659) (lf 878304191582781456) (lf 2885787659) (lf 2885787659)) (node (lf 100617462112403) (lf 981870486714155036) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287332377) (lf 891820491177246788) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528306077753) (lf 8117450201319434911804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 107214464729134) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 688204) (lf 35738222026781) (lf 35738222026781)) (node (lf 15034196186) (lf 8117414146134136815628) (lf 15034196186) (lf 15034196186)) (node (lf 8657969217) (lf 14496366680) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 131954482577520) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 864791189650931766) (lf 127008023109831) (lf 127008023109831)) (node (lf 134156258156740) (lf 9002956945263654748180) (lf 134156258156740) (lf 134156258156740)) (lf 3277107)) (node (node (lf 4362346521) (lf 95662612267032) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 9150593984532266614870) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 14093533222) (lf 1974385) (lf 1974385)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 105558753935384) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133264076821) (lf 860280997248581652) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880275) (lf 11945836594) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143965709) (lf 136352529055768) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036538004) (lf 12483723322) (lf 134153036538004) (lf 134153036538004)) (node (lf 136354476007624) (lf 14497079384) (lf 136354476007624) (lf 136354476007624)) (node (lf 8255135803) (lf 8707773037675025088580) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980732527781374738436) (lf 107214598144054) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 131956025983066) (lf 1581247) (lf 1581247)) (node (lf 141302345474265) (lf 9002983962463372509196) (lf 141302345474265) (lf 141302345474265)) (lf 3293453)) (node (node (lf 88521223348365) (lf 117657408552976) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081294923) (lf 1008911876090331200) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860028488) (lf 129749620293668) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3277173) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022219) (lf 117653516222488) (lf 129205167022219) (lf 129205167022219)) (node (lf 103367511432038939215052822) (lf 12818645028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205941) (lf 1098981670956531768) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1140973575) (lf 13087653934) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136281) (lf 12214501430) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 120959097700444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1062957271447568452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 963880284506996808) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 864791196093382710) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 7748434233061047418900) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 270363) (lf 9150449830861283524624) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 8265105225299742343240) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1062960569982205988) (lf 68727060930637) (lf 68727060930637)) (lf 3457353))) (node (node (node (lf 1171591) (lf 3539325) (lf 1171591) (lf 1171591)) (node (lf 1974447) (lf 10469670940) (lf 1974447) (lf 1974447)) (node (lf 53332287348821) (lf 107764957872184) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 852024) (lf 16712130743) (lf 16712130743))) (node (node (lf 149534722342924) (lf 14631067738) (lf 149534722342924) (lf 149534722342924)) (node (lf 103916399583387) (lf 131954281152576) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 9395552268) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 134153975529546) (lf 2023615) (lf 2023615))) (node (node (lf 10330573028833030774804) (lf 136352529055828) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1630279) (lf 117659824472140) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 8117459186528457113620) (lf 7852597349) (lf 7852597349)) (lf 3211559)) (node (node (lf 1564827) (lf 13422362648) (lf 1564827) (lf 1564827)) (node (lf 131405532717199) (lf 131949717749836) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927727) (lf 11408850982) (lf 7449927727) (lf 7449927727)) (lf 3391829))) (node (node (node (lf 5033517067) (lf 286744) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 8265123215508996046876) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769417) (lf 945863686705791044) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950943320) (lf 118759872987196) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403094675) (lf 107214061338670) (lf 10403094675) (lf 10403094675)) (node (lf 1423172670715281436) (lf 16643981388) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 14832844956) (lf 7748515293456293724172) (lf 14832844956) (lf 14832844956)) (node (lf 17249018049) (lf 129757136912476) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477269) (lf 864770297587499024) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486430125394151096454) (lf 900819986133090358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 990873288862040084) (lf 7047274567) (lf 7047274567)) (lf 3522871)) (node (node (lf 6510092321) (lf 105565196386328) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 860268902083624972) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723052) (lf 15838576678) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244381)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 105561438289944) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 64327672045637) (lf 891817739512496148) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 115460666966066) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474035109892) (lf 878301993364799516) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424633258023) (lf 13825900622) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072629275) (lf 852031) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250171) (lf 13154189380) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187332) (lf 981891933365026870) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581121) (lf 15033401440) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191840) (lf 9932406804) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457297)) (node (node (lf 121506840682637) (lf 136349106503696) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291179273090748661770) (lf 1008911876090396736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 972880879511109668) (lf 7181262891) (lf 7181262891)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 1008923970718318616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415303) (lf 882810541734133802) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117027414004498612) (lf 972885277557686328) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301985295) (lf 13087719478) (lf 5301985295) (lf 5301985295)) (node (lf 1405189058262908952) (lf 12214829110) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1810525) (lf 1099008064269221996) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 118760544075846) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 117660831105100) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 1116992775226589238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 945837291111645204) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 221207) (lf 981863889644388368) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 117653516222540) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 852004) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342667))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 1974465) (lf 131951865233436) (lf 1974465) (lf 1974465)) (node (lf 53332287348809) (lf 778296) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 1062964968028782648) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 15033172035) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109995) (lf 113263120072776) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556749) (lf 9395699724) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067577) (lf 8707854105766852788298) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 119858847760468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 118757188632596) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 1564815) (lf 14362001432) (lf 1564815) (lf 1564815)) (node (lf 1071978770998018190) (lf 1008919572671791182) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 990895278289027110) (lf 16175194319) (lf 16175194319)) (lf 3424599))) (node (node (node (lf 13624254603) (lf 107214597963800) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 100067235512366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103972048137830297584173128) (lf 909835989198389318) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554777) (lf 9002956967253887303740) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161207443) (lf 1080959575597105187) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187741) (lf 136353267253326) (lf 106115557187741) (lf 106115557187741)) (node (lf 778327) (lf 108861046964236) (lf 778327) (lf 778327)) (node (lf 1157561459784024256) (lf 134156257230956) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 51131384569869) (lf 1116971880478343184) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166964805) (lf 1008906378532192310) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 118753161691172) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 12953329809) (lf 12080283672) (lf 12953329809) (lf 12953329809)) (node (lf 51133264076883) (lf 860290892316508172) (lf 51133264076883) (lf 51133264076883)) (node (lf 17248952557) (lf 1098997064119549990) (lf 17248952557) (lf 17248952557)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 319523) (lf 12080611352) (lf 319523) (lf 319523)) (node (lf 64327672045651) (lf 9396019212) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 108863060230186) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 113262784528408) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 113261375242286) (lf 134702322573461) (lf 134702322573461)) (node (lf 136903762043081) (lf 990900776048754758) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708437720) (lf 9003002003250161090620) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1220629) (lf 113262785364046) (lf 1220629) (lf 1220629)) (node (lf 105565801365660) (lf 16107044948) (lf 105565801365660) (lf 105565801365660)) (node (lf 1827023) (lf 115458116829196) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 1098993765584797778) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1477237858288345158) (lf 8265105215404137693238) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 62129454227529) (lf 972875381952888868) (lf 62129454227529) (lf 62129454227529)) (lf 3244349))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 1117002666804314136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102762089264516544363790356) (lf 990896931314827284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582389332) (lf 134152364916786) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418967) (lf 16644472952) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139091) (lf 15838576735) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 945863680867319876) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966046916740) (lf 927848738104918074) (lf 98966046916740) (lf 98966046916740)) (node (lf 1153027620231151776) (lf 7084369475098456277038) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942181) (lf 882786895388786708) (lf 942181) (lf 942181)) (lf 3326229)) (node (node (lf 121508719730829) (lf 819734302119346192) (lf 121508719730829) (lf 121508719730829)) (node (lf 129206509461643) (lf 927851479636213832) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 972885277557686308) (lf 16040943819) (lf 16040943819)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 12080873500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 1098983323848310826) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 13288128568) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 13423108168) (lf 13892706443) (lf 13892706443)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294605) (lf 9002677717688710758412) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105591) (lf 972886378143219782) (lf 2105591) (lf 2105591))) (node (node (lf 48929945346069) (lf 1008919579315667022) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 1080969475765698624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 86441664369572614215221262) (lf 98966515712024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 8322187340) (lf 1695823) (lf 1695823)) (node (lf 15906717924) (lf 990910671452045348) (lf 15906717924) (lf 15906717924)) (lf 3490127))) (node (node (node (lf 1646737) (lf 878297594512916496) (lf 1646737) (lf 1646737)) (node (lf 11289920813158002606098) (lf 819740899189112860) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 12819333180) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440295481) (lf 1099008059235991608) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805715085) (lf 16644595832) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150619963546) (lf 136352864600136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105180088500219139439820828) (lf 1062926485121597452) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658034785) (lf 129756465823826) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 1117015865977405536) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 123157382922336) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443613413) (lf 7969939277134040809492) (lf 16443613413) (lf 16443613413)) (lf 3162419)) (node (node (lf 4362346525) (lf 1015832) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222141603906) (lf 1008926169741606996) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 13288128550) (lf 16040911023) (lf 16040911023)) (lf 3211609)))) (node (node (node (node (lf 155659) (lf 3309923) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 1080963973643681816) (lf 1466531) (lf 1466531)) (node (lf 64327135158293) (lf 105012756545548) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 134151828045866) (lf 16846332147) (lf 16846332147))) (node (node (lf 42332338626571) (lf 119859854393368) (lf 42332338626571) (lf 42332338626571)) (node (lf 1098981675319574676) (lf 136351119769646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136354476007638) (lf 1098989372571549770) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 111063828348996) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 13087703164) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 131955757547606) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 129751768203276) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 9003074078436385194076) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 9664299024) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564270277) (lf 9150485886046581620800) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960349040712) (lf 118753161838628) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 131948912148504) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 107764957872164) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101522781798484) (lf 12616958008) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771571798148) (lf 11677319203) (lf 85771571798148) (lf 85771571798148)) (node (lf 135252682399894) (lf 109963377180726) (lf 135252682399894) (lf 135252682399894)) (node (lf 138003407855819) (lf 990907379560972370) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 9002983993249698086980) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910035) (lf 107215269232704) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 864786791067549742) (lf 614467) (lf 614467)) (node (lf 942147) (lf 1098959680723795988) (lf 942147) (lf 942147)) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 864770298393133072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053962173196812426) (lf 963880277192114248) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 1098986069003108388) (lf 15772246187) (lf 15772246187)) (lf 3293511))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664260750) (lf 109961632350236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 11946156082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 14093533240) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 13825761358) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 113262583201856) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 9395535884) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 120959835799626) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210772) (lf 119859854393428) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 109964384813188) (lf 1008916279774150728) (lf 109964384813188) (lf 109964384813188)) (node (lf 8929278100447367282850) (lf 882786897804951572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 1564833) (lf 12214255640) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339913230) (lf 119855089664076) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 129749620686884) (lf 7584211047) (lf 7584211047)) (lf 3277139))) (node (node (node (lf 5033271307) (lf 927848735286345744) (lf 5033271307) (lf 5033271307)) (node (lf 133602945179827) (lf 1008892084881031196) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426865737) (lf 13153894463) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305946681) (lf 9002893916859104002108) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570207763) (lf 878301994572759086) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 14362001484) (lf 68723839311931) (lf 68723839311931)) (node (lf 123160135155868) (lf 8707709956493916209164) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657838145) (lf 129756868477016) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 702640708586242064) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 8265006136212335362102) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892455) (lf 8117540251321749930004) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 6509830169) (lf 1080959575597105176) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222074355730) (lf 1080987064193646688) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946281) (lf 14496235558) (lf 62129856946281) (lf 62129856946281)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 1138821) (lf 1138821)) (node (lf 1315106069256880132) (lf 1008911876090232856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327403610181) (lf 860285395295158292) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 107764085456946) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 10940022812) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 12886376512) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 14496292952) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 115461874925636) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187346) (lf 927848737836482614) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1564859) (lf 14630748250) (lf 1564859) (lf 1564859)) (node (lf 123709890961569) (lf 8707854071681992327180) (lf 123709890961569) (lf 123709890961569)) (lf 3326221)) (node (node (lf 103914654638229) (lf 119856431841296) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979623499) (lf 1080969471202000960) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 134148203675684) (lf 1925227) (lf 1925227)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 119852807913496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748167) (lf 1564710) (lf 119311441748167) (lf 119311441748167)) (node (lf 136355885498596) (lf 909834881834975288) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3154255887) (lf 1474723) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 123157516910646) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 1098999268176199772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1098986069003403332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 1080973874818842696) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 900819993112412214) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9002812830075578630164) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 270359) (lf 900799095412162576) (lf 270359) (lf 270359)) (node (lf 59929625469003) (lf 9150548940839411433544) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 14093533220) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162443))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 12953444497) (lf 117658213859356) (lf 12953444497) (lf 12953444497)) (node (lf 48934106603593) (lf 111063492804664) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880247) (lf 15838576696) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 14631329882) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001394393259) (lf 136352327729216) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057741) (lf 97865930522636) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958079) (lf 7969939306820854759498) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 13087244372) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 123157382692940) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 111060607123476) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 1826971) (lf 622616) (lf 1826971) (lf 1826971)) (node (lf 1071978770998051014) (lf 136347764326476) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 11945787430) (lf 7449731119) (lf 7449731119)) (lf 3424597))) (node (node (node (lf 9597722763) (lf 1335320) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 9150593952646429409308) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287234073) (lf 972885284470063172) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943288) (lf 120958896275516) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 963877534318641198) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656064114716) (lf 1015884) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15034196124) (lf 8117450174931155845132) (lf 15034196124) (lf 15034196124)) (node (lf 17248952545) (lf 134155183489116) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 79169937670160) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 9150485880549023481910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 9003001981259928535060) (lf 7047274535) (lf 7047274535)) (lf 3178809)) (node (node (lf 10805813393) (lf 109963242962968) (lf 10805813393) (lf 10805813393)) (node (lf 1089988771729391762) (lf 860280996711710732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723048) (lf 16375513126) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 109956263641112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995510293) (lf 12819005460) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 118759201898546) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474236461060) (lf 900827138327379996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 65424633258007) (lf 1474644) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961290) (lf 1564776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 129755526299716) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626131) (lf 1008913531129298998) (lf 99516339626131) (lf 99516339626131)) (node (lf 11806492703664705601592) (lf 136355548954736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564941984) (lf 945837291111481364) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490065)) (node (node (lf 121508719763613) (lf 9664692240) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233316286277107722) (lf 1116998268757901376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040960235) (lf 990895278289027108) (lf 16040960235) (lf 16040960235)) (lf 3227973))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 8633913991695749628042) (lf 1117010363385823256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441649815) (lf 891806191083634730) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 990899676335603768) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956875) (lf 12483584058) (lf 9731956875) (lf 9731956875)) (node (lf 1405189058732695576) (lf 105565599039546) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 53332555817045) (lf 666609713080860684) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 120959567364166) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 119859854393420) (lf 14429642887) (lf 14429642887)) (node (lf 55531042086981) (lf 102266661666874) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 972858889278521364) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 221199) (lf 1080943082922934288) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 119852807913548) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302051044) (lf 15838576676) (lf 131957302051044) (lf 131957302051044)) (lf 3391821))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 1974417) (lf 136349911810076) (lf 1974417) (lf 1974417)) (node (lf 66526963769431) (lf 120959097602104) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 1098993765584617528) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956877) (lf 15033983072) (lf 9731956877) (lf 9731956877)) (node (lf 138001260044443) (lf 13422461000) (lf 138001260044443) (lf 138001260044443)) (node (lf 51132995575837) (lf 945832893065134092) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067569) (lf 9003002010946742485066) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 1008926176385433690) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 123157382692948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 120956211920916) (lf 7315693605) (lf 7315693605)) (lf 3244331)) (node (node (lf 8191210140627507527822) (lf 14630469656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 1117005965339295822) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 13153894438) (lf 16175194287) (lf 16175194287)) (lf 3473751))) (node (node (node (lf 11476787339) (lf 107214866432024) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 102266258800686) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103971162662587912732344344) (lf 909835982755938374) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303956283609) (lf 8117540273311982485564) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013756563) (lf 1080959575597277230) (lf 12013756563) (lf 12013756563)) (node (lf 103916399665309) (lf 13825441870) (lf 103916399665309) (lf 103916399665309)) (node (lf 778319) (lf 8707754992490189996044) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 8117540285406610391122) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 85771570872336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 1116992771199696950) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 129749620146212) (lf 16577781959) (lf 16577781959)) (lf 3473723)) (node (node (lf 15100813457) (lf 117659824472088) (lf 15100813457) (lf 15100813457)) (node (lf 48933972369477) (lf 882810539720867852) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663541484) (lf 1098999263142838310) (lf 140753663541484) (lf 140753663541484)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 352291) (lf 100060658843672) (lf 352291) (lf 352291)) (node (lf 51132995624981) (lf 945860934504169484) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 118758665027626) (lf 8255332435) (lf 8255332435))) (node (node (lf 7453250302387237781643) (lf 13086916632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 11677630510) (lf 134702859460757) (lf 134702859460757)) (node (lf 136904298930377) (lf 13557555274) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754200477912) (lf 1098981670956892220) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 15944596496403) (lf 117660831875158) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916332548252) (lf 16643981396) (lf 103916332548252) (lf 103916332548252)) (node (lf 1843297) (lf 118756651761676) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 990910672257384536) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 102264245534736) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125765) (lf 9150593966940080570422) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 107756703383588) (lf 66528037642313) (lf 66528037642313)) (lf 3277117))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318601250) (lf 5637767192) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102762974726248130400632852) (lf 105013293416468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936103172250681444) (lf 9002956961756329164850) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79174300680324) (lf 1008913529384468508) (lf 79174300680324) (lf 79174300680324)) (node (lf 104465887019158) (lf 1474684) (lf 104465887019158) (lf 104465887019158)) (node (lf 121510733439131) (lf 16375513151) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558077) (lf 9002956971651933814852) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 810733704834072708) (lf 1008913531397734458) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 819750794793762862) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 9932423188) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 6936696433977169445004) (lf 819734302656217104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173398212802) (lf 963880277192048712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 990899676335603748) (lf 16040943787) (lf 16040943787)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 100066027552796) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061571270) (lf 882810542271004722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 13556596792) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 13423370312) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949035) (lf 12483264570) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 76969572335628) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 9003002008747719229510) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846101) (lf 1080977173353726030) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115941660810297348) (lf 1116998272784728128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 7748515297854340235284) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 1319067) (lf 864776894657298456) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 1008923970718318668) (lf 61028197556295) (lf 61028197556295)) (node (lf 16108069092) (lf 118754235842596) (lf 16108069092) (lf 16108069092)) (lf 3539279))) (node (node (node (lf 109960827551876) (lf 107214464483344) (lf 109960827551876) (lf 109960827551876)) (node (lf 11289920815357025861650) (lf 85767544733724) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287332425) (lf 12617244732) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926621122617) (lf 107764756545596) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1319057) (lf 1335420) (lf 1319057) (lf 1319057)) (node (lf 9224227823600260169882) (lf 13422788680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105181121531399715726917660) (lf 1098955282677432332) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034753) (lf 134154512400466) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 123158389555296) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 7379562420672666271798) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676933) (lf 8117513229723985657876) (lf 15906676933) (lf 15906676933)) (lf 3195187)) (node (node (lf 6509830173) (lf 819750793317302296) (lf 6509830173) (lf 6509830173)) (node (lf 102157552558725185994768402) (lf 1117015860944044116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 972886377069330470) (lf 16040714415) (lf 16040714415)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 3342691) (lf 286739) (lf 286739)) (node (lf 160531180961796) (lf 1116992771199516696) (lf 160531180961796) (lf 160531180961796)) (node (lf 51133264076869) (lf 1062954524816015372) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662547) (lf 8117540263416377835562) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 123158389325848) (lf 15944059559941) (lf 15944059559941)) (node (lf 134152566751380) (lf 11677958190) (lf 134152566751380) (lf 134152566751380)) (node (lf 136354006221000) (lf 14094426194) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615675) (lf 7969903274725300846660) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074117) (lf 878307492667850806) (lf 46730922074117) (lf 46730922074117)) (node (lf 516151) (lf 136353804124246) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 134149814779916) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 1099008059235991656) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 113259361976336) (lf 121506572230797) (lf 121506572230797)) (node (lf 118760746303684) (lf 105558754033728) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196222757368004680) (lf 120952453529636) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3178869) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 136347495530520) (lf 129205167055019) (lf 129205167055019)) (node (lf 103366625961301253300994070) (lf 1564708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250566740) (lf 972880879511109688) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 12214435894) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855771) (lf 1098993770618060882) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 8707854102468317904964) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910023) (lf 1116999922857476160) (lf 1677910023) (lf 1677910023)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 7231925398996240449556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 864770298930003984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132458688581) (lf 981894675970031688) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 13288128548) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 1581231) (lf 10469605404) (lf 1581231) (lf 1581231)) (node (lf 9076798001593970114710) (lf 990896933328093234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 14496235576) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1597524) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 12885590080) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767885) (lf 990868890009763852) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056383) (lf 13556842570) (lf 2056383) (lf 2056383))) (node (node (lf 10330573028832560988180) (lf 123158389325908) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1026930679425286276) (lf 113261777895500) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 9002893894868871446548) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 1269911) (lf 12482723864) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 1117015860944044108) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 134148204068900) (lf 7584211023) (lf 7584211023)) (lf 3293523))) (node (node (node (lf 5033287691) (lf 107212048072720) (lf 5033287691) (lf 5033287691)) (node (lf 102816485367955) (lf 1116978477548535836) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972287513) (lf 13154902084) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926621024345) (lf 108864268189756) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570453523) (lf 900827139535339566) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 15033172044) (lf 68723570860061) (lf 68723570860061)) (node (lf 123160135155868) (lf 7453367388276404027404) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249018097) (lf 134154915053656) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 9663873040) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093634) (lf 8855301946572114755638) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449944167) (lf 972858890352525332) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 4362346513) (lf 1116988373152940056) (lf 4362346513) (lf 4362346513)) (node (lf 120410953375891) (lf 1117015861212676192) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926084186217) (lf 14764703782) (lf 70926084186217) (lf 70926084186217)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 1080969471201902616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933972254741) (lf 105013293023252) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315731) (lf 108863597101106) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797105876965343236) (lf 13087506460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 13423247432) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 14764728412) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 118760409858116) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 107214598209590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 131956428636256) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942040) (lf 1062926485121990668) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375377)) (node (node (lf 121506840682645) (lf 123154966773776) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385855918146) (lf 1116998268757835840) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 882808885621522468) (lf 7315742795) (lf 7315742795)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3342709) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064422562) (lf 123151745450008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415315) (lf 778278) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117027414004498612) (lf 13153894456) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301739535) (lf 1597620) (lf 5301739535) (lf 5301739535)) (node (lf 1405158271937331224) (lf 131953610063926) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956933029609626) (lf 129755190755432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 111063962566726) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 113262784528460) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 100067638345782) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 882786895388934164) (lf 1876163) (lf 1876163)) (lf 3473693)) (node (node (lf 270351) (lf 79170474967056) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 9150593976835685220424) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 14496235556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 16174817455) (lf 119857237147676) (lf 16174817455) (lf 16174817455)) (node (lf 66526426882133) (lf 516152) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 16375513144) (lf 16577781975) (lf 16577781975))) (node (node (lf 149535729000462) (lf 15033172003) (lf 149535729000462) (lf 149535729000462)) (node (lf 138001394393243) (lf 12885917760) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555702301) (lf 882782497342423052) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445859000902036996286) (lf 9002956974950468698186) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 12080611404) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 7969903248337021779988) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 1237135) (lf 13825064984) (lf 1237135) (lf 1237135)) (node (lf 999912930287337614) (lf 963883575726997582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 458790) (lf 16175194347) (lf 16175194347)) (lf 3359063))) (node (node (node (lf 10403029131) (lf 548888) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 1116978477817331740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 990899682979577924) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 12617318460) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161191059) (lf 981891932828155950) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656265465884) (lf 123159127523406) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 794719) (lf 8707745985290935238668) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 15838576744) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237020685) (lf 79170474541072) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 100061195894838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 1098959680724336660) (lf 7986798631) (lf 7986798631)) (lf 3211577)) (node (node (lf 12953329821) (lf 12080218136) (lf 12953329821) (lf 12953329821)) (node (lf 1089990970752647314) (lf 860285394758287372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200706664) (lf 1098993765584617510) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 109956800512024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045589) (lf 9932890132) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 120958225186866) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321394720907) (lf 927848736091652124) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633159703) (lf 14362771542) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 852063) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1130536563082215610) (lf 134153572876356) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 99516339626117) (lf 1080971125167358006) (lf 99516339626117) (lf 99516339626117)) (node (lf 96718788228421268288241696) (lf 16107143280) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564909216) (lf 972858889278357524) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522833)) (node (node (lf 103914386137229) (lf 783705505100316688) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233317385788735498) (lf 9150593972437638709312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 909834881834975268) (lf 16846266603) (lf 16846266603)) (lf 3260741))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 1117015860944044056) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 12819185706) (lf 135804116164807) (lf 135804116164807)) (node (lf 136355885383860) (lf 107759119401016) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 9731956871) (lf 13087752250) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 7231790286609372577804) (lf 53332555817037) (lf 53332555817037)) (node (lf 974959) (lf 13288407110) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 136352529055820) (lf 14429905047) (lf 14429905047)) (node (lf 46734412128261) (lf 105565196484672) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1098959680723943444) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 188431) (lf 79173159321616) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 123151745450060) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957302051044) (lf 16375513124) (lf 131957302051044) (lf 131957302051044)) (lf 3359055))) (node (node (node (lf 1646727) (lf 878287698908119056) (lf 1646727) (lf 1646727)) (node (lf 131954281660560) (lf 10469998620) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332287348761) (lf 129755190755384) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 118754235842616) (lf 2039929) (lf 2039929))) (node (node (lf 1187983) (lf 16107462768) (lf 1187983) (lf 1187983)) (node (lf 7010609527555859234970) (lf 117661166649416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 972854491232010252) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 118761349382226) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 1080983770423492698) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 131953475846228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9932963860) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 1318945) (lf 15033171992) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 945863679390810150) (lf 16040943823) (lf 16040943823)) (lf 3490135))) (node (node (node (lf 13624270987) (lf 107215269134360) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 105564793733166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103972048137830297584173080) (lf 13289119814) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1153058410315284696) (lf 972880880585080892) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 106115557138589) (lf 14362001492) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843423) (lf 111060070252556) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 9002984000946279481426) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 7084252365015470014480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745223) (lf 100063880249398) (lf 57730333745223) (lf 57730333745223)) (node (lf 135255904018630) (lf 909820588183601188) (lf 135255904018630) (lf 135255904018630)) (lf 3506491)) (node (node (lf 15101075617) (lf 123157382692888) (lf 15101075617) (lf 15101075617)) (node (lf 64327403610195) (lf 891817738975625228) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990771) (lf 11408965674) (lf 1990771) (lf 1990771)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p26952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c21a5c33106950ea619a83a8874f0cd41d343d78a0a0f5a1eac50507a90f6e28283da85530c5c15442ad862e0ab21f8c33707e10b9e18a82e685c30c5417042df862a0b7a11dc20b047509de106827684f7083413d43f9866e0fe21f9c33707e50dd61998374889f140c227444d8a061132225c50308950a9e18b82a685570c5c155427f841a09fa13cc20d04f109f6106827c847b082c11e437786660dda1b9c33306e50dbe199836e86e30ccc1b843ab866a0eaa1d6c33507590fde19b83f6888f140c22344498a061122192c3130649146e27f851a8973140425c44b58a0212d2259c501096512de28084b68a3313fc28c451789fe145a28ec4ff0a3933be1058cee9eab140c7aa4f87841a3e1a7b2c3171ec93fe60238f2a9fef068c0914de3829a34b63ff8729907e1ca2695cd2b1a5a37ec20b8de29feb00e41a34df782323f1c1a347df900a1f7a3b7c83f0edd34a66948df6906b1c8c41a4ff38ace0d42063c0c7018600b21a3c329068d3fc627b86ed0a19377e6ef83ff083210546a34ddf9bbe10342048d489bbf35942108ea087eb0cdc1fa4d2b9bbe37842108d2a9bbf106420a8d249a533fc469484211bbd3fc620684091a493fbe0aa817e9fdb10347514ea5884210347524feb83ce201c0bf873b8f2e1cea7ecc1f31fb13fa60ac869307c2127a7f3c22f05c1144627b85109fcb11c4234845714753f8e2ec85d70a993f863ff883d907e20f27efc4f703ce134c2864fdd9a9e3ab42008ea69fb735d4758840b1e0539ee1948039022e3f1c1a343f58c360fd26fbcd2d1bee102c6f14d439a8639ec2058e6c87eb04041fa4fd989ee1bb42868f8f06413d2e0218f4a85c70c541714fd781ee0fda7eac27f005a08b40b382e484cb08241324d15866e03dc1fa4d03866e0fd2680c0b504890b9618a82e499df16b4042823a976f15542c74225840e01ac1124bb38bca17842a64b47840e01ac115451f8dea147a59dc4791765280e232845f08c62eda4f9c9f3140633d41d88d14940727cc50183af19ed280e1da89f39a0634041dd8cee93e327c44f98b33056a2cea4f9c2af05662d1a4f8ca0313e20ac44f94fd38d961b0c3434fd18dba1aca798c32d0b363cc47e64eaf876e0ecc7574fcf806a3f2a7e6c20700e608aa7e5c55b06911e863fc87a09f9303b401b840d1eae3d4408b47238ff21c8a31bc5650c6d3f1e3d187258f121c927e2c53b0a7a1a7a7e1c5330a6a1a7a7e0c4690a190f6627f80c107b13efe18986f903fe0c927dec6f90a393eee0f880b51f73200438dc8290e36035a7dbc6e1063d3ed627b86e90a1d3ece2ac86ab0b753ec62ae8599040e01ac7bb82291f5f1d643a24fad8df23eb23b2c8450ec93eb627f81ff0a3d3eae08083f885430c3c1504fa988a6117c5134f8d86163e3213ac02d1e3e09d41554fa79d2e0efc6834fa580f60ea279ec3ef17b11d8642b87608e67213439940ad9e7a1efa054c0a9002a02b27d1c07b07553e867cf8e9d1f323a327cfcf9f07660ec46864f9f9da20efc67f4f9d837a03527cdc15709413e661dc83b119e13d1628280cb1e893e5e03d83ac9f2b3e5474e83bd1a193e561dd83c119e13e4e6848ef3077e3a627c8c4f703e63e342878f8f8f26200e40288029f1b07cc1914f8b862a1a6c2eb86d69f13140418a869d0dad3e1e30d810104f506c6305854d0c9e18ea0d7c1af038e06c27c2c42101d6046210ac55704293e0e2bc805106bd3e060b68689892a13ca342c6890d8a1a127bfc81f0e913df63eb88570e4d3dee35483c10b753de637f87989eef080c01982169eeb165c2dc4f73807a3dc607180a69edf16642dc4f6d8f3a207e41c881e9ed7066407080a29ed31aac316470b8f421c2c7b3c74d04251c1e38388330c593d9632d813f05551ed63da88450f313d8e0bb809a9ec31ed442287449ebf06840904f5d8abe00e421083489eb7152429a83509eb3103407681189eaf158410b4f558cb604fc2254f5383ce0714286873d10ae1fea7a8c74b0e43208c3904f4f826619140a88f4d8cf204a639688051081048e094801702453d2e03c80a29e9313fc28f4f47866a16b404283aa9e871a6c1704007800e00147a14f3981e603c40ee4f37888a19723a8c5751e72163c79b87509e8b179c1ec434d86620d3278cc20d050a3c627a1c60304c91d5e28283d88e1b1c343ab4f418eaa1eb63fc87ac9e7f1b042fa88551e7b215c4124f3b908a1ed23d2c33106a11bfe37f87a49e73001c000857504393cde42288109e570cc47954d7f8b32165c6bf4759908a1d623e6c7070f993cd62b9835c9027163c380c70110253cce2c785290c491dae383876a8f4f1c043d3434f86620d3a3a9c753108e1d9a798c39b0f721d7a797c6dd0be93cb642387529e5715a41a8412781ea049a3dcc70b0f711d6e3a988470eb53ca642287508ed31da43aec8390eb93c9e2ba858e9e4b0364791c8011e4320a438d45c7827204f401645c38b8e14cc2e14f1f827604dc0164f1d816a035a190c30b064118fe02e8061005918e631f85350c713c6e235846908a628f278cc0f50c2209ea725c1c9039e06b2720ca2f179e117c5e44e359c82392c1df8e349c830ee41d98e409e2f072c0e881ac9e2b106c2018e5c8427080c109493b927a0f8449d4f13808a0d42788c043024d0d0e19484170685) (q (ReplayFast.packedGroup 6 0x432632582a0a0d741ac3e050c7a012035a7e8c8491fa143164298180a1871ce43bf504182aa1a3c8208180a1831c0429747158e2a1e8a3afc0110ebd42fe2c790bd8e021e6a85dc46b1fe141d60fc9074a0ab41541915089862a422285cc03f1fba00b285bcfff0a1942d6020834ca1671ca43c78322a16315f41ba509183ce11ac08690911fbd42be01f8124a15b058427481aca15709742e1436786ce0f6a854c363071d429e0e38324a14b1fb43fe50a386420604850c7390f25417605b80d49f9741741a347058b663f2a0aec7d70ff614420adc15b02ba18fa096c12f025a09943b5870485970554165509f82b6057401642cb85de0b2a84ec13102a1426e3078d14a1333c8439f5097904a17ca84ad05f01ad424e28890919a5a054a847c715104142361c9908b8baa0f2a844c69705c6185630a86d6a10f175412150858b1e420e3808746a1031e4c4018510a0ff00d404d507d8d360b9283dc6cb08953f2e05a85d11f9540d617890348c930bbc3245079816a035283bc4d90dbe143a827c2f1209d0b2e34782caa0eb1bd428e50738b4608da838c33b1d1941be37083210d6a41b6419878c8f671ecc400506b8fb610ca834c1f32039405680a85f2a0cf07c423a90658a2234b40a850638e022072830c0450699417e3948718a08706f4821505d8e9e1e8a82dcf230a2141663b0871689431a4c1c984a0a0af0c7c82ad01302a1414e78f82aca0a302ec1e6504f83ca136480e504d8d3a12e2825c4f5096d41263258f85826a10ca324c68f02aa0c3426c86df03ce13dc3fd87fd0ef61ccc41982cb059205fc0c086b50d663e1403585990c0603ac04985b910361d643b288090452099432485d31015411e05a9042a08b010c05250438642408406a50418d6a214e39d8852a07f0564250503d84e60a9a81dc23905cd40e62b3834aa06f04cc0a850358dc20c82819c161096d40c62068e94a05f15747d1902d9efe16ea815c1fd0a3940a60b5869d096d409e1b183d6a04b04340bf45f78e5e1fc22f8c5f70d7217c2811c6eb0641408638e8792a03f1bb4190501d8dda0c847c7850ea037209c2fa501980f602aa80bc5cf06aa0f32416c795105940568068510a0271cb43c9501182ae1a341f0849ea01f143c806c8031055402e7e480d6a0131efc38b50078baa0912802c7cd0f3d400e346849ea0030ecc6d04fff90661ff27f4cfb91ff53f9e03e80850ead3f76029805503b93f5600887409e4b3c947fd4fcf838a20327e5c0d50be63f2638f882c9f83176c1ed4fbd8bb617f27dbc36308993e6e05b80d69f271b7c26c850c8f031e044034f918202186c13e4f858d66156435a4f7b841a3f5213ac31704e93d4e27b8f529e67154c7994f4f88ca3d3a7b5cddf1fb93da63728fc09eaf15847b44f358ab23dea798c30b1f213abe7ca8f929a0313e47f4485d86323f9a42dc3b91d5d21661df8fce90af01cc7984351866a0d4242ac3111a01213627f8fbc90970c2c7db484784063f22422c3291f9520fe27c8f9a90730cac79a4829806e3d5a402c5610425085610182148ff300f47b547ef80723e12131c20904c5083e101820e86470c2c19142438622090a113c207044d08ae103822a8453081c114439f865a0e7a3cbc1ef1e39143e27b850e86b30cac1ac435f86560d7a151c30f0545087e102821e8437081410d421d840a0872122c31104890e6e196839a8423080c10842678412099a18fc30b063d0c76185831c868b0ca41a2434380720d0a1a0c32906810d26194834887d30cbc1f4435b86560d6a1aec32b06b90d86195836087cb0cbc1f243ed865e0fb21f3c32f07cd128627c84a0879713f41e5449d89f2127239ec7970e791e563cb87948f031e5c3c047738f2e1dca397c7970e5d1c7e3cb871e838b20140e24739900a1ce23e2c8050f891e2640287ee8e3b201438e472d900a1cb23a7c7890e9d1c563c4871480231fe400847e98ff21fa2389c7f90e251f3e3fc87ce904f20a441347c390521f0a3d9c8290f651f5641f87d48fb720fc3ed47b1907e1ec2419c84d10951fb642687ec8fa721343e947bd909a1ef2405c85710151c2642b87088fd7215c3f547d790ae1f5a3dfc8570f7d1dee42b877a8edb215c3b64823904620ca3fac8230fe91f9e41187e68f0f208c3c3477990461de23f9c8390fe51ede41c87b68f0b20e43c2471190721c423f2c8470fc91dde42387769013211440446fd908a1bf23e4c8450f911b0642d86c0901f2164360480d90ba1b02405c8550d8114be405852e901320242974743901e14ba3a0c80d0a5d07163a081c48e7f1cfc0e2473d8e860712384c73d0389004638480108e0b1c1400847038e06004237ec6fd0021085e1018559042d3ff602387a485930c3416442cb861a0b2a24fc4f9093d10c627d8430885f13ec217443389f610ca1e4c4fd07910f3627e83cc87330cb41cc439d865a0e721cbc32d072d0fae19783ea8a1b13dc286450989ee1422285c4f70a153fce1988ff29fe307cc7f8451f89fe147a789c3311e253f5e19b8fd69ff707c47da4f8d8dda3e327e6c59b1f993e9619a8fa49f57186c7d54f97866a3e5a7aec3291eb93e8e2ae8f769f070cd47d14f5b86563e0a7a1c0451eb5140e18a8f42849b0c6412643dd8a0a0f7211ac20b046908e61058238846f082c11b44b18a02) (ReplayFast.packedGroup 6 0x15948a14c399872461c62a4c13a282304a8d1c31522f70b0454948438f2a210a8bcc6e70cee210c3ca8322958f0bc45635157894631a41fb4cb987762112607c043166703dc0904b318a66150c31a4a61862a0c5c1898b3116660bac5304c0d892e0faa386c70d0f450e561ca8c2e97f720bc313483f9e5208721cacc2d22ae0c5418b8395107e31bc01d8c0d1972301c5f9840b17f63044308827f002e007c109874d0f420d1c1bc806697f731bc41f8395181a32e45f99157180e102c076803b0c02084c5fd874d0e961c8c4118c0e997332e46134f5f802e3d3e01180a69973455c65c840b191d32e601d82130e9a1e841a38cb786f232d601e8caf80ce32b600e80a698f300f48bc4c69802e008c0524c0d872a038c6064c0f822e18ac18b831316d70acc15a8b6a97f7084c300840d01da1d143a6874b0f921c8c41183e91eb2045c315862d03c21b6c7a7483f872a31e401d883f22e620da41fc317062a433c14091a70a6a150c2ff8f1922ae20fc6038c1117f610247ab85c5181d20fe18b8315219e0a048d380f51e32455c41f8cb9195a31a24f3c2b1056a279a656c5ff1eae32dc646c535234520fe021883f0086102420d8f5f195920fe65784031ebe32d21cad157062e31bc01d83951e32469c2ff82150e96208c6478ca918b210242fbc66b0c550e5660e8c6f00760ca461a857522ae081410a87450e9a1d2c39187a1104632342108f5d068e0e0464787c901da18047ac811710120fa41f5862b0c5a078409983950d1a132c41f866b0bee0542646cc03191a450461f4c8d807608548ab8c8f0e9a1c8c61a8575062a0c5c076840b023205b46468cbb84fe005c01180e3014932362ff8611065230d410287450f9220241f585990b36125465d917b1919463e18a83190b46463a79ac5991e693dfe7bf85b8904316e48b98820a36319c42c751af828e045a3b4c2c10ed146b62b9858ca357183c6814b8d855e26125b3cb6705662e32555c2b3056a2aaa619c53b0b8930b661985570aaa30b2619cc790ac630ca8d4d16f1031469e18a8317234b03d413f4129825205327c1c5a11f05468e2a185c4a343159431a519f89460fc28cec6c90da61a028c9c03b2326084a8cdc013003e04928ccc65f0c71465e3358211232b420c2c551938e8e1c0489a51919f96084a8c7c079047946360358096a3171c042c65189a2e61d0a8c3c315063216b4042823c8fbf1f7c40650c1a182163a8c2d0830b1943f62cc88089c8339045e390fd1451460e517917fa2fe2df28c0c0170f4939062158e4108ba1194515517f855e0acc5cb50858aae421410a497192e20ac44b9513f81d644fa8bec0110e9945ee2d08f96a2f3019c8bbc01d014945d63858348a2e71d3c10951718b7220848b7c74f042145b6036916b8e9a1c4c04d51698ae60d628b3c4a31f2d459621a916380ae0dd28b0c0730b360e728afc1a522bb0c541898304a2b719a420c862a9e2715a47894abd85de2af2592c74b1046189a4f4cb25056627a28acc60f0c69455e18a831722ab040430d827e94370acc50d5153903e16da8a8d145012d1da6001800504561da41334ba1894613ca5b7cba105662dba8a0c3150632450255ccad5055e2ae28a7c315063241ca8a6c61104f1452e035809aa2930b048a3c599168d451638887489e23068478851438c1e18f28a0c079046944fe08b8f51042944f62b4834aa27700dc08b91399ea2084a89bc681225a1a1a89ac37d0ae62eda899c3190626097a898c4351a2944be07b8124a25b15a4895c38d069544a610991278c564496411874aa247026c0b68302a243180c315511f8c1e3f5a88ec5d10be544262329108a2370c34347880a8c2b186430a51198d1e1ad288bc6f5205544560fe851ea11702ec845511387022eda865c16b0d3a12d2849c6df219502fe0f69092817b02f405f802ca043408419142c982aa1a3c164484d83fe2132888c1f90a35443e0fe8f48a21b1bb4885505d83e24172885c1f10a214426099864508610a46130861d0521441e2b18346a0830bbc82047738ee6201a76dcf1f005a09ac1554b3b904e1cda51dc2b31db50a8e15981310c8e0a8a511c46508e22f82501ca03147e288c2308a3a9407280c59d8beaa2032c64570847913bd43ce8798a3908ce289251eca3d220144168828b150986297a882c4c109b2295a51ec4751479440e09f844ea20344045da84771441440622e845f144928f6239845b147943fe32286769db704c48324e9193e6216c74883bf1db543f623b8e40a1f703fc07d81dca1f316cc59050f793ca16cc4f050f588ea11ac5d850f388e611a450f50f1826204cc5bc50658dca07b423b9064a1df057c17e81a6a1db13a428e43678192176c1b350eb82be0b92874c4d108d63f62873c2af147d43962f380cb07b5432609a90c8832b065479c50e3808e0492870c07921bd42fe85f8344a1bf168c11c501f83e6407a81fc693207d43760f186dd01261c1284bc80b212d436e04981e320ee436679180d4a133426406a414583e213dc06b87171e421c2440081450a21435e01e80a2a18716ac11d477182a21cb43b84a75a18605fa537ca6f14ea13845e74a6f89b2135453750d58d96195432d8d150969434e01f8066a1a304dc15350cf81ea09da866c13f0899432e2868fff0d6512ce19b83350965))) (q (q (ReplayFast.packedGroup 6 0x15547fa4faf806a3eba87ac47721e9423605d908c89430564250507983de41e280ec1f1203940462649010a3cb158c8f2413b82760ab2164c2ef059143b60fc90eca06b079481a50ad83f242b283bc1e720ed217634d885c90b30ca442c4829840620a28f2c03b0689478e2b985751bc9478603585990451477e25183aca17712f485d50cd8cb64332630c46918c10a8632382a0a3bb13a483a51db82c212d228cc1f90a3147662bd8372a3af01640ee51d586fa36ba78dcec306fa3be25f5c0eb18a908762ba821c8a0b141406081dc911707ac0a648899112222c2a6496d83ca07bc0f5896c947f3c6c51f8f1b08b22faa8e9c0b70f261c7406b51d18bbe1532798c6ed1e61473e05b85cf079947360ff86f90a35472e3088634a393020c25583aca38f01e411d51c583ee0c92873c2b121cd46061f985352301470e301826482bb1b940f6815d22113fd61be8ff4981b03b4606513b81da44ea62ac03718a947060cf8f4aa37f15948ad5185a30a084a8dec19f208946be0768401235d46ee206862a822f00dc08b519180760e048c851b980f208e2613c403075e309a8dac045069d43f68da83409e4b07c47924207840e154487e51b7852e086a2d8c023002a04822c4c5b10b1146d685e8bb6a2270e0488990bd068946ce300862aa34f15d42c651a382da13ba8c7c5a30475461e3088285182545ee0f986ed06463e3c7f847158e2a0d128bac7df2211457e05b81f11063416c06b4813902620c28aec0f504f9456e2d185bea28740342f9513f892e30ea89cc2c11f99440e30880f5050a09f21acc6ff0f920fa41f3852907260d621aec0510af20d72851c0451fe5288e23b8a228097012c37e47078e0e1e7a619c5311865421e2b38ffca0870ecc1a447258e4a1e8a820c61104f9406e16683009f8f00ec8ba4faf877a0d227d5c0f5024920d641a862c9ed3184431e47e58176421a089cfc7022511f623e87e50f353d3e7a783229ecf40342fa47038e221c0a7a7d01b0f2132c683686b2995303dc1fc4c87866e3eaa63bc5a1074d31d627f850109d50dc602b83708d6f1b7c35b4c7389c2024c0f186dd05e2410c8514c6b8d3a05ac1724c6189ee13443118f691fc219da62ec6ef0d0d314e85e858c98a3154c8ad47cf8e461f3c08b846507d1313e028821c988f1c4c7b34c298da217f2613c497177930962d185c4984716841d54c1b8c4a30662d98588982f16b41d64c1580da0ee404b4c118926300437786d6981713ac0b084f4981313ac27a8c0782c212e2600c4930ca2122a5ffc2cd04f90e6e036859707720e6a5fed1730fa12fe62cc82131f5e2d1a392c725022d2fde1df834497eb196c8814bf380ae0dda3c2c21305ea1e143a44a6181de099c50482128e43183c14dc4a31fad088e617839514c2088c6238bfd183200dc075829b18ea1c845f98745185a084a5f9cc351e521d9413285290bfe182410f8c7300a231ac01e80e3086a3d3c6814a098eca1d12390c395188e30d414b8c5285372ff41ca8c470536306418a831308261c8463b429b983230d418b8c53052e2822111ca61185e0e5461a83170076158c14d8bf717e603ac1118bf517f20a5c10987451e521d9413285290bfe182410f8c07009201445ff8c011812105c504c1471411300618a8319071610d41ba8d030a76008c11e422384462fe461a829718a1098e81a87090f15088e07585630076102c20e84170842301c6058c091822183c5fc8c35052e084c3a28f290eca3cec13282630a5614a410d821f044601240288bff071610d41b883f1078a1254251839f18010a6e18a83130536305c60a841d0e42313a60bc29b182e306c20e8c2698370a6c60b915f1965305e6148c1722be309260bcc350aea158c01d8317081e308c60b829704261d14794821f00a2306c1c58aad06762aba614c5630076107420b82130e8a3ca48ae81a5196230d42ba8c5d052e087c01e804900a2320c071838b00cd30860f290a28e430694182429ba28230fc62587210ac600ec1948c35040a3074075829b0aea44fc10987450e9a1d2c3b287230f42208c08c834903c232a4301862d0c56202413384e10db61664820429b983a0ba414d8721186a314414b8c608537158c01d8c350426180c07587450e9a1d2c3b287230f42208c13282670fde045c1a383490c5a18ac14b829b058a078423c84e10db6060433c883d0e691c866108721182a30d46288297182d1c862b1803b186a0c541898c2901d6314414b830502da069408c8c5d0e420ebc3cf834898a30c5c5594c298ac600ec18a8313060a069462783af22e930866438c21188630a462880eb0ac600ec18a8313060a05b462ad139023130862b1803b18aa305462f87450e9a1f243d08349077630940d284f3092a128c6108c3b81de30ea62fc5630076084a62ac5630076084c3a2874d0f921e841a483bb18aa30d418b8c4f18ba0a5c5594c55834a13cc24a84a3191e03b46258c3b8c120faa530ca6118c9304e2b2863c94c30e540e681d318262fdc0d38289186a298414b8bf8982730bc1ca8c1305120e546238315228245ec61d4c138512304a621c565187316842e24c13953a312c61a83172346304c205842118720a5c5484c399886158c01d8315062630e462f85970762084c3a4881f0b762a4c622c2ed1529310e8c78c451886) (ReplayFast.packedGroup 6 0xb2a5c3d0e7170d3a4e0b2904a924324844494e918766391a211c3b1084527ce311846909a2424a42dc9f31d22216c1e083bd1d254b4e23c9046a5a3014410f502589be4092967c5b32231210e42190fe92ff07ac0f0897ea59b394c3348e56a597393c964ceef0cd63baa213c4cf084d4ade41986b0a4534364287521782020fda4d9c269256e0b8a4d4d2171e91268e028922892f700f4033497192f625c415a82b3134525ee4d9897b055e26a2908c1f91e9124be1be91ac90f721fc158887a924324bc15789208f67059c90843858f660e12963c03b006e352218fc6e7063d4b162d98f0ca58715ec1bb4b898c2209ea50bc0c107ad215e1608856941b28341588a1696df2e245b74edb82763b6a5d6c9f11c9d289623884651759288650f8a2108ae28921b7c57b06dd17a629885e8979f35546b083b11a8928f65e78a2a940728f45014275827609d293ccab924f1379e2ba8de697731b9c3758bb8984f3b2c74b8edf184e3ba22f4c5330bd14b062d283aaa57f01dc03a81dca57b169c11c52bb81020772519c45d14654ae62a583f6a56f073c15552b5808602ac0118120a56711dc2388b9a9b3f0acc6cf52b18db611dc26a850ca55f0ad4238884aa55b130c0ab8f52a55701540a04d9f8db60784238810d0253188c094490f85fa09c46cf487f90fe0acc48752a997e60e3a953c46b08ce274a951c7c50f2548561aa813308de41443e087290f621f6c0a583838706102c2174f1181ea3c42407c0b515091a4e27e84a10d26203a425c10d03d60bc426f884b0f1e1e4c3948739242904a60988647025149fe0e4844aa3e30b848f882e2a4ef4a8c155526389be498a916d27713c648b458c5277a4ee49fc58152a5890e443a951c1cf05cd4a860f68c60a53f16742df529d841a0aa290ad21502994a6e27d90110d1a203e3f6880e94eb137c16482ef02aa29d28e8c5e323a14a6613882e2a52f296c1788b1ea52b1b6c3118676a527134c086850b1a5a052a948c9d908aa276a947c01b004e02aa946c2af15754a2e0b58304a5134a2457289e308de2c1a944d28908f211c456e528993a611b44ec5287866e0ccc4688bf511754a160218120a5071b1c36886310d014a0656482af15592ae619b8333088d2aae5558ab8a4ff49dc91689d89fbf21d443c854c91cb238c472854c91bb236446e854c9bc711ac0f6810d1bc63f7a24fc69302b2127a587cb0f08c211545834b0f95fe11b4587527d88ea2c0a09ac0b7026949ee92689caa4f3171c226527788e211a44ef527587c23ae2939c16107ed49b636f926ca4e30bb4347926f8c461aca936c4d50a1149ae26784d115e91f0e22687c3088d49a603e8238a4cf340c25c525183da133c21092509efb3bac74b837d1d752f3e5d48479179d04d609a8f7ca4cb188c4fd52638d66214e429817ea4c304cc82b4f7d86aa192c7be525f9ca639141be8e36a4bb2a5415a89caa4b703b462a5259821a060a381c703013504a60948676a4af0b3411b525581262932066c023003e0332929c4810a3d49466f1850aa16f09a47b246b7a16e1ada927c1350861298e531810d16bd4936522810d1539492e58c82b315693fae7f5850ea4930be413f828ea48f342c3358d0ea48b1b1c3688680a0d71b7c268850c9efb41ac1e64b89856a0abc5c447e1a3aa36ea3eecf7d02a110ce32584328f8704e41fb472f82620d5432584330fba1f843e1872f202e06dc0a84e059c0a0df470152439e363a7a8ead1d51b4148fe23c8133247d490609882a0a47f0d5491ec645086548ee3748510a4731ba428452378ae6421291ac03b069148ce147826f060948c679c8140a45f2c2426a8aeaa45b11ac23b8b069c6b0abc5484cd99c6a339466b83b119b148ae53f82b5139148a62bc8360a44f05ac0b183f6a44b00ec0198cf6a44704fc156522189061a1a41fc83f0e89487e00f8066a43b345c67b837d19f9486e23a910aa4330abc55b470b80761c2a8a9d1530e91313e2bc8c4ea42f07242264f6183923d22385c70b23c906d60198c47231902660198c47013106ce7b0839c830b0b341474183830606cc0c2415384c243220a7c153036a053a90ac1bb02fd484e1668304a423058c31f4bff85062ffa82bc1eb20ad1eb603b87ac9b6736ac66883b31b6505761f0815c943328645cf846b173943d60b582e69e9b191c7a69046a1e743d487951778dca07b423b85109feb004c8bb470d8e1a3fd23d6c18d01451d563aa87ad1eb5483e1dc83caa41b119481b51f9802a47e2905cae5056a2b22904cb07056a2b3a4e6c2b11399481e36386d10c661a023d9c7b30a21481655385b31531480e6f18510a4030d542194c15834a02a204ec7131829026604e80030131367e0af82e29997332c6cf83b91991332e1df83b1199547fe6d083bf199947f603c80a6a3f72bd456082ed159547e600e8066a3ef00f405351f580ae0dca133c60301d6099a629cc530689046608c800d013547ce07591c2a3e3020411c51ef92fa261c177899ca227155488951718aba45c2530c60914c147b62d283ac84eb152413a45f78aa617da8c8c5552321318636d8c60817f11d405f51938aaa464a823c1e921393f960f79046947f3f9451f4fc78ac63f1a8f5c0e321ad057622e815ca3d300dc10951e78aca16fa821c035208530362038c0c9feb)) (q (ReplayFast.packedGroup 6 0x103430083ea9a67389c69a84091a65389e210840b1c4d20fe41f8212a12713640f39092835705840fc84e9035534062638d008fdb02d484c47d98fda1f629c6c2ff1f7d4e2e1418f6482d313a428c416582d2059299fc03d267d4e2683685fc8f3b1e7427250c5a18a1aca836c6ef0c690c7e359906d063d4e1e41e9294a70705ac82683f527054e163d28fa0a7071a741715367a6ce0e3a9c0c5650bf94dfe29c854b0c694df61418324a6f7178c1b583daa6cb0cd42b293649f6f1b1c3628fb682cb0594016537983a20f4425c4f4d85663d3293fc11b0ca249fa9bbc3d507ae1b440eb844ea09b05ac82646998d2a1a642a653758bb61d5a9b9c561080a1ab496d537181820f6a1a7c047069d2f6627e84f917b14dbe00c802902414db621a84a323be150c1f8536b8fea13929b4c6f10a2d4d9e02087a497bb19a45ee53658b4215329b1c03507321ed41a253618bf21b5a8b2c38b22c901ce27e84f900e6166c1cf535f80d608a29aec0e319694d6e37785fc8cff194433f535980f63dca9abc0e312f64d5600f8120a6a70e241a647f789ce1fdc9a8c74f1f454d3e1c590d2a69b068c1408122a69701ec02180a6a69301ec053534789023eb29a2c03f16650e6627e84f90731138e27c84f709c54d0e27c84fb0c020f929a0c0e10a094cfe03d802ca00b13e427d84090c02401442244e38d52138a802d00507c90d6e37f835aa67b1f9c3d5533b80ea01ec3ab439789fa13e42cb8396a2d313f427d9168873301b41cc533989f213ec07683e6a66f03dc01653358dea145a999c6f51f79406602181a120314cc6159858ea65f18241324fe78bb63f9c86f532d8d5615642db424581760912995c0cf0bd60c6c12f5329862e194c36b4f4d88f23d3260bc085182d4c9e3288680a64b1bd42ed851d03960f6a991c019004a029a861c2d5218544a62b09128a643188c552531f8c2e184c36b497583c2078c4ba531d8c1a182c36b484383de1b9c4218322a6371a3426386b0a00f02ec803501f8dda407a98cc6eb203f07cc80f53178c9e19342a65315864606fc3c787292611411e0f782af2166411a600cc010d014c4e2d191c6a6231bcc985502183de4082987c6511f6f0d8c7db81d707b5408681080d6a61b04cc32286e706461e3c39487db107a222c884840d0ced48f6099846524794bee12f80cb0bce4bea985c2ff23894c260f48150a027404c96a53078dd2442a339c6e322161ffc400883d104e19cc982c6bf0be93e3615a8f8ca607110402d8374906b194422647ef8abe1fbc3018834a6030bf487552ff8de2121c28b52fd8afa1b5a97dcf4519de09328e9c1ef064128960f786eb23a60c823b1c6e3144909162ea908b0ec609126a8cd511abd3d4601b82131ea2044297cc60f07e135de6bb8eb4a5ef173c7e548c7918a231c01652f58c2209fa622c5310a7616fa09ac5cf02692a4e5498c45154d4bce19d90b51d2d4bc6023834ca5df16a41d3513b8b3e16fa5dac6e317691d8e3e2876282371bc47a441158ac6102c89d40058236001408a517da2fa083a6a8cd4506fa3542976c4211a7d4bae71b83811ca54b862b192e0981f0684607497f83d225fa911c653244549061599240a0a3175482852a58de24a92487c697121d4ba632d92228f9f03b43e7412d826204b25f3ce5519b60efc71b4be38dca14321a0c5b51eda0d0251fc3bd19b528ce0d092b4944728fc5118be317cd288e5118a32a5cf00f480c527d93b249f456e4aff93b22c0c22f8afe92b7114c23589da92a3256c4af83e112a147662d283a695832b2c5608a4e86f70dec744837f1d350dee1c0837b1d7d449674b83bd1a0d4406734870b1b35433602b91d89c0f36dc6838e0722023baa7f9c36321993c167b58ddf082e0ff46b54dc380823fca3f9c211224a18ba1e7c57b079e47d23cec7f30f3933fe1d78cfe8997132c26b8be499e710346794d779e0a102c6bb4d23a5ce370c69152e78812108468e52e5807200ec68d51438dd2450c91c4b85826204cc5c2500f8dd2403c2f9485390a64b52948d29108c611bc57f4fcba046214e41688529a7f317c2b1803b1f9534ee2af8dce9a6f34dc69f84091a7539ee076840b1cf54b8e149901505154b862ad85551b993ace2ab855d0ac63aca96fcdbd076236c296ed2dd0842102c72e52dd9c86103471c4fd580a208140398fd49b87102c6e1462d8c0618b296dc6010c59412e6d18d19081a36b27cbc5df1f2e285a5d5d04b17554b662ae85511b8d485e30086268c37186c90b4b0f8aba084a510cb0f14412aae55589d0a567130c5de49cd955627344f150e795e611dc4ea4a1983d60ad496a4a1394324acc5094ac185d62b027b3c3e11dc92ed691d85871ecd28962c385f4944328845128bb108b22ed2505d0e7170e0ad4505520ba416274a490c87b1241359e6b384091a954b5e086814aa203155c0da50f3a1e6440296ac6eb06451c2e2b1870a9427284c50a487f85620ad4503487b90f60ad443f500da01a17c2840c1eb0295407e8408f8ca02b03d40904a1388d2284a7c7c6e92029397e0f986ed0a223e3c80f4be397c6117c51c4e018aea4212519ca33146d337e72f8e0119be38ec6c68555036941de20a9190a09711dc50e48538dd617ca3dec9d3021a2b7235ac68f02aa214c35a47818f7a1ff2165d0770f02) (ReplayFast.packedGroup 6 0x352914c6ef0d0142960f8922888a713640f386df08a64044852850ca8134a3c7d0488d86660cd49f944c3a812130c455487d911a413443e4959923a2fd44ac491397ea244a437c86f09a612f4438c85f27f221c24b4d41312ca1ba44b454138dc61b944b154119de63a64a07c3b11d99503612788c28987130c4b3540b91362fd445144c389862582a04d409099a13644ae5409914e130445253fda7fa137c26c894ea7fb228426888a6913b4ff444e54078ca22ae2a02c5370a8a17142fe540389d24fe25dac4731769500632884831571446617791189e03179c199833501960f726b9cf01081635ca784cefd1d52102478453ff86620cdc77e8ea9081635b29fec37927f7008400d8066a7f3058425953f789b613144b053f58d9a0f729f9c5db07a9254e23b845f27e6254c328894aa7e7114422f8ab912954fc6134939aa7df094c11c4db38b66403a0c2c1850525332e6658db2a7db0bb44f946fb8cfa1bea9f5c6d7095a14ba5a6cb4d08f211cc4ff4b4d969a11dc4fa53e98c661a121c2c6e90b0e11cc1c253e79d2e3bbc2108d5aa7cb3a7c9f1cd6308163b9a9f0c2ed22314f7e2be865122c54f762ed90cca7b707f408d47dd855e1f729ecc59d0b3e1b5a9ebce751cce0ef467453d58c6615aa873c1a10a313e168738aee8fbb192c09987dd1f094f4e3789210a7a336946e0840b1a3d4f3e20b8d3ea79b04e49df4eb38da21b1c34343a5818a0e926d5ceb325c236ac2a88da8a3171d1c293918a9b97371c3358dcaa7971bcc99753c99c720ffc72153c79a9e10446a553c5847208d42d582e2a78715f43288376a783248468553bf8ca2112a9decd4d08323ad2278ce9309e1025e0368096a397472c14452c38aaa15d462952559b2219a46ca51b187623bb270fce1f1d953cce6e58d9b050e347a70fc3b31a0d1f3e20087ce874b0e943ab4e1b8bb64b0a70cc6f10906443a698c6031c4d306e251861a98331a6c17347ab8aea46c2007c3bf001e3852312d255131516b62d484a90759162604285ad047114be98f83f687d312a4977400f9832306c7998c1907720f041bc8e1f1a6238647fe8ff90a9e14d47128e210536386c007838d1c39003e2168573065619a41ff860107d2003c005835f0f561bfc3d38823102214bc2c486249e670f041dc8c19183638842a883791c3e34c470c8e171ffa3fe41c385351c4a38746c186691f461d2c3a388230e02164c2d98f3307fe0a6c70d4c1ba5e234c21f4c6010ae61564216866907d21f2c3e48701105e306a9ddc5690c79306685a93bb06f24ae402083891b06388470e8e171e5615742b98e251f4619a43a5874710461c0460c862ea7774ae40208e1d1e56106471253b98c1e4ede25183f6a76b0abc429418182aa0bbc0c053b38a66150c31e509d855e42729d8cf13034d4ebe18b831327254eb620d8faea29345243ac87451f4508663b282050c0603ac40486fd0432470a99bc61504fd4c1679c8124859f0b3c13f4a4196de29020dbc03f266d03661c4913c81a7034c0db80d88cf31b8c3c78791107a209c9828678a39f0c3c098873c8fa7073c17144298a1a10a43e987fc98431b840ab84cd1841431e0f780b7218e473a9d5c4871f594a6634b9298a59f1b7496753a98a6214f431e500da01a3fea9d2c6f323894aee11a807d25754cbe3298686a5e711d428852dd894a0fc269bd2dd1a6d24b64968d0ea5730e3485a5231954a0ad44fb414f829e42ce0f590b2a22b0cc466f8fa0a00303bc9974a0981de28249974e918aae084249fd0011b6124b674f83bf1df5248674d83bf1ded220e2d083ac82532484496893f12722504489888303d61b6c0944b97a4620772555c5470a7217124e6c6cb089d1f0e66d8e911c6d11860fc84ff0a323d240b486c50d92018423092b903164e9409f81690a324ae40fc811b222a3eb47a480610d8a11843e181a1155601944e692891c9d2aae2e18aab17ce393c5cb8b8f08e2284288fc61b223e0a2a95cc16903f23d24362806108c21f0c36486d91f5a445408d84ff257204fc07181cf0256170c0d382e925e64e9e5f39393a7262aaa979cacb15e62bac4ea89cd08e2415a95ccab90896113402b92f301fe4ae484f53a588964e942a58fd6a74b2ae422581dd01ee02f269dc5551a751f0e85a87a5071214d43e153a3877e36f2230c06508c145160198213228a02529d0ceed1d960ee4683539fa1f22c725e4d39f27422f2422c8a2ea743115c2388a28a73f289c5dd846517854bce06f81dc88c3038c2304cdf8a8a14dc2de4461a16a07e47a486c7222a05a408d85c308c2337c9798371074e14cc2a1863514424e7c9648be6a73f3df457252f39f5a03041ed805706ea14c429e863514422f9c90592c925e62c1a66fc16908c2305c85a81f91f5a046c0678a2119be11b65658af3056a2752230d1150b8642d40fc8f490d8e046c1ec8fa106e242d456c84611efa11542368bc888c32eec5e184611ef94e76105824ca737194c155426b84d60a9a9ccd09f034d408e0e28793101a4e645b890230b6d4e6637086db05714e5e018817501353dfe2ae8f7f1f45027604e874ca72b0abc4f05393863627329c8c0e312f54e3e79c90aea13307ac0f789788b7716642dd4e278aea0a5c2c788111e521d9410f800b04c934d614381228d6f1b7c35b43eb81da)))) (q (q (ReplayFast.packedGroup 6 0x1514198801b066a1714053885a82bb0cf4055888d02ba22141c9887c82bb239419e888d0b7a233c2cd869307260574610469388920ccc19b891b17ea4a822dec95d072625122cdca3b11c90cf646780ab11ca0cd419b833d125241344af859b12d2258c2de8951098a11241988333066a0cdc9bb894707263a342848fe106660cdc5fa891f0c8e112444881310566494433b45bd91ca233c19e86930a9214dc31a85bc8d27188c4b545bd866e3b9a2cdc337066a02ac19e8929209a233c47285490a6e166c4a8863512d6188c773459b867a16f42cd89468b7b0cf419b8335015624a4826895f119e11242a48537072616f44a886931d1e18d476c469387260cc419a848120e224d22dec337066a3b222cdc333066a0cdc9bb44e187663a7a19fc331066e3fba19ec8cf11ca152429b863519be0cf431185b31df50cf62a485370c6a0cf446780ab004e006c1998335066e24ac82684f312c222040d0833f1292285c053433f866a0cdc1c98ed31aaa1034764433d919e23942a485370c6a337c19f833d11d10cfe27084db12aa22aa19ec623258902ae05588ce864f4f847ff8ff0847b13541d8896524d902ae46588e90a9214dc31a82bf11ca00ac0138545064e0cc41998335066e188c26d80ab04fe0cfc2cd940d047a0cf447288e91196136c055833f0b36230c27584f509621b0c98588b68b374a1c4ac86db08924a1c938891d109e0ac49c3433f91ca23a446580ab1cba500c2a485370c6a16f434988b6867b3b747818eb11d8e38ac7088dfd0c1203bc19e833f0af2166c7ea45bd8c460cc432286470b791a4e349938d11851a4e26d86db08920c6c938884f107a21ec94a40ab919623a426d88e50c46152429b863500560cc400d83370d2602ac9fc81211fb502ae4ab869306660cdc5fa88cb11d2136c47286230db61a3c92785490a6e18d41868449004e006c4b39403114613ec4a1880b113e02ac689489f8b92144c44f94051151259e199833717ea232c47488e50c46152429b863509ea12342248d130342507a4abc69306660cdc5fa88e5249e11244b3940325411a4e14a88cb11d2239431185490a6e18d419886930c8a16f64ab8e9f066a3b4c29b854507260ec461085bd1df51a4e46588e909b6239431185490a6e18d42a28331066a1a4c76e8eb107621714786469386660cdc5fa88e911ca188c46585490a6e18d4224833109e613ac3498881034a0684a0f8d430a260bb48e288c28d27223434988d49287188c36d868f109249c435988c311eb0ba47df469389b6188c36d830d1dae250c25086930baa1fac47a884924e2503276bc4db0d1e0cc419a833707c234047538ed70fd60ec442486b0a5631124950c48d00dd4a3e15992a0a50f1a3c0f993ec8fb3473c3ec8d0092ab12ec9fc93f689c34a1c27084dd12a94a1e4a084df1271493e465816d1cb93d3637185871e99480e0f592d4913f0ccc19a85c90b9e0f5444f4fef99e23fbc68251cf87c2493a47fc5cf0baa23fa4abc333066e1914323895689630cd419b84b9181612c2472c5490a6e151429f88e4a31307cc7cd516f812633c288ac1211ac53fbe2048d0e9ec307b49014d2d9a5a2f8a42fc1e103d2217a443c335066e202c88d868d110d3d4e0f692b09e5b07c47dc495986660cdc322864712b1115605b80b508a921f619a833710f9397629b854506620cd42e29408851b09a41464d6d85de3fba610c333066e24545fa8942916711240f3850d100e13dc4598311016a3d4c8e78133250d2ae6199833711da2fd447a496786660cdc32286472815255e4ab8bf51235259695b87fc92a71bb43708966929f0bc4610494ba79210541fe8e5c92671b84810493186160c44a0688f891130d54828488792ba41344934455928a3c0447c444988aa1122440c33522291156444893111021154443493188b2118c498488988a23782224c449129611442a485370a8a14fc444846f1bc224ca449c5490a6e151429f88dc88d311449e9444988d21144a038333066e112455c889303921b144a78f4912c9253e235895288d3253c23b8469110d253e6b6888f08e2253a6b6c45115721b1419983371ec211226b2c68d0dc21aca6abc4490d8a3d820eac1d50dad12ce198833709664ffc203841d1d4112ce1988335066e35246ab8d651ada125c20184b29b4b194c1544767852e40043b38f2d25a101be0378da4a1b303b47a8406f86620ccc7be404b80de012a76ac4fb09f20fb22dec88d0b7920de8b78836929b080c2ae8597231112ce19a8337129a12cc9fc84b112aa071c361851b27f93a2e0f890d90a15344e19883351a263ab271dc6df2559387ea0a89049b4b36946db8335066e34fc62f874d0f42479476a8e1f251e3ba476f81a10816356a6f0c33106660e3a6d2c3311b4a0cc46f085571d5537861988de106620ccc74585790a9214dc2a2853f04221d143a38eab1c763f7c794870126624b42410c55d104150862cb83b10b711f4e13482a9054e1b2c3e94d139a260ecc76c4ed5866a0cdc1d784031da93a3e1988335066e3a3c2048ed4a5a315e4968541f86620cdc6ef8ead1ae335c42058efea83707c4376851110023c84a0d541d9f42232aa0dc797111a094c7cd88f090e312ec26c84c110e15066187831111d9505e12d88c2a82b0ccc19a8a169e0b1144782541383e2) (q (ReplayFast.packedGroup 6 0x18247124331882a0ffc75140ab8822103c1fd8ea6814b33a473a81771a8101be106820b0d3a0b9a010c6eb1e9d006e00d806f00420f1c461406f889201bc052848711250086224806f014a121c2a485370a8a14fc46e88cf10f222dc01086e9015642440529311112d00ae2af8346804f1bac82340218726006e055802b0042009c198801b0666497c4634393889201bc05285490a6e151429f848711ba2384a0b8065015611248bd84bb072621ba1e3c0ab0892407a1c9c44928350cde32591ce84fb02bc1ee40ab8156152429b85450a7e3f7a055c0ab01c6097429b85450b7e09f219ad32709161a1213ec331066a5072055d3fb015609f446182af1176029411e81d7014a194c17d895303d6152429b85450a7e0ccc19a83d7066e2374467839311d10cde224886b124e0f2c492427d815602942a4802b0de60cdc329823d1b4a1a040e4937d04f90cde9fd833106660e3c9fd80ab0056152413f842f014a121424380a50de6152429b8335066e18f434086cb078e301c275859b11950f1e42f83c6885f096c05286f30056009c2a2833100360cd4985812101460a3c8f3941c879702dc41843c78892152429b85450a7e234446e88cf112e04cc949439385da43a2131c79720b22152121c7770e8d07ee37986ef04bd05763008409225102ae19a8337209a02ac157815d04c6246c0fd8869072623b41e3891d0dda090c488921b067f3c8c3cb4243866e0cd4826891b057e02942248917217612f43ff87fb0fb61d843f58de1090a246409983e1086210bc35d86bf093a215419f8242878f02941e384871bc10f1e0fd93fa87273c0448a839304a6247a1c9c86908921bac1c9891d221620047909188872721a42e786eb09f207ac18580a52802246409990c701ae0d5438b89110f7e1c2417d83cb0c82126c40541fb81560abc1318337066a413448d82bf02ba094447681fb04ba247a0fdd415122a07ac052844907262474a0092a5123224440998355202e1f043ed81fb085d0e4e91d87fb0ec21efc80387e520a2422c19fd2d10eb63f3217dc6f1090e1a1a131c2fb116d06f6185815704c5057605582af014a057478081bd016e0e4c48a41bd81560abc0ae81bd04a221a20fdc3e1122d06f605281fb01560abc0ae825110cd05760ae81bd015e0294013854506660cd405a80b711d623c49f8826908a906f60ae833f02ba02bc05280270a8a0ccc19a81bd08a6219443393f104d20f1c22ac1cf07ba1b3481d4453814a057419b8335209a0ccca0a83c711e223e447b8ab9254a23bc479835524e90f1e05280bb072707ec482433f814a07ec48641bd82ba06f40528653015e1124199833510ca219c4388fd901760ba443693f5136506f60ae81bd066e0cd48268449067e23dc55c84c11fe21fec3f5900307c223ca19fc0bb1c3e0bee05281fb84d236920aec333066a23b405a80bb10d2285c48a40ab866e0cd482680a5281a230c3798129015605747df8325098607ec450833f05f6218c0de8fbf016a115448086df11650cfe05286f3064a07242a485370ca64fc431e868085f7503446180a50de604a4055815d1f7e22842a485370a8a14fca0c89170262237419b8335209a112417d8961255a096c374896a85f7112471d88d4847b194c15641df8dbe14320aec8c305f222da094c2fb238902ae05288c3066e0cd4826865f00560cc400d8333024204a417c8fbf015613bc0ae810d1a96354c6b991931a410576224802b0036048419b8335209a230c17c8fbf09de12cc05286f3064a07ec0ef88ab114a229c44e906b090a1ffc45187db07c204cc218864b0fa6226a094c8c3066e0cd4826833302522fd448688991212241c0f081572022114c3f8890b0e763efc17490248253152429b863d0056006c0908331066e09ec6948903052e2264699810d1a5d02ae05584bd09a62292055c8a709922572052c0ab014a2502055c0ab0726131c27040ab815604a434684e08253152429b8635072623943118ca702ba12c409483c70db613f40528333066e1acc424880b0c8e244c19f412986663b0a055c39311ca188c36d80ab096213f42a485370c6a11241998335047a04a44988959123a223c159929510763b4c76183c7110d04a617481291f7e230a094c23d063623941c986230a9214dc31a80a508920cc419b8e9f1dce102c094423d86660cdc5fa833e8157141c0558333066e2fd495840ab815622fc22488e5072623a4268823d0ffe20f440186e5096213f419a8337209a22ec1878647252a0ac4a0688c30b7a203434688d48b7b096c47f44e1814a02ac19a83371246413449e44b1814a0ccc19a8337067e4ddc49b433f87260294472833f0c46250219fc3930a9214dc31a80a5066e3b9c19f893a8727029449c433f814a02ac19a8337209a248a19ec647251d08f63728508814b029446785490a6e0cd411e86351da508f61988335066e3a342048ec882bb0cd476940a5919e02ac4728549005614dc198801b066a0cdc0ae80a5209a500c31a892b0c463a7c773840b222902960ae833d111a233c47285490a6e18d411e8623067e009c00d8393222e41d4052439386620cdc27981a127c90cfe19884e1067d08f64b083931291057647280ab066e0cd40ae904d124e1b9422488cf0a9214dc1988635096224ac3458623047a3a7a2cdc537004e) (ReplayFast.packedGroup 6 0x276019809d1f4506ce2cb81b2927b185413d493b85da2922257c4af03a90b7616e823a9273394471686af1ca924de6de8db90d5e366249ac1671263058c016461f8a52187c2c54445888a42c2495c083075924a615782b516f9249e71b81471a890dee1bd8f7c924b11d480f48a5914a45da491cc6b0c35114e13482f908a5247e2b19234923b21f448dc0c7049924662a98f26922f039c0ee42d985b2077248ad2e907e9244e0c381dc922324444898d6b0836351a489c403080a353a488cd671ae9243604081dc92171a3c177909292132b8c56c85b315cd182e2b28c132766182c306877d0b7d241e32884850d0d22a62ae82108983130445448978982225a3bec4c10ef910be260842e920b13049ec490389824faa297c4c10a5d24062608b9691ff130498248f989824aea47bc4c1266d23ce260938e91e3130495f48ef89824c7a476c4c1263923ae260932891d313046084615898218520cac4c10329239e26090fa90f7130443d48e589824222470c4c11fb9237e2608f8a91bb130479c46d789821b5a0eec4c103b9236636d926e91ab055434790c49027154c409862a8cff1bc4241867e91a718445ff44c1898231d464c48d182ea4512467cfa300664542466c5791011232e3a387012359231e30082068e1b1c3496848c3877e1c2a392c02304751a4e14b90008687051c01c8725068518b616086928a03158431644ff806e4212260c4c10a02131c46184ff1635140646184ff0a022c42461c4c10a0212f2260c50116022c2427f84c1160522fe58484c1160112f626884bd162922f64008f21282522ee1578b7a917301e41298234916f096c18048b3a4622cfa457c8af11662f2a45acfa9145211ac5dd48b397a2131c5df48af915e134425e8bcc90cb21945e88bcb099a29b2457cbc509822ef2432c86509a64aca432ca6b097a299a430c0131959211626a8f308d071b4436385e30bbe1c1c34145bd8dbe419a250c4a10fd61fec936445388a626cc15586c30b791df62fd93608e0f18cc318854c8d8303d414281248b37157c20d83bb0d521c1c422415784fe09ec1418c6a80df239c430806f1192055c360859b15564cca0abc25b0292006446f90dd02ad1b06460814905d2236426a90688bab1b742d9911c825304a412f454988ca49822a2c0b5113d0a7e2d98852853b1bc43ab83d503963d24243848306e901be432806f0292055e457889480df21840ab806f119a239c36e84fd117a1a3c0aa81e3003202d42e88311041a15243be873f0d820b24095829d0a8901be430816d029222d417c806e837b1e4c38e879682af237c43088b304b601be0a4830500de006405a831111a6225447388cd118213e4346815703c640d42ea86e1037a1e2c095880b0c820a7c15688b8916722cc432c8611192233446088e70032052417486e11fca474c3c9878d0f8a20cc846908b11a60ee41db806f10ca22f2459c149115f0bfc45a48ab95fe256c4ef8459161522a602d91d682d705ac34e90cb07ea0b8a453d2a31431229640387951f19228e064802c914307c44f9428d85fa0a3244fc1f11fd120de2b088370bed227634684c110161fec0ef489b840645f244cc4d51b651d560f4900b0ec5164e023912e8b231d5496845218b2614842c848978af64bf20dbcf41189d006e00d81b69127006c99f469980361a620b2c01b02c9224600d9398911f006c84f488d80364c5a443c01b20a51ece00d87b282b7006c0ad488580363b6a440c01b23a102f600d80bc90fb006c5d9487b803642e243cc01b1fc521c600d8f7a8363006c0d8486f80363c7a2e3c01b0b8d18fe00d863e805b006c016454d80361532436c0370c0644a2435c035199d21a6328848518b907560e981d4864f1b84193472f88d61cba382c6dd0e09219e0f7832289c31b84270433188220cc2432c6e127c1218e0f692f290bf0ecc9b1454b890a4c3a13ac54b04e9216e1438ff69077185c96e42cf81fa0b3a402c033100920c62af93ac9007158c69d47f18aae47a20f9c1f3213109ae09b826a8fcb120c93f47d980f2430a1d2c5df0749031e00d823f0032031a3ebc5d524291ad617786b48f83079c7f5472f83c24a4a104c4630e5d04b6104812c8eef3e5c9b8476983c2409213ac65504e9132e26e84ca8eb70acc969473b81821d5a2cdc019047e097a14fc78b0ec21e4c18880b503de215414f81c48a6f1bc428e4149916a166c473853711821b8410682890516041443a937f03d6369419088b90f1e0abc0988729029114de460820d041614dc17882df02be225229bc53711811afe01a914a8d2718243b48a608b8308346d2459b841a22d4145859b26fd16f60e483248b374c44106936f051115267908f9a8a8b0a9c45c453f816e408229bc2ed117914360f792d4803322bc4648253003113be0eb824c898707bc97b401984a2130c00c44e185da474a00cc5470a7217049918025075600649c244c98b66239a261c0cb0bce4e72259c64b0fb112c623a931889371a3c837406f82d601ba22ac5e10499114e36586c505f2429c171435586aa1efc3eb83cd0d7e480219fc33f22191126082829088630b8c16f85ab237110be33d867d0dad0f760d0807b20890f2e2ba85570b1d044e01c8112878f193c2bf411382260d1a1c9cddf1ed63c146b8431d8dc232c418e43339dce))) (q (q (ReplayFast.packedGroup 6 0x6440ee4fdd87ae4dc42ef91c882cb059425c4fdb8292067c9b742ab8ca60aaa7ead30104fd3f0e18b8ea321a137de01c8df69d4703e47514b43888210e41c745d98bb215fa488c6d30d921a1a471c8e31222107c5a14fa98de24cba297d1df0a864eda257c4af0a5d3e9e2d283ac8b5336849d18ccc8b4b16942d44f9787de4efa7c9cb5d22f62d027c5c4a307e50ede67883b71d193df674f870b1b7d3dee67d83b31d6d3cde74d8f371d9d3dae1b891630bc61cea7a7c2b51549116e22d8ba89e173c2c2c44cbf807632fa7a0c6bd20dd38467088ac89ceb39d468481751ab93ce68728a409e6f0ecc6854f27a5823c8e2d686d69e3f12347b28c1b17e92d9e22d8b6714553c2e8728f4699670a4c659828e9adf3aac6b784211e1532f601a8cbc997f00cc01b8cbe9dff278458684591609229657989d51596229457749c188063bfa4d7c9af22f627022dfc5350b7d3c36754870b1b893c1644083da8d6b078408684df0d692f0e5c78bc3144e2eec2a4c6e70a913b360e481a68c3f154c30f4549856a1522025c32b00953b1e0f58ecc912305244484e8f83d63b1a3f7c57d1e6d055e30881568d2f10843f746198d2e3a3a13cc61904f12fb63718bec9e03079c7c94edd826e40f276dc03b220d3b662518533075a008c29a83f69daf018c02f806500de00b2766c5d127693b1e22b930c9d4f4a2c68944ff8aea13fa136c26d051135267d38eec9987103c66144139a92104c9e34d499d523ab420f8d489987105466147819c6e34e42108e5687870f0c3c0850e98033b3468483b31d312d0e2038c011d4d2ce66c48d3f1c6d0c7e36d831e9417345425c4887a53a221a222ca0b088927fe5a189ff055e2ce245dc8bb14552e061578b809d4703f40ee4e8f84e20b82743d1251dd12d9e2318bc6934f171c225496580c218fc2e388e7089d238e7ed89a71fda2442297c8e70a5d230636f89650a1d116e460845b08ea28a2460cb67143921d643a88e3056a2302737d25d154939764ef8b19056a2b42718caa71c622a524e7c9cf13a138ee570901f159109e616882789c0b020c1d440a1813e02840164b1196222c0a6f0cb1115dd07560b081d4960f37845834b0b9aea381458589de9c6749f495389df08de2b82563c2eb158d38c61788a44961738142318b0a9c57279426a89d4939f279417689ce9c3f047408f802c994f04cc82a41d583a607540af8ca69c232b9c1788a4c9c0b35d422d847513b512fe25e84bf160137f673c8ce9077e399a6f0c9e3021a29726d9caef1cbe2b2a6bac9d315c2117c56f4d73a2a6084a6b8cac91cbe2b826b5c5d70bb21c1c9224d67a1960fd4656418d831a0372623c897188d2536196894c9aab12a42754b11a4d648ba263c4c71621354e36186cd0bf906b60a481ad035e00fc4474d4f8046020c4b44d4b911e24026a3c26905bd350e1fa839285570c5c437802d03ba03f41554d3b8aca18d2699c165125534c68ca82149a5f237409042d785ae0c140b08fc292d323844b44d21803a0dda31ac8ed0c6932f601c8cbc8caf195c2bf43698cae0da249fc93f199928fe51f8e5098a7067c629830898531b146144d13860a0c2413482e698a70a046294d119d823a741be8ef68683156c20d86a90681337e974848e96cf117c5d348f98c0636fa11ac235165223e2508c8f7051d24a62cf85c4828319440a0427384e60c0243fcb67055e0ad45ba40e1a306038443f8a1081c324a48bf40db81c2036a667ce9f20623512662c43f0dad2fb637286db17d9036e06d88dd0c7d1a6e17386970d35330e2098d74996709a41824b9f8cb6221246fc8df173d0b4e16988f8991738dc3358e9e990732cc1d78c8a98f7320c1d78c7a9963159458a42378b5608da656c69d21e9329e482869e96fb06645be4c998de6241a0b1c16303ba03e41734b29803a2ca211bc2d5046d31d64778d0298a70b9c1824c4789820dd2610c7070d012efe45a8bbe9803107448849a7922210847ed4977935e25dc15789a69747167c5cfc6970a992db660084929437286c5d1436986d215fa222cb6d088a2e7a608c1ed12e5128626a84a08d371a6c2a64c079df619ac77b4bff881610846884bd191de2f364738d02979732fc6628409198524a649482b316d119660ce85150401104e20b841908263ac232ac6590caa15325d9c69902ca12da5cbc54304fd2df67af80a7028223c22d4c5a90dad2dee23892948bef208c2fb4b718e0e0a3a5b7ccfb19e20df46854b4d8b461532594c0230281204e2b9881285a70b4c0ee44458566285202dc05b08892c5648285be94d729ac58a8e870cda39fa58ac66b0ce23a024f7cb29055e27ba4afc03512bd2bfe7338e7706fa39ba55cc1490f660b92555ce051c1129b69238cda94d738cc71886691c5d299e33585531a61298648285c494833d1c7d0443180f210c411a4a1b94362dc2506c6cb0d861a020c7c19b031e07724b5c5290b1925a60a081dc92cf15942e24963842a420c29049618ae6257e2aa8c5292bb23c4053495b98ba1a142b2888c81cb03d401640dd81ca03740ee49598612484c147411982321d324abcb4d154925562e3844e92a7059425a411980621c8c389811892a303e40a04949a2d6083a4a3cb6f141a29024a2c6af0d5a3bea4a1c6f50921025e0198c470066025a4a0d33d08f5) (ReplayFast.packedGroup 6 0x9de13b893c96af002c62a4b558152010c67c4a6f932225f44c2899d1336367c4b749c79a460b746008d2892db25b44e344cf94de133c5ea4a778ce2444a471c3fd1a391ac636d86b089af02dc85244cf94de29dc26b8bee878707c41e1432791c60c9c2678b5d16ca136c5aa44cf899e2d442688b56899f133c26a8b60864f0c9c5ae4ff5911a48a2610d1cb05252cf62ab91a90b1d0c9e5b08b3d064e2d022e0c5c118412e8e5d192c89e133fd478450899e8e42227cbc5e5078d3a3e15a8e8e8caf178c32b4bed8a0e2fb2118c6f12251030e06182308b4f04e47cb424b8b4e092a072c20d01c92d361058b4c8827104c9f34a0b8d32282a44ec4f9113930863298c208687105c1a1434187760d02597c5cb0b9a20224f7c9ef165d247626c8b02810f073c0eb808684e309c448e4949806625228d2ce670e1636628cac07921ad13be27782ac9ceb402c36b40a5814a39d2721cf151c8546260fc8890a30b024c4c84ce593a2407c4ef4c17982e40c266bccd71a7e331a125c24b24d124ae4958ce51105460e9688e88923319ac48c517f967245be8b78e56a2fb2a94882d2cb259a2e8e33686711df10b965d182e49917322c74d50fd890e4f4a0edc1db0daa1d5a6abc3650bc60f52223cd57088d05e60bc900f806200dc66641799a3600cc66040a582f202926d6cd1b1b6a10346df4da99dd23bbc2028ede9aef3d746a84a73802e487a401cd77100636b42a98da8895f10e421b84ae947b155487e4a2f91460f6a4d3ca73154909de18a827688e728f42398475145d16c62d88b33134d3fc60fc81a69edb180c592457b8af6458a592cb25042123ce47981a69e47072c7a44f0980de31a4449417982f205ec66048bd8d7a403a284c8bd0a11352e08f8d4a9e071b8c2f946778dca19da2e3c8ef0b8d3ad62898f228997062c31744c5a20a13142654eb1886a0fd2756c1d10396069a751c07f18452fb65f686df0dd22fc2451c0c51145365e01a8d969d0b0f6c06288829d033a8c47b465786d6195a662c1751839062e0cb818b03b9171e7eb84a5198a0cc2043c0870b8d39b62b08b2504250c76176831c9cd33a6c77184091df10ca6194832f1d2936762ba883e94e7115c23889fc8c2f29cc30b46798cf2480a6bbc8030ac2155c75a49c1819e4512198c8ef1a2902ae055833090cb36743858e6a815702ac432841b1aed219605589c11d5920b641692d489974414265886494e729cc20784111cd929ce740841b1cd10b86635861b05c10cc678483311d620ff478146179cfa3a1420a8e6a85c30b8416f8617244d131643284c509ba29ca48ec26f12391fb618887ec905b20b42f84ea59fe23682750c035199924ae2d0892a9aef10147504923924645526b4c88309da0eda5facc23076d196e09f865b095e2fd267cc19312b933ce7b685b885bb35dc7528d6908123532040c08105b91c962d582db0e4a23da410c59710412ffe34c84b897972f2c5ff8cf319f145be71b84091c9945ae8d584b8a2a70cec8b7490d860a0a04656407d80fa2432812cc6f0e1630ba472c8e520490b4e93482d2a2a332b42c4904c8c4b189456c51298ca24882892d0fb14953486277823c937f2b2455f89bb85da2b9a4d5c3a51a4112ce4df89b7135626944dc84b3137544762479117a5d24e4a5cecb83055e2e7288acd371539443621b8902a217064427a510786ca0dac2454b7d9ad617f2053c0a9014e00745be4b7f93ca4a3456b4a3197322dfc1578a30a1f7270c1578a46971b2e344b74b9393aa2abe56582af155d22ee45d8b92a1eb2b5c80f8b1a956b2ad44ef504b85b6412a863c25d00de43166b5935a901f3e6c40780d6956b2b441578ab4971b2e344c450bba502274a85cce671ce20ec473c50b1a5d2122a822c5991041286e36f8a1a86bb068482241b7836e0d72853c4d51181427e4c4901f132d426603f83aca127096c9c94f6d9eda0d12848c98913360ad44b74ce580fe0772670cce1077a0efc7304ce199ca0eec670508d9496024c4c45089a1d631ac9775071a5d2123216cc95105b141be90489d892f3078c4bc506b9c6e419e3858d889b1f38f43858d8ea0b323bc1f8505585164694149505380260dd2828ce471caa0ed472842bd93a62b7c22c8adc84870af41218212a09716ac34f444388862f3281ec1a1015140ee2b491589e0316647bf423184620932324c6491e0112be25781dc8cab195415650318bce40c202dc2a900b60a9a818c0cb0499409683e854c97572eac5d4462f80264d52314c91522a9037694285b101e603c406e90448a4b18bc2928628a02f16fc609501180f2402e12492bca00f220439d50038ca231725b3c6f72389116e5b3845a947f28fc71b4fff91020f52498c2e105c608b44984cc3877e328a5b3c37916cd1d463a88e008827330c2094e179c2e38541be8e208b7f150c2df4fc59f8a0dd27f8c3811b753fb66da840b1a353fae36f915e9a47348c8254cff8aae30062ba9184876f300467f83b69fd315d410d4a719d321c2c6dc44cb899629c227fc4ff1ac137066e086091b093f966d883b91b7923e647c8d829e1f15847874fe38dfe0d725dfcdb5081236fa515ce1b0bf922d65df88b5178e116451541d583aa069a7efcb09159e0bc45294fc59f8a225a60bcc171e8933fe1de8cfe9d9b073c7664191833a)) (q (ReplayFast.packedGroup 6 0x329a117c78f0e5240da104c02114aa082452e8a5302a2290c7478a4b04b6296c2e88fd0841308bc4be92a5149a097452d86f10042295405d8a0d0d0223ac523853f041229449ef93708a7f0964892422f845e121c342422f82a2290c05a81e9004229545298459026608bc84a9308845f294c0a88a430042295405a81e9019e1bc422c81330176035c38c8729029604149268a0d233a23ac87d8a4b1f7e29cc17c8a1082a702d42e8875482a3008452a824f149605447478a5282a314fc52e84870e56093c52581eb00422954099889505f61a147d4864f148e20949f4870714a6297c22c86e102a21d6c82b8727045e0ba43b681530a052096529924d0246116469e475b94be292c524830505da38ba395c53f049e292c15a90fb14ba19e632982fa8a7f09441278a4b063202ec29f82b521f6297452286530de2369436b84ef04d216ac8fc823a8a7f008452a8a4d08c609444be824f149604cc98487290f1e14341298a5a84ab008452a845914a500860108a5d0176120c32886f1023607347e986d68043095452d86f500422934240910f12fa008452684811f5a292c37382b501760a7c29f8a50853f12041b18fb71e460f6a12ac29f148e191c12a8a4b056a480c3c7883d14be2dec529429f84aa292c15a81eb004229342408ff314a2297c52782578b9e0a7a12ac021268e2932010c02104aa25f418f8a4b24261744904425588f2097452d85870ba2290c12b82551495095e15a86788043095c4be825d14b6161c010425783d20c7c52592e9148e3d343ad8a5b0e56095c79087639e3a290a18fc1e908f21b9c15a9315204102ee18f8a4d017629743b18a5b04ba176c4be8a51138607a47cd87190e521f6c3ad923f148e4ba452a4763938620944be80bb14ba172418f8a4d0ec620ac38e81e90eaa3e6c05a921e904b02ec52e831f149a161c2e489c30043096452581eb056a00821e6cbff09e50d5605b8f9b06aa1c5a05dc9c31112178452185df14a202ec1e68a5b248e296418f8a4d0b922092444c9c3079a296c9238a59063e29342e488a70bca178c5218a51017620961188eb314aa114452f813306aa1b7441288890be5229e1e692451386296c44a870714be493409190171ac222262d98a4e879b491c52c831f149a172412e85db0bba25f45288a43016e270c0f48f9b0e2e1efc44483cd14aa0d4c24188350392046a3e2cb0114a50c7e36389c312764924529831f12fa443c240922f14a90c7e18f8a5b2492270c49d921514a2172405b87c514aa12044d48fad06a6292c45383cc8f8b270c49d9249063e48d452d45d7816e07a415a8a190897214c3c9871d0f8a483c06a431f94a609744e1893b0bae492436884712496293c054831f14be188c52b8a550902494c77781c912ce112c25193a094af3a3c90d431f94ae270c49d924b0976492423885dd14860c4490a8a5109fa172452f86db0c461a3418f8a4b03fe494c52a864507c245d218fca5f04ba25f40f485dd0bae1b3418d82b522f20c7c32382e905da38c45238a4904d247c2925d249138624ec363884d0a2e292c2408e8f14a9492652e86d113860bec49d5215a44e485249dc93b14b1485690a8a59248f270c49dc93b14a548564e185db14b6295490a923514b948be747922ea46b17245298e8f1fa148562ed85e72429489e1b189a89fa3191427d86e31496213425d8a53148a3efc17482f914be2924311868f22363f4249dc46b1276296c12e85db12fa29447f58a5e927711ac913897d127648c62358a529277141c36686d104b2292c773901f05d243ec52289b31276297a917c2591495489e374930710023c849108a430bce457c528522183da3c7290fca430bce294290dc25b149526a636386d1090226a290ad2a52756097a909c25b14b548261278a429a5b11dc0f68d2d0299480634183daa0ff3e147274e75a18639d238ac0350e2a41fa65eccbf1979475e8e88ad2964b158459251d184ba4e5455b49558ca22552558cab1211629ea8e7d24b13bd2cde1578b36815b02b484551cb9d3a3a341da8e98a3530eeca0748e791ce4ee2762c4e92221379e1ea83db03ae24aa491c281024d245648a89228af315e46f38ec495773d3455d417d83c6024c0be42dfa78a0b7c549512993aa11d457742398b5608e2764cee507623b22889c5d11f95412e622915b05c9027604e8d0aa053106451c4f0f91b21aee35d9294813b36ec04e8ef69dcf296472f8a4a9c0b4a5c5694df988722f325afc61520961b5a55ecabd15ad15e62b985791bf1087e2ba821e96a32d7c5b085b316a10fee1fd84111dcd21961db88649a87350c1474375912e0dd26b4d2df1b4113b62768d691d5d027604e8ece9ba30fd41474d1d9a7238dc2058e4c99634c845534b019962134c2688a5e94e35044538494f96122b3c580894f14a533e6924829299632c6c26f8a5898ab4a0c9038880869f15a41a742e582920b92608cb170b0e2c6230ccfd91529140e281861898033e8454c4befa03e292a255c4ab1c092f5636586c319612e5e1668b9724ad2c3e50a8dcd0ab2373a50ac5570aa615446e846198c32153249ec213161e3c3a0f9c1f3127926c60f98a1503d226c24bcc1e112f128560f9893d14292d9636f851081a306fc0684b5d94b22c6c1778ac2938f40a47eb48039006271a49ec1f11821) (ReplayFast.packedGroup 6 0x14ec0eb85410caa0e141b5857d03b63d1429e8a73004e116c2f183d506d61d5c29e91071a063f4c9bc8c09184d009e1a9811b0de228ac22886d70d021474345861d097618f40138fbf26160ba41858af50dba2bc2185c3830fb62754878830b177610cc5bb4383909e1acc57a430ba1e21ca43ed830b14d210cc532430b92ea4b5a013c0270f2e0c2c1c18a1d17162dcc5d381e90fb90c2e4d6899f137226944de830b0e311e5e3cb86eb0dc22f4a3cbcb950dba2e621c1c383172a2cb45c88b6906221c621c1c30b070628b451489eb140e1c6627d864b0ba21f7c8244383a1e2411c5bc8b270f2e1c6439487b10fb60e0c8404027971e2ddc5e089b7004e289a1c2cf4514a2178c3ab80c507aa0dac39d8d570a7614c41a9834b1ee617147d0838504b6280c4c6833f95962a0c19f8aee870b26345798ad915de2bc40f8838494af36247e38e3694ab434c1494a2b8dea28aa528c5e30e761d5c7a281cb14a2147c529cfad04bd29462f183d506d6355c2474a4f851e06148aa41b3877201b47d181b30b2e0ee428884cd205d293602b825d12f5292e01e93489493176c4744a4787723b3a522c97b18f2014c02a818e814b02940104a4383a2072c0d449118c1e37e2367c6cf1c86398a367c6cf1cb2102471e46cf9e2a101471c439589a213547e341d38112290c488839503a64504367831318a60c54632828b1525290e488919d0d9207345218f49071a4182521c9110d9228641c68b6c943307643698c93144643cc1c4844c922328440e680652266286464989110a3e48b250cca1100ca44cc2f58379225a0e2c9a58c2d185e31bc62f90250e8e1c0481e8c83125e31ea508c04301c632ba263c04326ad12f625e84c7163504d654b8a9b13062a445518135153d08be11793d084970f5412583d69387022406949a99a9634ba16cc149046a01f449a82d9278925f6019918c929f00cc700493b85262a92116c863045a09a436886cd24ed245e2a6887d018501f6594807c91c718048dd48cb9f461d3438987451e7600cc2cb806d073a026c24a91a28b3b259c646859d114e46822ddc55d006616ec3a48212918f0a2c02181a12029229e2b28929085d0f3694483cd0dea3d240e6825d1d6608c45398c74879b1bd49088f49038e1a146198c8d04ba01bc2b293650799225690884f2911347d41bd48679d0a31da431c023002a08b448d48358ad246d2415c17500410d0e0758342904b068442647e58082015c1c480668f8b159c895476d952a38d44e547638aae232c8f4475da1563052388c0df122d16ee035875d0e22207c8a3809b05de16ea3adc5510b1a418c7b7475584ba475a395d1f923791c768b987ae8e37276455282b516811c16076840b1bed1afe451902681ab0354a0989b08bbb15746b945d786960d3429890528b7b37e40ee45a794e642ba29fd08f0d7d1446019916d1eed130e56d8ac91316130c57144e18b9e175a234d18515d50cbe92a86710cda373a14fcd03015509567188a6a845f08bc20b88e2845f368c2008d1884130cbc46341c1a44e0a7a0dec48705f64fa444641518bba4a7a0a0c8eb028102fe0a880bf06f24a24719929108a21bc4328811b26d21f940e481cd106a06f436b84a509e506f61bc90cc82a302fc0108379251238cc37892910ca2114470c815108de25bc0de85db0a3e072c0e693350fca4dd436b84ad09e506f64f2809303c62784639870513a2093c4e44151817e0de49448e332522008422889d903c2008470c899101261bc432881510b4e06f42ed851f039607343f289030ead06f65848093160a31cc3828acf0377093c543415189e647344a740bf86f24a242348e328043270c0108a5903da297c36f815114b607044be81bb037a48ec1178807049e1e5452580bf23a506ee0108a590376292c87d87c51e6106ee0dd8a4d041229740108a590de6241c52a845f049e08be0108a5903da054452d81c112fa48ec4008f212442290a104c02114b2054452d81c112fa45dc40387951432292c4008f2103da093c3b141c18376019452641bd804248c452c41bb948a008452c8a5f0dbe054452d8863100e1e540dd8a4b037a480a0ddc259037506f60108a5914be11d45258ee721f60ba4176872a8377008452c8a5f0dbe218c403879510023c8423a81ed12fa1d8c12780bb14963b9c87d80bf89c20ba43958e3081771b7c2de80bb017d05460a88a5d037629540108a5914be1b7c0f68869149a218c4008f2104ba06f44be41bb8042296422f81bb04b62fba0ddca450042296422f8a5f0dbe07b428888070f2a06ea0dec2530ec506ee12e897d14be008452c81ed04b6292c3aa90fa82a3096c52582b50042296423b901e828b20040df871a817706fc0dd81c10289008605d897d04b2008205dc0212426054452180b503d2035c38e882b14be17545274021949606f40108a550412187429f8a5d017625f411788670dc2297a117c02114aa292c12a81bd03d608ba0dec02114aa082430e853f14ba02ec4be81eb02a2290c87d8a4514be06f43aac6e106421384174872b8fa6292229fc1eb08ca191415a91788177008452a92a5149a29145298151148602ec29f90fb0ca604ec1ec8a5103d61f5a1ecc6f111d60c5c95283d920564dc42548fc50fa60b446d2453fa54a29340108a5508c6097452d86eb03d6))))) (q (q (q (ReplayFast.packedGroup 6 0xecc1cc87b5208518ae2af862a877b301464b83bd18e100ae1be802b17233de48b447cf8ac21f3a5bbcb770b852e3e6078c1e9703247c6184b7986fa45a25bbd0a3186231c42f58c5b007632ac64f8553162a15d461b4b738ab62fda1cbc3b1072d1eee27e839b87364d443dd4b6d87e2340c2748c6896d7237c82f814a96d322d44348f8496bf0b646ee4b55a40a2a8a280c6a9082214025a0cd87077e364a59fd05515252cde8c083f0965b037477b4b27a1ca097a58ac66b1a6124ae757892b076d2c0655982af13b128de5c08a36958f4ba40e94abd8902443a554c55d205a084a49ec215127917962f2824c952313bc12f42d999a60efc6f941cd839a0b62488c1cd122129260e68a48935307344d44a77839a34ba03ec1cd00f929a60e68d4e948b07345224711839a1c422cec1cd0b3929960e68e7494c307346f34375839a0dd2473c1cd11cd297e0e68df894bb07345af4a5b839a34ea11ac1cd0469029e0e680a69257073449544af839a12ba479c1cd11e50cc60e68330899707342654a59839a3ad232dc1cd0cb5171e0e685c694a30734885418b839a062a523c1cd1d011c960e68724945b073482c418f839a063a4aec1cd12b915060e68540888707342214a2b839a31d2514c1cd1f4d06460e68190944f073458a4a1d839a2f5250cc1cd179916960e685a4940f07347934965839a259231ac1cd0c6925a60e6896893830734623418d839a06324dec1cd14c1182e0e6860a912f073444b477d839a1df2217c1cd085d24160e68904920707344814901839a240247fc1cd11fd23de0e688f6935f07349a048f1839a23c2477c1cd11dd23b60e688ec8a0b073428248e9839a23a230ac1cd0c2906560e6819490f7073443d48e1839a238246ec1cd11b91b5e0e686d683bb07340ee497f839a2f422dec1cd0b7913060e681871c3e064c260497792ee26ba4b6c9e30b0e278246fc1e901ad112e0f5909c816f07bc2e780b708961432453cc6b215a222e0108785958e2af23c1c6cb11bd1b560e68c5d114e48a2369c5571b391b260918d40896f2cdc59f447388e62eaa089c0e90225040e08184b725f1148e20a84171ac5083e44793b0822705b408940038f061e1c3ac874b0422083c2918003045519de01b8784849746a476883af1de5060e8728589049503460f181830e6a1cdc3948f2101a2052a29fc1e920264c22234c469004114761978dcb1b19074e0e98b6b13b1074e5ce8a38839b073485a81d289131fc43a588230cd6107c1c2c6a90a490c663a5882311c50c5e859888a839b074c1c681cd0d921b4c89b8a18839b1b240e981cd071a3d2218ac38512fe25b2189c6470ced0b4e2ad853f1edd076602b90d283a732740e98c5883ab10d424441d383aa31bc0ec81cd0632074c28e82d3185e00d461a85750aaa0c5418b8313042a1d1c3808c3f00d64e4c32f858b060a17ac0b689c1226514766178c6f0daa074c01a8c350aea330c53b8c9303aa1c2c7e3837906fa26f4143851d140e122a28ec6d503aa31bc0e98cc30e1626f41438fc706fa0de418b831301c218c411886c9039a307463f851d0816458c1b88c8f233e009a503cc1d18fe102c21a8c8e937b0c5c189919d01c126e62aa90be8dab0c4c0ea8315060107564dc914f18b226e436a86c9039a0c5c36981d3011226f49d7919d0c223c640ea8c65198a00824f5c1eb222526f661a8315062e319461f8c4b052e0b0455449b983a631946518c6f077e0c5418991fa83a7074c601411181d60442111c60f2261074e0e98222936f10d48d549ad886a26b24d8c45d17c518ae1a3879b0e021e7c411862b0a522eda4d6cf8b00464db24d2c1f7034d267e67881751ccd25e667483b91ce125d64268492919b0cac46649738ae60dfc2c746898d12248e0208f2a8d13342c1e080dd1df225cc6af80471d7e3bc47fe92f11db20e1c6dd8ee31dd618041ff89230e8a1d2c3e488231eae1a2473b49238ab23dda344c1a31246003c3448c3a92e70f0406e897512e636ec2ac87cf105125d6778852f1dc525ce85a8ebf070e3baa297ced90f4a005400b852e926315745fe491380fe228c1d540dd92263b3c1d880dd1d35085e141904081bb037495c8eea81bb24c47898ef91b76418406e8d5f083200dc2288065042e305473b42179df2085c355874b1046441429240dd8342327406e49319d9e0ed4778492f8d56149248ec6c302c91f3e3a588230e9a00dc30087cf11c5245e12e90f69227291c68540db83a6036a012c025122d06ce2ae81b2921b156ca1048e58aaa24ba0b1c31502c522760e98b548a831b0c2a044438392110a3efc0651ed5077e26881de8fbb0ce465e41f39362141c0f947b183ce25e2061c5e10185028e02180a30f2f064c0e989128e770ce46bb4271841a09c22d8d36f0b611c968868c748e332434184468b8ab633ca32ac14911c918f636f889c8afb15847b645418d9a1c92221c1d70885116e0a48930886707447ee41df83da11ac0ef4145828a41921c2c1e103c607944b943838d0a45f2169c5a3229e0b4a1b6c1f503590dae0108b01123a2c220edc567187103560f8905b01a9009e2f183d5004e15f40ed8531188a24a43be430b861636ec2aa8da08617155c2b18e9a804f178c1ea836d0e76355c4bd8d570a62178c39d83d506da1d5c0e5834b1f42) (q (ReplayFast.packedGroup 6 0x2f40e78077014502f6039802b0c1e345414d84f703ba11046078c85081e2c0a050c0f700862ccc7ed81870326028405e813d03b90a8e64f8c31070213ec27b8c9107fa3b6c3cf87e708f619c462d429b86b60a6c039802b18e2324415185330aca329464f8c3106fa2de43d486ff0f6e1e641cb91e519120eec8b38c9685470d6c6388bab05461bfc408802b053632441ad8c71193e15cc5db865f22b10a8e1ad82a318e10a6e14d834c86b700ac789807285370d84201840b07320d6c14d4399983e01cc0158c4d192e0a14788436189fa13e427d835b26720a6c1f383e5001603a429483610f5e1d3c60f802b215e0a1462f8c2a86b71f2c3d382a396f2327a0bdc40b267105de328867d1206113a039c02b02ee307c0398c4d01df03d414290ae80e730140778ca5073603bc652802b02ee307c0398c050e4232443b8829a81df05ec0778c9082f701cc2538c9e81df05dc0158c1f230e31341a684f909f603bc30483ed0fa21d3c62f8c3080e705dc60f834d067200ac27c84fb077a01cc65282a302f6319c143835b1862324448f87990f920f942ff8c1282f70a8c64b834d06720ef460284f909ee05ec3dd84e486b7183c1ad42a380e6329464b8177183e0d3401584031922183c151835b850e304a151cc67192e30140bd834d080632442078c9502ee307c015860f2262320419c83bd175630c41a68c0509fa13ec2b191e50e2a1e64004835a80e7325c1a68177183e00ac151840f08063254648860f226232040398c9e85470d3419c8c97077a05dc60f8c05005613e427b88590f3e1fd427282a302da34d46334177980a0d3401a84f909ee05dc65283bf0732325c20e883119710e661a68177194a156c015841f1922183c60284fd09f2327c0398c8109c6325420b8381073232249dc919f09463cf41b18bae89c705dc6528c9f00e63204015841f192230141a683bf0ab6183c27d84f7136e10d407f919f1076322442f8bc706f2144c28a89c080e730141a6803506fa01ca0bbcc9f083e32441a68339180a13e427b8555094e0ef464b841d02ee1e747d744a7869a15540158565180a45642538c8910be0de41c0837d192a320433e8057086a20ec1ba44a78b42477c01193b8883f30141a6802b08164ce43e6879f10b232945c083b3188632221a6c02b069a0de489e8c7087df10bc8d0434d869231c460f8c9f18620d343a287f0869b00ac37f916901b232021a4c02b1ff231c2151c4f909ee05ec35784e6853718240778ed483870e042aa8346823301540298796805704646558c05053600ac0e18c91054631c42108b8e854732ac01582a30692307a151c41905450d2608c8c0500560a6c65581c3181e32420e1c40d1466307a015c119180a32ac0158c71038632449a187cb0f4e01141a68379193e45a43da41c385360464602802b18e2011427e84f909f613dc29787a5069a14e40e18bdb17ca2f841f786be838700ac638829b023230140228c9f069a32ac27e84fb03862f5c240867f17ba32520e1cf43008a0d340e08b371a062db425380fb03fa1412015c29b195600ac65285590232301427c8c3100761a5c648841f06921e6479d83970386322220fc69719220ec464484a322ce150c7eb8c1f25da0de420f84e3076232248b3854322ad107e1d88c8922ce14ec2518fa50eee0304981818f083d1a5e01d89312685138e0b681a1034a307c63386ab0d2e313460d8bc50762322220fc3b125ce322214dccab0056329464b841f053631c41dd84e30f771fd43cf8b808537325c20f8cab02323014022834d193e0a8c14d87b58712320220fccab0836104463882a3a57232520dcc19f256904660158cab194a06e464b8c3107820a8c60f841f02ee046441442a38546324435487f6837332ac0158ca5054632444a08c9518621ed463883bf0372307c07b87bb19123e2c21a8c8117561c2a3dac2a3192214bc3dd8c8883730a8c6488941192a156404484f909f613dc19c83bf1eba10843da87990f3e128c60d86ff0eca208c5ef8bd917ca313421a81c123e644846408baf037228d24a0cc31128231c420a80350ab20efc1a493510f4525061518c910a5e0e6e1cd8c8885470a8c63892b9192a0ffc9a187718fa21d3c7d18c30873713f41cd8c30854700d44d141c389462ef20dcc2b308f206e40e189410ee20a8a4d1c3bf2009250627e84fb13451fde1e084f909ee4d140b687f6853713ec27b837f0cd225048b4407397222dca015ccab16ee0a6c039802b18e11f8e25385bc805730141bc855f10be00ac644407385360e3464a8567053632ac0ed8c89172a01cc3368c5a80e70de427d84f708f61f8c79d8073184a31025cac419210e307a2e3c8ef06623f5c21b84a50dad0a6e81c8c71053632ac2af8b9d0732106c64b8b95183e0a6c5ce8cab0abe0e64204885f173232442e38ba70b7e44c25d5c37d193d171e2fd85f90b8e2e9e64f837d19012e765bb8c0497330a6c81c8b77195630146388c950abe10541cc429b853632225cad03905362ddc3da8caa90631e7c0bb936a8f6b30146448c710abe10841cc429b96ee32ac602802b207231c2015cc9f0f6a325c6468c31005610842048c1f05363242015c03500563204418874b042920c627d84f70f9a1f9c9a18c91135a3254334838108f51ed601a88310f461d3c10a8c308733) (ReplayFast.packedGroup 6 0x3e2227bd3350b8512f625e88bf16050fee1fd8ee107fe3bd2022c0452691139e05a80d72012422a272ccc11a8a0efc6b044e38aba1442263c3791a7d130616d823a894f17e42fd8a5a891b048c6b14233991a18da0b3c88b1c62059c94c854d046641f2240cafb13ae0ad4566447d83de07a44e8447b8dda286a227cef30d563bd2220c9ef13ce27a21aac13303d20d5220fc57516290a763ab80c905390546922856502a1101631790d288071a1451c43f98cd200dc41490850e9614a44118c5087e310148d943ed8c220a149dd405580a6015426543e5962e397c56943e38dae1a6451440779336261403b8996877b0eec6dc439b851e0bf447b43999c6243ac5494397a3f200f44bd87ad0ff22382125c24b23950d865058ca886b72824454434d8c220a0c31d40d5816a03521a4ce7d1d5237147838efd1c52383c2aa862c865709740378878864f4dc45934019847e006443e402b80561fb2152c02b1f9d0a8e0159096853700ac79f427b8056408a100c02b2235073e015873e838b00ac0e2419d80561c220bdc02b0e790586015880c82af00ac40541419c66241c455413d871a4bc207dc05521a5036e56c91291b6502f6228868521e502869198308813f09740ed85a1017a0e3c02b809f266a259c5258c3300de096c03180a1074e0ddc06d80fb095a10fc3be40fba0f6254a06dc685027e2d0c05581d3028241fa050c1db0b420e3c4b38685149630cc64682e907a20d8c050888301b60c141008a1921950286011829f0141036e17480a3032a288c7438e4f1786350c45940bd813e097452585f900de0e2c43380bd02c2036c1b383a307b6072c0d4801b1c3e432c45b40db8b4209742fc83ab14960e2c43380bd013e3a8c12d8023003a005406d81db191a259c03785fb027a07240ab872501f5055e011801d002a1c944e68952827b05841bc825d00de06a409e88690cb612bc0a080e10d9e2c446c74141a72628fa09ecd1501f7254c506848c81b73c2c37a932501b502f612e838b1e16027c2d085f900de096c05e81cb04020f6c37a80db81b60e9a05ec05f0b42018c699830507163c2c64680bd195a432c08089130b79027e2d0825d00de472407d813d07163c2c04f825b00c60c241828d130cb20b9c1378ed7122629a424084f4813f17e409e838b033a02f425191dd0346114407d84bb04ba076c2d0896706f217ec12d814102ae0bf41478a47015e073c4bb81cf04ba292c0bd809f19ad073e12e8a4b013e2f2a0bdc25b04ba292c0bd809f179628dc5cd417b813e3a2a0abc2e902ae18644ff41579a6e3e4a0a0c8eb1e3d04f607d81db186632342fc813d033a147c27584a3034616844b38393071e1a1412d8063033a147c12e85a112ce01bc2fd877d02821c6c9168e4e828306740d185a105fa0a3c0a082a504d6244c0c841418cba291c1b18ea2827b168412e896703b61a1407d8a4b06f213cc27a84a31f5a094c2c487191d4e0e4c0e9846919ad03ee2d085f90d8612a41f4909907b60e2c44a84ea81b721348ee85170902359c18240bd94c231da051ced722c502865118e871785027e12e8a4b1e16027c2d080a11b76027c2f585fb0bf20c2c6bc8d811b5e1f846d0820500a201ac19588e5006a204440b86ff0dfa1e847ad80e9068e259c2158a2b177d028612e8a4b1e160c2c0198203013e01bc7bb87450e9a1d1c37f8f290f421c040508e091d7e3a6c12d85fb0bf201ac1958df11ca6014496886fd052a0a5c0748e210c2a09ec13f80a306f247e46118883145e055c34e803f1e364c045c6873b014f024c01040a381d234fc7ad83e3085628ac77140a1861616842f591e30b1a497c58a89672485027e2f5809f1dee36f49128ec11d3a085484188e4813f0c2c04f8dbb23fe1f846d091e312bd027e7bb87470e02027c6e98e091556469a04fcf770e8e1c043a4881f0e8a3ca43ac8033040601ac2cc91471ede0afc5f393c1077e2d7c8f1858d1d12014496888cd06561bf414a82970bfe03a413f8e1680ef25bc4ce8647056607b4630899080e7016412e806f00ee31747e9895b1d66193432786510b4202a47af809f07f20284851807327a64aa44448d75184d028603b8c5d0ca2193412e806f12b63d7c02c8fd30b4202a404f83f927a6302204fc16122d501de02c85650dde19ec4de4059a14617e4377825d04a6438402c861501523d7c3408a0d0ca63f5413d4059941a094c87085f904b61bbc12e877d00b201ce99d8f7280b33d7c43080a90ca2193447585af00de3e0c3428451007a3dcc44791f924ce0b9c24383f10282029c604889d05160c9a015c059192a01cc01e8c9f069a0a6c0158c8118620e2c02b8077183e1fc43a287c902f6324421a89b706e203ec07f89af00cd01de03990d31fb6131c04f80da80b3016464f807700b20d3420b803909f613dc1c0847d038501de0a38c5a80b3307c1a48451053601cc01582a30c1e307c0218d1500b201dc05088f101461104631819f16650286039802b0c1e3454050806f01ee010c016919b00ee303c599851b09821b1493c40a380e600ac3078d1500860a6c27e807b00f21b044788441181e31246428c3d18fa0ebc42b407783f22cca02cc0730086016403b819316650166039802b0c1e3454050806f01ee010c14d8075005a0164640407780e600ac3078d150142))) (q (q (ReplayFast.packedGroup 6 0x2c749f88ab6823f2c7c36f81f10a0e12ec57884f509d6302c28787ff10021f5479089e108d6197458e833d0c462adc55182ff08a64c2c56286c50d861a3c853811f134a022432d8508823f11ac0f880cf00de041408f8429084e0efc1ef905d097222141d18af88cbb4c44551465b816a093c5454659814e2bc2309c34915310b7616e8d231c0234a2304c0a9076d175e9cf8af28b372c142bfcb090b662baa119c5c300e608ca2a5c72f037e227a29fc53b13550fee1fd8da888bb117487f8fe113610f5e1eb847b874613aa222c2ad2725110612e806f0dde01cc5be40d5888211144b8847b01a9146e1c08e4e86830d04295859a89db2bc44c68ad91506054c57944e38cd636fa231c3b909c50d56231835485a70efc16944b78aba3dba259c6c30f05060e10288cc802b00540c140318fba00c21c3c6eb070d12be1c485d687ab075c1ea44438c26110a16fc2e905bd12964d488fe890b0ee4465444d84d20aa221bc07f14d10f8e257897e87b3075c48843d58392297a168c30905a20c121d6c5fb0bf223bc1fb83ad14550b46168828e878f16fc50e83ee875b129421b877c874b0974037842f1fe90db6476936486cb029c4cd4349814e260a19fc2f91f7d0b9e2d984db05c73d047e54247926606fc29f41fba06a0bc485087688363121c0e341958362096c0ca88a483eb0cfc30441b1a5721bd412d81ad032a370c6148f49039211340c441ad80824d4a0cac923032a0e343424195a572062e89e868483132b2c5798aed15d63a3c4ea40a5835e02920c1c02300f2246a0b3ce4f082e34e208cc03d232a470408c824682cb155428d4129a3063772092c6db0c462352079c4b713ed03c660c8cad075903464768c12818326744f28ae7163e2aec5904091812200ec0198cf081233a846d0408f811e33d40198da6811f00ec435401f825203040b3838d090e05e4017806500de0e2c0928091023a03c407a939b003e4f549ad84f51d5e03dc0798023090a1144082818300420f6c0e583d521ca01bc0fd8327078e0c941f1869b05d21b2c25a84c513aa12cc04780d0825303040b3838b00ca0e34017817900de049400f83d5012203d42e185a100ca01bc1e38707013e0a2a048c0c102ce0e2c032838d005e05e40378125003e0f5407a80f3004643940948a0d0122437c17385c304b6027c5498ce90066365a048c0c102ce01941c68983153216a4048803b19e104a60bc80c102ce0e2c032838d00de007c1ea84870cfa10bc9d988ed275215346099381025212a47578de10cb104a6032812307164394094869e803f05e4017806f024a03dc00f84870d9a176c2ef85e3248a479c383812303120f4c0b28fa1115e302432c41898d9a03c407b80f300460f5c0c584b523d9049632e812482cf1a14060805f00ca01bc1bc8179005e059c0c48123225e3eac09293d3111e4f347598fd30c164d6c0d68ff7032a12d406581fb0d0e06c42b48eaf116a22bc78641ada74a0b8c97d418982ce0304032806f27d21c1c341888d06ca15fa0b3c0c100be01940378179005e0e9476b80e5003603cc9d98e1f050e3f4c17183a51dae177c2a185330a76017c032806f06f206240b3843125f61bbc2fe81c726ca13d474984c510c906262ef854b074a16547d686f3049e0c949e281cb0eae0f6c1d0838909ea13b426288b5069103060bc802f031203040d6919b00cd06b60d680c921a506b603781d9240103060c48179005e4f6c060836d0cb63acc34280570eae0a1c0d680e714ed06b60a48e1f03ea0e8c27581ac831305e40178697018206241b6c12303ea23fa0c4c697018205e4017865b00ae4f7c1ec86810de2122c21e836d01ce1c440c48a7686db4b8c0c5836c87b3030433e86310c660a1c0a48881200e1694383937b220e07f41ec89a88cb7030432d86310c660a1c0a48f048d2f05e4017806f00ce29cc02b919b0cbb3154517465ba48a4dc232ccdb900663422327ce31061210c2018ccbf199200c468c463b8ae626e2239c4731c9d18de8e48a2921322ca40ee462d8ca6221a009c01d00261fe407187ad11c1186624a91608c2b2b4c12e89888c132bc412e898c891b49ec24644c18b5613022dec6e70dc62b4a2b8ccb1153910c622390b5071a39cc8518ce906f239dc6cc8571129e3762123c1491e9601e40c3819301ca00b4218824711b915e60a39028888f42d41c4838d00823cac3d2868514d614cc55285bd14d61a141bc814905164b8c07a85790c12439c8569211223e1b1c2238a2f17920e9c4bc8e788c131a1491645798af239fc59e8d9a8b7b1a14535893a86330c64414400b8eca3ca414b91c30016087a2b8ce2d0ce239da2b7c2831ed1156633592368a7315bc2b882a28a3f19ac315415d8076057228dc3810f5642f40e14517a5d6393a289c28f1549140e2958e6c82cf222c0b3850310ba24d49e2450594c61b2227ecfc911bd13de9158a8c870f1b9c3708bf081ff03fc93942e5a642395a0c6c18d033306644ae4255870e42d20ffc53122c5071e2e1851f03fe019402f80631b860e3c0fc81cb038e1bd427b82e525c60952172cc8d186601bc2b29365137a309417293752786222c1bb91171c590956342825489f70a4c12ac255154913de6e184f71f5a170c28f81f9060a027c0e593750bf21bd4619838f255213cc27cd04d087e) (ReplayFast.packedGroup 6 0x15bc4538afe80fb0564011802904b20a34378823101c6039c128805d00c242ac7d089d5060a01f43298da50d021b044698aff23122b04010826903c22d3c5918a9d0fae2d4a0acc259051a08c41bd80e301ce094402e80612156497c06f862d02b23e840798305041608d48058239094a10bc0c2430581c60c120acc02904b20a34030862d0de240ac118805d01ce037c1bd83e90756281c2558f4707520c5c2a3867b1202056427480a111162bfa18bca070956194c4b44305819e0b7e3f0830b155606d45b74291a32633ea014d0ab04ba038c08d825926e2497c1bd8379223a00a475788c91a2231549024029a6e20de41bd925f01be039c50b806104b24474922825d0236172422884bb11ce0a4401483d709162ad44aa914309922322014c37906f6497c06f80e7142e4dc436885e30bbe017412c911d046210cc38886c721ca0a449558637086e24044a8802909d22dc416f830915fd0a466d587e101c60de41bd925f142e4dc42f185df00c2096488e801f04261d34389825d02361b1c06785c10c5a01a41d184f302da0254902921c851b497c1bd83792239038697480e084fb0de4249837a810316ac0404261a35637420fdc4ed13a9077e0aa868f054905f672b91051c4e37d20b1c5750ae637a20acc7b302c625a20a6c56700ca0d2a099c88b1a8e38c2092c3fb03a5047e07a90e282372bc408f816d160a05644cc80a90cb2046c571833b216a33c208dc12502362c344f08b0502662b4c0a6845905f6121c32992191c9d05665518b0502662b4c08f89e102362c3422c81590eaa212c58f415995e22c14092814d254a2b8c19d8251163e04cc5698af1023e2c1426e89e1021a046c5868459206a07ec3c7878b02aa1f543bd8ac5084a098425c413382362c344f08133023e2c1408681e108b205340ac8b1f15e213747df82f9158a35b439a87290295056608f89e1160a04340b6812304b22664054865919810536578811f160a13740b68b17060a096458b8af1023e2c1426e89e1021a046c586845903c205b44cc86590a161ff440087331e423e740be412595e2047c58284dd13c204340f0811b161a04cc58e8e8f15a6049458b8bed1362378c3fe82b315461ccc55b8453158a35b458f4125963a2a8c4f08b0502362c34322811f021a11640f08133024a0534396884116f62c7a092c9e1160a046c5868e8f15a62bc408f84dd03c205b40ac8fbf13320ba417c8659163e0494562415993c20ad4148411f8042047c58e81590cba2b4a0accaf1163e0564582802103be2c7c08f8b1d13c22a8c1578ab703ca2b1417686e103d60c843c9878902362c3422c8fd9162e1bc468090ed1625079617e87d283bf27840f5802115e2046c5868133163e1b840f281df06462c5c3c787930f1a1f543c48833160a3bfc26d8317020a2a8c13e8ac505fa06ac589868d07c24c6c211849c84fb1a3c18e41df8c3a27840f5802102362c3409986e106461e3c3c987db0f12079458b81df160a3bfc25d84e9062e2c4c5518105081a127c19b8ac5051a2ada0f2caf109aa10a20efc11f163a00840fc8536823f046c58689e1023e077a0acc4db1609047e010811f03ca2c5a08fcb1f0dca27840f6811b161a2bc40998f5309aa201c3ca8f8d15462b4c17f811f156e0acc2138d2d0892117208fc9e115e23d4c40387951f1a2b4c08d8b0d08ca1ffc55187db247a0d4c3fd87eb09aa07b4099845326162b14363830d023e2c4c250903f02b22be41c8827d0339047e08d8b0d13c22bc47a987ff1546201c3ca8f8d15a64c2c36187db22120f7c8ed8b05023e196a182cad302362c344f0845f1c0a3f620efcad31d1e2c1208dc9e102362c5c0ef8b1d14760c12148c25915a5077e08d8291162e077c12c8ad307ca474458f813f15460cf456282ed21d22c121f2cb17124a2b8a0efc11b0522266458b8ae308ea077c58f86df15464c445699047060b4ba455b4291960a194408d8b1708d6241c36186f3163e2b4c1f2901f05d20bb415785088237077c08d81e58df24c2c551411b95a607ac58f8b0503ca0bb45518ac502362c7415a84710c4645e432382908237077c0fc8483023507960ef8b1f0dc207ac190878f0f1a20f441981e5060a137c58e86f11d8a2c4c6b2861d0cfd137e15a88d908e21aea182c1e5163e1b840f583210f1a20cc3c7883d08a2120c58e82b51e1d079658f84db15e1077e0108b1f03be2b4c70290350f261ce40f28ab7055e0c1458b8b05255e212c58e846f0de22b8c55e899909be008432c9258860b136421441e5963e00840ef8ad3206a1e34419878b0ef61e4c39c8e05160a079485b83090a09077e55181df163e00847df82e905f22b140aa8683156e0c143bf87390ed22c12341c02103be3efc17c8ac502aa2c7c34782e903c21a0c58e867f160a096430e8287021a1da453a899924c634e439882970d72093c3b0885515151a0e58f80211b3e2c120efcb1703be2c1232dc25913310c161308f6483bf008458f84d903c2077c235810d0ffe1ff439487331ada2b145518021021a07842298ab70262052a148d0b7156d07960108b1f09be2b4c3708e0503ca2b14182868f1ada0b24359810505222a8a130c26104d20b245624509956e2a8c4d98ac489730f7c1f09151162510a68bd8b0508d62782213d0c90ee626c219ec2b5055e)) (q (ReplayFast.packedGroup 6 0x157435588d102ea4cb499582f686fb01ac3af91e086eb180c0058bfa86a70a046a243499d123a6c0a89236867b245c4ea433792ae2eb218ec293051e0be48aa43179d76387476f87671bd90c562d1895b22b50c1684d83f5051509269f382491d3e10646a242df834a068414442b19682331a0dbc5d1036d0aae67d8ec107723ada14fc5d10dc617d214cc29f015603dc20942919f764c1a146cb091322046c57589d9049e2a1c05a84fd0ba909f6903801884ef1ef401042498a464f9a121c5751371086e5408ae113a6262c57380b503da3ee45b2420980ae0dd20d8ca5d206106560ca845121520654228838f00be386c5b48bc903624d6a0f0c5710919003e66a800f1c45015602a90d2839f035c79081ce82ef14cc2a185a11ffd054609a90e5040e4fcc10485db07b6168484c815100520de402990d31aa2078492f817723ba259c9268021196604345808ace82ef0dec0148379026a439410385db07b64fcc0eb8a7302ed082692f813521ca081c2ed83db03ae0784614935b088905461bc837b005204d48728a73040e176c1ed81d727e605440bbc8e90916124c0bb8a0c82a327541bc837b005204d487282070bb60f6c0298a7321a64fcc99986f50b421c944b389d90676333a099cc6b02662cfa09ac13504a604d40f081cd00520dec1bc925f02a247e486f900b14824d6c2fe80e11285054609a815103c200a418a8021039a082416f880f1e421e44565903515e908263f0802924be0c2c10887451e5208940f0806f014e0d2410483651ad6431c36a86531719082684682b102520cec23441518fc20de41bd802924be04d42f581cd02da08248ee91f907520894185809102a214447d08f370b3a0564921420982da0de41bd802924be1f840f081cd08a20894555830b00d645144a4821b041208d4869801d00aa2fd475742359d9a07cc4078f211002142c72e823d1569086e25d8f9523f22fd2104c2e904122b445508af7151207bc17e84e715862c6c7cc849a84130ba47ec8acd1fd62b5a09ac135040f0784014825e82a33b3c75b837d1d1904d63f08151047e07840e6802906f60de4124925f026a0c2c04882130e8a1d3479487a1046a3afc7448de523c6087410d8049052a0a5c8698e170a8247e41038f390e76490c2179392840f463c1e38184826b0dec92f815104921f8411f830b040e09f432f81351aa247a43a282091e52313c75f91e304360a5414b8e170a823e1c2178eb90632490a09ac02900de0dec228837921a600fc897801d0c5a255409a4207839a024418587e100520de410382430b4e3542121c1e123d21d145528f29046a3afc6f285870b062d14158821a846b313c6f8837d1bb908960e68b6e840f0734014837b06f2197c24186f114e642bc5158213041235443a28f29189e3a2467d8eb90816496c7e3816d0691054692f837902a20dec66f925f03c24e4a0a8c379005229cc1038d5102a2194c7cb84ef25d21b1c2f085c113962a6c4c18355153d081e03790d3007e014c48d85e508aa491438390ae82a31f8432f8379005229cc11f8037040e1bc43f0865f047e0734555830b0412084c3a287591e52313c75f8cfb23c63ec4112821b1a220afc14b815111ee385a103c7e103c20734014837b08a207cc555830b0412084c3a287470eb23ca43808c4f1d7e33ec8f18fb100d6162c55a82290b963e3a0f0c379005229cc10386f30cbe497c18d81cd03c21f84185809104261d2c3bc82b9052a082414b8e171712491413b42099be237748c98de483c3096c10386f3261600a41bc8a730cbe497c18d81cd06f61f8418580910426090c3a5877905720a541048d51046a19ec3198a2703c208e6086802083c33444103865f04261d1c38081cd03c2478c2bf858a846b1bcc340864d19f10826379930b00520de4202420780520dec1bc820721a601544ba4207849e096c1bc802914e635443f0925f039a08d492182092486497c18587e11aa247a43a5877910461d1418d8aa50572144c4718293052a2e5c17c8cf9155645542ff85bf06523b8c68891e3040d08d6014837924be0c2c3f091e90e961de41bd823504722a9424986f926162c1a11cc2b306f2124c31c86f91f7e123c985938b023629bc0a98a7a846b0de492f831b06f60adc24986391f7e0a0c70b829712da37c2104cc8b084219ac0f0ce9b1f8e170c9e041cd86f200a465a4159a3c62c5203ec959052500a60ac90ab005201f468880e304fa197c1bd87e11b5602440e68eaf27823e8452083e907524b04555842f0946084c92187450e9a1e840f0815d041215cc74441e19d2a341419d8858839b038c03e8091215636ac3f0827d0cbe0dec22882130e92207c0e6924303c20ba412c8db283c302443f08d1115fe3ecc3558502839b033c071807d05be056413e837b0cf619f4532820b01ce037c030805d04a2259415581cc82b342ac03e8d1101c609f432f80cf00d21f840ac8fa1119e02741488cf082b30de43f0820301c60974014807d012242ac6d5825904a201a4688925f019e0dec228839101063d1c3888aab05be046c10985991f2a4f045af85810bda17bc3a28759045208ac188848b25d210e455a8329247220243fd86910f7e055c14c8ab080fb00a407380e304ba094412c828d04621bc4815815900fa0fa47a3843711d636942f4924523b2) (ReplayFast.packedGroup 6 0xde45a391630c4e4c9c176825b15a900360018e9d1b423a6c1858e910e8a1d1c3ac8701001a33c40088b470a4e005c2f585f90bf6162c476865f2341005e0018e9d1b42003467880111d363a443a28759168e16548f34011801a000c74e82bf058238548818d4505d2267c010859d0b863a5c5b38927139d00360018e9d1b4238dc74d8e910e8a1d64071803d26b23a347e682bf0152003474c856505d205242e18c33046621845b3844120ea2ecc8fd84bf1cb900366d080e31c6e3a6c74887450eb24d6474691391c2a3f3415f9103015205b418582e9044202e448a8e94800736842cc8011001a005c733802301c63a6c74880030e8a1d641158fcd00d23a341ee8e990d5e0bd40b690d6804700446d0855d0045005e0088da10aba005c011ccf101222fe200bc1b90019004e12e811a801b36846a28037002216642ae8e3704261d143a687591e521c8c8a3822b044e3f346788009001a01a40388e8d01c6004c74d80231cce47ac00b816d13063d440f481430055008e071802302da3c22011cda11a8a00dc109874b0f0e1d147948f5105e60abc10f8ddc802f36846a28037050647ac70a816d00d60442009c0e300de00f46d08d45006e084c3a287651e523a7c02182671d2a3854080802d00ae04a414a8f8700260a4a008cda10aba0afc0088cf1009a005c01180431d2a3e448aa82950526368474f8d4510521d2c3bc87451e5238dc64582bb124e3a5c0718397071604a2021cda11d3e3514414874b10460e8a011c0171d3e368471b804d057e16642ae820318da03d402190cf22aa09fc14083290bfe399c16186ab11522c943a28749103e008c9964043809a00446788043002e0afc2cc85af012a457413a812700f606841258a98812b3a7c6d088a90e92207c3a58823008608342d782811cce3ecc04a81a11d32092c9b9807b1d2a2e7c18240959cce010c74f8da1118e2ccc74c93731d29005e71b8da1009a0afc8818d45006e3a6c308801119e21fc43a6874b0e461de400b812f02da0bac3148e95235e3a5c04a82b7052a32ea04acd451b421fc43a387010e8a3ca4071809518f104be02682bf220635146d0855d026e496c0974137809a0afc8818d451d3600446788da10aba04dc20380b91d3104de02682bf025f18a474a40b99a8a36843f887470e021d3439187451e5200dc8d790d91d2e038c52280959bba0de41c583cb056604a200bc2bf1cce085c141801701f20634183404d802233c46d0855d1c2a0b04733804d1a8a00dc10987450e9a3ca4391806b022205b419e80a880d738dc4938e9701c60e5c6ee838b052e460a026c01119e20b040dc8e6680472cbc0bf4011857e36840088e9f1c6e3e8c3a6874b0e261de410c8023050e440c70a804d06364664152404d850e01ac01980890b5e448c42d8eae804708646d0859900d6004474f8e371f461d143ac8229047e1d3438987230066022415f85af1a8a05d414f804d229602547d080cf016a02e470a8217050645347c88023026e0c0c74a85ad032246bc0668e970c720f4c21740b998da0b14088812f03d2073a026c29f0432004474f8da100d638dc7d18d4505d216643a2875904521d2440f874b0ef21d9401982bf02da05bc0b883030506385407582c705ee38546d082650a5a181444d80b91c2a38dc6d0835b1d2a16642ae8c6d1bba0904026827b054e110c15442a585ee0ae214fcda1057e004474f8e371f46086414f831b0e8a1d2c3bc8765060e00841418e15054a0bde14b8ddc854b351470a80eb1c6e368474d835b04ca0ae415b8e950bfe19c40868e9715660f54153429f85fe22dc5aa42199b42166403580111d3e3e8c3a28759045208fc3a5878701120afc2ae85af1cce0b042dd8e15220635144cf88d11056033c10c831b16ce0bdc2d9811a84333b347338e371526097c8638c29088905d66d0803301123a647578f62802305d470a80111a8a368401980890b3215742d78c6d1c6e084c7d887450e961d2479d8823103e3cd474c934d1cce0b0c355932d0ba205fc90b82a51d2905fe33086670cd60a6a0bacda10066157410987450eca38dc0ba8e950d2637720bacda12292399c0088d45006615741098749103e3cd474c81a300421d3438982c5011216bc71b817502fe078c14f897c82eb00cc2ae82130e92207c79a874d0e261d147d88603229202242cc85af0e621cdc39c8761104e21440ba82190b720a7e5d08fa0843317449678f2f231a002c42a41758aba084c3a588230bba189c335829e802301ac6d08033011216642ae85af10523ec43a287490eca3cec40f8f351d3205d40b7817100220864083810d054a38548e1886d056638da10ccda10aba1664019806b1f6205d40b78171002220a43a4881f1e6a3a643a28f3b011216bc10c8e15054b306c30d8e8d1f42186210ccda110521d1443b82191bb904be0a18e3680233684414874b10461d143e4874f0e9a080c63683291d2a180442380ed081a0fac471874300224b6c34686db0c86174c09780b905490e8e64588e282eb36842cc806b1f6208fc0ba8e6710521d2440f8f351d321d343898723006602242ae85af228a3d648a580cf1d2a3e846d088290e8e1c043a4881f0e96208c2ae8021074616dc74d861f18a23a5c4d681510ec63a221d1c5eb04be0bfc902417590521d2440f874b0f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x20dc6f8400d9ff211440069087142a00441408685220a005c72b8e25052e010c0be837906fe3b0c02d801c8087395c71282970bfe0ccc07b8d0308564ba400e8b750b220e24761401d970611bc507401788a244141408a15003a005a015c5751679007622891050aea2cf41bc90b4802f362447c8d830016005c71340119ff211441c1400da10e3fe477c8451001a38841408382801b3bdc6dd8561020a08443a588230a023bc40d18021001a4ad4685400d9dee36ec2b082110e96208c2808ef10e8a3ca43018c9b08a2022401980111c12007411f8c4f0d12010c767802b0019010e2978ee307fe2baa015c56104221d143018205065a165c4a68b2f155215dc35286a1053500766dd803301123bdc2c4809d1d9e03740678485001a17ac5294011806602241088749103e1d3438987450eb216647d89147030609043448f6f12fa2aa479781e3167635b2003c5511b790006001800125e20e340238ded1c9e3bbc1a782870b261b0476f8e1d0ece0e2475d400180060004140811e8003000c0238001033e2ccc95c8e4f062e0e24071872a8003000c0008d891b7635e46c1801d14cd000600880010066336c6698cd51a160a5c0038753043d00462b082130e8e1c040088e211baa384c48c801d86f24bc2008c56104261d1409e8eeb1bda002c727400d9b76208477b40098dee402c2fe400380223a746d0802b19e23e8c3a28f3b00d600240018e0319de0b3470a80591c6d00260088e9d1b4200ac6788fa30e9a1c4c3a28f29003a046c1858e9b0006380c733800d1a8a267c2318e8d0b1233bc11f8ddd057e087433b80090b664e5a006c0111d3a36840158cf11f461d1479d8e37001a010c70a805900d73a347d08597036601b4231839d1f023a6202cc0111d3a36840158cf11f461d147948e9b0006380c2c4823f1bba01362ba91b68087004474e8da1005633c47d187451e52000c7018f19050a03d414a8c010b12021412881291dae0762006ce6700223a746d0802b19e23e8c3a5882301220c2c74f8c8b0d5600341a492170afa1a1474a8eb11c2900ae0018e03004701e47b9401d8bd6000c701802319de22e400e4023802230a412e85eb0006380c12980230b12322c914801d154a04640c24023802217ac0018e0304a6162400e901123724d6c598401d80223a7474685971b4233c47d08f7e80233a6c71b80110ce23a5c64580430006380c2d191e70bf217ec47683ee8023368400e8e37005600445528e9b0046000c70190ab1bba1f4c7008379009a47e486f404d849e4e4a011c0031c0642ac6d080371a8a0464048401d9b42000c70190ab061600748f482131a8a4704048401d8006380c01582cd1c2a3a6c18587450e8e1c0401185eb003a15b42c540239c6e000c7018e9b237e008c74f402b9d3636840018e0321564c4c8c7809100563772021c0110006380c0218c8b154a01649898e9b1b4238dc0218c8b0006380c74f830b009a14c404882150e8e1c0400e85c280b30b6c16a828a803b168c2f593ef04a6148400e8fe706f20dcc0a8404d809a024489d820b0bd6094c58a90730ada12ca026c0810b4601e498987d927de412a021c6cd0d86296c008ce9b1b42000c701830b0cbe010c0088a0d143a18342b285eb00e62d34048856d1a61010e2fc92450aca4a7a008c0031c06082c0088e9f0aca10bc18a402b9c020de48fc40118c3a1a1471b8da11d3637742ba865f0616004474c802b012208547008b150e9605442f58823188a0fc48b28e94805701cc2e14011a15636840088037012240f46a240119c6e368474d8ddd0aea0c2c58a85eb0b85003674f8e9d1cce1aac6d08561154a39b490b828b0a563a54554861b1f42128c757400380063a746d08e9b061600ac32f80431d3e1a140068d450fe20c643a28e951e52004414a8653245231148b281288023004471b8e9b1b4200346a287f10e8a00ac32f830b00863a7c18c8e951f0e3854011c00b1bb9004674d8da1001a35143f887470e02010c011400d8056000c74e8043009a3a54015804300b2368474d865f001a399c74f830b042a1d2c41183f11d3200447fb4059801a399c0dc8090802300446ee404d809a1bbc2e1404da48a4c9c198404380063a740068e6700860a1c305404380063a740068e670aca010c2b78e148087000c71b8e9b1b4235143f887470e021d2c3bc87450eca3ca43ac802b0cbe0c2c0068e6701d6010c13282bb057214ac294806b03d6162c678911326bd010e17b8e368057000c74e8e371b420034733802b0aca0d3470a8e9b1bba0a5c8ac8e9520021dac3a58e90805738dc6d08e9b061600347338e9f19162a946ee802310222064005874f1c2a47a41a940239d36377474f80031d3a38dc48c815100ae322c18585750b1617ac1bc80111d2a003473382210b7e31148b2916306e64c0c74b92e92062008c70a800b002f20bc00b402385020b3c18e871104bd005e005829722421dd423782ba80233a6c2ba80031c6e3684185800d1cce0c646a282811c2a002c1ba82970eea204441782b90576162c1f881eb05c500360018e9d002233c40068e9f05d2322c2e1825d00b22c8455286ad052640f474c40118022000c2e18e9c802336840068e9f100a1d1c380874b10461d143ac80330ac2000c74e85eb0bf63a6c64583490b161484293856d0a52) (ReplayFast.packedGroup 6 0x96c2ce808f019a184c2348293100602841d640cd99b633ec6858ccd0ab2343a047c59d0f8a02f404880030156023c69f8dbb1b1202e628f8dbe811f17e412d85fb04a61f1405e8091010612ec22880ab04ba17ac401878111de0eb407f83d5017203340ee819103f2023a05ec0830f8a000c055825d0bd601cc8fb859d0152066c3ae903d00ea096c14992e50bf617e405e83e3100502f638d8b3881071f1400184510156004412e85eb010641d412d80bd011201cc7c1825301a241c406a40d19b12394c7228e511c8e00ec1d78960817b020c12e80ab20ea096c05e806300de017c44787c50122000c00885eb0bf2007c1db88671872027c6468565035e392c9eb90891526415486a82ac817b1f1422891f917ea2ea45d289b517161bb48af408384ba02a43e28091000602ac008825d0bd617e412d80bd0a6a159400f8bf50c120214041886723f2027c09993d6817b1f140488003015600442f58c39076e007e385801f1b7502ae00880ab0f8a0542055c01106f6159c1bc834a803f1c2c4b08dae8023007c1c58010803f007c61991f4811f08d45c6401f80220e2c2ed85fb003e167c3e2808f03fe1712047c5fb25d2195c0478011086a176c00f825b04ba015c9a7838b0b3e1b2c03780ab0d021c1c06840ab94b602ac4f89114815729541cd82d0811f004412e838b14e5007e1c586d708760822008c08f002209742fc80bd014630cc03785fb003e3ab49ba836d010f0a4c1c1401f811e004400f825d0bf202f40518367191a30cc05581c700de03c4299856512b6021a051d33b23ed021e01f84af16ce03cc05182991446021a051c3d1032e237423d80a281e74dd409b81d7018a039415340f1811e007c05e836704ba01bc01f888f191a30cc05581c70022171449485a10a7e4dd41b08f7318123c5a05ecc3301562fca047c0ab18662fcc00f8c8d04ba02a405581c7002212bc0478fd31252159407980bc811f007c05584af191a071c008825d00de023c299856512b603c4079c4f50532096c7ef40f184ba02a40e380bd94d6133c27a80f2811f007c05584af0bf630cc12e80a90bf2071c1bc80110bd630942e285a10a7e4dd40e881cb03ae1954192888b1dae3a4c27884c51256376c0478e6b25863a0a055c01f06c6400c0e3801104ba32348d080bd015213d41b580ab04b613ea055cc8d04ba421c12d80f31fbe222c07880ab1e8e0b82079c61708d233aa078cfdf1116271c05540bd803e323480191a1002202f41498b6706c6071c2fc85fb210e0a2c08e800325d209fc84484f909d63f5c0928c2707f6394c8c88d88817b323480191a10705007e00f80f0810f3a1c575401f8022096c12e900325d2015c00f8565010e295419b401f80ae0974869801e810f4cd41e693931c9d007e2fc85fb0022400c31a8c2107050046008806304ba01bc04f8c8d003e400c97480bd0fde04e4079808704a608dc3be40f3991a0974054819f0bf217ec8d0839b070502f6008806304ba02f40cc80a8817b096c00f92e920064e4c00f90030022027c1c481c70f8641fa00fc0111866027c0318389038e0de402b825d00de17ac1bb937504b607440e581d7114607cc4ae80bd026e007c07987c3032a393a079c6850c3a3f4c32f82e90b5e057c51880f311760a0c1438103116a12ec35b415f927e258c79b4137a7261f0c7208e4e817b09ac13990d0802317ec09b921104ba015c4bd80f125d2400c2fd93dd04b6296c00889f1017904de12d825d01520c24008c0f10022400c9ee805704ba434c09b40f19866458a008cc3325d210fc62e825d00de015c9ee91f50bf6094c12d877d1fce23bc482854d2072259c16b8a7323f225ec86982d124220e6c18089f104f2004407887c2826f3d5481c825d14e604dc2fd8a5b07360e4c234413784b64ba409b8c8d2342092209bc1d30a2e335a097c91f23ca0e046838cc1091e102c21a8d04817b124c05e8e4e825335e46f891e32109049e6ae8ef51b723b8408fc561063104662c48e088223394c722837f1c9d03d66b78523277902e697483f521a2340a04ec33902a23df43858dbb1b1236bc335863a812b000c5f390668103033c6c48cdb012e391a038c8bd118101b650184911c9d01ae718815f1525016e11c89d480b31f8c1fb40478dd616f456a4011916611ca006c01d00060e34006801d0002000c843801108621abc7748939008e19c477840478d5e24dc2ae82110e8e1c041c48ef112e63af2008ce791ff20042021c2590519003600e80010006010c02d90871dda01640238dbd00d63b441a8852f0ad23b9477d83ff0c0219a4006406ba10e36f47768e7900b20524023839100da382c0388d0d034201ac05440718aae421c7bb80710e8a3bec3ac83ed2272388a036c39100b2421c6de8eed1cf205240368d0d00e23fe477d40718aae3ddc3a38701006632841bc86a70d4619a484285390a4101b602381a100f201ac1ae405b8006000400e804300b501ae27a84f3166618bc48e910e80b7016484383791ff2111c1c480650d563b0c2b9903d1b7e343c0199105210901668438ef71ff239dc3558ef88087000c1c6801da5e2000a00bc0e3023100464a2844e801b154c8938e908003000c0008ff9001a37d422886851be219a46bc8dd7154a0a046ea8603008e00441ff84111bd637bc0d18b328023)) (q (ReplayFast.packedGroup 6 0x16d205cc0b9017b0de452640b9811208946d7837f257236da055c3390092004412e80aa80ff01fc00140ab9ad20f741de4049802236f405c80111caa01240558003071a44b400e8c0709fe37ca05cc0111caa012405580030aae17ac1bc801d1ac200dc8968efb083e37ca024c0111dda02ac2ab8c290bd6395462e8df30ce215d42c588190e9e01240068b20815700442f580ab017a3bb41c086710172148205ec0bd0066097402b838b12f502f60088ec1067236f40198089044a001c2f591ad017320643a78c5e8157004472a407f867200347fc8011185248a46df866b164101b69618d78800f155c00340499b7a47a46b0403380660124001806d00fe4ae4088407f806601241bc80111852000c12e804100fe04ec033407f802230a4024800321261bbc89b406d84ba1f94001404980660de4008825d0672054402b93dd0bfa4d6c37a804917ce145c52b934f1a3a10d40364049802200cc12985eb000a012403f8dbb1dee3dfc049c5970b320464767407f806601241c0801106f20ce40a893dd0bfa1bdc37a82530bd607d2024c01106f20ce40a893dd0bfa1bdc9ad92e104ba001419d93a3077e3e7c4908eaf07023bb402a89ad09ca3b9492d8093212100ce00885eb000a0124019833925c24e8c4908c5f0e8e1c048d38b5e806717ac0028003008201fc7298d89006608543a38f2b01234ae438091050a4101fe0018011185201fc1c6912d04b648a4905407f809202441c8800300820044614825304ba01bc62e825b24160e2427b90911cde4e4c23e888509ce01fc7e084808123000c00885eb000a2cb47f28557006608543a387010a4246b433882ab04aa4e82024c253000a012400885eb012236ec77b8f7f0b2e162476740918122155c01982150e921d1c40f8701234e163429385b91be502466de85510122028640e8701013f469c6bc40919b7a3dd42c48db0809300442f58005012200cc6dd80491b0102460488d811c1638242ab821523163dfa048c0491b763c0477b4049809236f43ad808f8aea35e2024c5571eee1d243a3881f0e023dbc8d38df2801700442f58e551b1241146ff40059a1601cc0088ccd000a317c3a387010016343c12e85eb009223946a98cfb00ae023c1bc838127ba341c21785fd269e1bd4660811503aa3412047c0730bd633340028c5f0e8e1c042b191a719a5002e0058d07199a001483b8d0a8017187466d8ccd1a1629b400540738b86046c68680730b6601244f2407393aa0126039800506723334048856304261d343d080830092341a041c47908e23b6a024c0831a1600146668563067202440398cdb04261d343d087451e520acc32f8cd3043e4b440248cfb0716023c04f8edb0b0e028412d811a813f00146668563067202440398cdb04261d1479482b319a64b4467d87650cbe0cec249848f086a4ba4682887f166a40047df828319a9023e1c5865f23ca04bc2c3934f091e097412c92e9128d020e536807380e6341c0418d0b199a001419c80910aaa084c3a38701011e0014685855519a615d42c585eb013d0286563848e813f170c2cd8d0c811f001466d8d0b199a1d1c380913519f61d343d087450eca334c1e5833b011e00fc1118d050d821a4c66a408f8716342c0028cc1025e1074205867d1a1234148b284351076225a041cd0b00e6341c66d8ccd00170014687855f007608548c987450e9633ec4118083086a334c00583f519a9020e6878005067234147f791b280e7001419c8091199a342c66983811c0100160478d07013e3304039808f1a0e020c68780050cd2342a002c01f1a1a027c66080831a1e3334414874d0e46023c6838419022e03ac66a800502da1d2c41187e90f9e341429286a91a120fd4215847f0a0e13d2041cccd013e020c660409f99e23fe46878cdb011e341c336800d003a0de46668b250a522cf4685408fa57233c2041d00f19e244b406c913d1a0e33ec1bc8d0b246e19c466d4073828e336a00fc5c3002301cc04180110bb60f6c06480c50396074412e806f02ee4fcc055801f0b8a076c2b2803f003621ec07290d122fe434c04f828b04b61db2041c5db04ba028a00fc17900e600449f985db10ce0f6c06281cb03a2007c041808f0aca441406685fb0142290c0d390ed0b5a027c52440a184ba1894309809f0525023e008807304ba01bc0bb85c4803f00442f58dc3003e000a041c17900e600449f985db10ce0f6c0e581d104ba01bc0bb85eb0106128c04781db12ce03341b28803034e027c5d8408f80e600442ed83db018a4fcc2d68867094609740378177078a256c1d2842f0f8a153c00182dd068e34fc09487991fc636ba041c17900e600449f985db10ce0f6c0e581d104ba01bc0bb93250352020c256808f12b610bc06680a5013e1892047c25d099e0d94684408380e6004499293f30bb6219c1ed81d104ba01bc25a86cb0d2a17649b286d5099e049a039c0110106023c2b29367014201cc041825d00de023c2b280110156197c801895b0b420d2c048800315b62b6456f8f7b1e6e24fc1ab90848143129c047c0830022370c1c780830d0a02ac8828ae481071f1400180ab002217ac1858083017a024404785f90bf616742e380a1177e45bc734815919fe37d2050c30b00060d1c3d1874f18be45fc05c8dba811f1f1405e8091010602ac008825d0bd6) (ReplayFast.packedGroup 6 0x16c5754049821a3572023d2910579011614b8051043d00e60a2917680671344543402d800e046a014c8350005008e27284211259004e0098065005a42d40144013804601940098685141a038c01c825d0b86011412c80330cbe000c0398251008e162455c80491d5e24b42d483bf135a05747724049a3f6036a009c0e304ba008c03285c3008a096401980cf04a2004c039802d008e0f3c2c4804913aa2bbc02e8475047a381c09f803300ca122a024c0031d5e4f041df804907023bb202ec9d515962bbc55784b0808f038c12e802300ca170c0228dab04b21f7c7d0808125d22e4a01cc25d0b86038c01c8065004601140198eaf01be011c245843d14a101266aa842e808f4f045af85750b523abc011865f0d0a352442d8179210a0e04001404584aa062a01cc2e900ca00cc12c80da806700b4011823103fa14dc3788065006600a49ef87df22c6082434085a50a7a12a49d4869f089a18da019c0652169008e855802d01c60964011800300722f9c019403988da0cec837403384ba046c01180e3019e096412880391b22338c71f8563036a025c6ff85891c91008e06f804500ca124c0a68047008a096401180e30066019412e80cf002601cc0738fc325d2280c7758db71dda161c87c8875119e01a431f404784b24e4c019404584b200cc88b804500ca123a022c1fd04b200cc020806508c2193c89e804501be29da022ccb32725008e0198065004500ce07180131ca6096401980398b0e1614128825d019e25b456a8a8d03d617446c48cdb10a643e404081b50b1237fa019c03901c600ca01cc06524162b24082806504ba2ee401c814f13a500e603292888067019490580331a72097401c816d15c623145648ae5008e056c1a5854f0ad201944e981eb06421e3c3b7854915be1c44974812b155a415c150847117d60cba01cc065241609dc69c403380ba039c174804100ca00e2016c02d06720104032801d01ce038c02e8259006610c401cc8911c2100ce12c825105d20194009825d121200e2016c02d00ca038c009825104b242ec55689d315022b2404a85af1d8d00b601980450292097403280e300e6000c009825100c2017412c826b0fa600b41858abf00d22b2402483bf137600e2024c003234a0bac38a40458006097403280e300e600d41288259008a1c2c8358b8b13aa35e46dd82b5048501161748013077e00e64e98a8113d62b22019c065152d008e12c920a802305b46fb400b882e0592004d3e3081210846ac400784a600440038ef70012002c04980071b76004477b85eb22e1002e00880071dee037400880071dee09741e083bb1a160114001400984b6001c6dd80111dee15746a9825d0bd622a43a287490eb2207c0118ecf0b1238242cc85b7001639dc004898905e20bb401090eb130d0026003825b00223bdc6dd88a90e8a1d642ae8749103e008c76785891c1217ac2cc85b7001639dc00486df03e2143c4008f2100660bb48a39079044d00ce00481f104b600cc00880071dee36ec45487450eb215743a4881f00463b3c2c48e090bd612dc2cc85b700161b7c7298a7f152a02d427390c721b6429456682d312423ef4006856920da09b49c9400b800e3bc40088ef7001209742f582e9182a41a40028615152a451c863868f001500ce0038dbb00223bdc2ae8c29001217ac77c922911521d2440f80231d9e16247048599265a16dc83486a10c2a002e56a88a1159d002612d800704a6394c004825d00224ccc0038dbb1dee15740058481212222a43a4881f004613dc23e84e6804700440038ef70bd60e445968f748017004437a85fd266630a412e806f245235ac62e82fb04622a5c1b7912d0269002612e806f002239748628aa0800f094c019825d00721b1c05180390dea1b64044800b000617ac0048c5f0e8e1c040248749103e243412e806d000e2a245478981072a135a003c011000e09742f5802280db2a144c78af715fa02d41ca90a48073002c00185eb0012317c3a3870104b60044003825d0bfa3ef42e48039150a2b344c78263234e0de49ee81cc807300442fe85c90016000c2f5800918be1d1c38088e500921d2440f890d0112001c12e83c90f8e1c7c06989810047091465b91a680173c4c0048011000e17ac0058023042202443a340238016000c00480490022097438583b1149602a412581a100062f3c9768ed280170de401180390672007412e80450012004400385eb04b601b460a800b1ac6349c69c8575232d002e00480490022001c2f58037001601fc7068ed31dea0ed4822400b80224144005407f806e122458a85751bdd01b60088d5305260e642184039817a0732011c023006500260048032802f19c46c440098092004400385eb0172002468d8d89002e360403f80ab01423dba004c009020a097401c8003182a3c4c95c8086807300e419c803d01720124008825d0bd6292c8fe8d691afe1a2a004c5eb01720024001803900920ef403640099b72031400885690012183c1959388801336e4024825d008a36c41da8597018a02e400880070bd636d420380c90b6a24dc0048811013d002624b80111e761f248b0839d227e36040348d8300120336141901a8193206c40e87c90e0225ac60640c581720124008800704ba17ac6df80c9000601140628db0819336fc01c8340818b1aa42cb83b50142))) (q (q (ReplayFast.packedGroup 6 0x7c1bc811f082a103c00d8e6512963654731804f181e230c673401b809e004472783fd081e047c19c801f06f2017c00d8d931cc2396c3858c0f0e42336200dc01b1466394200dc04f0ab60ce400d870b11863364670872119b9006e01f804f0672362c1588cc700362ccc034813e8053352433893c08023007c008838d0006001401a838b06f24b8404a802927820ecc1df80170b522d7c8f18ec119fe014409a8f03026e20fc056883880531c2c04e8daf005235e200bd3c10b5238045af4011871a000c00f837901524d640058011034a092c3854011802e00f40688f7300ea028c12686cd071a002c9ac80a90006007c1bc870b049642e4519839900220a4a00bc017071a000c00f837901523dcc9ac8075049628cc0628bcf00160044976802d0526481477d401788a2005c127811a802f3efc062884c802305b400f838d06f2000c008824b165a28cc0c78555179e04ec3828ec880230e3400183790e16002e0058017071636bc07b8dbb25720c2c001837900be00bc6c48d790052007c6de8d6902560ef497380cf1a3603a4082865f166200448b38fec805336ec2b989b9068a1e6437f8f291eb60114968842b1b060a541598f191a3639ec6da81012355005e6db80291a3636ec00b81128053002c00f8dbd06f203dc7fc8003071e04ac047400b942235e46dd8d890052346c972800b1b6e05fc082865f1a3635e4014833901ee36ec01e8daf02a2019c06f805301ca10747f684931b72183c28a805881cb362438682b3143d00a601480f6805f017c6bc8daf01ee4b940178339071e06e4072807b1b6228cc6dc859d075e24dc57a40e59b12006c0728db50ece360a047c1291b6e36ec6c48671011e103c1fe8db9181e36d2095c33902f9041607b812b0006041497281511b5e15cc00f8dbd0616163c4dc88171ad20ef43d092e7068e3fb460d916705be4eca089c1050256000c972841703861e6c380801f022644d46d741138226051c6c4411380ae04ac00184171d4a0c2c0898d69011d044e9738113019d04ae78980f781ee36ec6df812b00064ae46db86691a3610648518dbd0aa606041c48daf12e62054411817b018a0e146dc418182564184001412b9b760ce4095837923aa05fe02b9390825703dc68d8dbf084236ec09592e50c5505f66b490190779023e0478a3c81ef03dc6db8dbf003e36246de866d0d0a05c207bc03d02fa36d407b9345225e064c0c3819f01720c1421c88f082fb04a46d7817d1b7e180495a8193030e238408183791b7604ac409417d82fa36fc20d8bbf181e36e20becdbf0006003400e90a325720e245878db71b7636bc3348973102a208c2928411146636e20bdc92f086105de11f80a2826b173c0db4007800e04d2042c007010905d600386fa82e7001c1034171800e175a092c0070249030600380c082df001c1c3416b800e0c9a0b3c00716a90456003811482cb001c4b64161800e2d42079c00701e5057e0038c1082bb001c48440c9800e03220adc00713d905660038a0082af001c595414f800e23f20a6c00711f5046e003811b15de2a0c1488060815702ac1534149806e19c48424145869e0cd2096c48f1f59047e0b3804e81db02cc06b40d986d640cc25e404f8006012e0a292b91ca6362408f804b003a0de41c48e450ae62cf47fc91048097391c2cb832d1b12080c729855118ae393c69c803701b208543a281490cbe19a4331866f220a40ec7268401227a0de41c48e450ae61d8c40485ed0f921bfc01b8597040603b421683590c0e012c1f3835f1552058424c804f025a05cc0e241499ca6362469c8037042a1d1c38085511c9e25cc0d68e4481b3393c0a48d8908c6001469c8e5301b2395c1fc837920c103666c48d391ca6154406c91e88293362423180051e26441208fd2b90082047c7958e5681b31d1c3808e5312e60364722411f9ca615446c48e4f0c3a19a4342811f1ca21aa420887f2823f14bc72683ff023e34e40068be8828b007c72a413f82da1c5209cc4e902d504b636d868d099a1acc4278849107a055c2f686748197043409c40858bce032c1268f450192021476e8ed68147001c051408b815e04c203bc4d91ff61ff441987330ff61dec40386df061a4464164815503021a3c165808b0d66180c0968077028a0672053c0a7027d0516059837c827f02a4002404384b6010a094c057025104ee0e483d8827307a45b541378aae1c7209ac043159d04ce1b8815082633cb4983412fa2ee1ffc41e876f08ee1b94159813124820c4c2248f60825736ec2718d8880ef0c4405a817a8027004c03b412980264d3a02ac01300a9049e009821a824b004c0fd40c18026030208cc0130c25045e009839681f7004c07d411580262a4202ec05d041d044602e8e1e8207004c86940ff80ba06f2079c013098503c600981f281d7004c3d840e7802629ba071c01323dd037e0098a7281bb004c31240db80262e3206ac013213d034600991fc8037017400d40cf80ba224a064c01325f503160098c14817b004c8fc40b980ba21ea055c05d10dd02a600980a88147004c12f40a180262682033c01300cd027e009899c812f004c4c140938026265a048c01312dd021e009899a8103004c4c2407f8026261a039c013130101be009898a80db004c4ca40658026264a030c01313190176009806e80b7) (ReplayFast.packedGroup 6 0x4cc0ae80f280131bc401386530012299408a400f9596008402d8d391a820bc45184009804e3ea4329808f0229001e051816b2062430c1044005a16a4d740038005003e02f400490f300a2124c6a4400980c20a4c03d86111d5a3b3400f931127aa08f405180191c66093404780b71a922aba002c16d000a000c62f87451e52007c6d582e905fe0bf4051802d047e03240048283001e02645658a2515d1003e9e08be716be01340074009800600ec0048003007636ac9e084e516be008c5ab86d2800f0274174806109ea0dac00380490041027627a80a480133f1c0018077013a00247588248800f2c0c8348006810b004c8e78073852200b2034c24f006700cc051808500d100ce051806900ce2a2454780a3150e00cc9d28021005a01cc01c89c880d3272454780b900d22a24067803280d3008453e80b9005a2a2417788b1115a01a403940b9805a02e42d98a8281732a1c36e8a7d11ea1ad4010801f017e39e2050c0a101ae06fc0a540a18212043c06b80d301da028201cc4d30a9500ce0398a8d0146016405d89c9006607c401c4033805a45dc3fd847705fe1b7c06880330d5602e433984530bda19941008a7c806745dc40088270ffa20cc36f85f10be619ac35e80330d61034617f81f10172114c53e868f13e62a1a05dc0210146016405d8a8d01a2272445888ad14fa0bbc03440d1829a053c0ad815708ee192205dc2f908a602ea05cc0b91391033e9888058818b07c40f68090817f0bfc02c40bb93922a3405cc12f14f502de01680d519ca38ec87a824701762b42056cb01000d029e03892f500f50286058870280d3055436e84d900d1025e635858927050256941827c811f01ec03884c1085d023617e8058810b0cfc02c407b8512016203bc28f00b1018603089d480eb016495a81f705fe4e948e288250d8604740c380b9034201ec06c922d1dd2007c95c849306f229c2038c29300b101ae229805880cf0be402c4061805a024405380670122277c00f89e50b6601844f180270de2028c4e8847d13b20b9c17489cf00b2243c118827d13b604e45168f6713b9018602c806b0cbe019c4ef801f13ca16cc0488fbf13a211f473c89cf00e2095c286882d13ae1e3c0b2883d13a607044ed806113b101c63e9939280d7279404882e900b20bfc4e8847d05ce2762033c06b0122019c04681f10dd2279471585b300e2226480685cf0b9a172c12789d71c5627944e888450cd6305c2a9887310ee024424a89d90c421d0486087b906760e7c1e1406b812207c44e485d111322792033c0911c563c9202cc059152a019c0138aa50df2007c03a90ed00ee02144ec816116b600b45b0806b19421a34371934716b2191415185d1037502160338059152a009c658407780ce016454a80270c72059c77d407580ce016454a80270c720782035c06700b22a540138aa5012e2d2c01681530375016618d805900ea01ac02c812280eb28140ac8059012e271463989d480c3191422b929480b301841bc80970636019c03a83c5038243f45528077011e49944fd89fd00b2210c4f880850145023e033806100ea43f47a7807702de2a9431c81c1012e023c1728b58811f07bc191878f0e52483203bc06700c201d487e8aa5038228145b18e8f16c101d654d806700c2025c0168a991396138405b8aa50cf238d2035ce31061249346a04061954e007c18d80611c620c240b38119015233b2030ca9d00c2019c0358aa5152e1bc404b802d03de0c6c54c82e705d22a4c4e580bf048e38d49748653153e04e46d283551536179c0d8406b952e025c18f89ca80d301a408387c080d33fec3fe873303e201dc0858d6c80cf2a7403a8a79012e023c550806905d24074033406980ea29e40338aa1011e00b404b8ffb100e1e544008f2100d2008418d901d0a1a4974552806b139638d432982ad0392075c4e188f2811f023c5504075954201d4047c4d1154d01d604b802d0a8a2a82034c0691542134c0168545012d01a653c824f152a2a840f3802d09a63ed4403879502da01a4718901c80d32a5481a80a080cf093c54a40618636028a02cc9a713ea07044fc4055861e192c94d40279f5a015495c802680ab4eac02a884c804f4eac7d6824f109a08c4013817302ba0162013c0bd27be15ec8b1837114b2009a02cc84d1f7e031400f93ab049e197c0b9805901ba33dc67e8cd12326345a02cd3ab017a037c37c884d1f7e03140bc801f1f5a010c118865f05fe13a41f982dd0cf628a47d08b4880a32754030812515b22bcc127831f1595008e0118002808b000c69f803515d500de972803700a2380402240519a36105c6db40459a4e4f3c6f640379abe105c7754035801616a2017c01100561474342801b005e346c2bc8dbe805f00446db802b803600445d1801b0022007c1bc802b005e00d407a8d3f1d5500d696390851c0224f4294874b1a5617dc6fd402f8056006c008837907123bbc7758ebb1ab600dc2ac402b805600bc1c4837923c62cf2017c02f1abd00ae0178d6306f200d40158d3f1a9900ae1bc91910056349201ac011003e15ac3428aa5051e377c6a1806325d218a418e8a4f04e2028a017c01b00220de401b8035005e03d47008d2a805f10641bc8389005e3be201ac01b028e0044201402f82920fe40b1401b9b12006c263804e8037013c19c80111c9e)) (q (ReplayFast.packedGroup 6 0x1ba403085d10d0a033c9e58c990086008c30e809f00420204032810d00aa020c03682e9012e038a003c007245a00040168009052201a2004c007245a001c03080051c9e00048e7806b158600b458c86e311ae236c0f480690ba2007c005803b0cca00240b68b1b0b660804393871701422c0a004c00100422c6433591cf00d600b43718b5d0012050c04140078002000c0308379000a007c32f8685019e3264021802300420434727803700164b6400e4003800201a401685d10006024c0378007010e03145da40078002000c037809300d200b42e8800506221a147e98eb30de6033c021861d0dae027c01084670c82194448580eb00fe18f4033809700d9000e0008069000638cc039802d15c2277c0a98b188007000400280691fa63acc37986d70ca20004067802106d6010c9e580b5005a000c44f89df170a032a002c001000a001c0344009800200b42e8831101262c6c58c91cf016a199403581df1585001e016845120e200440428013008202d4098815f15c1001600086f308a201a400880c1000a04a40a28150800b0004067802100860dac002810d0061001601680910a8a277a001ce330462011a000c003003600249c98003003e0004004800f000e006c006800508d9001e03a92e900360044031805f005e01ec003888b03f206ac02e8c87013241ba007c0090006006c9c9800300124ba40088a2300310026001801f00020044031805f02ee1a147e9800f006a029476b801701de02e40538008802f01ec003804b01fa222c7b88ff0801f05dc00180630022006c00f80010d0a003c02480c700b2197c02f8379002e00ac6d5801d0ca216c41b4802501710076077909b1156028c01d80451c4e00a200bc0491fa6007c000817700f6016c08080f9277e22ac00c400f80b218b46d2823d006601d403c80ef1d9a00264458006800700b40018ac900de274c0f5800924162b94286878f0e52483456f92e9155a4a2422540098006274c56481eb005a1bac05e817700b2003c1188adf15ba116465390bb0c5a00fc004400f801e42ec00b400f95c22b24573904f0042488c05f8b0b137e35c2001c00f005a161c001808702ca2b545908039003a4e4a01cc04f08a2091a00ec00325d2288424780188007000c081805725e20542001c17700b202f406f8039001208c405d801d015a02ac89e80c3000500e601c804f08a202da01cc0f1003e05dc02c802d017a01c489e8e33007205b401e80db156a48ec0988801015e02c40598f21009a034c0448179002a026c3878f29043a01140ba867b14ca023a01ec17700b218b46d2823d006600f40668ecc807300b4010805301b62ad45bf904f13a200e4567405382ee36940198053019a1e14003407182ee016401680bd01be1a14038807708a20ba403e808d216209fc06d8ab50a861ba48af8e5f047602a4566407d805a05dc03e809d009a036c0458ab4809f010428d804e8067348401940598066025402c4097847e025a01ac0ff00b100160028034818f4fa402c407d80fa0162061c0051fd9030611f8126817f079402c40bb84c2016205cc11100b100960128032815700146d640a9a06200ca053c45b006502960618032814700146e0409d9966016204cc005045d020e02c80051e6501d63e9805880b721c4019405384d20162026c24d0065012e1378058809318c402c4045800a35ea020c0051b2100ee0028dc6806f001468f4031800a346a014c0051b09002e0028dc880030164002800b000a000403180110d0a0a0c015837900360a1c2d480288057004479586848003028c00080050022006c1bc802b05020a1c28e8171000a373477d8d8314ce35f2015c00500c6006c017828327264ba413580ab0552031c11680c30da209348e38cef19960622000c0050022006c19c8db71b76000468d8671028e278a014c0051b6e346c6c18343000500760028d88803300146db40179c6602da00ac0050b51003e0028dba800f3664002c059000a003400a801900223eb400c8011002a001405180070152003c51986c72221001e05180070032006c008801f00be0de400a8005007e005c0888169242214640618c17074e1b1c0d18fa110c603845e491fb2201005e090826b2725001e00c8011000e00560028015001b0ce47fc813d00961a140068ba31641005600280190022006c00a807506f2007c001803b0e160b649e080291c01005600a8019003600441bc8061003e000c0228c5f0e161d3400b87a11446284c041846b25d22e1a00ac019003600441bc8061000a1a141428da50146007c00a8aae8033007c0028103142203ec029805702a2007438584cb1d5d0016002801900823cac01540238de6050200cc00500c2004400f83790006317c69f870b0e9a1e8400b8083006d005e6a491b126b23b2a00ac23f1b56197c759800f16be1d449e0400f802a3dca003c0ff04623acc29d90fd25fe4aa427983a10539001685a8005000e003c127801700663efc17f8051005a008406090dd01cd005e0078005000e4ba4096400f800a001c00f8dab26ba00c410987451e5201449d380a3047e001c028935d003e0a545af8fe92781001e05e80df26ba009c378823101460254004800f03f243bc00380a6801f009c32f82310de24d7401080bd0062007c003800f17ce37f400b80db22a63f7a003c2e9000e) (ReplayFast.packedGroup 1 0x2000c7d68011003e00040018fbf022e009c02892b90029000e000800500d2000c030800701260024043847700310026000802d0126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26952 : (runProg 6 (evenMask 217) (s26952,get4 s26952 0) p26952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h76 h82 h84 h86 h88 h92 h102 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R (R Z4976 u26 26) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2140,Z6070,Z2140,Z2140⟩,⟨(R u49 Z2920 49),(R Z7429 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4084 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1320,(R (R Z5317 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2273,(R (R Z6575 u40 40) u104 104),Z2273,Z2273⟩,⟨(R (R Z3119 u92 92) u116 116),Z7726,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4368 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R (R Z5398 u22 22) u86 86) u106 106),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7012,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7837 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z695,(R (R Z4784 u22 22) u86 86),Z695,Z695⟩,⟨Z1832,(R Z5634 u106 106),Z1832,Z1832⟩,⟨Z2653,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2653,Z2653⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5015 u76 76),Z1023,Z1023⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z2971,(R (R (R Z7615 u40 40) u104 104) u116 116),Z2971,Z2971⟩⟩,⟨⟨Z284,(R Z4164 u106 106),Z284,Z284⟩,⟨Z1364,(R (R (R Z5336 u22 22) u26 26) u86 86),Z1364,Z1364⟩,⟨Z2319,(R (R Z6645 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3182,Z7754,Z3182,Z3182⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4464,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1630 u24 24),(R (R (R Z5417 u22 22) u86 86) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),(R Z7049 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨Z715,(R (R Z4825 u26 26) u126 126),Z715,Z715⟩,⟨Z1911,Z5750,Z1911,Z1911⟩,⟨(R u113 Z2732 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3863,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1142,(R Z5054 u76 76),Z1142,Z1142⟩,⟨Z2230,(R (R Z6323 u40 40) u104 104),Z2230,Z2230⟩,⟨Z3018,(R Z7650 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4270 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1452,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨Z2351,(R (R Z6894 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R (R Z7780 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4620 u102 102) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1733,(R (R Z5535 u26 26) u106 106),Z1733,Z1733⟩,⟨(R u113 Z2533 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨(R u15 Z736 15),(R Z4885 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1944,(R (R Z5799 u102 102) u106 106),Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7278 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3683⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z3986 u22 22) u86 86),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1235,(R Z5102 u26 26),Z1235,Z1235⟩,⟨Z2250,(R Z6490 u92 92),Z2250,Z2250⟩,⟨Z3075,(R Z7683 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4304 u22 22) u86 86),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1495,(R (R Z5378 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2368,(R Z6978 u92 92),Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4708 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R (R (R Z5571 u26 26) u106 106) u126 126),Z1791,Z1791⟩,⟨(R u49 Z2550 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3536⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2084,(R Z5839 u106 106),Z2084,Z2084⟩,⟨(R u127 Z2847 127),(R Z7357 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4984 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2144,Z6082,Z2144,Z2144⟩,⟨(R u49 Z2932 49),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R Z4098 u76 76),Z247,Z247⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5323 u22 22) u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2289 u106 106),(R (R Z6603 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7734 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z463,(R Z4404 u26 26),Z463,Z463⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R Z2475 u40 40),(R (R Z7018 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,Z7845,Z3325,Z3325⟩⟩,⟨⟨Z703,(R (R Z4788 u22 22) u86 86),Z703,Z703⟩,⟨(R u68 Z1848 68),Z5650,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z2668,Z2668⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R (R Z5023 u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2162,Z6162,Z2162,Z2162⟩,⟨(R Z2988 u26 26),Z7623,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4180,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5340 u22 22) u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2329,(R (R Z6650 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3194,Z7759,Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4504,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),(R Z7062 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨Z719,Z4836,Z719,Z719⟩,⟨(R Z1919 u102 102),(R Z5757 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u88 Z1159 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2237,Z6415,Z2237,Z2237⟩,⟨(R u63 Z3036 63),(R (R Z7664 u92 92) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R (R Z5363 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2355,(R Z6907 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4648 u126 126),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1737,(R (R Z5542 u26 26) u102 102),Z1737,Z1737⟩,⟨(R u113 Z2537 113),Z7132,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3491⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1998 u40 40),(R Z5805 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,(R Z7285 u82 82),Z2806,Z2806⟩,Z3697⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,⟨Z1262,(R Z5159 u102 102),Z1262,Z1262⟩,⟨Z2254,(R Z6522 u116 116),Z2254,Z2254⟩,⟨Z3085,Z7692,Z3085,Z3085⟩⟩,⟨⟨Z406,(R (R (R Z4312 u22 22) u86 86) u126 126),Z406,Z406⟩,⟨Z1500,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1500,Z1500⟩,⟨Z2378,(R (R Z6985 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,(R Z5599 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2575 113),(R Z7160 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3557⟩,⟨⟨(R u15 Z763 15),(R Z4955 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2107,(R (R Z5852 u106 106) u126 126),Z2107,Z2107⟩,⟨Z2855,(R Z7369 u83 83),Z2855,Z2855⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5003 u76 76) u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2148,Z6098,Z2148,Z2148⟩,⟨(R u113 Z2947 113),Z7485,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z260,(R Z4112 u76 76),Z260,Z260⟩,⟨(R Z1339 u82 82),(R (R (R Z5327 u22 22) u26 26) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2293 u76 76),(R (R Z6631 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3137 63),Z7744,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4432,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5408 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2479 u40 40),Z7026,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3375⟩,⟨⟨Z707,(R (R (R Z4792 u22 22) u86 86) u106 106),Z707,Z707⟩,⟨Z1871,(R Z5719 u102 102),Z1871,Z1871⟩,⟨(R Z2672 u20 20),(R (R (R Z7235 u82 82) u92 92) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R (R (R Z5028 u76 76) u102 102) u126 126),Z1065,Z1065⟩,⟨Z2212,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2212,Z2212⟩,⟨Z2995,(R (R Z7640 u92 92) u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4255 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1401,(R (R Z5344 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2342,Z6674,Z2342,Z2342⟩,⟨Z3198,Z7765,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z518 15),(R Z4564 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5509 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3451⟩,⟨⟨Z723,Z4855,Z723,Z723⟩,⟨Z1930,(R Z5772 u106 106),Z1930,Z1930⟩,⟨Z2755,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2755,Z2755⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R u127 Z3050 127),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4292 u22 22) u86 86),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1480,(R (R Z5369 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2360,(R Z6915 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4664 u106 106),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5552 u26 26) u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2542 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R (R Z5813 u102 102) u126 126),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z7292 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4032,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1268,(R Z5174 u106 106),Z1268,Z1268⟩,⟨Z2258,(R (R Z6543 u40 40) u104 104),Z2258,Z2258⟩,⟨Z3091,(R (R Z7705 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),Z4340,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1516,Z1516⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z6994 u40 40) u104 104),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3296 127),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z682,(R Z4738 u76 76),Z682,Z682⟩,⟨Z1813,(R Z5607 u126 126),Z1813,Z1813⟩,⟨(R u49 Z2596 49),Z7166,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3578⟩,⟨⟨(R u15 Z767 15),(R (R Z4966 u26 26) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R Z5872 u126 126),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,(R Z5010 u76 76),Z937,Z937⟩,⟨Z2152,Z6130,Z2152,Z2152⟩,⟨(R u113 Z2956 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4136 u26 26),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1350,(R (R (R (R Z5331 u22 22) u26 26) u86 86) u102 102),Z1350,Z1350⟩,⟨Z2313,(R (R Z6640 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u127 Z3164 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4448,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5413 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2502 u104 104),(R Z7043 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3394⟩,⟨⟨Z711,(R (R Z4796 u22 22) u86 86),Z711,Z711⟩,⟨Z1893,(R (R Z5724 u102 102) u126 126),Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R (R Z5040 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2219,(R Z6302 u92 92),Z2219,Z2219⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z7646 u92 92),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4262 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5350 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2347,(R Z6706 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z7776 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4596 u102 102) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,(R Z5517 u26 26),Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨(R u15 Z730 15),(R Z4870 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z5786,Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5084 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2246,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2246,Z2246⟩,⟨(R u127 Z3062 127),(R Z7674 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z4298 u22 22) u86 86),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1490,(R (R (R Z5373 u22 22) u86 86) u102 102),Z1490,Z1490⟩,⟨Z2364,(R Z6974 u92 92),Z2364,Z2364⟩,⟨Z3264,Z7811,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R (R Z5566 u26 26) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2546 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2027 u104 104),(R Z5818 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,(R (R (R Z5313 u22 22) u26 26) u86 86),Z1283,Z1283⟩,⟨Z2262,(R Z6558 u116 116),Z2262,Z2262⟩,⟨Z3096,(R (R Z7716 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1527,(R (R Z5394 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7000,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z690,(R Z4747 u76 76),Z690,Z690⟩,⟨Z1818,(R Z5619 u102 102),Z1818,Z1818⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3585⟩,⟨⟨(R u79 Z788 79),(R (R Z4971 u26 26) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2135,(R Z6054 u92 92),Z2135,Z2135⟩,⟨(R u88 Z2889 88),(R (R Z7389 u83 83) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4977 u26 26) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2141,(R (R Z6074 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4088 u76 76) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1321,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1321,Z1321⟩,⟨Z2274,Z6586,Z2274,Z2274⟩,⟨(R Z3120 u92 92),(R Z7727 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z455,(R Z4372 u26 26),Z455,Z455⟩,⟨(R Z1549 u126 126),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7014,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z7839,Z3321,Z3321⟩⟩,⟨⟨Z696,(R (R (R Z4785 u22 22) u26 26) u86 86),Z696,Z696⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z5636 u106 106),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2655,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2655,Z2655⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R Z5017 u76 76),Z1037,Z1037⟩,⟨Z2157,Z6150,Z2157,Z2157⟩,⟨Z2977,(R (R Z7616 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R Z294 u86 86),Z4168,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1366,(R (R (R Z5337 u22 22) u26 26) u86 86),Z1366,Z1366⟩,⟨Z2326,(R (R Z6646 u40 40) u104 104),Z2326,Z2326⟩,⟨Z3184,Z7755,Z3184,Z3184⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4480 u102 102),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1631 u24 24),(R (R Z5422 u26 26) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R Z7052 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3418⟩,⟨⟨Z716,Z4827,Z716,Z716⟩,⟨Z1912,(R Z5752 u126 126),Z1912,Z1912⟩,⟨(R u113 Z2733 113),(R Z7251 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R (R Z5073 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2231,Z6326,Z2231,Z2231⟩,⟨(R u63 Z3023 63),(R Z7651 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4272 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1456,(R (R Z5359 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2352,Z6895,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z568,Z4628,Z568,Z568⟩,⟨Z1734,(R Z5538 u26 26),Z1734,Z1734⟩,⟨(R u113 Z2534 113),Z7127,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1945 u40 40),(R (R Z5800 u102 102) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z7282 u82 82),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3684⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z3988 u22 22) u86 86),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1256 u26 26),(R Z5112 u26 26),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2251,Z6499,Z2251,Z2251⟩,⟨Z3079,(R Z7684 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R (R Z4306 u22 22) u86 86),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1496,(R (R Z5379 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2369,(R (R Z6979 u92 92) u116 116),Z2369,Z2369⟩,⟨(R u63 Z3269 63),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4712,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,(R (R Z5576 u26 26) u126 126),Z1796,Z1796⟩,⟨(R u49 Z2551 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3542⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2087,(R Z5841 u106 106),Z2087,Z2087⟩,⟨(R u127 Z2849 127),(R Z7361 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4987 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R u113 Z2940 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,(R Z4100 u76 76),Z249,Z249⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5324 u22 22) u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6618 u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3124,Z7736,Z3124,Z3124⟩⟩,⟨⟨Z470,(R Z4408 u26 26),Z470,Z470⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5404 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2476 u40 40),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3326,(R Z7847 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z704,(R (R Z4789 u22 22) u86 86),Z704,Z704⟩,⟨(R u68 Z1853 68),(R Z5708 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2669 u20 20),(R (R Z7232 u82 82) u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R (R Z5025 u76 76) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z6183 u82 82),Z2189,Z2189⟩,⟨(R Z2989 u26 26),Z7629,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4188 u126 126),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1390 u92 92),(R (R Z5341 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2330,(R (R Z6651 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3195,(R Z7760 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z512,(R Z4512 u126 126),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5451,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),(R Z7063 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3436⟩,⟨⟨Z720,(R Z4840 u102 102),Z720,Z720⟩,⟨(R Z1920 u102 102),(R Z5759 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),(R Z7255 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,(R (R Z5077 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2238,(R (R Z6422 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R Z7665 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1471,Z1471⟩,⟨Z2357,(R Z6909 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R (R Z7798 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z587 u4 4),(R Z4652 u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5544 u26 26) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2538 113),Z7133,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3493⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2001 u40 40),(R Z5807 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R Z7286 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4004,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1264,(R Z5160 u102 102),Z1264,Z1264⟩,⟨Z2255,Z6534,Z2255,Z2255⟩,⟨Z3086,Z7693,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),(R Z4316 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),Z1503,Z1503⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),Z6988,(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3273 63),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4728 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z5601 u106 106),Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u116 116),Z7162,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3559⟩,⟨⟨(R u15 Z764 15),(R (R Z4957 u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2108,Z5858,Z2108,Z2108⟩,⟨Z2859,(R (R (R Z7377 u40 40) u83 83) u104 104),Z2859,Z2859⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5005 u76 76) u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2149,Z6110,Z2149,Z2149⟩,⟨(R u113 Z2952 113),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z262,(R Z4116 u76 76),Z262,Z262⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R (R Z5328 u22 22) u26 26) u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6634 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),Z7746,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z481,(R Z4436 u102 102),Z481,Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5409 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2492,Z7030,Z2492,Z2492⟩,Z3378⟩,⟨⟨Z708,(R (R Z4793 u22 22) u86 86),Z708,Z708⟩,⟨Z1873,(R Z5721 u102 102),Z1873,Z1873⟩,⟨(R Z2673 u20 20),(R (R Z7236 u82 82) u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1069,(R (R Z5036 u76 76) u106 106),Z1069,Z1069⟩,⟨Z2214,(R (R Z6222 u82 82) u116 116),Z2214,Z2214⟩,⟨Z3006,(R Z7642 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4256 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1404,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1404,Z1404⟩,⟨Z2343,(R Z6690 u116 116),Z2343,Z2343⟩,⟨Z3200,(R Z7766 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),Z4568,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5510 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z7101,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨(R u15 Z726 15),Z4857,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1931,Z5775,Z1931,Z1931⟩,⟨Z2767,(R Z7270 u82 82),Z2767,Z2767⟩,Z3656⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2243,(R Z6454 u92 92),Z2243,Z2243⟩,⟨(R u127 Z3051 127),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z4294 u22 22) u86 86),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1481,(R (R Z5370 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2361,(R (R (R Z6925 u40 40) u83 83) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4668 u106 106),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1765,(R (R Z5553 u26 26) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z7141,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3500⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2019,(R (R Z5815 u102 102) u126 126),Z2019,Z2019⟩,⟨(R u63 Z2824 63),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4057 u22 22) u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,Z5183,Z1273,Z1273⟩,⟨Z2259,Z6546,Z2259,Z2259⟩,⟨Z3092,(R (R Z7713 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),(R Z4344 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5388 u22 22) u86 86) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R (R (R Z2399 u102 102) u106 106) u126 126),Z6995,(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R (R Z2399 u102 102) u106 106) u126 126)⟩,⟨(R u127 Z3297 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z683,(R Z4740 u76 76),Z683,Z683⟩,⟨Z1814,(R Z5608 u102 102),Z1814,Z1814⟩,⟨(R u49 Z2597 49),(R Z7167 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3579⟩,⟨⟨(R u15 Z768 15),(R (R Z4968 u26 26) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),Z6030,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7381 u40 40) u83 83) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z939 u20 20),(R (R Z5011 u76 76) u126 126),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2153,Z6134,Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R (R Z7612 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u22 22),Z4140,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1356,(R (R (R Z5332 u22 22) u26 26) u86 86),Z1356,Z1356⟩,⟨Z2315,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2315,Z2315⟩,⟨(R u127 Z3165 127),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4452,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1606,(R (R (R Z5414 u22 22) u86 86) u126 126),Z1606,Z1606⟩,⟨Z2503,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2503,Z2503⟩,Z3395⟩,⟨⟨Z712,(R (R Z4797 u22 22) u86 86),Z712,Z712⟩,⟨Z1894,(R Z5734 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R Z7243 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),(R Z5043 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2223,Z6310,Z2223,Z2223⟩,⟨(R Z3015 u106 106),(R Z7647 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4264 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5351 u22 22) u86 86) u126 126),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2348,Z6710,Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R (R Z7777 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4600 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1723,(R Z5519 u26 26),Z1723,Z1723⟩,⟨(R u113 Z2530 113),(R Z7112 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨(R u15 Z731 15),(R Z4871 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,(R (R Z5796 u102 102) u106 106),Z1941,Z1941⟩,⟨(R Z2778 u22 22),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5085 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2247,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2247,Z2247⟩,⟨(R u127 Z3063 127),(R Z7676 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z4299 u22 22) u86 86),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1491,(R (R Z5374 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2365,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2365,Z2365⟩,⟨(R u63 Z3265 63),Z7813,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,(R (R Z5567 u26 26) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2547 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3519⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u104 104),(R Z5819 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),(R Z7349 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4072 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,(R (R Z5314 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2263,Z6570,Z2263,Z2263⟩,⟨Z3100,Z7722,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z447 65),Z4357,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1529,(R (R Z5395 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7002 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u126 126),(R (R Z7832 u40 40) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z691,(R Z4749 u76 76),Z691,Z691⟩,⟨Z1820,(R Z5621 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2632 113),(R (R Z7183 u82 82) u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4972 u26 26) u76 76) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2137,Z6058,Z2137,Z2137⟩,⟨(R u88 Z2900 88),(R Z7391 u83 83),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4978 u26 26) u76 76) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2142,(R (R Z6075 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u49 Z2927 49),(R (R Z7454 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4092 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,(R (R Z5319 u22 22) u86 86),Z1324,Z1324⟩,⟨Z2276,Z6587,Z2276,Z2276⟩,⟨(R (R Z3121 u92 92) u116 116),Z7729,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z459,(R Z4392 u26 26),Z459,Z459⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R (R Z5400 u22 22) u86 86) u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7016 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R Z7841 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z697,(R (R Z4786 u22 22) u86 86),Z697,Z697⟩,⟨(R (R Z1843 u4 4) u40 40),Z5639,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2659,(R Z7222 u82 82),Z2659,Z2659⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),(R Z5019 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2158,Z6154,Z2158,Z2158⟩,⟨Z2986,(R (R Z7617 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z295 u102 102),Z4172,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1383,(R (R (R Z5338 u22 22) u26 26) u86 86),Z1383,Z1383⟩,⟨Z2327,(R (R Z6647 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3188,(R Z7756 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4484,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1655 u92 92),Z5432,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2511 49),(R Z7058 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3420⟩,⟨⟨Z717,(R Z4829 u102 102),Z717,Z717⟩,⟨Z1913,(R Z5753 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2738 113),(R Z7252 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5074 u22 22) u26 26) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,Z6346,Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4274 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1464,(R (R Z5360 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2353,Z6900,Z2353,Z2353⟩,⟨(R u127 Z3249 127),(R Z7788 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z569,Z4636,Z569,Z569⟩,⟨Z1735,(R Z5539 u26 26),Z1735,Z1735⟩,⟨(R u113 Z2535 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩,⟨⟨(R u15 Z741 15),(R (R Z4907 u26 26) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R (R (R Z5801 u102 102) u106 106) u126 126),Z1977,Z1977⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z7283 u82 82),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3686⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3992,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1259 u26 26),(R Z5118 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2252,(R (R Z6506 u40 40) u104 104),Z2252,Z2252⟩,⟨Z3080,(R Z7687 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4308 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1497,(R (R Z5380 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2370,(R Z6980 u92 92),Z2370,Z2370⟩,⟨(R u63 Z3270 63),(R (R Z7821 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4716,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,(R (R Z5583 u26 26) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2572 113),Z7158,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3553⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2104,(R Z5843 u106 106),Z2104,Z2104⟩,⟨(R u127 Z2850 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4988 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2146,(R Z6090 u116 116),Z2146,Z2146⟩,⟨(R u113 Z2943 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z251,(R Z4104 u76 76),Z251,Z251⟩,⟨(R Z1337 u92 92),(R (R Z5325 u22 22) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6626,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,(R (R Z4420 u26 26) u126 126),Z472,Z472⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5405 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,(R (R Z7020 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3328,Z7851,Z3328,Z3328⟩⟩,⟨⟨Z705,(R (R (R Z4790 u22 22) u86 86) u102 102),Z705,Z705⟩,⟨(R u68 Z1859 68),Z5715,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2670 u20 20),(R (R Z7233 u82 82) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z5026 u76 76) u102 102),Z1063,Z1063⟩,⟨Z2191,(R Z6194 u82 82),Z2191,Z2191⟩,⟨(R Z2990 u26 26),(R (R (R Z7636 u40 40) u92 92) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4253 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5342 u22 22) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2338,Z6658,Z2338,Z2338⟩,⟨Z3196,Z7762,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z513 15),(R Z4520 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2521 49),(R Z7067 u83 83),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3437⟩,⟨⟨Z721,(R Z4850 u102 102),Z721,Z721⟩,⟨(R Z1922 u102 102),(R Z5768 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),(R Z7256 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1181 u83 83),(R (R Z5078 u22 22) u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2240,(R (R Z6423 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u127 Z3045 127),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R (R Z4282 u22 22) u86 86),Z349,Z349⟩,⟨Z1478,(R (R Z5365 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2358,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z588,(R Z4656 u106 106),Z588,Z588⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5547 u26 26),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2540 113),(R Z7134 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2002 u40 40),(R (R Z5810 u102 102) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z7290 u82 82) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4020,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1265,(R Z5161 u102 102),Z1265,Z1265⟩,⟨Z2256,(R (R Z6541 u40 40) u104 104),Z2256,Z2256⟩,⟨Z3087,Z7696,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z415 1),Z4320,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1504,Z1504⟩,⟨(R (R Z2396 u102 102) u106 106),Z6990,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),(R (R Z7825 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z671,Z671⟩,⟨Z1810,Z5604,Z1810,Z1810⟩,⟨Z2594,Z7163,Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u15 Z765 15),(R Z4963 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2109,(R Z5870 u126 126),Z2109,Z2109⟩,⟨Z2860,(R (R (R Z7378 u40 40) u83 83) u104 104),Z2860,Z2860⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5008 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2150,Z6118,Z2150,Z2150⟩,⟨(R u113 Z2953 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4126 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,(R (R (R Z5329 u22 22) u26 26) u86 86),Z1341,Z1341⟩,⟨Z2295,(R (R Z6635 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4440,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5411 u22 22) u86 86) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2493,Z7032,Z2493,Z2493⟩,Z3380⟩,⟨⟨Z709,(R (R Z4794 u22 22) u86 86),Z709,Z709⟩,⟨Z1879,(R Z5722 u102 102),Z1879,Z1879⟩,⟨Z2700,(R (R Z7237 u82 82) u92 92),Z2700,Z2700⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R (R Z5037 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2217,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2217,Z2217⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7644 u92 92),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4258 u22 22) u26 26) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,(R (R Z5348 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2344,Z6698,Z2344,Z2344⟩,⟨Z3201,(R Z7767 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),Z4580,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5511 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z7106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3454⟩,⟨⟨(R u15 Z727 15),(R Z4859 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1932,Z5777,Z1932,Z1932⟩,⟨Z2774,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2774,Z2774⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 Z1216 88),(R (R Z5082 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2244,(R Z6462 u92 92),Z2244,Z2244⟩,⟨(R u127 Z3057 127),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4296 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1482,(R (R Z5371 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2362,(R (R Z6964 u40 40) u104 104),Z2362,Z2362⟩,⟨(R u127 Z3261 127),Z7803,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4672 u106 106) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R (R Z5555 u26 26) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2024 u104 104),(R (R Z5816 u102 102) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1277,Z5188,Z1277,Z1277⟩,⟨Z2260,Z6550,Z2260,Z2260⟩,⟨Z3093,(R (R Z7714 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),Z4348,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R (R Z5389 u22 22) u86 86) u102 102) u126 126),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u126 126),Z6997,(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R (R Z2400 u102 102) u106 106) u126 126)⟩,⟨(R u127 Z3298 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,(R (R Z4742 u76 76) u102 102),Z688,Z688⟩,⟨Z1815,Z5615,Z1815,Z1815⟩,⟨(R u49 Z2598 49),Z7169,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3581⟩,⟨⟨(R u79 Z786 79),(R (R Z4969 u26 26) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2133 u106 106),Z6042,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7382 u40 40) u83 83) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z5012 u76 76) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2154,(R (R Z6142 u40 40) u104 104),Z2154,Z2154⟩,⟨Z2965,(R (R Z7613 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z273 u22 22),Z4152,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1357,(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),Z1357,Z1357⟩,⟨Z2316,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2316,Z2316⟩,⟨(R u127 Z3166 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z491,Z4456,Z491,Z491⟩,⟨(R Z1628 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2504 u104 104),(R Z7047 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3397⟩,⟨⟨Z713,(R (R (R Z4798 u22 22) u86 86) u126 126),Z713,Z713⟩,⟨Z1896,(R Z5736 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2727 113),(R Z7244 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3860,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1075,(R Z5045 u76 76),Z1075,Z1075⟩,⟨Z2224,Z6315,Z2224,Z2224⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7648 u92 92),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4266 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5352 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2349,(R Z6884 u82 82),Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4604 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1729,(R (R Z5525 u26 26) u106 106),Z1729,Z1729⟩,⟨(R u113 Z2531 113),(R Z7113 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨(R u15 Z732 15),(R Z4873 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,(R (R Z5797 u102 102) u106 106),Z1942,Z1942⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R (R Z7276 u40 40) u82 82) u104 104),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3672⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3885,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5086 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2248,(R Z6478 u92 92),Z2248,Z2248⟩,⟨Z3068,(R Z7677 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4300 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1493,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1493,Z1493⟩,⟨Z2366,(R Z6976 u92 92),Z2366,Z2366⟩,⟨(R u63 Z3266 63),Z7814,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4696,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R (R Z5568 u26 26) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2548 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3521⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z5821 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4076 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R (R Z5315 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2264,Z6571,Z2264,Z2264⟩,⟨Z3109,Z7723,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z449 65),Z4359,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1532,(R (R (R Z5396 u22 22) u86 86) u126 126),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7833,Z3317,Z3317⟩⟩,⟨⟨Z693,(R (R Z4752 u22 22) u86 86),Z693,Z693⟩,⟨Z1821,(R Z5623 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R (R Z7186 u82 82) u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3594⟩,⟨⟨(R u79 Z793 79),(R (R Z4973 u26 26) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2138,Z6062,Z2138,Z2138⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7394 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4982 u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2143,Z6078,Z2143,Z2143⟩,⟨(R u49 Z2929 49),(R (R Z7469 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z244,(R (R Z4096 u76 76) u106 106),Z244,Z244⟩,⟨Z1333,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1333,Z1333⟩,⟨Z2285,(R (R Z6602 u40 40) u104 104),Z2285,Z2285⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7731 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z460,(R Z4400 u26 26),Z460,Z460⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R (R Z5401 u22 22) u86 86) u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2454,(R (R Z7017 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3324,(R Z7843 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z702,(R (R Z4787 u22 22) u86 86),Z702,Z702⟩,⟨Z1846,Z5648,Z1846,Z1846⟩,⟨Z2664,(R (R Z7228 u82 82) u92 92),Z2664,Z2664⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2159,(R Z6158 u116 116),Z2159,Z2159⟩,⟨(R Z2987 u26 26),Z7622,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4176,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u126 126),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2328,(R (R Z6649 u40 40) u104 104),Z2328,Z2328⟩,⟨Z3190,Z7758,Z3190,Z3190⟩⟩,⟨⟨(R Z510 u106 106),Z4500,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1659,(R Z5434 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2514 49),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3432⟩,⟨⟨Z718,(R Z4831 u106 106),Z718,Z718⟩,⟨(R Z1918 u102 102),(R Z5755 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),(R Z7253 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4276 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1465,(R (R (R Z5362 u22 22) u86 86) u126 126),Z1465,Z1465⟩,⟨Z2354,(R (R Z6905 u82 82) u92 92),Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z7793,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z581,Z4640,Z581,Z581⟩,⟨Z1736,(R Z5540 u26 26),Z1736,Z1736⟩,⟨(R u113 Z2536 113),Z7131,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩,⟨⟨(R u79 Z742 79),(R Z4910 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,(R Z5803 u102 102),Z1989,Z1989⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R Z7284 u82 82) u116 116),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3688⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R Z3996 u26 26),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨(R Z1260 u26 26),(R (R Z5158 u102 102) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2253,(R (R Z6507 u40 40) u104 104),Z2253,Z2253⟩,⟨Z3084,(R (R Z7690 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R (R Z4310 u22 22) u86 86) u126 126),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1499,(R (R (R Z5381 u22 22) u86 86) u126 126),Z1499,Z1499⟩,⟨Z2372,(R Z6981 u92 92),Z2372,Z2372⟩,⟨(R u63 Z3271 63),(R (R Z7822 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4720 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,Z5598,Z1798,Z1798⟩,⟨(R u113 Z2573 113),Z7159,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3555⟩,⟨⟨(R u15 Z762 15),(R Z4953 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2105,(R Z5848 u106 106),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R Z7365 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3774,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4989 u76 76),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2147,Z6094,Z2147,Z2147⟩,⟨(R u113 Z2946 113),Z7479,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,(R Z4108 u76 76),Z258,Z258⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R (R Z5326 u22 22) u86 86) u126 126),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6630 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),Z7743,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z474,Z4428,Z474,Z474⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5406 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u40 40),(R (R Z7021 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3372,(R Z7852 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z706,(R (R Z4791 u22 22) u86 86),Z706,Z706⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5718 u102 102) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2671 u20 20),(R (R Z7234 u82 82) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3842,Z35,Z35⟩,⟨Z1064,(R (R Z5027 u76 76) u102 102),Z1064,Z1064⟩,⟨Z2211,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2211,Z2211⟩,⟨(R Z2991 u26 26),(R Z7638 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z300,(R (R Z4254 u22 22) u86 86),Z300,Z300⟩,⟨Z1400,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1400,Z1400⟩,⟨Z2340,Z6670,Z2340,Z2340⟩,⟨Z3197,Z7764,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z517 15),Z4548,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z7097,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3439⟩,⟨⟨Z722,(R Z4852 u106 106),Z722,Z722⟩,⟨Z1929,(R Z5769 u106 106),Z1929,Z1929⟩,⟨Z2753,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2753,Z2753⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R (R (R Z4288 u22 22) u86 86) u106 106),Z353,Z353⟩,⟨Z1479,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1479,Z1479⟩,⟨Z2359,(R Z6913 u82 82),Z2359,Z2359⟩,⟨(R u127 Z3256 127),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4660 u106 106),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R Z1762 u106 106),(R (R Z5551 u26 26) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,Z7136,Z2541,Z2541⟩,Z3496⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R Z5812 u102 102),Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R (R Z7291 u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4024 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1267,(R Z5163 u102 102),Z1267,Z1267⟩,⟨Z2257,(R (R Z6542 u40 40) u104 104),Z2257,Z2257⟩,⟨Z3088,(R (R Z7698 u40 40) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z426 1),Z4332,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1510,Z1510⟩,⟨(R (R Z2397 u106 106) u126 126),Z6993,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3295 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z676,(R (R (R Z4735 u22 22) u76 76) u86 86),Z676,Z676⟩,⟨Z1812,Z5605,Z1812,Z1812⟩,⟨(R u49 Z2595 49),(R Z7164 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3575⟩,⟨⟨(R u15 Z766 15),(R Z4964 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2122,(R Z5871 u126 126),Z2122,Z2122⟩,⟨Z2870,(R (R (R Z7379 u40 40) u83 83) u104 104),Z2870,Z2870⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5009 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2151,(R Z6122 u92 92),Z2151,Z2151⟩,⟨(R u113 Z2955 113),(R (R Z7598 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4128 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1343,(R (R (R Z5330 u22 22) u26 26) u86 86),Z1343,Z1343⟩,⟨Z2300,(R (R Z6639 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7749 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4444 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5412 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2501 u104 104),(R Z7034 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3392⟩,⟨⟨Z710,(R (R Z4795 u22 22) u86 86),Z710,Z710⟩,⟨Z1892,(R Z5723 u102 102),Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R Z7238 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),(R (R Z5038 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2218,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2218,Z2218⟩,⟨(R Z3013 u126 126),(R (R (R Z7645 u40 40) u92 92) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4260 u22 22) u26 26) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5349 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2345,(R Z6702 u116 116),Z2345,Z2345⟩,⟨Z3203,(R (R Z7769 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R Z4592 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5512 u26 26) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R Z7108 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3455⟩,⟨⟨(R u15 Z728 15),(R (R Z4869 u102 102) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,Z5784,Z1933,Z1933⟩,⟨(R Z2775 u22 22),(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3665⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1217 88),(R (R Z5083 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2245,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2245,Z2245⟩,⟨(R u127 Z3061 127),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R (R Z4297 u22 22) u86 86),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1483,(R (R (R Z5372 u22 22) u86 86) u126 126),Z1483,Z1483⟩,⟨Z2363,(R Z6972 u92 92),Z2363,Z2363⟩,⟨(R u127 Z3263 127),Z7807,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,(R (R (R Z5558 u26 26) u102 102) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2545 49),Z7147,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3506⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2025 u104 104),(R Z5817 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R Z5192 u126 126),Z1282,Z1282⟩,⟨Z2261,Z6554,Z2261,Z2261⟩,⟨Z3094,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5393 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6999,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3299 127),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z689,(R (R Z4744 u76 76) u106 106),Z689,Z689⟩,⟨Z1817,(R (R Z5618 u102 102) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2609 49),(R Z7171 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3582⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4970 u26 26) u76 76) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2134 u106 106),Z6050,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7387 u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R Z5014 u76 76) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2155,(R (R Z6143 u40 40) u104 104),Z2155,Z2155⟩,⟨Z2966,(R (R Z7614 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨Z275,Z4160,Z275,Z275⟩,⟨Z1361,(R (R (R Z5334 u22 22) u26 26) u86 86),Z1361,Z1361⟩,⟨Z2318,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2318,Z2318⟩,⟨(R Z3175 u126 126),(R (R Z7753 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z502,Z4460,Z502,Z502⟩,⟨Z1629,(R (R (R Z5416 u22 22) u86 86) u126 126),Z1629,Z1629⟩,⟨(R Z2505 u104 104),(R Z7048 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3399⟩,⟨⟨Z714,(R Z4804 u102 102),Z714,Z714⟩,⟨Z1897,Z5748,Z1897,Z1897⟩,⟨(R u113 Z2731 113),(R Z7249 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z5052 u76 76),Z1129,Z1129⟩,⟨Z2229,(R (R Z6322 u40 40) u104 104),Z2229,Z2229⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z7649 u92 92) u116 116),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4268 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,(R (R Z5353 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2350,Z6891,Z2350,Z2350⟩,⟨(R u63 Z3241 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4616 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1730,(R (R Z5533 u26 26) u102 102),Z1730,Z1730⟩,⟨(R u113 Z2532 113),(R Z7117 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3464⟩,⟨⟨(R u15 Z735 15),(R (R Z4875 u102 102) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R (R Z5798 u102 102) u106 106),Z1943,Z1943⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R (R Z7277 u40 40) u82 82) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3680⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3980,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5087 u22 22) u86 86) u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2249,(R Z6486 u92 92),Z2249,Z2249⟩,⟨Z3071,(R (R Z7679 u92 92) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R Z4302 u22 22) u86 86),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1494,(R (R Z5376 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2367,(R Z6977 u92 92),Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R (R Z7818 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4700,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R (R Z5569 u26 26) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2549 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨Z758,(R (R (R Z4948 u22 22) u76 76) u86 86),Z758,Z758⟩,⟨Z2083,(R Z5838 u106 106),Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R Z7356 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4080 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R (R Z5316 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2265,(R (R Z6574 u40 40) u104 104),Z2265,Z2265⟩,⟨(R Z3118 u116 116),(R Z7724 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1538,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7009 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z7836,Z3318,Z3318⟩⟩,⟨⟨Z694,Z4757,Z694,Z694⟩,⟨Z1826,(R (R Z5624 u102 102) u126 126),Z1826,Z1826⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7194 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3595⟩,⟨⟨(R u79 Z794 79),(R (R Z4975 u26 26) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2139,Z6066,Z2139,Z2139⟩,⟨Z2912,(R (R (R Z7427 u40 40) u92 92) u104 104),Z2912,Z2912⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26952 ok26952)
