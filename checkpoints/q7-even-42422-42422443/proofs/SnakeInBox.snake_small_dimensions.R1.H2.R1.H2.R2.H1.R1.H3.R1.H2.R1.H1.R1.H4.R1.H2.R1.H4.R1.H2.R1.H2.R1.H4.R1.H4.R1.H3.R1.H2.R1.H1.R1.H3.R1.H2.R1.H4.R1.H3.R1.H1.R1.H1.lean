import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s33643 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359031) (lf 9002920925262728740900) (lf 90119)) (node (lf 10805813393) (lf 94567664025616) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297862) (lf 1062972116733624328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 1044909887320358920) (lf 7315742763) (lf 7315742763))) (node (node (lf 79174032212100) (lf 3342691) (lf 936856480001851440) (lf 79174032212100)) (node (lf 26941189316623) (lf 116558702215196) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045589) (lf 1004403882979688484) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 1062939679260966924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 107212584845336) (lf 8560181064089500958776) (lf 5570207763)) (node (lf 16711622839) (lf 13825065032) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1098976173398679602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 7674584206371291693076) (lf 8255266907) (lf 8255266907))) (node (node (lf 101715094446217) (lf 878304194132918326) (lf 9003056058540317540434) (lf 101715094446217)) (node (lf 1035945575865442498) (lf 1116992771199664182) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892547) (lf 1099000918718709842) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 8707809040083765051412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3211591) (lf 7231925408891845099558) (lf 1335443)) (node (lf 125355869642914) (lf 7895981161854204739600) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510223433) (lf 122607894986764) (lf 6510223433) (lf 6510223433)) (node (lf 7584194605) (lf 8560117987306438590472) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740152582155) (lf 3424633) (lf 1044949469739221040) (lf 24740152582155)) (node (lf 1369155862660497452) (lf 837755297430192156) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14832803989) (lf 1098968476817285156) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982863572) (lf 111055640854540) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 9002902928456405270596) (lf 46731190542357)) (node (lf 1126002723126591642) (lf 138552693194836) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057749) (lf 1004413780731969604) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619420) (lf 882786895388868628) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 12101424440460528091144) (lf 7516979272) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315693605) (lf 882780298318807048) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 7305676355290286866468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 7231925411090868355114) (lf 13221568645)) (node (lf 58827026554891) (lf 79172354179088) (lf 58827026554891) (lf 58827026554891)) (node (lf 1712272) (lf 129757338238988) (lf 1712272) (lf 1712272)) (node (lf 16040911023) (lf 8117513223126915891208) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3441023) (lf 7453367409167124955186) (lf 9731956875)) (node (lf 7852204083) (lf 113261241024556) (lf 7852204083) (lf 7852204083)) (node (lf 16577650887) (lf 1099000915765919782) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 909834881834975244) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848893111279748) (lf 13826023502) (lf 8707854102468317904964) (lf 954848893111279748)) (node (lf 2105505) (lf 9150368781461153497132) (lf 2105505) (lf 2105505)) (node (lf 138553297944732) (lf 1004418178912763974) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980549853) (lf 9002812830075578630164) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832345243) (lf 1135020368882270286) (lf 14832345243) (lf 14832345243)) (node (lf 6241787979) (lf 981902372954128470) (lf 6241787979) (lf 6241787979)) (node (lf 7449944167) (lf 7674512142180183867400) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 7231925407792333471780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 828760191729549360) (lf 11208417415)) (node (lf 59926672416811) (lf 774702706307989528) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991730552880) (lf 990873288056143884) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398541) (lf 963877532305375248) (lf 9002947954557074407474) (lf 44533509398541)) (node (lf 135802102669491) (lf 102266795671606) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978131) (lf 122609505796144) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130745) (lf 1098992666072973324) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 954870334929666092) (lf 8117513259410799607882) (lf 13745439023113)) (node (lf 125908377182341) (lf 954857685445673004) (lf 125908377182341) (lf 125908377182341)) (node (lf 843877) (lf 1099000918181838922) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 7453376399873705295892) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 1117012567442522202) (lf 1826977) (lf 1826977)) (node (lf 6241689613) (lf 1004393985495842824) (lf 6241689613) (lf 6241689613)) (node (lf 66528037642313) (lf 8560027915313891016712) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 7305793448880598712356) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8707800041680603316260) (lf 1106053)) (node (lf 1319057) (lf 9664266256) (lf 1319057) (lf 1319057)) (node (lf 8781650092016033906830) (lf 122605478772748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726091) (lf 7231925392399170682888) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3342697) (lf 1062957271447273520) (lf 1138699)) (node (lf 131403384971407) (lf 10469900316) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832804051) (lf 1004411579561197604) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 1062940778772611084) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 981891931351760920) (lf 8560226100085774745656) (lf 12013707411)) (node (lf 1531963) (lf 16643981384) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 891813887665029176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 8707601874500905631764) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458905) (lf 981891933365026870) (lf 9003074085033454960744) (lf 12416458905)) (node (lf 8486466157489704943750) (lf 102262098165818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 1098999263142862940) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 9003001981259928535060) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3424585) (lf 9002902911963730853926) (lf 872488965)) (node (lf 56628003266567) (lf 9297933711458680799248) (lf 56628003266567) (lf 56628003266567)) (node (lf 6510223377) (lf 122608834625548) (lf 6510223377) (lf 6510223377)) (node (lf 1135037413930598572) (lf 7674728314962298044424) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944059559941) (lf 3187075) (lf 1044956066809086000) (lf 15944059559941)) (node (lf 1466419) (lf 1134992876326420508) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1004400584578973734) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 129749620228108) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 107212853608476) (lf 8707773037675025088580) (lf 86321931657363)) (node (lf 12550774941) (lf 138552827412566) (lf 12550774941) (lf 12550774941)) (node (lf 68725987057693) (lf 1004418178778546244) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599029) (lf 945837291111579668) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698373275) (lf 10939531336) (lf 14698373275) (lf 14698373275)) (node (lf 7181295691) (lf 1135043453861691464) (lf 7181295691) (lf 7181295691)) (node (lf 15906709733) (lf 1044909887320064008) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 9002776810074652622884) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3227987) (lf 8560172049193664806954) (lf 1105927)) (node (lf 96218878664843) (lf 95667712540696) (lf 96218878664843) (lf 96218878664843)) (node (lf 47834460741651) (lf 1004392886789505044) (lf 47834460741651) (lf 47834460741651)) (node (lf 62129856946225) (lf 9003056017858387312648) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222795) (lf 107214597963811) (lf 8560172053591711318066) (lf 11745222795)) (node (lf 3825508373) (lf 11543511084) (lf 3825508373) (lf 3825508373)) (node (lf 16711868629) (lf 1004411579963850794) (lf 16711868629) (lf 16711868629)) (node (lf 66528306077753) (lf 1062957271447273484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 1335392) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 581699) (lf 8043600165833586163756) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1062958370959122502) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 7674674278363839266836) (lf 1056887) (lf 1056887))) (node (node (lf 14832345237) (lf 116561319559252) (lf 14832345237) (lf 14832345237)) (node (lf 7315480645) (lf 1117012562409160794) (lf 7315480645) (lf 7315480645)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 7748434241857140441124) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 1044932977064558640) (lf 13745036271623)) (node (lf 26941055082509) (lf 954846689523990552) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929188018558074372242) (lf 1004418175557320724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 747687700647411724) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072140) (lf 89619862257680) (lf 8707854092572713254962) (lf 82209907429036952849072140)) (node (lf 135801968418983) (lf 12214730806) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694811) (lf 122610311200816) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114409) (lf 1098999263142838284) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330320810210796666888) (lf 1116999921515298860) (lf 9003074068540780544074) (lf 10330320810210796666888)) (node (lf 1026937276495052932) (lf 9150548925446248644652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 1044949469739343952) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 8707754996888236507156) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 138549404860512) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 1004403881100640264) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282196222757368004680) (lf 7231889363602151653384) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162411) (lf 8707745998485074772004) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8560280132286187012132) (lf 1597573)) (node (lf 417827) (lf 9664593936) (lf 417827) (lf 417827)) (node (lf 7583965263) (lf 122606686879756) (lf 7583965263) (lf 7583965263)) (node (lf 16846250187) (lf 8560090965708674318344) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885804043) (lf 3441009) (lf 1098987168514752560) (lf 2885804043)) (node (lf 130853629149326) (lf 774704902646890524) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510330785989) (lf 1004417077119418404) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 891806189405683724) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 1135014318682636312) (lf 9003002001051137835064) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 13825343566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725987057755) (lf 1004418177973239864) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 8707610881700160389140) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 1135014320695902262) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874311) (lf 113256140750920) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1099005860212703327) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 8707800042780114944038) (lf 1409392645)) (node (lf 819750800901554310) (lf 981863889644355600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843385361) (lf 122609505796108) (lf 62127843385361) (lf 62127843385361)) (node (lf 138554371768492) (lf 7674737322161552801800) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 3020136461) (lf 3416479) (lf 1099005860212703280) (lf 3020136461)) (node (lf 133602945163411) (lf 981870487116922908) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 1004411579695415334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 1062947375842476044) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525703317) (lf 13087637548) (lf 8560226106682844512324) (lf 117108525703317)) (node (lf 2072749) (lf 138553095848026) (lf 2072749) (lf 2072749)) (node (lf 8389369885) (lf 1062957271447494724) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719085) (lf 6789203541226405904404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10477894764999764770828) (lf 954876383787122766) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291233317385788735498) (lf 1117005965339394126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443613413) (lf 6124985639985762959368) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 891802890870849572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 7674755355251759988778) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 113259898847256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 122605479002132) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 81367081844748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892968591) (lf 13087408144) (lf 8117459203021131530290) (lf 13892968591)) (node (lf 1387172460663029780) (lf 100067235512366) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16644751572) (lf 122607492284464) (lf 16644751572) (lf 16644751572)) (node (lf 13872496543863466164280) (lf 1098987168514752524) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429659287) (lf 16644333688) (lf 9003002008747719229510) (lf 14429659287)) (node (lf 1630403) (lf 7822257251347178405932) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 936859779543466058) (lf 1827035) (lf 1827035)) (node (lf 1007679) (lf 8707691946493453205524) (lf 1007679) (lf 1007679))) (node (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 7315480589) (lf 122604673818632) (lf 7315480589) (lf 7315480589)) (node (lf 15638257831) (lf 738665108900970504) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 9002812838871671652388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 891813885987192880) (lf 79791760533807327459983364)) (node (lf 11068532859376786292748) (lf 954846690329395224) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132995625029) (lf 1062972117538930708) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 828752495148040204) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817673) (lf 878287699444989976) (lf 7305793459875714990136) (lf 114909770817673)) (node (lf 1107986675685179542) (lf 113262180548666) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439179) (lf 134148203995184) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 6125057704176870785044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345582600) (lf 107214061240366) (lf 8560280156475442823248) (lf 10330428900450345582600)) (node (lf 47834057990151) (lf 9298140892434703007788) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 1098992666073096272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 8117477200926966628372) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 1004411577682149384) (lf 131405666967755) (lf 131405666967755)) (node (lf 15638249700) (lf 9002776794681489833992) (lf 15638249700) (lf 15638249700)) (node (lf 3326251) (lf 8560181053094384680996) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 9003056033251550101540) (lf 1597575)) (node (lf 1466531) (lf 6862963493724590800912) (lf 1466531) (lf 1466531)) (node (lf 44535523123217) (lf 14965669900) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194667) (lf 7453313342881852227592) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476885643) (lf 3539313) (lf 1062960569982206000) (lf 11476885643)) (node (lf 62125695688749) (lf 774704904257503260) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 1004423674189283364) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 1098971775351734284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 878297595318222876) (lf 7453376426261984362564) (lf 1220629)) (node (lf 12550758555) (lf 119860995244116) (lf 12550758555) (lf 12550758555)) (node (lf 8389369947) (lf 1099000916973879352) (lf 8389369947) (lf 8389369947)) (node (lf 70926889558109) (lf 8707628896098669903892) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 10537361555) (lf 10537361555)) (node (lf 44535120437257) (lf 1135023662652096584) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 738665108095467528) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 765702099828031524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 936842186350526506) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 927820695592353808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027440272) (lf 122610311200780) (lf 14027440272) (lf 14027440272)) (node (lf 7449731119) (lf 9002920909869565952008) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3539325) (lf 8117396152626348228658) (lf 5301739535)) (node (lf 1089973376418857106) (lf 95669054717996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248573974) (lf 1004423674323501094) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 990893079265738764) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822122132367603810436) (lf 12483584058) (lf 8560235113882099269700) (lf 7822122132367603810436)) (node (lf 516151) (lf 16643981424) (lf 516151) (lf 516151)) (node (lf 139103053717661) (lf 1004413780866187334) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050861) (lf 7674647256766074994708) (lf 17249050861) (lf 17249050861))) (node (node (lf 10478164980977407000588) (lf 113262784675918) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1053955576127045770) (lf 981901273442500692) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443547813) (lf 6789068426640514777096) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 1044925280483147812) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9003001993354556440618) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 10201464856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 1004410478975811604) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129454063665) (lf 891794094777597964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 107212047974416) (lf 8560199075189475590194) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 11677728814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644751512) (lf 122608700391472) (lf 16644751512) (lf 16644751512)) (node (lf 16712130805) (lf 1098989367538040844) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642887) (lf 878301994438541356) (lf 8117504252211544850506) (lf 14429642887)) (node (lf 5704851525) (lf 954857684640268332) (lf 5704851525) (lf 5704851525)) (node (lf 12986944728738600452128) (lf 1044946171204460618) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105591) (lf 7674728321559367811092) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 1135024766928781398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315628113) (lf 74773166129160) (lf 7315628113) (lf 7315628113)) (node (lf 16577781927) (lf 7305649318299359805448) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 8117396144929766834212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 84122371432583) (lf 3195235) (lf 1062950674377408560) (lf 84122371432583)) (node (lf 15906218149) (lf 100066027552796) (lf 15906218149) (lf 15906218149)) (node (lf 46734814781461) (lf 1004396186398179364) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 936838887815544844) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233928) (lf 878296495538143256) (lf 8117450199120411656248) (lf 936836693155233928)) (node (lf 8120639543) (lf 12483035194) (lf 8120639543) (lf 8120639543)) (node (lf 121510733373595) (lf 1004411580500721714) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 6789140490831622602772) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 107214061436974) (lf 9003056057440805912656) (lf 10268893321)) (node (lf 98531217785703672605851654) (lf 1116987273641852972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 1044950569250971730) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 8117504222524730900500) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 6715299469142098378768) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 990866691188293640) (lf 131405532717255) (lf 131405532717255)) (node (lf 1925227) (lf 891787497708060680) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 7748542328248197529636) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 7748569349845961801764) (lf 155655)) (node (lf 1319069) (lf 95667175669776) (lf 1319069) (lf 1319069)) (node (lf 8191291231262545068174) (lf 1098953083654496264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 1062924286098276360) (lf 7181262891) (lf 7181262891))) (node (node (lf 83572078723204) (lf 3178857) (lf 945863679390810160) (lf 83572078723204)) (node (lf 91277957943850287122169870) (lf 117658213859356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 882795693293994020) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1098968476816801804) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 927848735823216664) (lf 9002902921859335503928) (lf 5570453523)) (node (lf 136901614297241) (lf 14227767368) (lf 136901614297241) (lf 136901614297241)) (node (lf 8191345281055680184474) (lf 1099000916571226162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 7748371182666264117268) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876937) (lf 107214598111286) (lf 9003074072938827055186) (lf 10268876937)) (node (lf 963883583311200390) (lf 1135007169977581622) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892515) (lf 1044956066809110620) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 9002956945263654748180) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3260743) (lf 9002812839971183280166) (lf 1597587)) (node (lf 125355399856260) (lf 774698307187736592) (lf 125355399856260) (lf 125355399856260)) (node (lf 7583965257) (lf 107758515421196) (lf 7583965257) (lf 7583965257)) (node (lf 8389500973) (lf 8707691939896383438856) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140957195) (lf 3449251) (lf 1062963868517138480) (lf 1140957195)) (node (lf 11216124826914795126800) (lf 954848888547246108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16443416773) (lf 1099000915631702052) (lf 16443416773) (lf 16443416773)) (node (lf 1117027414004498644) (lf 114354578391052) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5704458261) (lf 963877533110681628) (lf 7674755369545411149892) (lf 5704458261)) (node (lf 1532077) (lf 14362083414) (lf 1532077) (lf 1532077)) (node (lf 53332555767837) (lf 936856481008582724) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227553884) (lf 891794094777827348) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698111123) (lf 113262784528456) (lf 14698111123) (lf 14698111123)) (node (lf 12101532530700077023240) (lf 136347495694408) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852564549) (lf 891787497707765768) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 7674611236765148987428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 9002812842170206535722) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 85772107743256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 134148203995148) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 8560280116893024223240) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3473791) (lf 7674728338052042227762) (lf 9731956871)) (node (lf 3422855189) (lf 116559775957036) (lf 3422855189) (lf 3422855189)) (node (lf 14430036119) (lf 122606955397162) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 936856480001851404) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 14227767331) (lf 9003002007648207601732) (lf 1237015)) (node (lf 17181376672) (lf 6863008545114027376684) (lf 17181376672) (lf 17181376672)) (node (lf 1135028616763703452) (lf 990900776048754758) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980484317) (lf 7231952420594004721684) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805813397) (lf 981901280086278228) (lf 10805813397) (lf 10805813397)) (node (lf 7315529803) (lf 117655261151318) (lf 7315529803) (lf 7315529803)) (node (lf 7986815079) (lf 7748299118475156291592) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 7305712384087305895972) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 882803388063301680) (lf 13355901063)) (node (lf 24741897609229) (lf 819738699897421848) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 936830092729516052) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279994892218925104) (lf 1044916484389896204) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 44533509398537) (lf 981891930814890000) (lf 8117513246216660074546) (lf 44533509398537)) (node (lf 101717107859607) (lf 12214403126) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 115455096930352) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283625) (lf 990907372917112844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143619751945) (lf 981891932693938220) (lf 9002956974950468698186) (lf 18143619751945)) (node (lf 125358554259650) (lf 9150539918246993887276) (lf 125358554259650) (lf 125358554259650)) (node (lf 876645) (lf 945870277333106768) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 7674737328758622568468) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 7315431437) (lf 1004396184519131144) (lf 7315431437) (lf 7315431437)) (node (lf 108807751488355205487820872) (lf 8707601867903835865096) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211559) (lf 7453367401470543560740) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 9002947946860493013028) (lf 1138821)) (node (lf 303139) (lf 113259361976336) (lf 303139) (lf 303139)) (node (lf 1712209) (lf 90166329114636) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 7453286321284087955464) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3244397) (lf 1098986069003108400) (lf 1006739467)) (node (lf 131403384938639) (lf 136349911810076) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 909817291058266148) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 1098969576328445964) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 107212585041944) (lf 8707800052675719594040) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 16912449608) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810525) (lf 1004411580903374904) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 9002749779680795328532) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 107214598307894) (lf 12416393353) (lf 12416393353)) (node (lf 44535120453701) (lf 1116994970222919738) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1099000919389798492) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 8707908119275567382548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 7674755353052736733222) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 783705504831881232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583965201) (lf 111057050353676) (lf 7583965201) (lf 7583965201)) (node (lf 130307833233580) (lf 8560172030501967134728) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 24740957921293) (lf 3219847) (lf 1062970465587003440) (lf 24740957921293)) (node (lf 3959873587) (lf 8043735265026314502172) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1004403883113906214) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 134148203610124) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235091) (lf 1116999920441557020) (lf 9002920942854914785348) (lf 117108257235091)) (node (lf 16980074669) (lf 14630518874) (lf 16980074669) (lf 16980074669)) (node (lf 8389369941) (lf 990899676537126980) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180253) (lf 990873288056373268) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 13087014984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7181393995) (lf 954876377143345230) (lf 7181393995) (lf 7181393995)) (node (lf 16443580645) (lf 1062924286097981448) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 801730896981262372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 8560181056392919564330) (lf 1006706695)) (node (lf 129204361732267) (lf 100065759117336) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618214931) (lf 1004393986301149204) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856913489) (lf 9003074032256896827400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 878285499884830736) (lf 9002893911361545863218) (lf 13892706443)) (node (lf 7852204069) (lf 11543642156) (lf 7852204069) (lf 7852204069)) (node (lf 14430150809) (lf 1004423674591936554) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515496) (lf 1098986069003108364) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 1597536) (lf 9002920943954426413126) (lf 10268893331)) (node (lf 614467) (lf 819749696624312364) (lf 614467) (lf 614467)) (node (lf 778331) (lf 1062972120894373958) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 7748461254658811691028) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 116561319690324) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730061) (lf 1135026961187078234) (lf 5033730061) (lf 5033730061)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 8117369123332002562084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133315338247) (lf 3408225) (lf 1062947375842476080) (lf 40133315338247)) (node (lf 59926672416805) (lf 1134990677303164952) (lf 59926672416805) (lf 59926672416805)) (node (lf 8929206032956583854226) (lf 990873288258060308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332435) (lf 765702099425329164) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907429036952849072136) (lf 107212048302096) (lf 9003001997752602951730) (lf 82209907429036952849072136)) (node (lf 828762948696850582) (lf 136351656640566) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 67626072629275) (lf 127550328922160) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641238713) (lf 1062977062656868364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598996) (lf 1135014320024813612) (lf 8560235120479169036368) (lf 10330428900450345598996)) (node (lf 1026937276495052932) (lf 981879283209945132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843843) (lf 1044957723055947856) (lf 843843) (lf 843843)) (node (lf 1153058960071049438) (lf 9002902902068126203924) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1826967) (lf 138551552344160) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465358) (lf 882780300131205128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196226605860028488) (lf 7305676339897124077576) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195179) (lf 9002893903664964468772) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8707854084876131860516) (lf 1138823)) (node (lf 1351843) (lf 136349106503696) (lf 1351843) (lf 1351843)) (node (lf 5436465169) (lf 93464864047116) (lf 5436465169) (lf 5436465169)) (node (lf 16846250155) (lf 9002812823478508863496) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3457393) (lf 936859778536783920) (lf 5033517067)) (node (lf 130853629116558) (lf 7600833263271384809500) (lf 130853629116558) (lf 130853629116558)) (node (lf 134705007206611) (lf 945846088077295652) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 936842186350477324) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 10940022812) (lf 8707908139066776682552) (lf 14161240211)) (node (lf 12550824107) (lf 136353267253326) (lf 12550824107) (lf 12550824107)) (node (lf 53332555816989) (lf 990893079467360312) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 9002758786880050085908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 6107144219) (lf 6107144219)) (node (lf 44535120453641) (lf 981901273039798344) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1099008059235991647) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 747687701318516772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 9003001991155533185062) (lf 2483134469)) (node (lf 1035927981531652258) (lf 79171280240656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192721) (lf 115455096930316) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 1099008059235991600) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 9298140883638609985564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1098976173398310924) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 11678277678) (lf 8707800059272789360708) (lf 117108257235077)) (node (lf 2072733) (lf 917600) (lf 2072733) (lf 2072733)) (node (lf 139103053766869) (lf 1062972120760156228) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 7231925398996240449556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127537679366701088780) (lf 963883583041880142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 1135020364117311566) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676933) (lf 6272559592575707807752) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 909817289648767012) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 9002920928561263624234) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 116558433779736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 1004400583371014164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695729) (lf 801722100888010764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7600842263877932630150) (lf 878296495001272336) (lf 9002902918560800620594) (lf 7600842263877932630150)) (node (lf 1499191) (lf 102266258800686) (lf 1499191) (lf 1499191)) (node (lf 14363033752) (lf 101161445556272) (lf 14363033752) (lf 14363033752)) (node (lf 13872528070710259417144) (lf 936859778536783884) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 16644595832) (lf 8707908146763358076998) (lf 12282159251)) (node (lf 1663171) (lf 837764095133827116) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1004417079669555274) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 9002839851673342902292) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 117660831187030) (lf 221207) (lf 221207)) (node (lf 6241787973) (lf 122606552866852) (lf 6241787973) (lf 6241787973)) (node (lf 16040911047) (lf 6567779555349635563528) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 7231952429390097743908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 909828284765110320) (lf 9740205138888510980100)) (node (lf 11611234469) (lf 1116976278525575192) (lf 11611234469) (lf 11611234469)) (node (lf 64327672045651) (lf 1099000914557960212) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 882795691481792524) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 10939990040) (lf 7453367412465659838520) (lf 87970662170760)) (node (lf 1107986125593821334) (lf 116560715481146) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139091) (lf 134155384815664) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018041) (lf 6272631656766815633428) (lf 17249018041) (lf 17249018041))) (node (node (lf 84122774184073) (lf 927848737299611694) (lf 8707854109065387671632) (lf 84122774184073)) (node (lf 56630687883271) (lf 94565516967980) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892581) (lf 1099000918584492112) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 8707773011286746021908) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830105) (lf 5756068777307456864272) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300559) (lf 1004417075240370184) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355080093924) (lf 801715503818473480) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457325) (lf 8707755005684329529380) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 9003074047650059616292) (lf 1204363)) (node (lf 1351717) (lf 774698305577123856) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 97862910623756) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501035) (lf 7674674271766769500168) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624369291) (lf 3277173) (lf 1098989367538040880) (lf 13624369291)) (node (lf 62125695688721) (lf 9150359765465805717532) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 1044925280483532836) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 97859890708492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677893651) (lf 878301993364799516) (lf 7674737355146901635140) (lf 1677893651)) (node (lf 16845856939) (lf 14227865684) (lf 16845856939) (lf 16845856939)) (node (lf 6241869853) (lf 891820484734795844) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 9002776801278559600660) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 107214866743354) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 117654187327560) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 765686706262343688) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 6567806592340562624548) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 1044928579018031146) (lf 4630814725)) (node (lf 1400875) (lf 954842292282884112) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 127550328922124) (lf 14027440272) (lf 14027440272)) (node (lf 16040943823) (lf 8560226073697495678984) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3359103) (lf 8560118010396182773810) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 100067101294636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134471) (lf 1044957720237375526) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 1062950674377408524) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848893111279762) (lf 13087752250) (lf 8707809066472044118084) (lf 954848893111279762)) (node (lf 516143) (lf 16912449648) (lf 516143) (lf 516143)) (node (lf 138553297944788) (lf 936857580520210502) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050845) (lf 8117369114535909539860) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164982626875768844) (lf 113260637323342) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1053962173196812426) (lf 116555749523540) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15369543845) (lf 7231790284410349322248) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 1062939679261065252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 8707908131370195288106) (lf 13355786375)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (node (lf 118211795902611) (lf 1004411578487455764) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184976) (lf 909808493555515404) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361898505) (lf 927831143100301328) (lf 9002920932959310135346) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 11677859886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644735128) (lf 108858027065392) (lf 16644735128) (lf 16644735128)) (node (lf 136905775554745) (lf 990906273405468684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 878304193461829676) (lf 8560226109981379395658) (lf 14429905047)) (node (lf 6778691653) (lf 94564443029548) (lf 6778691653) (lf 6778691653)) (node (lf 12987084341976450695200) (lf 1044957722653294666) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 8560172037099036901396) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 119853210615843) (lf 1319067) (lf 1319067)) (node (lf 6241787917) (lf 122604673400840) (lf 6241787917) (lf 6241787917)) (node (lf 15503777959) (lf 7453223270889304653832) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 8560118002699601379364) (lf 3260709) (lf 3260709)))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 1098979471933243440) (lf 84122371432581)) (node (lf 129753983303844) (lf 102265050841116) (lf 129753983303844) (lf 129753983303844)) (node (lf 64327135158293) (lf 90166329212964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 945846087204503564) (lf 16846315731) (lf 16846315731))) (node (node (lf 114359947894920) (lf 878297595049787416) (lf 8560172056890246201400) (lf 114359947894920)) (node (lf 66524279136281) (lf 12483166266) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139035) (lf 936846585403932722) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 7231862348601457147924) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393367) (lf 107214061568046) (lf 9003074071839315427408) (lf 12416393367)) (node (lf 98531217821732469624815622) (lf 9298276000423524368428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1062964968028889170) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 8560226080294565445652) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830169) (lf 9150269686876188377104) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 1004423672310235144) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976939) (lf 909801896485978120) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 8117477209723059650596) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155659) (lf 3506487) (lf 8117504231320823922724) (lf 155659)) (node (lf 10805780625) (lf 100065222246416) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092566125297806) (lf 1099000913752653832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960235) (lf 1098953083654111240) (lf 16040960235) (lf 16040960235))) (node (node (lf 83572548509830) (lf 3211625) (lf 990899676335603760) (lf 83572548509830)) (node (lf 96218744414351) (lf 119857237147676) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879364) (lf 1004410480049553444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 882796790993436684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 963859940656201752) (lf 8117477220718175928376) (lf 10134659219)) (node (lf 16711622809) (lf 786504) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 882806688410271800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 8117306064141126238228) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416393365) (lf 927848737836482614) (lf 9003056064037875679324) (lf 12416393365)) (node (lf 1035941177349128326) (lf 1116992771199991862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990891) (lf 1062970465587028060) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8560280123490093989908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7453367402570055188518) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 774698308261478416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416017) (lf 122608700391436) (lf 5436416017) (lf 5436416017)) (node (lf 110016824881924623630630956) (lf 9002839845076273135624) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946263563) (lf 3506553) (lf 1098992666072973360) (lf 1946263563)) (node (lf 1369155862660497424) (lf 85768350007324) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295802005) (lf 1004396186532397094) (lf 14295802005) (lf 14295802005)) (node (lf 1135041812513980628) (lf 120952453464076) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704491029) (lf 981891931620196380) (lf 7748542345840383574084) (lf 5704491029)) (node (lf 1532061) (lf 14362214486) (lf 1532061) (lf 1532061)) (node (lf 8389402717) (lf 1004417079266902084) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025498824900700) (lf 909808493555744788) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550627467) (lf 116553870278691) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 138546787385416) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 936823494652559368) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 8560054952304818077732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 7305793452179133595690) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 6346382606463792283672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 134155384815628) (lf 50033618231379) (lf 50033618231379)) (node (lf 1076488969238724782) (lf 9003001974662858768392) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11745239183) (lf 3506559) (lf 7748515314347014651954) (lf 11745239183)) (node (lf 7852154917) (lf 117659287601196) (lf 7852154917) (lf 7852154917)) (node (lf 135804116164807) (lf 882798991828877354) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 990899676335603724) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 14228676692) (lf 8707908145663846449220) (lf 3691192343)) (node (lf 1597507) (lf 7822239236948668891180) (lf 1597507) (lf 1597507)) (node (lf 138553297895580) (lf 1004423676470984774) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345131228) (lf 7305739396888977145876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682645) (lf 116554675683363) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436432397) (lf 1135024762163822678) (lf 5436432397) (lf 5436432397)) (node (lf 7047274567) (lf 8117233999950018412552) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 7453286336677250744356) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 936846584397054000) (lf 13356032135)) (node (lf 59926403964965) (lf 819738702581776408) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 1004417076045676564) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 1062930883167813644) (lf 1990771) (lf 1990771))) (node (node (lf 82208726765350394861289480) (lf 89619862126608) (lf 8560235103986494619698) (lf 82208726765350394861289480)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 122609640030256) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 1098993765584617484) (lf 17249018101) (lf 17249018101))) (node (node (lf 31337759285257) (lf 94565516730412) (lf 8707854105766852788298) (lf 31337759285257)) (node (lf 116561454579844) (lf 9298113870836938735660) (lf 116561454579844) (lf 116561454579844)) (node (lf 827459) (lf 990906273606893648) (lf 827459) (lf 827459)) (node (lf 2023663) (lf 8117459186528457113620) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 13087146080) (lf 1269903) (lf 1269903)) (node (lf 7315628045) (lf 122604673695752) (lf 7315628045) (lf 7315628045)) (node (lf 13282196226605860044900) (lf 9002749773083725561864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227943) (lf 7674728330355460833316) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8707809048879858073636) (lf 1204357)) (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 5436465225) (lf 122606552645644) (lf 5436465225) (lf 5436465225)) (node (lf 16040943819) (lf 7748434226463977652232) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3285391) (lf 936857579513495600) (lf 2885787659)) (node (lf 96218677297294) (lf 138548935098396) (lf 96218677297294) (lf 96218677297294)) (node (lf 16443416787) (lf 1004413778584485924) (lf 16443416787) (lf 16443416787)) (node (lf 112434676557187077582389332) (lf 93461709930508) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 107212585173016) (lf 9002947957855609290808) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 116562057658446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332555817045) (lf 909828286174543928) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 747678905225494548) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 107214598438966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57729259987013) (lf 1116994970223116346) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 1062977062656868447) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9003056024455457079316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 9002920926362240368678) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 9150404794865009737744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192777) (lf 122609103093772) (lf 62128917192777) (lf 62128917192777)) (node (lf 138554371817644) (lf 8707745983091911983112) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1946296333) (lf 3375485) (lf 1098999263142838320) (lf 1946296333)) (node (lf 3959840787) (lf 954848889352650780) (lf 3959840787) (lf 3959840787)) (node (lf 134705007206549) (lf 882796792805621798) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 828760191729549324) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 1135014318951071772) (lf 7748569367438147846212) (lf 117108525670547)) (node (lf 16980074653) (lf 14630649946) (lf 16980074653) (lf 16980074653)) (node (lf 6241820701) (lf 1004423676336767044) (lf 6241820701) (lf 6241820701)) (node (lf 16980599021) (lf 1044916484390125588) (lf 16980599021) (lf 16980599021))) (node (node (lf 1286173) (lf 13087146056) (lf 1286173) (lf 1286173)) (node (lf 50033081278475) (lf 963883576398102606) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241477) (lf 1098953083653816328) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 828752495148138532) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3293523) (lf 8707755008982864412714) (lf 1543577607)) (node (lf 102815948431499) (lf 102264782405656) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 1004396185324437524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856913457) (lf 738671705165299724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 7453376416366379712562) (lf 11745222791)) (node (lf 7852204053) (lf 136350985551916) (lf 7852204053) (lf 7852204053)) (node (lf 16711868569) (lf 1062972119015325738) (lf 16711868569) (lf 16711868569)) (node (lf 113643749955258445950943288) (lf 1044943972181000204) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 1335408) (lf 8560226107782356140102) (lf 10268893319)) (node (lf 680003) (lf 9150404810258172526636) (lf 680003) (lf 680003)) (node (lf 778327) (lf 1098987168514957382) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 8117396136133673811988) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 1117009268907638868) (lf 270363) (lf 270363)) (node (lf 7315628107) (lf 1135026961187209306) (lf 7315628107) (lf 7315628107)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 8560090981101837107236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 1098976173398310960) (lf 40133852274697)) (node (lf 59926672416781) (lf 7822347312344609701912) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206034056095482002) (lf 1004423673115541524) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 90163174998028) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849055752) (lf 1116999919636250640) (lf 9003056040948131495986) (lf 82209907429036952849055752)) (node (lf 1107986675685277862) (lf 138550679928886) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357961242) (lf 129749620613168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 1099005860212703244) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428896601853558792) (lf 878301994572759086) (lf 8707809073069113884752) (lf 10330428896601853558792)) (node (lf 1630279) (lf 981879284283686956) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 1062963868517261392) (lf 843811) (lf 843811)) (node (lf 2105473) (lf 7674755343157132083220) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 136352529055856) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 1004410478170505224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355080093924) (lf 8560054936911655288840) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244331) (lf 7453376408669798318116) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9003001990056021557284) (lf 1204359)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 53331750412361) (lf 122606955347980) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 7231952413996934955016) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3482023) (lf 990902974870536240) (lf 11476787339)) (node (lf 1071952929991475342) (lf 7822194192156302082076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510330785941) (lf 1004418176631062564) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 1044928579017981964) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 13087506460) (lf 9003056044246666379320) (lf 14161436819)) (node (lf 12550824091) (lf 138552290541646) (lf 12550824091) (lf 12550824091)) (node (lf 6241869909) (lf 1004423675531460664) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 6567806583544469602324) (lf 2072701) (lf 2072701))) (node (node (lf 6107127819) (lf 954870335869190202) (lf 6107127819) (lf 6107127819)) (node (lf 57729259986953) (lf 116554675683400) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1099008066416705644) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 9003056034351061729318) (lf 4630618117)) (node (lf 1035923583015338118) (lf 79172353982480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298454544) (lf 122609640030220) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211023) (lf 8707754990291166740488) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3473789) (lf 7231952437086679138354) (lf 1171471)) (node (lf 1089973376620322978) (lf 1116978477548699676) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426781003847) (lf 1004417077253636134) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 882806686598234124) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 12215148598) (lf 9002947964452679057476) (lf 117108525670533)) (node (lf 138550948757660) (lf 16643981408) (lf 138550948757660) (lf 138550948757660)) (node (lf 121510733455517) (lf 1098986069003329604) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050869) (lf 7305712375291212873748) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478164982626875818004) (lf 981897981551394894) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173398212802) (lf 1117005965339525198) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676901) (lf 666607514862911496) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 936838887815643172) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 8560226092389193351210) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 119856968712216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222074355730) (lf 1004403881905946644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722499121) (lf 828743699054886924) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 878301992559493136) (lf 7748542335944778924082) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 11677532206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136353804877976) (lf 122607894986800) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710125199416) (lf 990902974870536204) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642899) (lf 16912769148) (lf 9003056051943247773766) (lf 14429642899)) (node (lf 1728707) (lf 9150422824656682041388) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 990902975072010314) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 7305793440084505690132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 117660831318102) (lf 221199) (lf 221199)) (node (lf 7315529797) (lf 122606687084582) (lf 7315529797) (lf 7315529797)) (node (lf 16040911015) (lf 6789140484234552836104) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 7674674287159932289060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3539297) (lf 936849882931986480) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 94568469331996) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132995624981) (lf 1004393987374891044) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 891802890870751244) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233928) (lf 13087473688) (lf 7674728341350577111096) (lf 936836693155233928)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 882803389875388466) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712016057) (lf 738671705970737172) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893333) (lf 963877534318641198) (lf 9003002014245277368400) (lf 10268893333)) (node (lf 98531217821735768226848834) (lf 1116987273641721900) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925349) (lf 990907373118521426) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 9002920916466635718676) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 83572547584016) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967751) (lf 945830694914506760) (lf 131405666967751) (lf 131405666967751)) (node (lf 16644907238) (lf 828737101985349640) (lf 16644907238) (lf 16644907238)) (node (lf 3359023) (lf 9002902910864219226148) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 936839987327270950) (lf 1335435)) (node (lf 10773348923200854310916) (lf 7600833256674315042832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750412305) (lf 122607492284428) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389533805) (lf 7748461248061741924360) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624500363) (lf 3252619) (lf 945870276460675120) (lf 13624500363)) (node (lf 62125695672337) (lf 9297933718055750565916) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832804037) (lf 1062939679261450276) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618513108) (lf 101158828245004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5704425491) (lf 878304192388087836) (lf 8560181070686570725444) (lf 5704425491)) (node (lf 16845856923) (lf 14227996756) (lf 16845856923) (lf 16845856923)) (node (lf 68725718605853) (lf 1004411581708681284) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 801722100888240148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 107214866874426) (lf 12550643867) (lf 12550643867)) (node (lf 57729796874249) (lf 119853210615880) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 74770012012552) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 6789167521225479897124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1062942977795948586) (lf 10000343173)) (node (lf 32438747504683) (lf 963849491537641488) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027440272) (lf 127558314950668) (lf 14027440272) (lf 14027440272)) (node (lf 16040943791) (lf 8707800026287440527368) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3383707) (lf 8707691962986127622194) (lf 5301723143)) (node (lf 3825623077) (lf 102266124582956) (lf 3825623077) (lf 3825623077)) (node (lf 16577650899) (lf 1062972118746890278) (lf 16577650899) (lf 16577650899)) (node (lf 16577781975) (lf 1098979471933243404) (lf 16577781975) (lf 16577781975))) (node (node (lf 954846693886673028) (lf 1335368) (lf 9002956971651933814852) (lf 954846693886673028)) (node (lf 1515681) (lf 138555109113976) (lf 1515681) (lf 1515681)) (node (lf 121510666338460) (lf 1004417079401119814) (lf 121510666338460) (lf 121510666338460)) (node (lf 139104664527069) (lf 8560090972305744085012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361557) (lf 113262784806990) (lf 10537361557) (lf 10537361557)) (node (lf 8634058124478159274122) (lf 1117009263874277460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9003074085041038983332) (lf 7305577260705321746440) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522841) (lf 1098968476816900132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 9003056036550084984874) (lf 11208351879)) (node (lf 26941055131685) (lf 138548666662936) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605361361107) (lf 909808493555867668) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225344864161882050265136) (lf 936830091722391564) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 26939175837705) (lf 927848735286345744) (lf 7748569357542543196210) (lf 26939175837705)) (node (lf 101717107957927) (lf 136351119769646) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 122608834625584) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 1044949469739221004) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026202252887867526) (lf 107213927022636) (lf 8707800062571324244042) (lf 7896026202252887867526)) (node (lf 5704818693) (lf 927836087681400876) (lf 5704818693) (lf 5704818693)) (node (lf 106390194929471084095471648) (lf 1062960569982378058) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 8707745989688981749780) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 119859854442586) (lf 1319063) (lf 1319063)) (node (lf 7315529741) (lf 1004384089891045384) (lf 7315529741) (lf 7315529741)) (node (lf 9076870068535266164902) (lf 7674584199774221926408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 8707691955289546227748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 684626317392527492) (lf 3260771) (lf 891820483057057840) (lf 684626317392527492)) (node (lf 1433647) (lf 10469572636) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 1004400584444756004) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 990882084149297164) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 878301993096364056) (lf 9002893914660080746552) (lf 1204243)) (node (lf 8120639513) (lf 136351925076026) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 1004423675128807474) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 7305649324896429572116) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954912905) (lf 1116999921649516590) (lf 8707854110164899299410) (lf 88520954912905)) (node (lf 98531217821735768159698950) (lf 837769591081353270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 8707800032884510294036) (lf 2105597) (lf 2105597))) (node (node (lf 6509830161) (lf 85771570872336) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717199) (lf 1044909887320743944) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255283307) (lf 936823494652854280) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 8560199067492894195748) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 8560226089090658467876) (lf 77978150488493595035746308)) (node (lf 1319065) (lf 102264245534736) (lf 1319065) (lf 1319065)) (node (lf 8781650092566125265038) (lf 81370235961356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846266603) (lf 6789203534629336137736) (lf 16846266603) (lf 16846266603))) (node (node (lf 83572548509828) (lf 3309929) (lf 1044942872669356080) (lf 83572548509828)) (node (lf 131403384971431) (lf 10469769244) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 891802892548751396) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 936839987327189004) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 963877532842246168) (lf 9002920936257845018680) (lf 10403094675)) (node (lf 136351858475160) (lf 917576) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029609626) (lf 1004410481391730744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 8560027921910960783380) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780617) (lf 963877534855512118) (lf 9003074078436385194076) (lf 10805780617)) (node (lf 1035945575395639430) (lf 102261024423994) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 1062972122370768988) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 8707854076080038838292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7674728331454972461094) (lf 1089541)) (node (lf 1368103) (lf 9150359758868735950864) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 108858027065356) (lf 7584096337) (lf 7584096337)) (node (lf 138554371817700) (lf 7305793433487435923464) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3020005387) (lf 3539321) (lf 1098993765584617520) (lf 3020005387)) (node (lf 1369155862660481040) (lf 1116978477548503068) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16443416725) (lf 122606686961702) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982748884) (lf 127550328537100) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83418980732527781374738436) (lf 107212853477404) (lf 8117477227315245695044) (lf 83418980732527781374738436)) (node (lf 2072763) (lf 136353804124246) (lf 2072763) (lf 2072763)) (node (lf 6510321693) (lf 945863680263340100) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245789) (lf 936830091722620948) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 119859854393416) (lf 14698111115) (lf 14698111115)) (node (lf 6107553867) (lf 138546787516488) (lf 6107553867) (lf 6107553867)) (node (lf 6778560549) (lf 990866690986311688) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 8707628904894762926116) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3195219) (lf 7674728333653995716650) (lf 13221798021)) (node (lf 102816082665643) (lf 94568200896536) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227757764691) (lf 738671709124853780) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129856946281) (lf 8707908112678497615880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3539327) (lf 8117450195821876772914) (lf 13892722831)) (node (lf 7852154901) (lf 119858310889516) (lf 7852154901) (lf 7852154901)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 1044942872669356044) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 14362894422) (lf 9003056050843736145988) (lf 5838675991)) (node (lf 565315) (lf 7896026213243641315372) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1044943972181205062) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 7453313349478921994260) (lf 1056891) (lf 1056891))) (node (node (lf 14832378013) (lf 116559172075604) (lf 14832378013) (lf 14832378013)) (node (lf 6241738821) (lf 119854284406874) (lf 6241738821) (lf 6241738821)) (node (lf 7047274535) (lf 8559955857719852957704) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 7674647265562168016932) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3318163) (lf 990889780730806320) (lf 1122313)) (node (lf 59926403964941) (lf 837753098406936600) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 945837291984273428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 1098959680723648524) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 107212048171024) (lf 8560280139982768406578) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 12214599734) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 120952655151152) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 1062970465587003404) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84626873552489231146975240) (lf 1116987276527599660) (lf 9003002010946742485066) (lf 84626873552489231146975240)) (node (lf 125357547602052) (lf 963864885774172204) (lf 125357547602052) (lf 125357547602052)) (node (lf 876647) (lf 1004423677142073424) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 8560181044298291658772) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 136352529055840) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 1004400582565707784) (lf 1695823) (lf 1695823)) (node (lf 13282160193960349040712) (lf 9002758780282980319240) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 8560172045895129923620) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 9002956954059747770404) (lf 1335429)) (node (lf 352291) (lf 9664462864) (lf 352291) (lf 352291)) (node (lf 6510223439) (lf 91265840758796) (lf 6510223439) (lf 6510223439)) (node (lf 16040943787) (lf 8117369107938839773192) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3408241) (lf 1044943972181000240) (lf 5033271307)) (node (lf 130853629149350) (lf 6715389547731715719196) (lf 130853629149350) (lf 130853629149350)) (node (lf 14295916693) (lf 936838888822538276) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028083) (lf 882798990016725004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 1116999920173121560) (lf 9002956965054864048184) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 13825212494) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 936849883938816056) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 6567788569145960087572) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 954876376337989704) (lf 40136939708425) (lf 40136939708425)) (node (lf 1597603) (lf 1062977070374420584) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 9003074038853966594068) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8560226090190170095654) (lf 4630585349)) (node (lf 100617059360903) (lf 954842291477479440) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750363153) (lf 114355585286156) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135037413930598572) (lf 9002893888271801679880) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020038157) (lf 3391869) (lf 1062977062656868400) (lf 3020038157)) (node (lf 7718002739) (lf 9298113862040845713436) (lf 7718002739) (lf 7718002739)) (node (lf 134704470204565) (lf 1004410480183771174) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1044932977064558604) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 11544059948) (lf 8117504248913009967172) (lf 86321931657349)) (node (lf 1417373) (lf 136354072559706) (lf 1417373) (lf 1417373)) (node (lf 68725718556701) (lf 1044942872669577284) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599005) (lf 1098959680723877908) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 136352529055816) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829174300683) (lf 981897974907617358) (lf 58829174300683) (lf 58829174300683)) (node (lf 15638241445) (lf 6051198663690790535176) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 882795691481890852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 9002902914162754109482) (lf 2617319431)) (node (lf 102816082649227) (lf 10201137176) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 81370236190740) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 765693303332175884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706439) (lf 10939924496) (lf 7748524321546269409330) (lf 13892706439)) (node (lf 7852040213) (lf 138550008840236) (lf 7852040213) (lf 7852040213)) (node (lf 16711852185) (lf 1098971775352168490) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 1062958370958917644) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 1597552) (lf 9002947965552190685254) (lf 12282175639)) (node (lf 1614019) (lf 9297978762848117375020) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 1099000917913403462) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 8560117993903508357140) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 1135023667417153620) (lf 270359) (lf 270359)) (node (lf 6241738765) (lf 138546787516512) (lf 6241738765) (lf 6241738765)) (node (lf 15638257863) (lf 6272631650169745866760) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 8707664933691781955620) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 882806686598234160) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 8043735262827291246616) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1062930883168428052) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 801730896981164044) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 1135014318145765392) (lf 9003074055346641010738) (lf 114908697059465)) (node (lf 1107986675685277846) (lf 12482838586) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357895706) (lf 129757338239024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018089) (lf 1099008059235991564) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428900450345598984) (lf 878304193596047406) (lf 9002956978249003581520) (lf 10330428900450345598984)) (node (lf 47834058006599) (lf 9150566939844758159404) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 1062972121565462608) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 7748542319452104507412) (lf 8658067577) (lf 8658067577))) (node (node (lf 999887088542466190) (lf 138551552344176) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 114912858300615) (lf 891787499385962504) (lf 114912858300615) (lf 114912858300615)) (node (lf 136355080093924) (lf 8707628889501600137224) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309867) (lf 7674737337554715590692) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 8707908128071660404772) (lf 1335431)) (node (lf 1400995) (lf 6715389541134645952528) (lf 1400995) (lf 1400995)) (node (lf 62127843434569) (lf 6375735308) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 7305739390291907379208) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3506545) (lf 1044946171204288560) (lf 13624270987)) (node (lf 26941189365777) (lf 8043555121041219354652) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470319301) (lf 990882084351082532) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 1062942977795899404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 9003074058645175894072) (lf 7748434236364146507923)) (node (lf 16845856947) (lf 117661971955796) (lf 16845856947) (lf 16845856947)) (node (lf 68725718605909) (lf 1044936275599810616) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 8560054943508725055508) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 6107389979) (lf 6107389979)) (node (lf 57729796874309) (lf 1117009263874179144) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 666607512983797768) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 9003074048749571244070) (lf 2483200005)) (node (lf 1035927981061849222) (lf 927820694518611984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712334) (lf 120952655151116) (lf 1712334) (lf 1712334)) (node (lf 7584210991) (lf 9002902895471056437256) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3506557) (lf 7674674294856513683506) (lf 3154255887)) (node (lf 1089971177395601554) (lf 1134992876326617116) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248672278) (lf 1004418176765280294) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 909828284765110284) (lf 16712130743) (lf 16712130743))) (node (node (lf 702645114753925252) (lf 13087719478) (lf 8117513256112264724548) (lf 702645114753925252)) (node (lf 516155) (lf 16912449632) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 1099000917779185732) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 7453286327881157722132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164982626875817996) (lf 113260637192270) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 981897982089117834) (lf 963886874932985940) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443547845) (lf 6567707497755597504520) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 990882084149395492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 8707800044979138199594) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 10201333784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953392339) (lf 882786897200971796) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926084153393) (lf 882786895388639244) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175854093) (lf 878304191582781456) (lf 8117477217419641045042) (lf 26939175854093)) (node (lf 93696104730989123407855654) (lf 116559910174766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136353804877976) (lf 107758515421232) (lf 136353804877976) (lf 136353804877976)) (node (lf 136905775554793) (lf 1062960569982205964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 16913031292) (lf 9003074066341757288518) (lf 12282159239)) (node (lf 1613893) (lf 927836086473392172) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695248) (lf 1004423676739420234) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105595) (lf 7453367392674450538516) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 1117010368419266646) (lf 188431) (lf 188431)) (node (lf 5436383245) (lf 122608834625599) (lf 5436383245) (lf 5436383245)) (node (lf 16577781959) (lf 7231862342004387381256) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 7748461263454904713252) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143287027277828) (lf 3162467) (lf 1044936275599491120) (lf 9740205143287027277828)) (node (lf 15906218155) (lf 95667980976156) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158341) (lf 765702102982148132) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 909817289648668684) (lf 16577880275) (lf 16577880275))) (node (node (lf 114359947894926) (lf 774708756306296856) (lf 7748515317645549535288) (lf 114359947894926)) (node (lf 3825655833) (lf 119859250413626) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 1004410480989077554) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 6567779561946705330196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094462601) (lf 981891932828155950) (lf 8707908152260916215888) (lf 101715094462601)) (node (lf 98530627489893313900199942) (lf 1135001672419639340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990885) (lf 1004423677276291154) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 7748569341049868779540) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 6346364587667236257808) (lf 6509830173) (lf 6509830173)) (node (lf 114912858267791) (lf 1004418174752014344) (lf 114912858267791) (lf 114912858267791)) (node (lf 16644907236) (lf 882780298319101960) (lf 16644907236) (lf 16644907236)) (node (lf 3178801) (lf 7674755351953225105444) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3162439) (lf 1098969576328527910) (lf 1597579)) (node (lf 94569074278532) (lf 7822194185559232315408) (lf 94569074278532) (lf 94569074278532)) (node (lf 62127843434513) (lf 101161445556236) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930605) (lf 8117396129536604045320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 909820593553129611) (lf 3375481) (lf 990906273405468720) (lf 909820593553129611)) (node (lf 1369121227842879504) (lf 819740898920677404) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16443482325) (lf 1062972118612672548) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863588) (lf 107756703318028) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946361877) (lf 927848736091652124) (lf 8707755023276515573828) (lf 1946361877)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 909834883244310596) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227619436) (lf 828743699055116308) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698127515) (lf 1116999922454822970) (lf 14698127515) (lf 14698127515)) (node (lf 12101532530700077023300) (lf 119854284357704) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693637) (lf 828737101985054728) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 7231889378995314442276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 1098971775351783466) (lf 11074084997)) (node (lf 32438747488267) (lf 981863891120898064) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027440272) (lf 129749620613132) (lf 14027440272) (lf 14027440272)) (node (lf 16040911055) (lf 9002947931467330224136) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3408255) (lf 7305793456577180106802) (lf 5301985295)) (node (lf 3825623061) (lf 11543314476) (lf 3825623061) (lf 3825623061)) (node (lf 14430134423) (lf 1098969576328912934) (lf 14430134423) (lf 14430134423)) (node (lf 16577781943) (lf 891820483057057804) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 1597512) (lf 8560280149878373056580) (lf 954848892909928580)) (node (lf 2105529) (lf 783720899605282860) (lf 2105529) (lf 2105529)) (node (lf 1135028616763703452) (lf 945864779774967878) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980549869) (lf 8707664924895688933396) (lf 16980549869) (lf 16980549869))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436432453) (lf 1135023662652194900) (lf 5436432453) (lf 5436432453)) (node (lf 1892455) (lf 7453151213295266594824) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 6789203550022498926628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 9003074050948594499626) (lf 13355835527)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410819158163) (lf 909808494965243924) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991998988336) (lf 945837291111350284) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 8117504239017405317170) (lf 44531361882121)) (node (lf 101717107957911) (lf 138550143057966) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 114355585286192) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 1062963868517138444) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 954857689941966892) (lf 9002947967751213940810) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 927836088755142700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450596896) (lf 1098989367538212938) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056439) (lf 9002893894868871446548) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 119859854573658) (lf 1319055) (lf 1319055)) (node (lf 7315628101) (lf 1004392885984198664) (lf 7315628101) (lf 7315628101)) (node (lf 1908841) (lf 8117306057544056471560) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 9002839860469435924516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 684626317392527492) (lf 3309923) (lf 909834881834975280) (lf 684626317392527492)) (node (lf 26941189349415) (lf 113260167282716) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 828752497765449764) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 1044925280483049484) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 878304192119652376) (lf 7674737348549831868472) (lf 3422724115)) (node (lf 12416639129) (lf 138550948364346) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 1062972119552196658) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 7453223277486374420500) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805780629) (lf 1135014320159031342) (lf 9003002015344788996178) (lf 10805780629)) (node (lf 127008023109831) (lf 100062001168438) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 1098993765584724050) (lf 1990887) (lf 1990887)) (node (lf 2105593) (lf 9002947938064399990804) (lf 2105593) (lf 2105593))) (node (node (lf 10805813401) (lf 702640711539064848) (lf 10805813401) (lf 10805813401)) (node (lf 131405532684431) (lf 1062924286098661384) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742795) (lf 990866690986606600) (lf 7315742795) (lf 7315742795)) (node (lf 3506485) (lf 8707773020082839044132) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p33643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd542334231842a08c21c3c351070d131e2a984c68577086415d42b584320ad215cc2190571096610b825887130d441c4438586a20e121c0c35107010e0e1a8838287730d4c1dc43bb86a60eea235c35508d514262a885088a0b154428245038aa2140a283c5510a0d49ee1a8927aa48f0d549235233842e48ca8ffc5b923fd48861099220a3bb08648ee51a3808a468a94bc0f900ba08d294ac549066e06448de80b501e54a4e0b5929190da1ede45187b69f7707d40558fbb03aa06c2947c231046e1754148528d851a0334062807c8f9b1f340ec528b80720d7a944c4a70d414a1e2d585ef250b15fc34f485b90e6216a401c8a310054a0e10280f8a503128409d527f8bb2174437b436b8b660daa93ec1a723650a2e3b5828b03dd49ee03285db071149e606680c900490d7e1a3835ea4ef053c177446986aa11a293ac191036944e6241847b2271215e0d380c103dd13b63bb854d09da111442f8861117a22c443488570ab6073c25b52738b5217ca938c7770a46498c937c1f724db21d40da87c990261f22276c1970e061114276455f8a92157a1b4c04106d149ae2a984d0a4d3053c17552678a921ddc2ad86cb24cb21b4450c8a31141498e2a481f70a46156a930c5d10bdd497e1e483e31db148462dd9210a4bb3e248a1847922fd11a633f8468a4b731cc6c084791a6d429e8458f2f08f2429a234c11508d1496601f805900f9495e300808d0ae2090c44087f190221fc292ac1e103d60632929c04706d54946085846aa49f004400c807ca49b4914924524b8aa61352924c059046d491e2a8855308c949162ec85d50ed5490e0ff818ca4830d540858468a47f0d54234523d8b8a01442f480752477221c3cec8670f3948e601e81830105055e178814f02ae020a91bc3510b9e0e1291ac571045a1e4444052338c2a027412b52318ede1a1c3904225842616e4112522f8b3217a2916c28f2453190431e8590848b083c04682449dab3b549148ec507923b9a914ced524520f1c764522b873616641af5229879a3b5676b8ed507be3b02913d2271bea037c74e522781c2038c6cf5225808604da911c3cf0796450240dc867103548862dd80470445487e2dc869ea43b1bb425381850276486e19986a0a43316c439f869ea42f1d0490ac49f0d41484e40e87b190221ec2908c04723311c4e2ba85770e25464e2ed9192a41f04940da47058b521744382520d8c6e0cec14d80b70505223e45788b1111d482e06280f6a41315243bc84330ab9481e3f487d4a40b16bc2d48fe8a4071c143bd876a8de30d442aa855307111b7e36f86f10ed548060498242a3ff084c0218222a3fb031c07a51fb8b221a3c31351f9822a11b216cc33905b147de3cc8816a3eb0d4402f80d1071147ce16e9192856300940a682b105dd47c62a98159004a06640f747f5917a1fd20d9c5490aba06cc8f7c86b0e0f22c43e047058e0e1c142c851ed8412031407c4235842a08d28c9c215232547ae3bf8301068545768ae913323d2448a8aed15d07960f2476f515da2ba0f8c76940fb841203ea8f4c3d107923b0a202c55501a210128f3c70d08ba14128b9ce291c7a0f8c6d2512fa25e44cc1f08edea25f0f7c1f28ec29db73b6c8b983e3225d47962d491e38c1218aa438c87310e147863818197061d477e2a887110ed50d9e0228366a3bb19fc08a82b6a3b703148ecc20901e5475e2e4805306f5475604c85830b0215f412c91d3834200928e8c21d239f01cc8e6c7d70f3322ac3cc51cb82be01d28e4c7831029471e3a18152a38b15e42b98384a3870c640f7488b913a222a8e0c6c102b60bba0bec01f00160d9a0b9c17d02e607ba8dfc67d0e220ae28dec1f703b2156c3e588bd10d11ebe44687ae8daf1b5c371876aa3771eec43988a4a373129c09d51b783be0774149876505e146d619c81450d5a0b6c3698801117a227a8d9c7090a0905062d7822082770504006813a810f021c13582691b55021e6cc826d1bc502160438009010946c62f691af8dba1bbc3b551ad86a6185404e83b8a357041c08281ee843f084c10f44058c8610128d4c643052543e62aa8643081120be10c90f88fcf155420247918f221f9a412c8671049207e454882e8f071e0c40f51a7903e22a444151a3869e468a3f4c8a90fd1212e0a881ee8f171e2c42548858b8a0de23c3c787110920863c38820a34b0d3c25283648fc722ac3f151a38b6e12bc1b451a18fc622ac3f5519f894a46761a783688f571eac73985ad1cfd1f8645487e0a3370d3c1b347ed913a1fb28ccc2130449465e085848f027d1eae2d785bb1d8d18c6437862d912a1eaa0acc15502b200920a9c6310aea18b20a6c15702a600920a5c14d029600928cac709033e14128c9c065046d1e5640488bd11591e4e31b84270ef2152c05b81fd0aba21a443787950f26217c3d5889309de03a41e8865ea07b042415b4fbb81560392353c24905211a8635385770d413a3674b8e8d04de40f274bc26b04d2097474b4f999cda3eec1338f98a227406c7de826d1d05441632c8655222543e60848675056d43ce87990f907964412879c3cf07c243ca10ec20b043946468c78a37174210a451a4a37884210942068a36a31f108c21384111721463602e806103dd462e8c5918d005200b4726518da31636bc0198d96a31700ac01880371b31) (ReplayFast.packedGroup 6 0x5409b53678d1604947c452c7a58e06c298ed31d10754d960d181eea6c71d5c3ad850726c307943f3535f917206da9aec7c710194bee0c886fd25f606da9adc7b70f954d660c2813aa6af187c14e8433262b1dcc90493151db721bc3a78edaa6ab22e439047c18a521f029a9c33710121e3c187814305520bba9a8c1e50a0d4ae606892b8a69f1e343f7534d807a4804012534ba54e4a729a4c04106c9474e0d291d2a68f16e41105345807e4d0e2da9198a5774aec1f5534190c221aa3d6c61d0f594cfe0cc819b004920e64308838a67b157c9488170a677063c18853399d4a3a7c1e38ea0a66f0f2c8445335874e18e41f546798cf21daa999c04323314cc63c387d6a12b42541f083cf20fd425684283cb21291eb605b86370f594aee95d80e8a65f20a41d1532d8a521dcc2ae532b83221bf418853298c16094a993c5b723394c961348e929097154c4255323905621ba990c12f0252009298fc23d06214c7642c84b8a63701b40754663816a0754331531983fa01b498bc55f252205ba98ac77925524822989c28d052618f412b531183224c3e0db870710d61562906c7df103903b603680ed0c62157a3d3c29d016e08f4074920d0fea1e9a986c1e903194c2e38183a709dd4c2605f83eca60b14a498253078e221422982c1f708660a74055920925ae21bc0ea862d01d14c0e357814909714c0673c8e9304ba3a8a97fc7c30f6e05aa97ec7070f994bee39188b98f9222e297cc25904f54bde0a782f0a5eb016411a52f38ee6149431192f1a5521572977c5b306c54bb60c58084a5d7051c0b752e98b6a0882973c19f0a0d4b9631a83eaa5c7176c1c352e18df613ba96bc1f725ad4b0e0ff813103951d2e961865e8cc70c4411d82908cbb198c3a5865ca5bf07dc2ae52dd818a0a4296dc03f04454b660d78f2ca5af482496ad1ef036d4b4e0c881b6a5a342141eb8ea4a59f0f5474f52cd836e47bc2ae52cb8c6a0dbc1f652c9807e4932963c7070f694b1617a834281cb1f0c3e287b70c5a03940eb8168a5874af42af52c182f207ba95fd20101014af64388896a57720dc3d352b98c860a4295bc5d124914ad62e785f2a56716b41b152b18f162062957c3cb1fc94ab644d88baa5574a74954c723254f226c43552a58c6203aa951c00d247d4a8640d87d0a51f1fc43e95257808649362d78222a47b41e483783e31d3948ae43e8868a447080c1a1520180aa015c0f751fb8f1a1f4244cc20706851eb6074865f0f5a22628f4c01300f9474601f821ea37b1dcc294929ca36b11dc790512f9b5e11ec6f24edb9126197a463c311118b203c43a48c3822a19fc15c48c1841e495a45ec5b123f522c62a491bc8f27143c3c948af842a4a3a276c6ab09d922ae1ca923c9153085492641b383ee06ca451c02d23a1156e3bb855a913b0bec8da4895a25e3b6a42bc55110ad22161e8922290e700bc9154705842a1c12433c603240121961a4888490270f0c8f4428386760a0a121c20f04850ec61a583b08abb15242ae437586920dd21bdc34906f50b6e19c82da845b0834116422b841a08aa16bc33905ad0b5619c82d4861b0cdc1864451869a11421bbc34906ed0de61a4837886fb0d241be444d869a113222ac34d08a9113e1a6844e89df152c27743eb8a9e0faa3e7c8130f9d203e409880e900f204c40347bd90261ef23d6c8130f59076643981d890a721cc42947c790e61f1a41fc873107d20b64398864902321cc41647bb90e61eea003c811000d1f7e40887de8f4b20443d2479f90221e7a3c6c8670f191e8e43387a2909b219c4264893912a224a41ec895107920ae44a882a8fe722543f948519146214242cc8a310b120a64518828913722c4457486191622182405c8b1101521f645e887c8f1f22f43c7485f917a217a42ac8bd10a920de45e8836901322f44044801917a2002446c88d1135210e44e88429067227441947fb913a1fea420c8ab10811fe645587f890ef22a443b478191521e02422c8a910891d564618754917f231c3aa48bb917e1d52440c8c50ea921fe460875490fb22ec3aa457190fa15c243dc87b0ae121e643c857090ef21dc2b847d3910215c23e8c87f0ae107663e881d88f9f1f4c0ec47cb8f9e07623c7c7cb03b1001e3c780068f1b1e3400347898f12001a3c2c785000d1e063c080068f8307dc2a4855d10d622c43e08191036a22bc37e872110d222f440482c7061d4a7e02284ab23390c2e19b830a861f0cdc1874311866e0c4225bc54d096d12e62a684b887db153c1f64453869a114a94ec5490ab5155e2a485568ab315242ac436b869e0daa93ec55124f90da61a78368a36715448d95249842a4922929c34f24a549461aa9250a40b16b490251f38bb647ca904c1fd24114a6e104920aa3f319fc8fc51c580b647128dfc219237d478619b91e08283084c0a051d78692475a1b3c34f06cd479e2a891e6a33f16b48cf51958a6e465294cc043043d469602291a48447084c111422184260882204c5550811094610b825084ab085c12a4253842e094a280c5510a010d961a7836486c70d3c1b143bd86a60ef21dbc353076d0ed61a983b4a07b086481e44038aaa100a200c5550801101e2aa840688cb0d542324237842a08da119c215046508e610a823884af085c12b42b384320aca15bc219056d11b61aa846c88cf)) (q (ReplayFast.packedGroup 6 0x134a814c101004e00340058009041609bc10e82c90faa1f74422879d0586413c027805120520e1c259844f09ba0eec1e8902ca053440c869943f205140b688390db205a50fe16e82b6a09f21143f08783004e00340058009069a1e04046808f287e0adc15c82d3293a0e54827838709661144227856909ba08b41dd902d05ba441a827c313209d52760518072a87f002c00490db07760ee426e83e7089e12cc1c390d320bb0e5443247ab8aee164c013800d069a3c5c08087ab206b462480c8eed1c9209bc1058027001a0b0c164949d21da445416e82b9206a0c4c027905d287e08723d5c027001a1eac16790168f5715dca4f82cf0f55527e080834d059e378416382cd1f9a3f6c15b82b905ba0c241898f951f4a0834027860104ce02349a782449e2f3e2c7c68f071cc609bc1628f3d05720c241898f17240f180410e92070489527616182b721d9526e36093c4a93315d42b983ef070a525e00983b8a92b1fec3f254938fc61f5aa48c4f124a1523e44f86d2a91b1bb490b548b820619b422954898b621a92a43c29b0455521637686a2a9071bd42f6535989424d62a40c791103951fe3f0822aa8fb1d0c317547b87325192a3cc01b056551de13f82a0a8eb161415a547384de0872a38c39d0b8a01442f38073083e0de2a36c5c528d951be039923b0bcd51b61c8946b8cb2179aa34c5c50bcd519e339923ea3ef47dc1af5465805e0d7c8fb8072a8c700bc40e88170f3e1e1c03a82fb245d5186361922ea8bf15f4317545d8afa189aa2dc5b10d3a16143135459807a060c03f5457828e4efc8ddd1bb02d551562788464a8a7014403a54518b0a1a7aa1fc08d287d513e004801502795136028816500e94aee01783d507c60f24323c5c5072a01443ea87dd0fae1e0c3ce878710ca01d403985e703f202e432986472575512e30a809d04b1512632985e6a88f180443b5445801a4672a21c57d07711e4e0cb87030f2547368e6821ca883153c05f81d8a87f1e343ee543d808a12ac1b2543b89760e1aa1cc3ef235950de2e28374a86b016c1c354338b6e0d8aa18c6530c4950be2548362a85b1824313542b8b5a503a8cfc045233d50a602385bb2339509e33a82b4a84b16ac3515423872a1714a10c05106f5507e2db8368a83b0e342e2922ea83712ec92054198976173c1c35417821604f2a0ac5b709460da2a09c57728230034111540f8082466aa06c03f281716e4111540980b208c29c8c6372721501e19b86fd10f94836906821ca80b15fc1c28462a807085c10a828e88c7118c26346798cfa19e216bc6ad05560be416b54018dfa1c8a9ffcf49221a0b3c7ea46a7804a49e4353479385361e4a9fec0ad03ea06da9fdc6ab0d954fe631b8431053619829fbc6ab028e12e29fac5110df61dcc0fb937726594e260fe80b92712157a9f9c1a90e2214129bcc77326f14fc60fd806d085e4cf29f7c0c1018600920ccc19b03324fb603d807900494fae0c893e98dfa0c3a9f3c6bf05e54f963b985110ab9456628783a7081e45629f1c1fd085e157a9f0c325262512de0a386ab096d4f7e847838f210d4f762d3835ea7b74a9c39253d98efe0d0a9eac86d10de228444993d50da54f5e462929ca7ab1d4c32d42db8abe0b6c9e9c80710e94a562939294a7a307dc0c9851325ab4b5494e516585f6459216dc2fb028a1ab416d53cfa79e09bc1368fb8a79f3a9c1358e7ea79b4f3474e826b1ce14f36137826d1f594f2e75d82691fb9499e80b90af04d23baa5b8c68524cd2a5e54b8b710a262a7254bc5110a522a5a9e4c5e116794f1e30f8724a78b056c26353c38df64bc29e0c1fb02dd4efe35586cea2cb05149d741139daa221489383e322c9043e089810f03dd4ef622b84d895671494293850f15654eee0208082a773050c0b753b7a522059a9dac03d02714ece29285270a3e2aba9d8c00b0026020a9d7c777262f07ec98b53ad833a07ba9d5c64301a2101a9b5c14926d54ea63058254976b109c2078bb4a74f19d43514edb8a6218743b881f7084e4cb476d92f08f5b07d43b880ad0f5917d62fa85730bed4c5699686318c6203a23e1c1490d5e076440282d8855f03341178292825704ac099802481b30abc15687890f16114a06bc191066e07d406c81b101ae03743e587b702cd03663e187bf0f6e1e3c06c8166956b2ad498a8b38a74b16c434f53a3809e08b29d0c7610a094e7613b8152a6df190c9b7539b851a07a41795315a7364c54292832f0c3a1c549ce539f8c26095a98ac61d08561c5498a832f273b054c75480af16e94e6e197937a956b2ad45095399836a074c0b35397823e07cc0da539383ee109c9964ab596721c5455a832302a64dec9c953958df61c8a9c9d393153618740578ea8a72718740568ea8a7230a6c32f535d82a63aa255acab516714bee1558b8d8dfa0644187935d03692ad65c685250a622ad25c6d3910ee22ad45c681f50c3a02b497d539195162bf4214938f8ee61f029c6c2b9237e19fc282538b8ebe46fc177538987d64e1e41e886ea70b0bac35d82b8a7070aac8f053818a4207ec9bc537582924dd2073c26901cd4dfe08482b2a6fb14849ab537b853a2b329bcd29d26ef4a9c39053758a9a0cdc35782ab05b24dce40388bea5e31dcc978537186aa0d4c281536f81a20a4a9b6c67524314dae35782d8a6d3) (ReplayFast.packedGroup 6 0x17ec7858f7504de0ee410e83e70faa1e0c7f68f6b07de0f747bf45fb8aea164c2b985fb1dfe0ee41f387ab07ce220c3c18fed1dfa0fbc1ee8f008f57164c1ee8f0129323bf41ca80511fda40dc41386c30f3e472c26d45fb84de08743ea87dd0fb21f5c3ce888b0f0e26942fd83dd1ed917ee23988450f0639647b08385070e0fd41fb84b30986130482e85fb0ca63c92002c4dd0e1211543b5800500061eaa362c53b033e15122fdcf7118c2110c788876b0eda17ec31287150a7615142fec19f0a1117ee6308c5f18ba199c2b385fb0bfa179436186c90d893c467b88c6118be317433386f91e2218942b385fb0bca1b0c36486c70d8b1b1426d8f471102057c0c4882d00de07bc001818f09de1152788cc610e2a14ec2a284fb038e07ba72cc39500a23fb403983e71c9f035421c49a584de08743ee87a30faa21143c184730cce0eec1dc84dd0aa20f9c7f689a50002000c1ee845509660e1c7b28f6309ee0fc42688e4f0a8a06b40598e5381aa1102727c77b0ed60b2c3708f44934b09bc10e87d509ba21141058667069a26943c08455096609bc10e87dd0f3a134c0af80a300dd2696137821d0faa1e0c1f38fed0aa21f743d1879d08e600141ee89a51eca3d8c27b83f11e4601bc3d5815f0ed6365e26d86b509a52696137821d0fba1e8c1ee85510f3a0e1c1f783f91ef213dc260876b0f56037479347ab816601bc0d6815f0a8a1dec26d43ab9f1e3c247b9866707560eec1dc87d50fba13741f38783108a1e747f68f69070e0fbc2598f7d08aa0e7406f800300e5191e1e88f8f1e12191c3018f190c320ea2323c3ab0faa207c2398f870416199c047834d10ee17147b4838507ce0ec426e82c5246a3cfa1d5c9a507530b1479f42118aee15d42c98573069a39947268e670416199c1d484730faa1f743eb8e610f061e743c382111cb21714a3888770bfe191a108c8450cce0e141c384b30986084472d83bb07de137472e8455073a194400185eb00ea1b0c0af84da84230f9c422881f0cce17fc1e18e5d042213741d8800508a9084660483f70a7a110410082c5275a0ae472940a58aee15d42c98573004e00340058009069a1eac0528d97042239947268e670416199c1d487d50f0621141d58e5b0bfe21dc2e28e59070e12cc162844d1ca6137426f92351cc10eae1dd83b909ba0f9c2268fed09660e1c72c43a98aee164c162821d1ca6099430c8e4e842315dc2ba85930ae60d341088f8f1e12199c10583ab1ed20e5402883a90f2e1f5403980af04390ea62e2878310ee3fb41d483e707723dca1d5c667070e12cc1628f3f134a0eac3ea8f73108a3e741dd43ab8416199c1a689a50faa211422683ab10ee171c78882cb056e0b747a849a5843a098c78c861986260ae2108c5770aea164c2b983dd042218647858f01134a3bf4a4c83d11dfd2696333834d0b8a0e544d283d11dfe0eec1dc84dd07ce3fb44118821111a1e2c43c844d0c3612cc346902d8d86134230cc3dd04de08743ea87830c323dfc1e88f7507720fbc1f38fed1ed51866137821d0fae1e1c3ea820b069a199c81683d10c32199c137821d0faa21147b083870966113426e83e51ee248d629d853d065a0ae282ec0dd1e4940b6333826f043a1f54422878307760ee426e83e708a6113400184b3070e417426884d305960adc1818f449e47037479142118aea164c10887d528e60f747808ef707a23bfc1dd83b907de13741f38efd291617141ca8051108e20841bc42118aea15cc1a68845205a3c2c77b86670422040ca45845109ba12cc1dd83871dfe3bf404780510f0140b64228575205a3d04a4583d109ba0eec7ba502d84de164c10e87d70f0e082c1ee834d0cce0b1479c902d1e6a18662e2839510ee18642f3502da9320f4479b4f9d89ba11326cbc34d0f2337246d78dcb1b2e199c10585770b260b141658db71b720adc15c82dd06120c4c6d88db30b8e18049479102814b15dc2ba800d0016002408080a50cce1e441678de31b323e7442787f1058e374c15c83090626440c6e74f9d88a613741dd83d11bb51e462bb8593205a1e44167866702023e4416383dd0aea3f1c7ce884710420f447e283b907de0f9c7e18fed8b8a0e5402883789f3b114c26e83bb07a23f127c8c2c71f9d1e462b98593059e199c08085770aea0d3416682b705721e44413884f1112114422984b309ba0e1c1dd8f910b8a0e5402883790bce26941d387d30c323ffa7c8cff307a23fb23c8c30905a61fc43c891071f220b747ee910306263e727c8c3091f2e440c1898f90a20718041338244a05b199c1a691032059481e16e8236a20f171c9d15103859e0b3415b82b91d0239c416982dd062639a4735820d0b8e013c3009234a05b0b1c1678e6e814b15dc2c98027001a02947418dad205a413e1618eb2a06f17141ca85e8a05b3a0c1648ebd1dde3a2e15b82b905a60b741898e8b1d32171c0278265045a524c10e40a5820215dc013800d069a029480d8e4b04160b2488b82c321de0adc15c82d305ba0c4c81b905f0b8e013c046822d0fc61e12052c5770b26009c00680a51bca40a613782c31c260ae41848313240e37c2052c3dd020215dc2ba85930ae6009c005834d2052402c1e8900107760ee4a4c84dd07ce3fd42e2839500a20de44d2882710461ec4003878b014a113c09384b302be))) (q (q (ReplayFast.packedGroup 6 0x11bc2418479188a30d4768c673248d3a6608584669c970d548fc4de78b6a4b6a6edc27925d1373674c8de70b32392c71c8815103a205c6e688450fbe1e1c61c8ddb1da21b0c78b8c091e22311497482cf18193c8e2f3948700e53c5e12d8279043a3032788c5510aaa1cfc90c92170d4216143398675187211bc61a8c1d2916137c1da8c2c9dff30a493d8c109da312846f84e99807600e46068e8b9812396613c85b52665392e71c8dcd187237c423784a106be00e46044e398aa2155430483b49be315443a1853a9bcf154c2aa839b071a2f6c6148ddf80b60e0a6edc5990aa61554a0e8c2924f630442e385e907360e0c02d8bda9b9b0f1c1f08c2c9b931dcc3924dada12a4ce24d2ce511e4a0f2c790487b8a4a1b3c426d26525391fb6103830506851eae03292e286e7152429086850ab608a693286ce800701040238045004e003400584430c4a11bc114866706e6000c6d78bdf02021e441668dd5093a377c0d787ab05660ae43f68ddb07720eec26e8453109e1ec4093815f109a0fbc1f8949b0cf21bcc26c484d87b637723f6c04700821fb23d5cddf08864fcc1dd83cf1bb5000e11482cf000517de029822a800708a40208047008a1e44005804500820dcc2fb800304521694333862508de009c10e87d5108a114c26e83bb1b7e137c3d54003845216941b98041008a009c0058103020236dc2fb80030c8f1f5410e4003808a01040808625000637240208045093a0f946e2400382020114020822906e60b2c6dc87830016040c6db8bdd0006001400684430c8e1d0c39c8dc5079e36fc1dd93f3057215fc33c884d2906371a426c3b907ce0fc41fc8dc11b7a0e444324647800a189a2fbc25b04c6191c6d943738452189402080450bee0dcc0808dbf079e1eae24e8dc486e7189411485f70b0a199c2378041008e0114013800d001221346d78dbf0416169404783730faa1e4415c83131b66098c10e43738afa17e41a6884510ee1e0422884b306e61eaa426c62504520b3c02380410bee376c3f6c3cf0fd917de004800d004e01140238041000a11bc2fb47ed893a377a2fbc5f70f231e4416282c71b5d1e466db82cf1ba517de30a86090b0a15f4333834d05720adc18485f71b5e378c6e78101059a083c04691031baa1fbc16e884d0f1a3734228805309660e1c6ec45f78c2a184430686090afa17e410582cf0b4a0b2c5ee8dc91b6636e488182dd0fda36c443d85c71bce371a114c0050082011c0228027001a372c6f28c050f22392c13782290faa0ca416182c91c92384c2fb8e24845301040228dcb0202011c6f2862508de1e4472582291c72003400587e9108a0b0c7098dad077613742298665134936b62c28615057237c418491028f2301041148e39008e37940228dcb020218942378005001a002c22186090776137472c87e9108a114ca45856f0cca384c3c88dad1be2091418482b89cb3002c02080471bca01146e58005004e00343ea82c31c2636b472c4de78dbe17ca114c04107a2392c04780471bca082c0228dcb020230140028027001a002c1a682c30592384c7128dad079e39143a183ab1be2180c7458e490b360ca43ea87e9048a0c2415c82b30cca0b741148de69d17189c2be86070c0a1b7c9394e59859238941618e13180a0ca472485f78be217dc2bf85cb05720c5c36f49a585720c2418989a49b5b096c13782631c9637c462ec60b0c8d26968818df08453180c3f4878110ee08a443347ab870e36f23c8c60b04ee0eac9f982568c8f0c4c12b43ab8e860eaa312c00506c517ee38485008757182c13b862e86c3182c31543298b360872108c609077101be2be823480d718541dd40058082011c0228027001a002c00483570b2615dc2db85b306c216b4052821108f60004725912f205236b2000c00900160034013821108f60eac0008eef08f6164c23a8e830aea15cc2bb80050cda3acc1648e8b1d7900167748005043a1f543c187dd0f3a1f5c3c3806b1da20e1c25988450202115426e82c3246a3aca035d4711cb23b82002c25b04ca3a6412b8313209d0006004800b001a009c108847b0756000480d857507a240041dc83e7000a52647fa839500d301447f688270f3e394c039400587ba402a000c00900160034013821108f60eac2ba85930ae601bc002916907720f9c035821d0faa1f743c1879d0f463fb48ab83ef22f60e7406f807700e60004034406b8016096c131905f04ae0c4c16190ee800b11ec002826921650016047847b08ea461c1058101004e00241a6821d0faa1f7440f88450f021e743d1805122ae0e141c384b3098201a4002807701ba42ca002c3e700a2455c0478d95073a01ac8bd80b307ea06b429e854509ba00142b783b080d3048403480b280df0024005800d004e084423d83ab0b2609bc10e87d50fba1f643c188450f3a1e8c3fd888b08f611d42ba85930ae60ca41dc83e71fda17ec091812500de000405945fb81ba17eca4c90908653189419483d122cd189607d85fb07a2426c8af8653073a28d22fdc0dd01be4292194ce59065203741e8909a86530f4484d914b070a0e1c1fa84b30982194c1e8909b1ac20a8c13e85fb035a02cc046905304b20ca412a45fb8a8a14f438a80050ade18921d5c1010aee164c1a69034842315dc2c98f17069a1e442bb85750b2615cc10886470756) (ReplayFast.packedGroup 6 0x151c76884d51a82057c23c810106be205440e88450f621e7c03bc45108a6049c0c9804d80ee01d40fa804d00961f2c25c40bba90e17142e38d0b24e652d467c94c1073600bc03385610ad204640b29255017611bc24f848d06be52dc6a08815103a040442287b108a6146c09340bb82ca17142e39273296a33e4a60839b005e2f542b0856b0ada15442aa8ed124963504361847902020d7c5388a6d14de205440e881701761ec43cf8787024e01d42f581930a2601343bc88b099f317142e38cf91a1649cca5a84a30b6e521c164925318c1521e2e285c70bbe51ae2578dcca4e7177c16582cd24e533e62ef946b0b7e393c2e285c7294252d425186ed0b6e1a8c33a8cf90586521aa50c2cf290f4884630546b92ca2f34a50544783160104a5d5431890611e4a5a8ed11a812f5e658818b007e52ea5eac5530aaa2f5c93d8bd4a4e71c6c630505399623bfe02c92069d1733e493d8ca89a83154c2aa8cb724f63502727c5530aaa0e025f8c5530aaa2fc493d8be09a17154c2aa8d0b24f632aa6e6c5530aaa3bfa664c965030a3322666c7e10f2d33264b2810912ca12bc6e6904f184931c62c285770c5d31862a9855529852db62578b6716d92f363768bcc979f1e7c4134bcd830a129c9254b6d9b9a30925b3d1a312c91e8e2cd946a8e371c6c257948718111d8e1078595288d1c6e4b2876312ca1e8c2578b671872310438d91ff18892d9e3d184af187a30645b68b6718712db62a88b6d17992d9e60c8b6716db194c6204b678a1e2f3a4b2c4af18111e8e2578e8a8c8f123476844af98c238e463084af0c8e25945b3849d0f452d9e05e87a292cb12bc32383e518d91e8e1f18c588f43124c7684647987a12bc63086470f463a642ca92250aa215541f18cc7298234a4107808d04ce12841a68b6707ba1e8469294b10a7a2fb40d680291c9e02ca3e9ccc924f632923d1c6470fa512be6308c3d18e212bc2cc86471a6512be61e8c6118e212bc64f92731afa48946668b6d111615442aa83b50bf215d43238d33006a1e8c40a835f07c211dc6c392131b291e8e107905304b64cca323c4a5017912be6308c3d0f4625942578c711116191c9398d7c9117154c2aa85c70b8a532a323c647244a222c2cd820b0aa2155482985f90769191e912888b0066166c3235053869a1fa443b82450cda199c1848cff295236525b6d0531a960e541c68c011a661294a5844af895e2db46285103809e228a5b6cc61095e15442aa83b50aea0f941f18ce9253e33625b3c6010fd221dc881866d0cce0c2467b94a91a6d25966309225095e330a445c26f04c633323d1ce3918c112be6308e3918c215542578c7107ba10dc63244af987a1e8c25780bd0fa6361c1f08d328fa70f8c1f28d2c895f489410d827b1a721f5413480330416154c2a8855524e60edc1da8089002617e42be86f1095e194c5b38b6d16be25941f28d7706e23512257c7df0b36082c6c38d7d1a960f841a685c51a661f4c25786671b291e8e61e84a11a721f6444587dd0f4609a4019859b0aa215541db853d0a760ed404481ad0e2a17e405980d501c210f4a188d6ea053042409b4d398066166c134821c86f30fa41bc4c61a99e31848148d38a99f34e42508c60a99b171c027822aa997352c93d8cbca42707242a884ad2425518e1cd9462a993182c12b4e99892a3a62a61c5c70b8a52ae63a927b191137c61a6847710e5356e2a9818b09b112a62a884a91ab5318669c8c61295612746f883d118e152ae1e58c589a7334e4a5554ad8aa615542e385c5189649ec62d4f658aa615547b24d39a95a34e4a50c4a524d534e6a5083e12985112e2a985550b8e1714659927b1a710dc622583710f01531e0058256a98b16641cd85e8a9870f3c69054c18aa615542e385c5297f32bc93d8d1ca97b00f40c094bb80b2020aa5ac5530aaa330493d8d4ea943355ca5084a5296952866ab94a1296a52e6022836aa9430f446c3526b8eba1d9c93594a0a96f154c2aa85c70b8a52ce65c927b1a8952b6a5591a3295a52cca5ac3cb1a5952ce1e794aca963154ca57c18309a54af695e865ea95b355c1f08d20a907507ca4194a0a95731841e78c6ca95319d4a53c109057135ae450887e9ab71d0429d437980a617241bc4c3d987a52946b54c3d987a0f141ee8d5aa94b155421b47898f161e22a51c467248e00542bf86f0a943154c2694d8fa4ca1b4a6adcd8f1ab51f2e42c87caa93f4a4c94e549d80120e0a30cc67502121862a49c57504ad521e2509486a917016c37854878aa214ec199853ca4d7061437b926aa9074954376926aa8bf154c2aa8ddea75b15cca2f4f258aa23c9291ac49f24694ce62d992e3893a0d8a947c7430a8149ce2a985510aaa0edc1da801b0b0a11b291ac5510a7548962a88555013a18541de52138e8214fa8abc6750571363e71c8d8ea297128c05e512f8e82150205ec5510aaa0edc1da800b0aea467205dc0bb017a1e0282fc6c309b141762a985511c95414e2a985510aaa0e041c1857d00260ef23b1c7630eba39643a2822586620892827c045094a04f281ac75d03c20d0a112c043044940a62a89001839214f27ced213024d3db695e86609ed300a406e8269239a01da7b2c383070200242b9919a9ec309fc1154dcd9b9a30f2792c73d0a753a662a985511d313c5e08492249e23)) (q (ReplayFast.packedGroup 6 0xd2402592251c7232943b18cbc8de3193c65786c7878e32cc71c8cbd07ca3042327d4a50c9e127465c8cb5078232cc6088e3907ba32f2327c077009a1554a528cb5072202f465983e9171d17ae2a9855106aa47e4654864f091a17aa327c5530aa20d548fc8ca91da217ae1638cc08903154c2a8810101fe32dc7258ca883d700e401d871b18e902ee02c82dd240e15fc15a82dd03da02ea08ec1ed059e0b24161811d19823464681805905ba481c2bf81ea823b0b0c1649415195e341c67b82dd0dda062c1834077809a11bc03b811d09020b24091864f1a0e15b42f5464f88de3b4423f84791aee523468845eb88de3b4401b859b1a522fb423a88ab1a5a1b0c90b456d8aa61bb40c584d48903047403b8481059e34da240c11d00ee04642a985510906496c1aa91f90586340a08ec077090204742b68c850906328a2b6c46f0232154c2a885eb090615b492d45eb88de154c2a88d290adb119ca099246895315dc111411d890201dc237804d1da234a464a8599007212a4a068d1102322fdc92a811c895311bc768847f1aee1bb4350873d1afa0f8c788448180ee11bc026847908ea11ec6428d371a5a5034a4683af875e16547928d32888f16e4a4243af97da00ac08c92551a0e047692581650d8622aa03bc04d00ee16ec2378577248e16dc2409349023901de237836908de01342a9855100ee17ac2b6811d823a2fdc23d84a91809047608c918b08de02f41ab811d192a11eca418ca2823b01441ca850b0692012c105859b0246514c45587970f3e1b0c3c188891fda0dec2f386ab0eea0b3c164811d0d9e1e044528853090a111c43b83af242e35822f5c5eb08de0464a4184818902362c23d8d768903120423a8d808bd711bc2a985510adb5114233456b904a1f72271cd1517f60246015944c80ef11bc929404d809a022c03b85990ad6011c2c9919d00ee165ca5a859909c501de03b804d2442022a03bc04d011601dc6ed856c80ef15542a985eb24f615ac1a3809108de01dc5f88873102e1e1c1cd804b2892329a2f5c56b068e0244237807717e221cc40b8787073617aa048c5df009a022c38d8091285250c42b54091809a022ca14856b068e01dc5f88873102e1e1c1cd80910bd70134045804b1bb615b4a248cdc8123177c026808b0e3601dc5f885eb1a820d3404894b50b72193c3e58009008e1bc42b5857f10e6205c3c386c70d451f2e026808b0bbe1c6c04894b50b72193c2f58d41069a01dc5f8919d0ad621cc40b87870d8e1a8c2bf8e4e8d8f01dc5f8839b00965182327c5eb1a8211e4929856a812317ac6a085df009a022c38d847b0bd602446a045eb8aa61544a5140918aa60d34816804d011601dc5f8804b012217a4443881b10e650a42b54091809a022c03b8bf1073648842b5408b8aa61554a55404d81160134a5a85df24d617aa045c04d296a01dc5f885df01160e6c327408b809a52d4048807717e2012c2ef85c30ada0b1416782cb01163324685464f8ad612942f5c2cf12c9170e016859b289209ac2e0c8890fbe0ca22b6c5530aaa532a026c5df009a51aa048c5530aaa337493d8ca6809b0134161808a809b0b2468586ed0aa615b403b8bf10592342c33a86ed0aa61554048927b009a17042b9839b0d46138e251856a812319d490c859b00ee2fc40258ca709c632f4a2493310121170603b8bf10b3633747b48dcc8adb057c26c456b8aa61554a5f4569821204fa273c38300124672271c553073613442518cae812301dc5f8802d0b3651cc6e640778bbe51aca2f809119625034644805900ee15fc0f682c30592022c68582dd03d70ad405dc313115d0246a2f8091191252d41678cb100ee15fc2ef8965058a0b2c0458d0b05ba40f2048c0770ae64b6a03bc5df2916024404580bb1a1601dc644871b281a0b34a5a4077a91632c42ef807728d50246a458cb100b207ac3b382a901220bbc11b4091a91602445eb8c888897062c04140918586024208dcb33082a2c42048ccb10bbe52f44b2404b8b7e171c2e2804b17e2522c04894868177522c82940918b8e17140258bf10b7e32c403b8c6125b650342bb94b5059a0b1c685804d011501de16182c901163bfc685404d8ed207b465882dd056e0ad400a8313052208e2025c5c50b8e177ca3585c50b8e0134a5a8cf929820e6c0178bd50b8615842b4854709060b1c1af8815103a21143d8879f011641746a0804b020201da025c5c70b8a0134a5a82c7011641746a08cf929820e6c017856109060d7c40a88450ad2046c22981630b8a171c67c94c1009a52d4241811b00962f540b085470b8615a41cd802f0ac20d7c40a8845058e022c82e8d4108a212e442e87cf10b2205c3c385c109ce13a4225887f1c721b1c445864f0bd5022e2a985551d15012e1cd802f0ac20d7c40a85c50b8e15ac2b6804b0f02022c6e6404d817617142e38cf929820e6c0178bd50b8615842b4856b0ada154c2a38555179a52b43e5846f093e12341af94b71a822054080884508a2114c26f84e308964894026816302c212e442e87cf00961e0404887d2809b171c2e287cb091a350424f94b70ad211bc05d8bcd295a040467c94c1073600bc2b0835f102a211422984e308a220743cf87b117aa170c2a3804d024d1f2e2e285c701762f34a5686ed19f253041cd802f17aa170c2b085690aa6) (q (ReplayFast.packedGroup 6 0x60c09e4bd18b9617343b54bcd8a6a2f3216cc6ad05b12f3622b8b6696db1de430e93db27252d9e0cf8504962f0b241668de494e316042bc85ec94df018c1c14a6d83c607740e54a41802a0554a0249438c1a0ef2483c6050b521642482c5d3070922c602f81ee9117108421284231481222610080c303dd221e23e84831f091ec644388890f960e543d84889910e1ebc71483911c55221e44487cb110e1ec2444c7af1c4d221e3e5839d223521fe80383931fe11ec63d891308f970e643e5485790ae0e341c5917890af45541cb914e90a7171c1154825904a0b0c16790e0904b3dfc1628f388fdb1fb416282c31ed51fb679a82cf21a51f4e3e990ed059e3cf23e9c2c505863e323e5c39b071e45323d8c39d072644723d7c7af1c760e3471847af872e0e2c719479b83ce1c0633c82b88de3155406381ee8d8f12349e2466b8a264a7232fc905120e1642168c2ab05a1193e30a809d0a6e0eea323cf79200a0b3c8ba46318c76164230cc29b016e10cc31892088bd7187c3b8865e8bd302e420f863507d9170e04d84f9077515b63ad87610e8913a6102885727da15449b244e38efe1fb2270c1f7036912060fb81b682c71ddc9df411d859e0b1c63e40bb871a4a2a03bc5df0176058c08e8d3316da058c05d811d1a6616c403b8c850e7e0b241618d0719ee1bb41d7c6750d3d047605d8163184a02ec0b1804b009a0d240f58077190a166c24084e1198e00dc3238d29075e08743ea8101041602343c08051023a2fb2270c0370c8e34a41d7821d0faa082c9128d210bfe21dc332866d19ee0c4c15a82dd0592341a240c04b0bbe259425394b117da0e542e18cd8875f09ac66c41638946058c08c948282c7177c5b340778bbe1c6c08c816300ed049e5868b1b08362c7203bc5df0e3601dc05d864703d601346948101281a2fb41ca802b0902341c0b2944d0f361ebc0938c25035e34b424f83ae89031bb424041638946520a05dc0bb0bbe138c2f584e90c32138c05d856d009a0e342cc804b00ee00e4080835f103a205c3d88787059217a40b184e08c33154c4b284a7295d17ae02685990bbe00bc2f584af12ca2db46068c412576087415e8265183a186460a45eb805e01341c6859900ee47dca2644e98bbe2f6c5ef82c9095d138e05d82f50ada01341c685990096177c38d940d00ee00e4080835f103a205c3d8879f0f0e51342f48bdb0d86485c27181af09c30bf409341638aa206b4897816289031da40f685b928160884004827306620a4490f857f0469058e60681af193105862be8252817701341c685990bbe058401d80bb184212bc03b835f103a1f7c69c8cd48177058401d804d071a16640f585df0dda2f344b2807706be20743ef82c302c602eca398d3909022f9c9b68c008177307405d8bda82c7058401d8599009a0e342ef8bcd12ca01dc1af881d0fbe012c40b87870bce087440a856d0202082c1a4805128ca1e0414e80a118310586026838d0b32177c0b08c0d0e36503403b803917b60d7c40a881d102e1e0c3cf87870bd5058602685df095e01dc0b08c8102c650345f44163871a012c2cc85df095e00c41af88170f0e17a42f387750d8620743cf88150f060464341806700a23fb4a38925506f6519431a924b277e02e424f88a509c620fc1e783ea82c301341c6804b0b32177c257803100ee0d7c40b87870bd2179c3ba86c3103a1e7c40a88450f0615b408086830a8e13845e98d5b17be01447f6945306f6519431a816102c612d49df80b9113e229c3e7887d09d219ac22944e1809a0e3402585990bbe12bc018807706be205c3c385e90bce20743cf88150f0615b40808683069250342f58bd109c2193c24f83e117f5193e3ba85530a8e15545868b170c6a12d46b593be89c32114335845309c21c045fd8877093e250a2f5c04b0bd2179c3ba86c302321a0c0f081e700a2514ca38837b02be058c9df924b114a127c43881cb0abe047c543456d809a0e342cc86470d06012c2ef8c35095e00c403b835f102a207440b87830f3e1f7c3c3856d0bd2179c3ba85eb192a50345fb805128a60dec25b93bf10aa227a2f5cd3919c915b62ef84af006201341c6859900ee0d7c40e879f006251345fb82c9281a3252240c0bb19a107ae2ef81eb095e30420f5c04d0bbe01dc3278caf0b320e340f5835f103a1e7c37886c71982120433287d30bd61b0c35185b918ea0b24655856d28a62f822f5c64f195e166403b804d071a177c0f5835f102e1e1ca0e448180ee01343278caf071a177c0f5859906be205442284810bd632dc22986f1103a1ec42a887d3024e06b428d87cb0a7e32e23e9c6f100ee01343278caf071a177c0f5859906be205c3c3815f24961b0ca0e47cb80ee01343278caf071a177c0f5859906be205442284810bd632dc22986c71982146c3a08cb88d8f01dc026864f195e0e342ef81eb0b320d7c40a88450bd632dc240866708a60b3c3638c750f9632cc26f8cb90e860f2465e46c78c9e32bc37886c68f9701dc026864f195e0e342ef81eb0b320d7c40a8349009615442aa9225194a083c3b18877197a17e42da8279077a002c8cc46c78aa214ec3638cb88de31bc465c849f19821f2c65e82cf1bb631d23e5c5eb196e01dc026864f195e0e342ef81eb0b320d7c40a86f11972127c66086670f960f2465947cb809a) (ReplayFast.packedGroup 6 0xa7414c85750ae64d947fe864514560fd43108ed09ffb3ff451c5365867a4d92a55ccb30ca63e9e7d3825f1d014d962b98299053a280c504936523864cbc32993cea6cb15cc65e9365265e194c1308fa4a9472ce43438b3a947335f451c4de39bc609846e74e6b84da098473554a18f22379251cc33d29422c1ca3d8643294628e420c8b10a94715cc6ee900729460e5465e91c31fdd528e80482611f4528e62068a38a94335f499642298d0e08a2a45c6ad0d1208a6114855ea90f3e3c1368e66a577079495d828c9c6f38dc724838d1c5d52160d4819f0669520e21d864328f7284414b8adaa8e7018c2618386a8d70c5415c5449a89251cc483528d83f61ab40a2877728d5470e8e1928ca8e716bc2dd8573043e00248e2944594220a5c56d9445160d51ae2af886d28c31edc40188a128c133360158ccca51b190c3b4838923ea004c946546185b205ac16386cea89b194c8994f8b9f165132a24d449120d470e32187690986241400980cd2385221e7ad88871f193e2e32c86551f1551367be86531ef5512614c829d043e00242d785bb0ae60cf47bc8a0314125116321838508761ec2a02c75b280951063b786870d9d50c602c805705e5241e4838aca981b3034a0dce7901ba3772a09c7771f2b07ec2af49078eb63e544839405868644bc1038084a78f402c1608fc6920f241c7ca875b0686081c8978a472702190c55f9191087e4db46ee53c5a02e3fcc1c68fe8a6f7520405d536795762b24902c145262d3e566be8f949da348147688de2a29f15d42b9914ea51b018c8e1d31323860a328d0d1a104553ff6321843a9f2b241c996833d0aea15cc9bd928d0ca64bb40778e7f1f2a4d9c0209393266a19141f883d11ff94cd63b48e27278a020c0bb81ef01324cd29e2c76900264cd490053938ec21da43ad88a900b20bfc04153678b7a485c1f290109f2b39fc0778cd51fe20d2419e85770aea164c3b087690eb60c0418288a924ce3e547e685c9272616dc9dd901900264804334933504aa3e94133c27f04cd4cd699a8e26a51b4cb466a85750ae6405c7f993c51d022afc946838d0c8a3fa41f89349093a4d9c7ff53c5810a2afc27185e123ed4dee483833d1ef24dea9e1c2e3046d4e4e37685bca713190c21b537ba6f6190c9c0ca0105362ae29bdc43b26594db60368a00a65b4db432a932ca6db405c32c9008a6cf0f3c809528d8aea1da480b8659201233540788ff3071a3fa4020944703164a329b2c3f5267b01941c2533586324c4a997d0171d5e378a996c653200d47a600591e890774cbc41d526b958249ac55f5319a646157a985c0e328f54b2e0158dd6a5770c6404c9312a51b020c9468013240249ce18c8256a4d70dbc5624eaf872a3fca483c9071595398e3bb9052920f241c2d785b90aee1d6c3b28eaf0dee44bc731524781ba2302731c21f23ee0034021803f248e398c5004eaf920e3aba933c769056e0ad418a810d03dd49661928256a4ab072409d5253823e492e949855e9ddb157c09192929d5f16bc2dc85772532087c006803f067a3abc77692479c92371c34382c7159e384491dc32705713bb62bb85b90b5e087c006803f1cc63de45004e6381ba3bb47318687057248ae1938ace9d5f15dc19e8f7923ee0c0415b8eaf1c2239241638dc6a3ef4dec5134eaf8aee0adc73180dd1401398e7768e63058e3aba483cbf1120e47da8fcd1ab026d47de2d7821f007e3bac72380dd238a2802483c907159547161048f799ef246560f480f2a29f47b407c80c70c89447e1ca839b223d358691d8072920f1d6c4838d61225f08241a14d618b5e16e43b2875b0dee19645668a0106860a6c56481dd040e2ae452386431ac2019c92c916505e22aea6b0ca01087a358288ec7032455358676f80dd1c792ad65bd8ab5144d241e6b0821f007e0cf417a865706020c1448385750ae6191455c829b1402415606380f2920f476c55d8a47140205145648907157d414e6c7855ea05f048c54a502d87e246b27bcc5750ae6350407986f1018a19127b4c49f09b53c9635686d29e47016c91b4f11a4ca157a77fc61d159d3b461c78ff29d171dd4356865b0da638ce45088909c4f03141464dcd90de224c32d4d7d8dea17d26b5cacb1ac32b342f08abe9a83076c0f280f29a4345248b483cb1ddd345608682b69a2300bc1cd8ccd809e533466680729a172b2c683c623167533e602d838499ab0fd48e24cbd8aea15cc65e4cc9913e1b3a660c04f102a207440b87e10f3e1e1c7914cbd850e08d465dc01304a932e62bb857305ba481c00a82ba8d4f500c35347c38a9a1f0a460c1fb267903b60fc80ec84cf099c46042b18b160ac21b9c76f06e532de28893c2996b10749c44cb3a79e499a658c771278d32be3b993808f5b10ac3d64cab8a5e4d9a483c42f26311f2e2e589068f5f1f2c3d7479b82221e6a335c1f70cd518660fe8618995300cca3940bb8b3202ea653c33b2881329605f933498eb065c9854c61882e4b2a2adc5490ab522763bb889c97d3099c5f446c78d821b1a61ac02d0651118e35c84629843123ca0d4c1d83ee4cb2439c34710e5219e10788668e37046438d4c198aa246520f5c1eb1975305682a827f205d30460ed81e501ed303607080e31b312fc63298aca97d30234300824297c313c41dd4bd78086072409f4bd5807a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c65e8e8904123f0c7bc8cd51d9e014c2e4840b01aa15d4115827d04a60c9c192831316662cec5448eb103ee0b0c8fa422b854a08aa16fc3a504d209ac74b8cbd04123f0c7bc80ef0eb644bc10d8769197617d4659944727264aec03d8ebb03de0c1c16f8eb0997732f43ad8209225e15dc2ba8301060a499c7588ebb01064cd465d4ebb807a0b0c7324b6d886e3f0a3c8cf0f058a3c4a1d2c2091f863de4565806708161d6c89785770aea164c2b983a50c8a4bd4564877908762b343c8818b148d1e4656482f504121d949d7936702860bcc378869b822251aa21dcac90ef20bd4180830526ce291a1d2c75b225e035413e9393053e009c3fc87d7043907361048437229d06ee10d87911b960b0c70941b9837207340dd41f1806e08720b8c1f1120d05b60b881cf02d907c6655875b03e20e9434d8acb04d63a5c1348cbd257610ec1a18ebb236e081c882443b85121da419e81ef02f62a2452c811f08751a6e0f885b70b5632ac13e821b0d3609ac74b8269053a32cc7648cbd0cb23a2476f8d11010e3354767838d14111a6e1d28e6903e232ac321875b14023e9c0fa8b6d06862b24103869b148e1a5408f8acf1feb02b48fa4b6d9cd22db42718ac90d372b347fa83270d362af45618191221704949384ff58d062ad45674b6d85ea39a4523811f159228045b68acf064e1a5434d8abd159a2b0c0c8927096db07d42948c1d23ea21b443580dd0f6e1c1c9cc46cd83a606d21d2c1f1195615dc2ba875b064a080c1a183a5159609ac74b826904ae006c15c8eb1058610ee90e8e64874b1d6c1018343064a16dc2d5864304fa086c2ba8769074a09ac74b8269053a32cc7648cbd0512095c95d8e89001607bc688808702ee3fd21d2c75b04060d0c17a8333064a1d843198ac1157a2b3c2a783370dfa1dc41d284e305fe1a84a588acc874b0ccc5678325157a1bf45008a47159207e4341852526f107c665586430eb60e941a181f1040e080c21d8a01159629d405692d6874b10ec1d28aca887709ac74b826922160c4c77782c51d610e961d28e691956190c2bb87610eb628047d381f50d9a0bfc5b68acf064e1d1455e82b50a16064421d81b50e0e21ac9048ac88877046421d4b6d89c62b343438ac9156b14a45b646cd9cd232ac32182f50d9a2b343ba8a47023e28040fa8fa71592491c96b46cd9cd2291c655864305ea0c0455d8145148e047c560854f1402035c55e8327159e07d47d38ac925ae307406e93b6874b0c948858acb1956190c192910b1582153c19982f50aee18cc56783a509c60bfc3668ab4a21715dc2ba826b1d2e09a412b8eef00360b1415c8eb0874b0ccc5678771074a04645648a4714020bd49f88abe874b0ccc5678771148e32ac3218fa7064a2af437e8a0103f22b04564910b156a1a1c9bc850b0a220e940cf8ac6a5af1d843ad8a011f4e2b24523811f23ea2b3c1938745157a142c96b4cb18a5230749538cb0a9632aec3569375117e2b144078bcd27062b1a96bc19125ad4e060928ac2a3eb14a460e91ef03750e960fc87610c6632d49bc83a50a22141c56346cd8d0e1dc455e82b515761ab4155940721de227c32986cca21715dc18082b5087710ec4124fa79402107c5604ed1957e0a745044e6993fa0a7453a4caba8f64e045654c0d96762a246558b1c94cb15cc5158a6494e749ec8fa828c94cb15d42b98645145b0e14066828c94574d940328643120927e64fc829d14c927ee26d84d90912131a483c90714565012483ca2b14e6241a4fcc9fb05fa0be44fc49fb945a0bdc4fd4a738eb644bca3d864314e616bc7348a11087e3032734c29d141e282c20d843f295d29ce3ad912f28f609f41a182070b263e9c0438e6b196629cc65e8e69299a171c3f088832216511436491130b6e3b445088a5900da179a768c29d0ca63b42a22ca13053a2ce2885c75b0686080c103912f0b261d9436186f70d32179409d94c29f4f1d6c897947b0c8615cc2dd85b9087a1d943ad912f0686081c37b910b1f4e087c0049444a217442c52c949585fa2ce2885c29d14260bf44fa4b859d7a09b488b4a73a79a3f72532ca7305fa0be45324a73970a0bdc539510595d20bdc52c4fa7a20a442c32991089cd739ac7d34ff5867a1da4a58807d25764802515cd7d14550a96a4a82a49f8715d42b9929b297d3e5e24e83649dfb3fd477e82c71f85341e7cb8fe8945728ac48394c1296a341c66a91d10eca062c26d84d9296e16f49dd848b2957015c26354478532520c2f08adca78b511c659838d278a3e5e1368e729a0f0c148e880ef01e2102c2ba85730ec21bb42de8f972776191400983f104aa4d24a55849d091615b42808a591676341c5998b2d03f632daa23ce751fe709b47f94f97a3a216f40209447266939a67cb826d1cd1530e14e8a3913ea047c4fe547ba8f60a7414c8a02a98315d4a5a929b067a15cca5fc645018e03daa5ec7690eca020c1838015240251aca1854b78d8e0c1a9c9c0c5067a4e4c99a54b5a5da28aaa58c7610ed21d6c454805905fe01f2a57d00904da39e2a56cb0729070a6456a5449872a39d29e1c1a906412e9e3118ba6a6cb019411a532f82362c1a7fec06127853b466888fe8945728ac19e8f7894575124515890694733c1c3298f08945728aca418a389bc7378c99782611f4a0e547d04a2b9472) (ReplayFast.packedGroup 6 0x18a43478eed296a051455d54fd8eb644bc0c591da94bf085c10a8e26948b40bc52f81251489522e3ad912f05ea4c5c3a4c06723b51b565bc877714022aec0fe948a8da31b543a486d0a9f71d0435054f982e224bc49892289ddb1de40fd875b0eca1bdc17a8eeca3ef18f40b8862a94c351fc5304b79a3ee2de2a7ac77329e953de2508bd6a0a71a2c0928486839f1ab479282ab20a6227c0e7880105b133263568cc8a9eb14942ab54f38d121a1c59046cf8eee1a1c3674a0b8ec218cc5058bcd158d1b3e3678556943b287420a8a1a8d9f21b443588a111361b3c3a69230a9e302c49e854ef812a0952a76cba90d122e6241ccc7510723292a75c50903c6131aa74c12315014b4e05892d2a9cf21ac058870725a5539605f83ed82920fb2a71c72129c322e40da52ada55a4e523e6c80b0f994d2e9a59400a99f188c21d81fb1626103c97986fd15fa0c94a678a8a88771a1c21d51c38d0e470a1f6c36f0d5e0fb2a67c0b1299d4a5e26c929709b5535634394d4a9bf095404a80f2a9bb051c3b99316a9b35364210840d16b943fe88490ff071a43d2a6dc48b098d215e42b914707224482a6ccb5b081e2d5aa6bcac1082a2afaa6ac76f0a4a07ec43dd3790e9a21ea94bc457293510ee3b7843a9d2f4bd494b443b8a4a07ec21d4e6b9d2e39aa1b9c1fb06e61a143a68caea9a704840dc52e78a6e4b9aa68ca1d081e288a8ddd1bb0d9d1c96058811f0c4614c40dc88b90e49533e08f91f4a9971ddc2af4a91815a2a42664d4071991530e400880905aa09fc18654c1a52615627fac1f9023e3fd26e4c15b05e5299608f8c1d0a5221b443587b70e0e05a40e984e094172b3c55e8abb15922b1437e877326e910ee9a58dc8839b1ddc3438a0a82e305c40e6843b09c653040a98333064e2c1c59c8b3315122bec3bb8a64a98307345654a6581621084532443b8876073452c54bf948e0a64524547f948e0a744fa53db8fa61fb41ca81ba965f47bc9694a0b8a524f6c60e41cd887605c430b875b0c66282c89782f528fe0a6459784e305fe07346e68ad115b22b742168890965f08245978a48a8ff1d6c505912f05ea10ec0b886170c66291c27182ff039a37342118acd11222aea0e6c75b225e190c0e6807b2725282e5058e6928fe05c2505ccab0c8610ec0b8875b29820a74a228a0b13ea106c2718207263a0d0ca5f8a1519631a1c65854c19956190c21d81710eb6291c103834302a652fe17f85b50b5216c42bb8327087a0ad40c28efca05f047c8174ccd999a492a9b9d37305b149be937855ca97b0514572c14715c952d63ad876529430c0437b4a0b94160a745605445941e0a7456453b983f607e4507531da88a47da966c77716713f365a2928d16c13bf641286590fa71f4c77e8fcd20312096412900b1e020b1c7e3529580a2508c5e78072837706eca5051c38e3e1d343674e8b9456470a6d2c6870e4910ee745843b02be05c42d985b50b5232ac0428643087e46445658b071422491c03682691b493f0e12f8e729d173f0c0b881530eb644bc74582f508760ccc1938a8915f62ba4058931c9f8710ec5654e8b82e21d6c89783011f86102c21d815306660c9c7458aca9f8708247e14e8b96662ce45448afb0eee02c4532c191259922462f08e8a887710ec7688cab0c86057c04281710b6616d42d48573087e46443d8924706da299451583850512004c9f08e6903e622441348ac9158228043bc855f270e17a2448cda51dba0e6c761443b841210ec5978dcc887705c43ad8891225e0c0417a843b05324ee45688ad9028a1de40fd842d0abe054c43683330f6e29dc5b6c11f02d510ee0b8875b112244bc180820902a60ccc1938b6d084610ea5b6c06715762b2453a8abd028a1de494a4b2f8c862db2448c891161205c4448875b041244bc17a86170ed22b3459a81fb05322b743bc842d0abe190c062886d10d607343db889b00ce4f040b68143023e07bc545819d033e0ccc57e8b2f167a1444a00489182be1d6c89786c311220c1a7e6c2c7059e3f32448c8912773190c1048b6ca38b1a1c5bb489191223736a418abe912315cc3ad912f0eea1b0c10482f502be05c430b85770c661d942f08dcd238a019ca5e92f5001a3f0c205865b02a62244199923b0f6e2a1c17981f3277148262169208a96305143ba9165278219643dd88a51e4951fe19981529b9b10b46e6546b9bc20b147084f0f828a3c3a98ec191276d0fb698e83eca75f1b249d74dcd83f637329f8c85722694e660a39398a77b051416c478580e61e643c252d383ee4b4a9adc77726b54ede0a292c7823e4b1a9ccc36f26cf1aac25c535b83f60b6a99ac7790abd4b5e3bc85569dfb1f4c78347c18ef21f023f6c7ed1df94b1e0f992c702d54b360fb92718a4e4b32933cf1b04ba3c2a7f0c39b072a3f82923cddd1fca0e6c80352098bc237328a9d2bb03dd453e18f81eea20b1ab417d86d29b9b1de46e6855ea0634d6c0b54f79822207ba787c779085a4c5a75dd3bd09b53ac63ad912e9d1317241be4d9b805a30d41ca8051239d335613f9030997b056c1784cbb9b363a441ca8e9485431f643fd82a0920f128492a4897a8fe1f52408c811112d17de7758ec9071a3b3a1d2ceeb1b560e5476742df85562862152ce47228a0e3c8a9422b8b9217da0b8c90702e20b7c1d2826904d6)) (q (ReplayFast.packedGroup 6 0x4e2494d40e783f6190c8c8843f299621bc31688f916220214583816302e20884508806d0172039c6ee48f98c8610fc0fd8171296a058c0b886331da2482430b826b04424cb216dc1fb299621b44508777028a0b6c47c916496970a1c8db4b49a79a4f2a51cca3904d6097478c4b4782c6533c59e4b458a6a2d9a3a4c11f0e9223025a1c1450d5a51825a0d4cb0d56363a59fc50b09612ad610b821504324e6a54dce6915112a5698e8b38943b2cec14e8a1494171cfc35248b9882a0dbc45c855e92bf172c2f848b9a70e4c22444c42f1439218600b838487db02fc20a83ec82c7058c565485790ae4fc23ffc54f18ea1c0c43047fd917248c23e5c1450d5a46ea36ac40f19490a063b982808d9f1dcc08f87ca8c77051c818456d83d203da1b9c52f29c50b463b782d085ab054426841638daa522c0b1875b225e0b5456694bf05fe15b41998acf15921ff4192837305ea1b3c2888a0a85af0aac43688691006202416b456d8daa522c0b1875b225e0b54a5f8acd159229d417f8abb0ada2b3c19387fd03ee1dd431d855e8ffb10b46e6463b90da21a4401880915722af40c882ab05af0b5c13f830a8adb1a1c55a43738daa522c0b1875b225e0b541b983330d4205c454986d5159a52d4567868711110dcea4586d502c61d6c89782d502e252fc56694b5158629d40928dcd06c6061494942d5860a52fa168c1f72521059e0c8920e82c7058c3ad948b225e0c0455d814505ea2b243bc81fb02ce0ccc1928acf05022b0c213861d196e282a140c1fb02461484a4f41679592058ca4587790eb644bc17a83011576051453a811f03f6109c9254163959a522c0b1875b066644bc17a8ac929aa2b3a0b1c75b29160a040b181670d26535c53a4281a9161d6c3ba912f05ea2b2453a8acf03f64a420b3d26d1591058e3ad948b225e0bd431d86d502e21d84319837302ce0ccc192869f056a058c5a08b75169a2dec5aa877903f6051437e82ab26ea530c5b48869115a2f345b78511272a19549f241638eb6522c1928333225e0bd436a86330eea257c3ba875b29160c94199912f05ea1d8421381fb0abe4a344368b4f050222843438bcd02c62d1a140cb4f16862d2434386fd0a224de20b3c3730eb6522c89782f50c761b540b8816716822dd454d8b4d067615240fd8145023e2a541938b5503220aac59f856d0d060b443ff87fd03b2200414082d4967f0644285853309c22dbc3df880927052a5654d811f16ea1de45bd87cb8a521b320b3c75b2916082489782f50c761b543e58b3f15322d2c0f98145023e2a541938b5303220aac16c88050f76329c0b38b5d00ce415254ac63b0eb6522c89787cb1532047c5a586ad028a07cc3ba82f5238a46ea549c6050c511f2e3ad948b041244bc17a87cb0eb6522c3ba912f05ea2a3e08f85270d991f2e54794b1251a019c205841b01f2031c54943738eb6522c89782f50c761b540b886330f960ccc192869d056a0dcc5ba8b6316f62d5451bc68b0dfa32ba1b9c77506e6257e59f8b5316962ddc8e2833b05561bf40a286ad1a024dca1b9c1fb06e62d945bc8b4e86e715243438373168a33245a847cb8eb6522c89782f50f962dd45b18a9b0ef228da3e5c7750eb6522c89782f50c76057c0b886a3205e04ec92981fb29f21f2c54a8b79151d1f2e3ad948b064e0ad43ba912f05ea1d843668a370a1625844af8b4516a21d147e682ab0f96196479e525396c22a649298b4a96f305143568b78a9f353e45b28a37153953e60fd837325222a52a5bc21504320bb2932d2650da118ee36a8171159a52d431d8a7506661a7c5678687291e222630e8dcd0bc2462231dc6d50eb6522c5668775225e05c417a888902be1d940f9811f29ae1a0c34f9457064e2b140ad94b706a2174c9b282f304320ae42c880150c762412a6bc75b291644bc56682f51592047c0f9877502e24a4456786cd0a1615b6a47856c8d9b07cc94e886d10d61edc38386cd02d54a46294868710f5218643088ba9113222494854b58b9617b2444c15b02be522c36a81710ec21da43ad876515862b3435194b5027606f41928889294e0bcc9228234a96b1a240918dcd0bea17847c651cf805a473c61a548f8c0a18aa936c779225e0bd45618a37159a0dcc567833314e928de0fd811f146e148c93181d324d9522e36a8caaa7330bec94646318c7e18c2948c15f09ad13ae27583ea82d34a440b44b6788ba2d9a949c5e106b23d6a929c1450d5a07cc5bc4ccd8d1204940568e6690ab21549cc4b7982461a248dd4a61828a07ec17b925291f3333479248f791ee23e42c8496792ce25a42c84a3783f6048494992628dab190c55f81710c8217c453084e3040e3a2c36a94fd16f228dc21f94b5229a132c93546d58daa53f45304fa79fe20e3c7f346d594c21d6c103834305fe0bd455f84e30c862b0c7d38a2516be106436a4fa789c60bfc17a8fa70dab1b5456448558d562154a474a61959629843ad912f29f20c043218a4715922aeca6b8779028a522aa7cc6410eb629841048e8b14be44bc0b8830726db136c26c8eeda9360d5422c92289c63116426d4a61957e29849b6808502e219042f88643146e10fc71d8eed296a2de4264838124d638c2a5ac5e115953bb653080851586136c0b88641157e17c43218a3726da10fc71d8ac929f218f456586531c7a) (ReplayFast.packedGroup 6 0x16488754d58a36149c5dc51819cf20efc73b50a7a30211e47c64f29a416443a6fccdf91e52429aa67c3db07c242028c7d18f265d532e3ba945695ef064c0c88af6a987175411952bd8ef24af2a60c0fb196f35046528cb68b97172c2d785f084cb3e641328e8ca95f2aec5648a4722ca2b325a8c1f702422d42a4fc1fb2981522e83b906f073637d26d1cda3071a36a2a41c39b071e4552a3fc50d1509344613f8d10a7cb3d0c7a984771e95405e2cf8599202d47ee2cd85a10b4e4512887c5d5046943de87b848308f2443a87bd0fd08f643da841c053041a024c8fd4df9a14e11ec24190829bef37e4840947f1bed37e69f2947f071637e29f2d3e51bf951fe1c9839920f94c3e29381f7261d51862e585a90be1511ea4d84d8a88b51146fe90a107364202a22d445072e0e746fb54459c020e6484353dfa7be38046fc838d1bed4f7e9ef8395073641f2884c4db09a205442634e1ba1ea386c1cd9108a7f72524216894ca7e339cc1c78e74a36f19fc8db53eb806e36ea9f2c38f21194f3ea57826b1dbe09a4a5753939f6a09bc751508fa79e4e4c843838b211d4f3e840908d071a42829e6c7791ed94c460fb931085ab0b540c653cb89b6536c26c53c5a1fe0e5c1c890f08f970bec3e5474b8ef21d2a9cdc10f08cd1d2e21386210e954e5699a85e11ed946d62f0866089c3064c28984e09e5346d4794539387220e5c83e4ecd871e3b329b9c7790e954af695e855888b7136c22d84d8a6db1bf40c894e10e45231660e88c526554dae2d883aea6971274a14532d9c4a037475e531d8d164de298cc6ad05f208a63bb82289e3318341f883b48c1f1da430782591e3202540f75271866e1ab417c82ab117e201c40782d985b2074c1874ed58a661d12406c1fd10192216342852126f1044e76a8113110a0f941f09128901b02b493841d98556076440693ea9da70e9c76952938dfa1dbc35682ab1176202c9f552919186526a946c05304594a0e036816ca4db128426d52678c3a50023cac79526551ffe28a87fea4a70db4a4d521f913e5102907c6050c4d47d63569440a39b07f4a6551c58c3a07328ddc89b0e392d063bb8b40a36f0454235471790fa1c5c3654e8980a63a227c8c54d1f2146563e381b8a30b473403a515386860774178489d8cb22272206c40d081e10844d1511d8ec21d94a75505b871a51a282ac38d0fd9413608a949aa05f0cc431350118a524d2a7e6c5b10c4d3de63b4810d1ef13e167c290110586439a7c8c6ab0d0e501c44f93fa9ebb093404f4f1981323322776c15b09b13b4698c83a29d17042c09c4e698c3a461a71ec3cb1eb938ce7c88f0896ab2d543e94e319c6219643298e3c9c6338ec32a8e469bc719d415b4d8f818e100a680c2fd05a133263078258996f1bc421b4caf8b5652d2653c5d3070132960ee919491f31d9426388f906aa18c25e6c1f316f7047c5c64b79842e084c13d440d937210344d54b478c1a0ee221dd143230a0e348a8417b8cea487a073c0e7040e1d6c0bd82d783160d0a0bdc0e705ae10ec0b894b5040e1d6c1a1822102f62b6c0b1863d0c8205c47458b7911212b6e3b482870512454a448ced1160d034e004800b01a50c5608883150565017e02f838488772d1c16bc17105ae039c21d807b23322b6c448443b82e20b5c0738221087622460b894b502c60a64073875b0c66511ca418add15b210b489782ff05ea2b449e7889096eb183c12a464585564daa16bc64505ad2b6e3ad9393225d1916073875b031644ba16bc0e708762ce40b18b33160e1d6c0738205225e0bfc0b88221296a1ddc322857d0ba618fca6f8b6f0c520ccc1938adb265e2a245748afb03ee064416b855e8c8b2c1c073820502e20884a5a8b7516f61914302860f176b39ac0b14b7b818e0fd49414b7582c605c45ba94df16f318ac5b74b758c1e18145b7cde304ba09ac82d904d072a37ba5b4c09903dd2d9e0fb91f4887703149c4928281cf039c21d8a8fa97e296221dc43b151e2ce25b1c01b027121ee0fd82fd10f52d5634186d08adb07742b647958f2a50025a9c01307092d4629194c0969f047c0f9876f0d0e1f2a5a3d47b02c52a3e5a3843b01ce32ac5478b32969b152488e866a951f0ccc3bb875b225e0bd45478a88968f2d1c21d8b32968f039c21d8b4690f71a1c3bb887a968f1d6c655912f05ea535459d47259c661b4221dc171291e039c21d83270e4a058c1108e6a947347bc0d8443b81ce058c14c843b15b91c9630782528877039c0b1829915b2058c14c8adf0c3e10ea073c72501ce295a42ac05702b917de9e282690bed1c9639280e716691c96073872516651d2613582691cc91c9651c872502e20ccc549875b064a44bc31e81630442476c73594c727251c9651c875b225e0c1c3ad8a39225e0bd41048a5f018a05c4a5a80e70e4a190474587750c8605c43a48b0f160a3bb42f0885516451c960b8822102c62a4ca5a87750e4a1784659472594fa1c945854a3981ce51123a4ca8703e6058c08f817104421dd43b4813b16361a24a2b8b2302b607bc95d828714721cfc93347258d0e1c92185c1f703224cd4462830a81cf1d6c0738209225e297c0b88641060e3a2c9b640e781ce2964a3f80e781ce1d2459c48f99c62131a3a4c0e70ef2190c5da875b152a44bc17a8b4706661d2454540e781ce))) (q (q (ReplayFast.packedGroup 6 0x4e64208139253f0f641ee8c36908304e4a9983d5177a0f74611849d253e50a45fe4473aa86320a09cc139108211ca64ec6090b212ff66038bef859e302a420cbbd2a6621048cd8045008e4bbc24e8beb98d62e4e1678c9690832ef48cd8047008a54cc42083db180d210616783db181511ce09c8bbd2a66466c1b38047086b31bc1678c9c838b0f6c61f413988e60f5c09c8473187e54cc1eb83d3077e2fac30485970a9e152461b81c5186611dc95893b5004e00bc01c884717b2301c4108841182e50dc32c8c27086a016c0c180d500fd07162788be10016006c04b809b0a8e12245c98467090612fc60381ef02fe07125f5c3d71855210e304947c8127153c2a580930c060ec2239cd31027211cc6118bbd0a96152413c8843173a0f1405883db1a3e2a9469586090a6e18ba421c54916b511ce09c8842889715f43154139977a54cc1cb8391073a2fbc6988d1b17d6112ca9e8c832a6e349c5fe847308f634ac62b8183007a54e40e48138aa6f12ec2349536aa7b016ca9a8d05059a396462b5535831633b2225c39707222ef41ce8bef1a362fac02d95330896349c2478c572a6a0b346825535aa66062ca9e8ced807e020a225c46f00b654fc5fe8c831cb2315c166844b1a092ff69da884f0fbe550c6114befa336503c1b18bd9000655225ded533177a16b42dd85b319da2fbc6c68c9d073a2ffc9a484a52a812fbe5f785ad0aee2ff46bc800507b23e5c6c14bfd89160d949a4800d17fa48fc1c984bb1a8d2fbe1ce83910ae654d45f7848b07ba30caaa4c48b17e92fbe1b2934900122fbca1d8bf4aa6b16ec00283652a6a3e5c1ec82cf094a31aaa9acf9707b2325a676cbbd2a6a5524676554b80b6020aaa4c6512a9133b62d98ced0cb255262a48ba0aa77042409e5535977a16b461d85ad0b660f746c64bbdaa6654d4a9d8bbd0b5234bc2da88439906308c66b854f0a92196469c80e11085550e69c8cd6aa6b54d4aa1554787aa3612aa2c3d31b09550e1eb83d3186d54d61eb9543181616d4a9a5543aa662ef42bb859300764ac41eb83bf059e30cc603949118552e4e2a58b92a4a312549285491892a5242627c2cf189d55061678c6ea56311dc1af92b1276b152c2a6866708993a2e1ea8d8c977b3a2c5de839707ae30ea5dece8b0ae634bc1c8839d1a362fac02d94350976349c5de93b52a7e01fa9dace8b1a5e0e4468d839d17d6308c2b994350976349c5de866719f2016ca3980c72a82335c9da884f0fbe34e464183dd0b6a34c29dac54b0a9a115422680fd020211bc9da8c56aa8315ec2bc8547040207bc99f953f807a00fc62b953d859e320a5dec5490306062c26684cb18ae341423d86c917793a2e2d48e8b2a7734c41ee8c22aa730424a9bc2c519e93a2e2d49536838b0714745553787ae54d61ea8c3eaa6754d4a998d34aa6b54d42d98d9307ba310aa9ac363093a310c1ed8d88a86f153c2a69436889f152c2a68101089d52e625294b8aa670f5c6215531818e54be10480f6908710d442187d8aa5b09d49d4552b8b4e0872a31c02900e5220e41387830fbe220c61a862128d14e8e2e3804f102a518c3f093a2aa531de42ae5527a5b615cc97a5525807e016404055238d1e1a5431855218d6e1daa035c09d00d546360329524a0931ad437b5045a31a08e27f0d521059e0b147994de9a08a41241ca8de8952302bc5484fa7aa463f847d355258bb60e12a91cde11bae0e346ec539f86364e7aa90cefb058e3f02a8fc57d0aea17caa76c67905692e5ea76868b0d0e2e5aa8ed51d139e1a244f8551d8d161a1c4e6551b851e0a4406682368cef19ec33b876aaa3316cc8cd551789224bba150c269054234e2a8ac2730281544e2e88236a56b1bd495a466f8ce219bc3b5551187963aaaa7dc6eb29f506de0fa80ab036d543e2dc86a4a6ef1dcc290868b0dfa4ddc2ab46b18d661ac42c8430386064bdaa86c1e9080d542e3bf912eaa0f1de4a8355098ef61d12330c7750866541c436886f1142224c36587530cc1541e0fe84330abd54162d6919caa07175c3b5532197a217b289cd4f32a05329e3d582930c86329a0cdc12f025249e40f7819b2641429ea01802524f201641494887a14e44e44435503963e1a2c59e4295842a0a52392c5e10e4a46d63ba91b4aa03053c0c64f639ec63deaa7fd081213e11fc79354f98afe17b2853d0a7228d21862c18860a95715fc02f45178a2e1a1492e547f80b60202a37c04506c94e563ba842d272901de03b8c3ca79b173c2f853c580a2194c2ca85c5072a51ba9dec1d507d54d9608080ff21894b6696c8ea69ec73d641c68f6296334d94590851116314d96291947ea12f421c75383cb212d43fe87f93c521f60e2c88047ad85361eb2276c50d09d909967358264a02f169c80b530985f64ef2973c6392611290635c8a40995316846544b458e1a2d128aec70925cd32f63608cbc88c7176c9b2415582aa118a000c46f000103661a680d886e30d241b84f9980b652aa515d3cd266917562ea8a2a9daf0fd44824ec1a2ba3b5c1ea83dd07863b020b4c1fb02d13a360068015010509967cc82651d1a098c75454eb80823e5a894c9d513be11144e54ed79dae0f141eb91289daf3b241df8ed6a9c72c1c2138b04a9c3003c00b8082a9bf16a431554db88462cca08dc4230235535e2d9940ea21f) (ReplayFast.packedGroup 6 0x3cc5cd8d57078a10e46b3456184fe15825cfc5530aaa013c02894b2973738e46c383e3229634b25c9c5530aaa0e6c1c78c3d034e35125c8cce904d230e207fc10101fe33f482e8d76969f109ca944a3f820211ec33384528acf16cca164561811a159c2b18561048746841214567843a225c3ea85670fd2090a519c59b186a4cc481b4897912e0872518ca59023e2a2216cc2f905561ab437e921f1002202416c49e988c603448c649c78a5207dc9bc49a983ba0d0a420c6990d221642349c6410ed518fe0fb92d4834f173c1c0411b834e28fa023c54f0a92011c08d44038e7e3f321bfc70d178e141a0e2d35f0e41011e023837f0dca1a4c0e284a3093e2e7c2d887310d3d0716023837f0dca210434985470816071439986c50d3a2e6c27884d10eb61d64201863e838b21041bf804708164d8c0e28b9f0b621cc4a1641c586fe1a4c02385b7253e1a7439881c4917b0bf45a746938a9227a41bf8047117a1a4c3729433173e1cc49b04693808e1a4c2c284a31f9a2e7a45ec047093e15342a4953f06fe011c339875b0eae1d642a3840b0c7e28c43f384f908071ccc37284030a8918fe09c8406880752d40ff84da86ff1524201804706fe127c5dd43fd893e2ee21bfc8412a82102c1bf8bc909764c1a1bfd5410c7e07941fe837f0ebe12f4282463f876655040238549081618fc45e875f0ec219c49fd8353008e16445e385b72a6d22f62a380472a8226a4205863f07660d4c4e388bd0b2216dc5cf48bd8806152445e49c78a8e011caa089a9081618fc2018549178e22f645e89c6935319cc28281e3223922f6aa085470816115c28281e32a1a2ef20e2c1c51b091af62a293f2880715242a684032a7913166bd84791a6110969aa93fc8807100c26280c70a961092262c8bd0816100c1bf84c508020ecc1a986bd0a8e011c33780c708de011c2a49433135216442d58d47146610ac5d044c58ebe1314518437f818e07a42a3840b0ed62e441a8837f07f615244d48b9b0e192e4626384fd080122f63b2840303d20ffc26380470ce60d541fe80c70a922e6c4d4863088072104205863f008e2e4c3748b91080622f42034b939082102c31f846f008e50cc26d81511d162e4420184072a1a19cc2788bc7173d2e46023846f286621045c9840b0976130499083f917222f2439e9546a6431c242a3876a9d1715249fd4bbd9d16101a5cfd5452a652e4e420840b0c7e11bc023943317260ecc5de86d90dd222f47e69536917b0ecc1a9804708de50cc2a483f927f6351c45e8ba1173e551a5dec04708de50cc5c988410a92136c0a8954d264232bca86945b174213c45de554d90822e4c23780470a8e102c20384c12a6e16c4337869caa6f5514a9b55479a620f5c61f4b9388161f9c5c88b9b241e2e4aaa2c3d307b234c2a9bc5470ed613dca99d5471a554d863508046a6a316ac34e463f8c7e0dfc2035321808e0fe46578d479a8e0e5c1c88d1aa23b54343374c9d8aee0d8a5e3c3530b6232725decb9f2a8a34c25cfc3d50ca234ba5cdc0470b6216dc5c88b939aba0efc6984b9187860f5468f4a3f83460092518c1e507f61422212c42514622e7a212c425084628fa518c42b146128f6a0780fa808f152402389e98a962f1a230c40108061d9409cc1e9098d011e5c88047027227a41aa8bbd0a9255049fd846093d315342a4840b0fce100406384bb147a10945cd4139a6422e440238bbd0a92102caa08b9306a204e43f3911d03ca27a45d8c7090a1104e60238bb108de04e45de836312be5532990d54f17614c1e20084030ec24d425e4c5010a061d849b04bb383524c1a5d8c0470a9e15342a48bb117924c845d68bab1766115c29985faa64355042a48bbb099613242058bbd008e2f245d8854909b63aec99087e7080207941a88503223a14cc4f4532197923aec26d804702722ef42a3875b0ec21404990849d2a992f262a5854916552ec6a99854b0a9255045d88bb909921a1c5e44bb1aa8254cc2a785492a6e2eac2648687176154de2058bbd008e55042a495370fce10040638351223a26a64d4842511c954de5de80472a821c5409c85470eb61d84a9b84c908ae4c842808d59093a34bc90783c91b1911862308630aa7b2e6c2a685492a79553e3459532aa9b35641df8d2ea23b10043f384bb06fe079438685089d1713043b54b93a23a1002386c70d0e1e1642023c047027230ec7458139008e0f6c6c14047977a54cc5c983d307b6308c8cf919b180e011c5f74b939d162ef4a99954d233e466c6358047172555367458d2b07ae30da6a3cd47071634baaa4c0c7080d550e022919ca563168c9584e8b9d1655062a685492a7f2e6ca9ec42317853a2e2a585491d162f1e5ce8423178d54e604d83baaa1b1d941fc84c6a96b130c1fd81eea8fb0b3c6494e8baa7a51f4a9c83532a7e132c264853302722ef42a4840b0c4e4fec74585ed296a1ae42e7950caa7f54cca9c84f12a6e11dc1eb8c32aa7b54cc5de947d2a7213c42a7854907aa0f5c61f8c3308ee189c2998baa96c7002c5b15539977a4b8ca3e9538a7f74fec4d45539977a308c1ee8d310e86189a35cc5cd0d721642a86d50d13f554de2a48bbb972a108c5dd547d90820ecc5c8c54f0a92046e08d8b90908321042a5854908462e72420c54b0a922f1a232c4bb091213c45f0858508c9)) (q (ReplayFast.packedGroup 6 0x23430088790fa220843c684492845025e5488a1a8063124c707400187c600041e890c107ba430c1518097013633dc2f280310b95179600083e31c1642fc1e890c10546025c04d83dd218633dc02885cb9c120df40f7817927610df6078818723d100c61f1800100620df485f84af20c50df61f183dd0002430c1e890c10546027482080311e6a40842e59062854700041f182a3204200c41ee90c307a24304831837d1c12013c25785cb217e50e4820437d80020f8c83182a320420f44860803107ba430c1be8d391f8217948208615235a0fcc3f145e58ca609b48c487eb0ff251da1bec0310ca6171c2ca83e307ba00048618cf707ca431c1e890c10faa1f5c3f487830f0e46242f290410d8618548d694390b860f9c1f990bf00a60df425984d9030e4b023f1d1a904e609522e5d18904fe1fac3f18852854700c42ca83d107c60004860835307ba430c1f290c7042a3cd485f906304da194c2578e0900b201bc1518fc1007e5494a5d85cb01de13a2151d063054634e22e5c215029652ea037c3bb1e6601ba151d0631e6a42fc2e287d90fae1fec3c385e50d860a8c2e583f301de10e2151c05925da062c06a84d909b60a8c244827d293608c22e5c6c300b242d436490cb093e134426d91c1030e08c442584f91e6512be01484ae8957170c0f7403180020f8c1e890c107ba430c0189021219212ac2e8861720c609b464e8013013a08d414885cb110532761f1800121920f4486083dd21860f948638cf7193a17d48d78f378c2213dc1dd4f3587de4632799c06b25720eda3f7c5750be112ae1f9843900ba17440628234806300041f184ab1e6600c41ee90c307ca431c1e890c1041a3cec04b83f31e6e0ee48d684f10afa41049b290c500be02341a690bf00a61e343f78f349e770f8c00082271f8a3cec82083d12182185404e91a928960c8c12a4f3b87c600047058f3b217d3f161f180011c1642fc1e890c1235a410479dd063231209fc3f587e30455382e00083e307ba430c1e890c107de382a255c3e3000212ac8644f37812e0fcc1db4f35a312418a255c00107c60f748618cf707ca431c1e890c1095613dc64e91af0be9382e1f183dd000210dc8614c9d87e210da255c3e507c6000486384ab200106fe27c81bf0a79220e0b1902d04f512ae1f1800107ca1284863400187ca220c00084ab28dd00061f2800111063cf49578f3a89570d9c25585ad21cd220e00083d107ca220c70591a5093a3cea441c5950002488464e83dd072a469479c8ef704de366c44180d51fda0f9c21c4c9d80020f741e883e5193a3cd405290df287a3ce279acf35287a434264ed0d7287a3cda052d49907de466c004800b28860e12002c3ef0709000600080a50946488400240a5893a0002002c3e51f960b3c8754001800200341b24001993a4a44033942902320f741e883e307ca185c0008fc9255e3f141b1943306ca029486e800521a93f260008c9d252204641e883e307ca019ca148617219a3f142ef836328660d9405290e2800332749488067285204641e883e50c2e3f147e490e3219a177c0004fc9a52204641ee83d10c2e4abc86c83630b6e0014870847b21b900162ba942929320d9400580050772439486783e7072a3f2286cc06728524354000c363286600041b24fc5a85248fc25d8fc5219a383486c92af8b5a4b8a866d2b321cd3f167e2839521a238348664fc58b2a48fc2598fc51c1a4b547e54fc58b2a3f1495790cca5ab4344957c88328453f262ca8fc9219e220c7f6529f87ce3fb2948c3d107ca382a707c6731c1b13c42354e0b86c64d241b285751c1e382c005800517c23832181c6b70605499e94891c0a43f15d42c286a4a343002c01f92f8a31309fc5f4514b8b52189a16bc20705ad01de03b866e8be715fc2bb85f290c71494978483d918a102c07b44ef8aee189a1f5c5b10c5507461d38703032e31d4277886303a220f41f5430d84760c320e7c779085a073a277c55d268213ba88ec297016e03a2887c41d183943de05681c4901b10a44064ff7858e3ef27f1c77124cd3db6396876a9dcf1664745c39b28c9362e2b9857f0d492da6128809516d1361e14d86370ef2541c2198f6c9aef43dc9f24d479a8e3bbc76583d51dc1359e8db949a87b30f6c1ec8ec89aaf355c9578ff69aaf0f141eb8fe29a8f351c1eb83e322f5351e8a483dd226935166a283d707c645da6a2d14507ba44c2696c765221e0bc267ec609077533a62c4857b0c5d2e7e1ea8b9e99972fec5bc4c9984363f8486582c31ebd31b62cf85990b46462261cc5a92a3e189a5fdc5890af6189a5e4c5870af2189a5e3c14b033207ba14ac21705292ef600d800b026d179e2e385e6973f0d5c44a83d707a63b9a5cdc63929c92e4e27185f4972309d49a1434b841e02343c040ff81fe0d2c69640ff81fe488464c44af81ba4f120d3c5530aaa069a07fcc3901fe2fec1a58d2d095e50541678d8a895f50ac257434b98720f2c6ab83e3069503fe61c80331722082c2a98551173e2e6c6c585a501fe355c9128ccb011a08743ea87dd10362ef4696834717260d7c3c0846f08ee03f42338d76977b15442aa83b5076e2eee2ba817c869738e46c340ff9736362c2d28c39011e0d2c5cf80331722082c10e83cb0faa34b43c080ff18da467c2574b9b80ce30e40f681e10aaa) (q (ReplayFast.packedGroup 6 0x145e8668b32824f034c0938af889f706ac27d876a824f027c042846307460b6409343a3829e0bfc1d0c16105e1049e57380d3813e0cc40698a09024e10b450840d380b6027c04080850662081c020945f00ce0db40fe8157085e3b441d08b3b1512034c0e683f70c2e383a1d0c1fd02ae3b448e68b3b294621b442c8aab15124fd49c78b2d03522bea0abcb0705362b52093ca1513fa4e3c1918a06813f019c1b683a1013e049c0ab82090662196c06380f708160cbc28b87130eee504c435881111360e8c58585250c3a3692408d49514622302389c51703f62cf45328a8a87473b442f081fb0746434452e465b82ae0cc402d809f01060e142b9857d0c4e196a28bca4f14b2296c28b8a428cb70c8c8d041578742039c04f865b02ae1d640b08307225d196e104809f024e0e8402d8083007e4ec4033836d1056196c132825504a21364261857d19f20c64378465b95962b34523842d03f63b420b0c5d70d8250d20abd45f02a61df47b6412782c22b641d0806706da08241988b37166a2c143b78127018e03dc2058b330bc218dc30e83a31022196a093cb05166a019c1b68b0f16661784606409f8742055c38981571056049c58c81610816031c03d820528be016c1b683510eee027c60a8dcd129a0c9454485270aae21b442c91d31557212c0f78aab16493736033836d0a2e0a641928a76982b019c1b68acb0a2e2f1e1928a7490573734583416196662b6414c8ac8813f055c0938b1907de102c063807b040a517c02d83510eee20ac4a68afb159618fc5448199178e212c04f8161070d18fe0c88527016218fa415c77728be016c033836d06a2178428b83a3105621bc2ab850b182a29d47c8c29914ed30561998153182a078c99f8b6904263d76132892e982b05cc0e54157824e2c641f7840b018e0e8460a8f5d08c6019c1b68331065e43640ab9017150e2a2c53b8a7b151a1de47f085e10c6e3e4417f8cbd1505405e80b90d71669405e3ba85e10a2e2b6459b8af90c6e0b647c88ae716460bfc65e451783ee3b420abc33100f6405c28b8f330eb2055a7aec1a51eb93b463bc85e11da143665838b09160a2c2c8e28a7c982b049c58c840b018e01ec10283a108c6016c033836d06a23054198884b1996046c99f8025034204443e88f3321b23f8458590dd94fa4e3c57750d9966a2b645738b37150e2cac57c833b0c6e152c9494fe19fc22a2c86bcafd271e2cf27f0c7790bc23b440fb8a7b151a0b6453c4c15824e031c03d945f00b60d441c38583029615f42b9807b040a4b6c19881ef0c4e475413d4b19824e031c56bc20501ed1c4e56e8b3905322b3228bd017225d049e23183a10e26377c02d83850ae615f409380ef01820d44430807b27de07942bf815125b6145c56b9239031612ec16b8cbd022e1df415a832306264eb41328acb159a2afc55c85e118292b5e997842d110f106c580451796662c3c5828b3515b2178420b8299182a2b241b4c32304b1049e02d83850afe15cc6ef815110c201ec102871307420db41a8884b09d24cfc91c818b0976132c1b482d70eda1df434e853f024e221c59a8b2b166e145c58d488796322b5a093d32f024e19644434ad78aae21a441b8ad71aee221c92e86c915ba4b9c5894f0f83ee144c9374c0d882e20ee41d92e696f732647604ad7961a4b9c56b4aab82864d9a431c4cb28691c8e28785270a3e2aaa389c5f50743016c1d0803f09c6020a1d0cfe12a160bd486e84e30efe436402d8ed70efe517c86b876b0df203c48f584e301de102c5bd83a1149e2afc0fd833104f62c2c30b88628743016c2718083007a1be43bf91eb21ae517c033836d1e1e0cc4191832f04f6185c8648fcd0c4e15cc3899473286a07bc26484fb181a1de4867855710da21ac414889b07421c8c5904f0f9596291c7878aba96f72b2452b8ae706620c8c1978b3715f22a1c15581f30a622dea86ed0d71fc2016c76b945f04b6138c3bf876b21b239ac3968152a1b34ec486b8fe100b63b5ca2f90d50ed5435e2eb86b528694356309831b04b1434699194f4a19f149428f8b2087430d641d04fe1aa623f8227ec4fd09613f8602d92391e46377c1c284cd0afe020c01f877f099a3a34104912f23d61bb415b88251dfa4cba2f2cfe10bc94336507829b15b1432630286070ed5431e0a282fb278143160888024a183292414d89f4a17f15cca2e4feb8b4e3faa85ac6730d49418e3ac8342a0830b9c8a746818eae1a023cac7730a521e5280bc2ff202d40b62ba9450a0434e7c19f876aa02f0cc47994fe9a3f6405c7f485951fcd400634786950b213fae01d8fea9f933f2432c944c9fd748341af4fc9a26219548a24fc588664e3a7e0d36f23593cee064809b03dd3cce59d8afb16720b645744eeb95ba0a6c5094e0f87f63b02705c27323a135166a28eeb1a8a3b746a283d51d8d38260b88a929b9312b492a4c618c16318264ec2772751092e2c2824a9933031c06083b898c35324129809505252a4639e8fcc9437031414946258c4a0d92441c0b918c24e1ca834879aa461a5490147eb88564e423f1cabf140201b452347d18d8237223c6d06d05863cba2f2cc991fd5172e27891b6897f29ec16c8a8c8957081ca8041cf8bc2073a125c24b2459124e08784f109124e6c70684bf0b0a12aa151c0510b8a0d340148595041e) (ReplayFast.packedGroup 6 0x162c011817706460ae406280190b021f2411b94fd052505de0bb92dd018a0a4c19a80190b0208dc43a88a786261f2243ac0c502ee0a4c00894bb23b505de104801900221d6c897887515b6476c0bb808290eb15e4549880f8022466413289308f9f0a2c0a480230af2007c2c3834f00220d541989199064e095c96e87cf101e382c2998741027e09945da8df912c1203e193801f0b0e0cc412b92dd0ed20314989877d225e0824011858103563ff40f747cf8b0e0cc42bc862a8f8f134c6cb84c685170524775832f0f8e031400f858727c20a2c92c92dc851708043b2875b0ed21d8489782e303820a2a3e3c0c5003e160419793e12492476a0a4c149122a0cbc2bc8b190b0e10f4315834f06a63b0231dc2e5046d120619182b90f9106d6197892a82933914240850b16320d441aa81f511a6237419181490f9e255c31d89851302153c05c811f066e064437e81b50f7e1f1c3c788b70286051c9188987131e1ad4263463b8b16008c15c81f516320d441aa949b09f6254c4a0893b128e0bf42a780b9066e064408f863a8f9f0524240814503ea142c08f82f725fe076605681b8838b051419c92fd272d052646e832309022c640a480b91382264c48184e303b20b644df414991ba0c8c240850b0292076447e924f11fe064448886fd03ea06b42c580230af2004415c8137044613ec487869f0ede1a1c0dd81c501ba1e347de41d983ea142c2c5802309c60ae40ec87c9131e26444c0876f0d0e1bf487b47c9840e0bfc0a7906305dd0766011835306aa063c0c981911332260428482ff029e4e2a0a4cb1903b20c8c1a98355067205240c78193032226644d0899311fe142427186f9133e1dbc3569231115a21f431a899c83b315242a789b882930c8c58c87c910ea229c0a484e303b2255c27182d913ce443c4df41d99342267c17c91f482930ce40fa891111fe07642c585790b0e16041a883550286052432f84c70d6a0b6448747c986720b4c19181f50b1600642bc85870b020d441aa87c9101e1f3c0a18149046e255c4a288ff0cbe4cac263823b0eca0a3a4a2c4e3132e132c4a281671275265e4cb82d913ad237646e89309e4724245d988fe91bb12042bc85870c5202ac4a7829d1d52187c4ab48d391a6391246bc62b04c9234e58c834f06a61d0c21e8ec0919b0d441aa8145028e15764c5949b13a5120647388eb1e4623340fb8b1911ba142c3bc841b0aba21ac3838f3311da3f2c4698fd711ae0d541a98bb311c6064c2404fd78a164b4a7e5c32309c6235c4658f6d83224e5a799c7790a163c8c46681f71632237420d855d10e218d42a7835106aa3ccc46b83371eda234c7e588810d5a1aac470c8d5293623827e5c6fd066223ba7b6cf3311ae1de42858f23119a07dc58c88dd0836539c2ae4f339e46233458c88dd08360c8c469835506a62ecc47181930ef2142c0fb855d10d61c1c240c50b01621202791c50b0af200441118b1911ba0d4c47586350ef2106c791832d22ba235c0e888e29e4715e400f8587065e0c94469862904ae0992781c8eb11b2178446e841700320d3c0088351087e45343d8836f00fe132c4704efd9dfa279c3bc89ec9dfb1dd43bb89e49dd70cbc19985790b0e18bc43c49239236526c4914ed1a02a3f2c1608fd89c8b21e42bc85871792383e198862a9c170d4c1aa85fa9b9b18d49b94c159dd2391406e90ac981b049434583729633190c1a8835301a21022555c75f221111c623a84711b7524160cf9370918314ac28a89e290f30d3c1a981129023034487c47f9aa3a461a3fbd157118604448d944fb86021adc17781dd23d50e8e0c881f70eee19ac436886910d62284404870723c206d415f82c7277d06a68c9936e813f27a4148406f80de17d404f84e30109027e03785f5013e3c8c9b7882b256d058632a88c480df027c555945f00b601bc9b788c11bbe0e1448281e503be03142bf828f257e003401e8161048e0ae43e88247010a15fc2b984e306623ccc34f843f1df90586a2f805b013e23040ef80c503ca4afc01e800d010a4dbc482828f070a175c2bf80c91556138c1d182b702c24e7c34941618afe15cc3be843f23221a7c412406f82c2016c0408041001602143d5809f231a17544f492b908821f9c03781a9089b222ca7141a98352110422641a9a466081c0d4884a889b081c425827709f222520b0c7ab2326056c0b0809f231a4ae42ea89e9042a517c02d83511632020c9d88e8d00821134104929b0de23cd43fb827709f6044a3fbc09f06a2016ca2f821513d21eac2ea9193231a4ae40b08b19089a4ec4810444da31a1eac8c9815b089a0824378444d8f56464c8e0918d00b60d44a2f809f042a27a42ea92b902c22c640418041007a009c74693b10966176c555827d03b6304418f88791e6a455c15c87010cca16142bb867d04ae113440884db0e7612c2226c25b01aa189c7f4832f0356137428086c5053e11bc3fb87f9108a1f5c226821d201e3c0c1668fd69633081403d884b0316026486292769557016c01f947f018a23048c68e0b257123069b78905052521e682088c28e571cdc395876a89f70cfc18c81c109f520ae10491ea90231dec43c90488e270fbc10840d39726021204fc09f010a138c04f80d30cb73bac59c40d3813e034c65541278cee11aa069c32f0662034c1918127166d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270c4ee897711c6147c14d81fd196a204c95e450d836a138419981491dfa0a2c31a81d113ba249431f833112c50a2e4f289df12f6103c14544eb86a20d5435586ad17610746275850f081e0742275c337036602e42ae87ff1391138677e8337036602e44d889b9137a26d42a484ed084e143438189b30aae1ab443888810c6e05244b941b581720d441aa890f0eca44220d9c0b906a20d4c1aa89cd13ce15242ac851f036627b477e88ad084e4b5c434886b113613844cf8fe30369138605c835306aa2ecc275853b09c113ae19681b2836b27c48ae89e10e0613ac43e41b3925606d44f08193109a279c05c89cd0a3e27b477e8427024a06ca0dac80b1256279c2c585790b0e16041a983551766267c77e863f03692136405892b0b1615e42c38581016206d2405c0b90a8a13823ddcaab0cbf0d4c1aa85090d8a14022c7d1a7206d156619d8fe089d71aa488444e18172162c2bc869d13da02e44e6834f06aa27c45e4852b0c3a0c468be914108ee461a0dac33112cd065e08f84e0817302e40da88f113c2279c4d7884d029225f4198833312d20c9c495899f03ee064c2898703047a231c2ac40b9832e02e4265894685b7260c03688d481730d441aa84d929361eec0cb81b511e20d4c538858f08c202e418880d50eee23c416d94130aae143c48442db8eee1524478834f06a20d4c1aa886d10d21edc16d87b100ce13ac48488fd0cbe243448183390bc218d48b5915b09ca21f2275c8f106a6431c4c4898d1016261216dc869106e21b445087771202260c4d1814505f644148b2883f00560b6c94a92e681731ddc2a48019069e00441a8807f2322215c78187b110d207f448089ad134e234c4c189a3106e0514356863501721e3c275887c82730d441a983550ebe1d8409c4857a8264734465483f83f6492a2c7c35109b21eec3bb81b50b1e15e421b8441132623e40a18ca5086e2c6420585790b0e019c707875b0b1615e400f85870b020044198912f16ea466417a8265262e23da405c427282621a441b9159074e4b9424f915b03ae4ebc8af48078b3202ec2e292a08f77065c0da835106aa15744e9949b0996262c48582fb1dfa27944a08807124e202c3dd88a50da617844d5480b8996242c0f9835106aa526c4c5814516d9201e4c588f113ba152c4a2855d065a266c38182ab117e201c98441979296202c210880b032e21d441f849f09420d3c1a88a7108821ec442b8f6303160b3487f483f8af2161c43c883f0c55202e0cb81b5101623648e6886f0c5a07f447889a706a60cc44ae80af223a25c458c84391da6268a405c42911b10c46188899713590c4620a842d1379065e4a581b511e205241988327066623ec3bb86ab0a9a248c4928917123a24640cb8703047a0c4440588bb0c6618e4487891e92471ddc49183a30c7e258a1d1c5130745248e4cc94f112b5243e1a8835312c119ae3bb866a91ff249c4a288e7032624ec3c748fb866e0cec4b748f18a66382a476c77d225d21d625984d8907f0cc40da480f86a20d543558fca89033bcc78a82c51e3506d64ab880f036a132c41f887513ae1abc240898e90eb132c35586ad0902261a41fc80f036a252c3b9858b0af21a7c4a98687107e22944388875081610344769507085e26b2476c34f06a223645388856881b102c1a883531b1e103243ac773069e0d542ab8c1d0a1612c40988481064621d2426c35106a6102c217841511da363c4df483f8d0e510436582f91e6612062c58023090106d647d880f11fe06d4487890b0cbe51044528871113e1dbc19d835106a6152416888f1107e242437d851110fa155c319863908162a4a0dac80f11fe162c2bc869f12ea06d459f81fb065e1dbc011834f00220d5409b892309625104285884c967f25d4493832f101d25d62c585790d3e004401181ad026e203c47f86cf023e279c3438f53023e07cc18382d30ede1a1ca2b8e4491ff0d4c1aa8975121e0cbc4f3892b0ee607ec294811f253a21ac38384e124ea23fa4bac68705fa242c19788f1138e1bf437d8f2291f73f844ba880f029225e40a488fb1a020cbc48c4975901e162c2bc869f069e0d441aa84cb1fae3f843b78687029225d44bc897114e24efc1688857114a2464205887102622cfc2ab4fd79fae3f860a4897c9faf162c01182f9029212044b6465f8b1615e42c3858106a20d5435586ad0cbe526c47e480f8af2161c317801f0b0e052412a8579101d22e631c88b8907f14d4482455d86a20d5435586ad0ab920b641f882d08220e9c9de92e093a315342a589d091a70cec469493b817202dc49d4f2386a60d5479149b386a20d544c2949b136523861a8835511c11f3e1a88355028e05143e74fcb8d5a1f3a799c98d0bc2260a775c35106aa25b4a4d89749c8b0d441aa8947293624da491c35106aa1aac356892297632744a4d898895b746ec4354a938802240a4cbc35106a6102c20d8d8f1345264e1a88353086e11044b0c0c70811251619d814912f10da61b4827a928318d431b893b93722c644bc4911885206ca47fc99f176627820f3c1e70ed5237635b82ec88ab15342a5845491a705244b848ad8c6e18d44df8b1912f920e62e4928c8f9f2644a4d89d88517143c41c4139827210220bbc35306aa2ec20a4c14905161f3c00881770032020c8ed4875923a24b416c891a82ef) (ReplayFast.packedGroup 6 0xd3c1a8882b225e0adc37a86ed0fda17943e993db00a21664a324297852e253c206842b11b10a5e211894e847f1de441f41d183a2252a11cc39521e1074649880b900320cbc19884e3122a255c36788f4836b179482a87d282ef18e41f64167927e01b446841399c2e0e3471040d9871e0e6c88040a98a46059a00cc0b909c6006447a401f89c602e200cc01905ea05da00cc149003e006203fc39b2095007e09c80b90b16008c15c84fa803304e417b80190b0208e4011858b0576007c2c382590022057c03f898105b623544c1896d03a206d43d48707123606440fc88c902be008c1a7801106a20d4c1aa8137023e36cc9cb8db11b7e370c6de8db7036208fc23884df00a602a406c41d18af2161c1998991065e2564314898d047a187c6f741b5816e07e40af8023069e00441a8891b026e047c6d98db11b7636f413f838b01d504e6192891506aa0d4c5d9835102920bd41938325064604e4a4d89d10022057c011813703e6047c0bb81d1032606d43e7897f12d623bc19d80b701561e3c3df81b083a325dc4718963052e02ac72841b583e6064c28e93970f7e1c1c43581b3119a23fa0d9c773253905dea8580b882730bdc49b40b982ee04e40d980b906a20d4c1aa81d1133a2ecc4ef854b0a2a3bf44f282a32252526c4c683390d5a0d6c205855710d206d4272887d0c66264a0dac17703a20d541a98139133a2ecc05c89df0a2a0d140da834f224e0cb429d435b869e0d441a9835508c226f420783a7068a448a151c1d113ca3bf40bb835506a604e44ce8bb313be14540d986890546102c2ab886d10a212141a2c35913590a8e0d9817703a204e44ce835506a62ecc4ef85150d1202e41a782a3226e4494896913d0a761cf41e1913a854706cc0bb86890172162c2bc86a306a60d548b183bf22dd06d60e889e503a20d541a98139133a2ecc4ef8929032605dc28a81b301720d3c3bb92630a7a21a441b814912f61b544de81b511d60a8c0568ec508f22442188d0f31d710a8e1a7835306aa458489b83cb1dc507460e885790b0e0c441518627069e05dc1aa8df90172008c0088333027d0c4605c858b0af21a8a151c17703661a241a78353213642cc1e4908a83a307441aa86a901720d4488441d182720d4c1aa82a306220d145d981d0868b0a8c05c85790b0e0d3c1a983330a7a383c089431185320524193896e854706cc3ba81770172162c2bc835306aa1a745e482a31766230429d834513d6109c2ab886d11420c44329951d0d950c461a7835506210d163428e688547162c2bc80b90d3a06cc3ba817702720d3c1a9899b13421494342861d22d245248c383450a761be432f41d18662256a0bbc0b902ee273c09c8327132905de05c8139132a05dc192892082ef02e409c89950b1615e438a869d02ee0d541a98bb3138614640d6854317921fe20bbc61d139504e615180b903a206cc09c876f0b1615e40bb869d2a3a2724490834f06b610041ae914888030d3c1a9840086b71bf41a9834524be0d4c1ae9168868b14941df83c915b653d2151c1390b1615e405c81770d3a0c240d980230032007c2c38345069e16041a8835306aa1a1429582a30576052412c823906b602e40bb8545027206cc342858b0af21a741a7835306ba10466908401a4be44ac1e88eca86bb15e42c3840086b7459c8bf914322a243ac82c90330cda040c1ad835d0b92180c8414401865e18ba151c35106aa526c05c84d0851707e43e5413982ee0d441aa82a3293627640d980b9139e04e44f184ed13d504e60bb80b9139e0744496841106a20d54151949b13b2153414581b3101e0cdc09c89eb13821ddc20044118a16241446042a382ee0744496828b0366203c19b82a3120a27ac28585490eee04e44e08401881e155c434887d0c7205244bf413982ee0744496835306aa17f405c813909a10a8e0bb899103a224b40d989e305461dd44f742a3829225fc151863713dd0a8e2a5927105170d4c1aa86f90e0617f44f141d185161bf40bb81ad01720a8c2a184010b1615e434e81b308220a2c0d9876f017227240fb90110c2e0742208c76f069e0d4c1aa868522ce45fc8a18721079611e48ca88b6851705dc05c82a308020cdc0d9880f13c61c0c4f587770cd62d34434863310be31d44e0890f05151006298852d139d0a8e0bb80b906a20d543dd428b83a2185c0c88177036602e414589c913d6239c296876f0d0a1092145c1910eee07dc406901111dd074605c8177035a151443c4177851607440bb81e503b602e41a8835501e6136c884818b20c50a2e0e883551832245414581d100220d5460c8177031e06cc05c858b004615e4351813f199a442c473428b83a205dc0c781b30172272446f877710190a0e31a863713662c6477541d18a1a06cc05c835106a60d540e884e10506272c4f289df09da27542208460850707442708b191dfa0cdc0d982830a961c0c145855d12f225044738755053610ac44991b513550a2e381854b16323bf419b81b306a20d4c28784270aae21c414588810c661104200428b8d561ab4775879311c10a0e19b81b301720d3c1a8835306aa270c4ee897709d6238c28f8549084e155c05b829b1b0e18dc0fe861910d221bc95e87f510fa18b41e883e305061bfc0759119054644920e8cefd01720d3c1f3843d02920a2c31a841103a2)) (q (ReplayFast.packedGroup 6 0x32240458c49034e517c23d8101187a2f7c45d88c10056090440a8873190a393c24e857309cd090610687810112012c10687e110ee1e0442985ff048209f464f8c9d18f123ee4738c5b059e353a47cc8e7180a0b3c5ee48f791ce34dc1678c5891eb31944738d73059e3242479c02d009e01d23d0c17d01fe110c3d08e9907811f361cd8cc110e51d76046820f009e1f3238dc01b04ad047638d811d0eba0b1c68c88e782fa03fc3a092349193127c29d411d8e360464154817d01fe047438d817d01fe523416382a92442376c62288c907c634da38dc2a90eba05f407f871b18aa233408ed48d023923364b2876903da078496481412a2a2f744738291189a302462880f304fe037450147cda69e462238dc17d01fe1c6c46681c924ae1f32478c00926d123360be80ff0392484c3ae82c526b2346238dc17d01fe484c3ae871b11e2233468c48f182fa03fc477c1c926b123ae0be80ff0aa24a3a3e6c75d02fa03fc3e6928091d3301469b838f1a9d239e2d7876903da312c2e8827304460a44472c0090469238e2508bd491c30beca2948df91be00e40178bdc91bf31640158bec919f155421f88ce91b700f409b48d9a4ae1c6a46bc18b11a90f062a88553023a392c1e08c6891ab154c37a84d88cd3199c33488d5192917fe2ff8601191a489463c48d5a0ba31f2469c1ed03c2155461880f7232103e60f681e10aaa03e48c88bf291a3178454548cfa32233823e6c8cf189102fe19b80bf0f9a4c7a21cc555232210e464848cf830a3202466c2c51901232e0a3883e8ebb1d740f092c4919333fc1638d94878336041678c94823b04746398c49058a314a08ec11d1a060b0c65143b58b0a15dc315417d82fa23242aa8437079e0f04618417d8aa2155471c817d076923262aa84371aa60f6c61648c78b6618aa460c04f00a2013245fcb370d0e2cd245dc5970b36328a458cd2920ba33da0bec5750aa215541db817d116234cc1f28c2491630f7c1f08c4089fb13dc27e43a99c660b3c1d4458f8b1e508a456c10108f21142448c48b25652216055931491030f94844487f870e1ec243cce711d7a0b147564875859e3cc23f5c7710c3a1faa1e1c219042a0f0a42fd065214a1eb61628fb48b1339b474d82c51d550d56109857b0b12085c1aa833111ae24ba314d07b1f5a0b1483043558af616243d6862906aa24ba3d6c8cf052a25344aa87ad065e244a42bc441080d073e17c81ce909b3cbc78e82c51de906de38381b6908316c4505406380c622c2416c77925bd204e3c881ca8f971f2c0e5480f813a185412a40cf819e0092375c1fd1109100637e8400880b118c202918c80b7016c0a446b980a2038c6b0946c87f318242d985cf233600240058385070e0eec1fc86b90e1a1dac2f6877b0acd126e2d5849b0ce61bac351480b8202114a3ffc63903551fe63b2875b0ded1b8e2e882150b561b8c36b866f0c2616423fac5d10be1174e2e9950280230044800424b8022092a3f6c01110810dfe008837e8e1b004438646b980221ae208dc01102351f3e00890a68f97004499f46b180221ac20cdc01103351f0e00895228c63004431844e9802213a23ddc01127d9066600881988d4f004435347a980224fba095c01102551e4e00892288f2300449a6478f802248b2382c0110e091d5600891f0829b00440a6414b8022052a0acc01102b1009600880248b2300442c8471d8a3218d430e87710df620b445b871c8e971d2c12e93248e973e8c12f8e788dff1bfc8894721850e09ec5da471584d209ac76446ff84d209ac77746d59fee3eaa342c7911de119ae43f8de089c307dc270465f85f652c2054c1f7015118fe2058b9e8c731c2476a42b18b1a0ac2319c03b2a5512ae17f84aa8c33128ca194047808e318a301c04719bd17f60238d228b17011c6b44587808e35922c1c04719f516060238d0e8af3011c647455d808e30ba2acc0471ad9155e0238d508a87011c6b1450d808e35c2284c0471a7513b6008827d052a49e2275c76f238513960fb926e89c31dcc80844df85f22d0a242c1f714c911c617b93b688c3096c448442588523fd2211c39525290ce619c87c281db10bc07642b18d760ac220fc52d29a9103e95c8a72881b067c29a92c28803064460643ed8ee6157a14ac933042a085c7138294878723cc9348934874f0a343ad835d83be0d0a1aac213042e09921a8cf09057e3f3a190d3d30c890a561908933052a10f2190c93312920c8452f835506ba1074474432192660c8452f88ce864325244998219042a085ca01828d0eca1d840f28ab50642253449c8935055641941a8832f0662244c9c7895486bb0a544dd435592660a541ae835511c90d7649982950866107c4db435b9f8e3f5415f8f0086ab106c46d429581a2190c14a43538af6160c2f84351853a058a1a7c4c1070d0bb617682eb0eb226a21a2c7710c3e1c7a196c7771e490b6e3218b46857712ec3d542a38db21b943b542978b4e16647dc4283a14a3c9c0e8c2cf1f69059e01c81011f3a0d7a0a4c0410101048e30883ba8173142428187090a89008e0ad86c113f5007e750907f07c6426200cc5a306bd004600f88f503a2253c0a4894b03f61de40088145028e0a0c77582990e9500460fd8019052e492c0918119262e059c06a806701721dfc2bc801103a2096c8cc858b0046) (ReplayFast.packedGroup 6 0x23ee1c6838f1bd923e605880af13fd23de0ba817f023923d68d68ec08c77176431d40b9817214f2475c0150f9d23a626487aa8def1d7c3ab86f691cf491c4738dd7073a3f9a473c3970732378246fcef31f520b1c7cd48d9883a3c0246bc15d0239061e0bc81870239112e22585ec91ab096c0a948d382f2047236ac109004915be2b786d4919f16dc24b90b4919b3354851419d840206740e548c185920b347de48bb85923ed220cc41929a122c69e7939321452226a8585f48f1b1c3428045f98356047220ec2c9059a402a20cc419083a2d5a20cc88908322d722b7c2cf0f19107620e8b5a89bb2b2455d8abf15822b140bb8ab888a715bc2fc845309ba0ef2086c10d023922ae9d682649153479c1de488d859e3c9a443d3010e963ed4131903890ef3dbc1678ff890a70fa415b48398c220ef240cc81905920af479c48199e920b0c85b481781ee304408bc1170f51204e0d281a10049202e2d4942c8f9b3a7c84083c520fd1e862d98a3c81eb1ea407a479183be4c323b5c14f02391da689f93491c85105e10280c50239105620a841714122c14aa48886882f10b420b8a0f2a922c3a20acb071666284420a954916211d9e2d493cc80c3018402e811c8ec7045433f943e8ebb199c45645d580a20e540b2802b00e9168e2d1928a813f175404f84628e57006c09e41ef89c647ac3bf93b1273e07ba325c2e505c6192c04c811c8e0b1adca5047018dfa271a37dc621174d1b8e1dc83b70c22141236fc70522951b5e1438cc88d73053c3e48209018a4b7408e809902221eea031d4f90d39012e02580628d27012c37145d38096174a346c04b10250fe602583f88547012c1514679809653b233bc04b23f119be0258f3a8cd3012c86441278096049a328c04b0e55192e02590208bff012c8d745e380962da2249c04b0925164e02586928aab012c380419b8096066a2a9c04b0ced1546025866e8a8f012c82244e780964afa25ac04b2a4105ce025817288a3012c5e843e9809619e2087c04b021d0f06025879084cf012c9004241809649120f7c04b115107b602586de83d7012c36b41e1809646c20d3c04b235505f6025876a823b012c0f740ff8096018c1c240f9894a50a205ec57f0aee17c2045c7d70f0e51a2026c1931e1d012e0458ddb009a022c2a9855501fe012c1b6945f01f202f4a4e919881f3012c2a985550ae60e02025c04b011603e419791d081f3022c08e85af0b2603fc02681ed03c21554079843d03c207b40798c3d0aaa464446780f911a63494460817c823b012c045811d065e050208ec08b25b603fc02688e7187a04746ca8d4b19de31046008d330b2e01440bec0dd1d15047604592db187a07b40f0855501e610fc8c883e91a7903fe045817d269603fa026c08b08de50a4026404b82fa03fc2a888eb009611bc29e404d81162364473811d0aa615440268d031c96496a026c08b11b2233408e847b090622c2025c2410116236446688e7023a1da40f685530aa2069c0a091d1242230f446f804b009a089c106829303d633cc6688cef17ca33642cb8e4b118221cc1a38ce5102a040433388770ec61e042fc8cc3011209520f5c1ed0ed2089c149808b23a207b40f080f31955069e12090350116236446681a72592062ca2f8c3d1a9633743298a30834f09040be80ff0aa202f424e83310a7d02f60d38c3d009a012c04588d911ce237c05e8d95180233bc69985970f9902f604588d911be013413988cd023a02f45f68cd911623094663834d02021d7205ec04d03c207b407988cf068e1654025808b04e6239c08e87cd180a02f45ed8be30cce099a0d3d035034e07ac6a58c2907c63472120d035048235f461e42418116376c1208597294a022c46c88cd03da078407b83c108a230046778d6f00560e5435c4451a94a07b40f080f707820fa60f681e101ee234c46784af01f10f069769034848340d404588d9119a239c6ca8cf30ca631142578c05031628c205ec5530aa22f9c7258bf6814309cc1898cb90441022e81a817d01fe23bc47390350782022c0508ca31892090436186f5187a22ec05e94a519210ce624e8624817b012c080847b17a619a41c880bd190a02ec40a8819102e211444687871016114434685e3096a0ce205ec17d01fe155424e80bd171e0fa464643398ee21bec0be85470c9619449564195832a0ce221cd37b1071090647383c101423124651847b01160db43d0903502fa03fc2a987672212136424e815f0316237c6428bdf0b4601441c7835f103a1e7c03880d50871028604588e7078240d405082cf0b4a259446b81eb11f2237c47b8051071e11dc1af881d0f3e472c46a40a181160db43d088e7206a05f407f85530ece31cc01b80a1093a07ac61e88bb2212134c361815f031622ac47c41eb82fa03fc24e85530dea1342050c8e718e600dc1e081010416022c1b6834d0f4240d447b925b0b4e07ac46b88f911d201441af88150f023faca3280a1188907ae47388f7187a022c63987a124b602ec40a881d0f3e205c3c381eb180a0e340259035245e1b0c6ad41eb8f06022c1c685a711ce31cc01b855500a201cca3880d5087e23d2045c7a111ce154c2aa808b11f649ec0d3945f03d630f44b288f9009622ec16780371eca23dc92d887307363304679408b91ce0f041a6817d01fe154c2aa8ca30cd2))) (q (q (ReplayFast.packedGroup 6 0x222403e417182e2257a1bec541022509ae10494c084bf15d40f0425d8b52112a073c715071e0df438a838f27e209ac767407d80fa096c655825b0d3e01f427180e704ba184c735820501aa097c037871101de10549e7471182f2061c18c85e28d3f097412f807d04b63a349d894e10c2639ac1288319151e082419283c10e75184e12f825b23a10976309820504b6097c9a2806f00fa05e412e93a911fe030408e461380fa097c037825b268a4ec464e825d84ba52b21d2c8f128b10976735825f29ae0972152c613074909a638893c284bb0a9434f838d127e09741348e908e771d2408f8f9114611ae60e186b88e5f13241c34705899204ea1a7c34f0cd11bfe8e087aa8d3f250412e82691d1d0e9618d8252854b240c12e82691d290a665c3893116fd097e03e947b04b6097c1998153064a080c03e8ca51a821bc42f182a51cd5097e03e947b00fa03ec205825f2a160a6212fc20901e6030c6a08ca50de201f412d833f074a0c9c2f194ad054a097a1d2c33f041203cc0618d41194a1bc403e825b02a60cd4a5682a5074a1a7c73546b9a66606f44a3469f8636246a152c07d295a096c90882210ae616d407f82a484bf39ac12f872d123519063bf8704853344bc3be82988097012c1c345f78dda542a14cc25b05322a2459c8b3b1666342c0e6429985322b7453b8ad919622b7a1bec2691fe5080610081ca85e71d7c18b82f283df122ca14407f8e5e1cea03ec07f00fa096c0f7808509c6039c14795250e9507be96e8e270412039c32091eb249101fe03e92b904b6476c230807f04b601f40f7877d0e5a0df48fb824e84bf24dc134825f120624fc1ca8dce83df01f495c825b23b6118446a807f80fe0a3c14680e70c82077c02f91eb03de2dba03fc07d2572096c8c6890d242201fa1bec77d00fa096c396873f0e0a039c147829102fa077c172834284db245c0be419b84b6066c3be872d049f0a3c148805d129d07be110821f0ae605c40048237051d066e9d68e092a35050e02e823680fb09f414a825b0a0e066c037807d09c6081c0738143114e0bfc3e486b924660d0c3ac92f7050a1dac87c809902221f3c01f89148287066c12d807d09c6039c0ae850700de050c0408461029200fc136414384b601f427180e7040e066c062807b049e0a4c924857d04ae0df407b407d833601bc283825b028624cc073815d00fa0314149864b09b24704189926680fb096c54a807d001600f401f874903de0c941998257143a40b434386fe83df0a7412d811f1535050e0cd825b02860c9404293b1018a095c9f0857d2491057600988ea8287096c0cd91d100de141c0428e8d018a082407b88db08161d2434f950b03de0bd495d8267023a4eec0a1815d099232cc51886530bee293c53e8b0516a22c0a34fc19b04b647440428e8d11b6082406293b10a0e01bc0738307121e0a4c3e78b49066a4924020890506260e162b9857f0d3e06d2157cfdf1f7e0b1c77c419b84fa0a5412d891d09c6081c0738385114e0bfc255814f055e0d0c0cd8924870b476c283825b08c2256490882a5043e08848c980090ae64dbc1c2491d84b6247449991db0a0e2a54230895312ad24ce3bf84fb0e0a47ac499831304061ca419a495392aa254c12d8a9b143a0a7494c82210d0e047c2dc9486923b476c283825b123a11844ad9211054a464c4ae936f2576080c11089478ae603fa152c2a5128e368c1cd8ecc92bb25543bf919326de0cd418d821f0012246a4add1db0a0e256623083a523264dbc48a492780960e0a48ec25b152a11844ab89271239255e65980870bc20a740368a1092a70c944a94955864e254e10f82210016524a493c333124d247614e830704b62a6c4fc821f023e010c48e4927943a096c54a832513f20c1c4938687170924ce3bf91eb06022d2c25a464b867a192a487c77d060e0d0a136c5f704da09ac49943a599660e9404345e59fba243c7a843a5854a0e541d2826b1ce90a9612d826904da0a949088cb31d5e021a283c25b11fe235439c872d0e861cfc193833324665324283800b0026006c1da8361247605c42d9817d18c2253c27d87c90d8204dc23685e4853b27d414e8a58929f090411b494b83ee07d45074933926639ca4a3cebf1d8e0e546d0494585ca05f24a0cfc31f3d24fe73a825f1f4124ee16182cf208524de65d825d120651246cc48eb801223aa49acba5175229ac9cc8b82926739d41c68e7e92630b645d142618ee620fa03fc07f04c20a92496ceb125b924ae00887f892531b242c749278b7240b4a639198924b1df419a4923891a111a39dc73b02f9248671e8f72923f395c73283c91cb5247672a826d1ea1246e2e98384923324647ad8dc7071e3d9a48cc91907360e346de49199b760e547aa49178d7e1aec2c8424f84fa0a5412783190296047248ac43f23224f3a489c72902f92446308817c82d305a47ca47158e2a341a487c2c32179243695c918d16dd242e3ba877717411d263a48e4d04da3c222f2c4b109a906ee2f281bb07361f4a484cc61051d24164828b8105ee296a482c2f905fa298a3a5d2b9232210fc3a549039f4a097c73f4901821e12c247fc3190132532244ec89d26b523f6396873902f923ee37086f302f90df604c837c91a7470426c437d86fa234a152c2a5223e38b41c68e3480ff37a447d807f1bd5) (ReplayFast.packedGroup 6 0x2204842429d853a0f7c1f08ea8853b42ac1f18ea483db0c4c132401f934e007a00ec1ed0082021414e801b003a266a14ec1ed010a304402088d507824d24a708e8d281e3e5c24587a90aea101c37141ed853a0f044e883b9010a4a6ca979531018226ac47a857d0aea4bd496d87bb0c2207b44e6461180fa35145658ab90ca62332306cacd05fa291a0f6c60d0c2207b4a8f49d390564a5a4e8c96d07730214a9780c12a620ee24e6d50b2a3e26aa4e1d0c114b126a646d868d84061a324b0c6750d49250e7d68f1f058641821dcc21107810a761e083b911aa0104a0783651f2e122c0418085276215d402a829d080f101c1dd43b993920ee4a9880848f7709ec30a836888271df43dd43b9878246b41dc952f01823264108857512da351496d807d0cb209ec56543b9878246b48f483b9042215d44b68d4525b601f432c827b144a104c5af48fd8662058c47e49118c1a2442346c1bd0d1920e658d8b1d086628323a4c839128612d20b6c11f02d9119e27884668783270c037808529c24ec47468c110ada08244cd83c1007e27443a4950b225e136426d8759098e123420e474993a253840428e8d133600fc020802718220824133929b01aa4ec44e489c300fa3b044d48749139a166c4b0821d0fb21fec14f827f193a414474983cb208d274604289c300de363c8c749cf8afa0da24e6c209253618ec79492f511fa42fa4e5d02d1f99272604285f50dea2222460c8c11dea0b2c79749c3810a5384746899b0082021a4e0c2c320c926a689889a922b522ee45d8f26937f0b2c85246e78dce3ee24ded21f1f9926ee25a894e9373383c31349878efe1adc4c349b792d60ae2426c96b22ad1b9e79682cf21611b6e37386da8adf15bc426440798224e8420349b5a1e63ad24d9c7ef229526c62f08afc935f0fbca218cf8935b39b47d783cb1f6526ae5bd952e93530f2c76e48cd919a415a4d3c9a7266e3aa24d3c3c9134d06a60d493aa92c3258474383cb2055269e1e88e9e933b267489749a3a57248cc40849a196162bbc582870114f91fbe2be87ee933f05f450d90d4882b102c20a499d8eb24f2a4cdc7a92a5d22e657a8af111722b4a4ccd317240a2b924cbd1a72839265603e8abe93272344544499185362b424c7ca8b166a2cf44628afc931b2c9459d8b3329ba2962360cced09b21b04a1844ef8b0a13ba207c4630bb6103a4c5d08b2a22426a36dc6db0cd21fb24c4d0731d3a0f2c83749878602454a1d2c18307492616027930a92a714bc829416788f2059a36fc6070dbd092e2ba824a8bd701f42f5478f92fa1e3a138c07d04e10a7e03e829e854f01f4153467d8cfa254a4c1c1f72379260601d93dc92ff01f431948ff84ee23fa4beca5f06a925ee27884910aea0eec00d857708d507160f981c492f31dd49ea497780fa3eea4bac76f1b4925ce78f8fad059e41ea0b1c07d02c525868139025078a3a123e6d3b312c22ab2043c0870f9a424c1e58ea2812b025404c817289cf00342734971a1163ebc1678f20883b10749ff48bd95c62c245858a7d117a293a0a6c2ef296e05321afc781102a0d7a12cc27b12d609624b6c96d1d524b3c751496d92da42044b7c3e3214525b61ee83d7211125ae189827a92d32a1c59b8a57179a2be222dc4d908b6526a4b3c91502390a7664c829d077125969d88e8d010613641338f991d7606aa4b1d07520de0f5c74e49618a5a14c45df495d95ce2cdc59a82d915f124064ae8aa68a830acc52082b485330a645d24025823600942a0890092b314944ac495d95422aa416c8a9e92b7142c08949598ee64aa4a7a495781e203bc08e456f823215ba4aacf790565254e18b82b4928f018411a49419e4e0b3c85248a99152164249fc17d062e15523ddc70902f9043e087846a834306843dd409b8ed6026c3dd43a188c60e8249bc4d90d824f2a499c4f70a7506660cc81869263090411949258fa2118ca4d404b8ba6012a12ad4ef04a924761ca8ddc923712cc82f48138106204c0c349178a1e149c54248d98a4a236234ec5b10d39245608d95388e93355c3a48e72902f15b440b490f94fa293c58586cf160924365278b0b15c62c145818145050124163b992aa91af099c46b49038a5a2a1a475c5270a3e2a02472cb2b0a362a1a46cc531150d2356020954a8e93355c8c0473b9e4e0b1c83247159c361c541ce839921f51c5670a83971c41008e01184d88e23128c35042218442087c2b988e48d3f15cc2bf869c88970e746ec43bf87220e4c6f0425584aa02640c393b0854b0ee4760429d95ae4ec212ec5b72335094e52e82fd1679066e1298bbb04a103fe15285d303360c6407f419b84a609442be8b52810f1f341eb83bf1d4101f612d807d0896021c2d4947b04ba0a7434f8301291e066a34fc29d0896096c03e808704ba51ec3bf834303be5184148441d91b210741658f7e8a0f141c16082cd1e71141e7bf82bf21c111861939328853b141c0434171922e49da043c07d1726021a073c09924e5021e03e869f0dea01f412d873b0d3e0504225829d1692021404381650e92467c3bf8343040639ac0b884610e2217fc07385d1273e019438a83868f9f27f40368a7c8e97284c0368b088e77096c2258caa8e2b13245b1471185260a3c2ff80c9273d112e225807d0dea1a7e2fa807c8c272be437e8b368897)) (q (ReplayFast.packedGroup 6 0x1bcc1988323067a0cbc2718301037619f418a83ff00951456078827708821ec43c7944506aa196c19889a90d0e145406741bb86aa42fc28a872f037526a656f8b3b053628524aaca05140e0b6450a40cf92aa033c1cb83991c911e3e95c878e819b329c06680d10705269e06e8dc08f1f1e3c8c68573145926967ba83cb1ccd146e28d8bca8e3b3f04a25430595122a2c5468a7f150a1a1c38e40f18c2e0cc419780f1060a269407d840b1331269618f80f1060a0cbc19886171331267e58590dd160903c619780f0933b29ec5408a8d26ee2a1a4cdc483210113b6276828c932b2654795499996162c2458281cd14f912fe53c84bf151526464c88ae8932b371406e8e60931b4ae403588108e4700bc01c8dae8db714b428f8aa48a2b13bc85f86db137909c6391851504e125ce06e8e8292d312ec234478fa57246343c794ab0519259e4b392d1213d259ea678e9f07a63a8a4b2d481220d1b6e36d93a4819f38bc1ce914680bb118c11894c300ba1022065c0cb019d25568bc9135073638fa472c91711c90ffe33c854107fe25524acd0db07963aca395c00b0e5524ee0fc94ca926b171c44b492d802a481a490c5532481247e9e48b3a922314b42958a8c84e31c8c13845158a2a14b455849018c120fcc4b345918ba6164247dc131248523e616688e39c6e520c8908395228d221625e817c901f07f444246cb8eee3c443bb86ca8703129ca1242698212155211cc269101e2eca09cc381070615f4a4b40d98472036409c409791f2025a46fcae705ee295a46dc72905451cbe09d88f10e5d235e1f18d9e91ab3a9c1cd8d9c89c3283c4fe8a1509c2281a11cd0fb04723852466c577233123060fe81f713e522f637e8958912b29fc9738a76911f38941678db890ab215416582c11ba5215670982bd1bc920f600483868fff3bfc56545d7a31a175a32fc65f216d1eee56682f915751b1e58482f915c501363bc804c8d8311442c845d7997a0e0453785d705e11a3605880af13f90c7e5048429160906ae18f81aa8cff054c7014407880e296c17c8a4a880f0bf4203465fa21a0b147ea463f840647aa2fbc5b7285d161603e861f068a223c32e44ff8cbe2c2227eca4f05ee2b8a27ac2c11f55120652382f7157511663108d0a883f127c2a243d9890224ec46f43b9912a18fc1ec914107ba3b1218ec669229509c620f8aac84cf106c6e641c18ef21dc45df4159816209c2091c1c703820472088c42129b503c617a8331121d015e30485c280ab01f4497401f8ae64a1200ec01d29c24ec47468110803b048c00f801d2691007e09180852776015c00f806f2a16267200ec01d0246021407893bb04ce015402b8e8d27620104a5d94d7003e50ac91081590efe1324415941509161274370831d065e0c8c13d845907721d846648fc10a010c7618a82f500fa058c47d87d30df20c745628abb15962af4326865726e9056609193bb00ae007c0378937060d048e4e4812309b602142fb8123003a136c74693b129c2365c269808501e203bca8584fd007e47446f3953502b20cbc7cc8267077213d427f811289fb021409184db0efe542c17a882b1d1a007c03784fd02c6265442981b489fb0cc419182b3036a243214cc7fb053d048e14c80850246542a22cc99f04f50da61b48a5688234dbc21b4385833e1b02091c01f010a0a6437686e10de600749d88e8d099203c4077882b11ae13f442a82f500de102c03384370246116419783230772379c1c2895b131a10442c282c712d21de44cc836889fb23f419983270ffd116621b882b062a1bd437682f502460cbc0da890e870b1bb41f884fd11f5048e0b1948511f6048c20443698d1a290a188d0f3062226d41e38eb685333a349d88459003a17d404280f1003e01bc26c88ed0cfe1b1c3dd832f064600fc1598299117a06d48168fcd06d10a66746808511da1b1c19182b3065e44bc3ad801d0bea03c4077801f00de102c033892d143608ec924838505311b1e00e801f00fa102c03394ae8cff47040ad949b0cfe2302360c5350401197e17e8a4e853324d414c8901107a2df45c58b890cbe299a22cc01d010a03c4183845925b654d42bb82670d361b0222cc4d9003a3a349d883070bea0214077801f00de1b1c0ad949b13a6255c22c88cd065e0ee2466c07d0d3606d455f48c18d36255a440cf4f1fb60b0c85d468d949a4e3c52e4585923e24841e883e31ead0ade03e8fea803f4ec400f411191b607244d4401f803e3a3446d94e111c61a3200fc01f1d1a4884a0785770b6e044415b40238cea25ac15a401f8046021400f950a8adf2f842c28e0c803f15bc011801d003e0a7479b843707e223ea2b7c023010a17dc01180852a1604447468de700461b843798669137215dc15bc2b70add184679690b1058e41a2088c0851056008e26d8023282a008c24f829d0b6236b430489b8821b04440864023803a008c9dd9221010a03c4133940f0aee1a6c2b74023803a02140788023060e184401f91d10f7744bc19783230eb22592308c023060e020e46089728047007404280f1004600fc6f392db010615d4133801f0b860a72011c01d0c22007c14e89af0045184600e8611134a262c16789ac8c2326bc94b8cfc8bf34b6485443bb92220eea203c2f715d50f0678f907b058e41821dcc33d064617e214ec29d1d3e) (q (ReplayFast.packedGroup 6 0xcc419186a10a82141c04c407981f60176271819d01de01740a789e1004a0814268812b2382085427483350356027a02ec11b004a0674077817900f601e420580e7086e01745848a7d160e2c0c49e8ae3160a2b5436d890b105a204c35685490c6e0ad208dc025033a4d24077818300f601e42fa80e70662061c66586c5062a046c13886a1135e44e4037843a80bb25f495c936f09d201ac02e42b590d22bbca03825986622c2a0d0c99314f9043e4eb86531f09043618184dc81cf138c0ce80e702f2062c01284d1013604ac0d08d6b11da2b0c12c8acd14ea2b2455d8acf03ee1ab45b8409b80f6081410a809b018a1ea44f49409209a0baa04dc21500f213a404d8237232615fc2ec810f098d026e10a8025040a470419a810d013610120d0c19d23a201f4012819d09a217d40738183031601ec476912f0eb6286c1ad80c70632068415a908f00be12ec34f8df886b7039ca9742b586d64674132857529dd039e0ce91d101cd043e012820509d2043a073c19d03162224271819d01ce35ac01280ef02f2062c033892f15862afc47682b509d20d6429f876881cf00940ce8179031601ec03e895701ce23b40a9854505390cd66b391c081cf535c8ce82650aea039a18ccb1b16062c3458f8a81163a07dc31a9394856b147c481425984b2148c2908a9c85630acc15a800d1199079e399872703cd099e1d490ef20360b0c7c7425996ee14bc54c41a18df629f45838b01160a07dc133412b997a0c0c2684025804a0cbc0128131025608141c281a1182203dc2b692c30de2030429c83b702a63b020d0c19d01de00940988385099604ac0bc81a1042e084c010858d125e11b4132812309621cfc67441a1833a03bc0cc802482ef31b40bb91470b3a45120bbc5950b2e452204aced727bd00960ce802513c205dc0d08259018e03bc06280c103d209e403d8079040a132c2679239063a025469682b1243203544f642eb85d60bbc2ec8e96812b03541988323225e1db43ad8415012909660ce8025030d078e40c835a834305dc0ce802513c208140bc841703421dac4ab80c1225e1d6497b9527139e3a5a0d0c025033a05e420b84cf099605dc4f0820506620c8c378912f0eda463c04a4177833a019c01289e10256081406a84cb099e05e40c3831d082e255c37880c1225e1d6c0d09345275210544438d6b02ed06862fa896d00fa35ac6a2417795722b0455f926b107500966a081e303ca009410984e900f601e409592db23a2379c2ba891506620df204cc099222a3d3c16390ba813309644cf409592ba267c25f81f711724e3c58a8aed15be05dc59440259a8201ec03c81e503c627841028025182223b4897875b086e2fec85f890110c61022012cd4100f601e40f281e313c204ac60884e311da44bc21b81a10eb62de413d84e9012a026403580250812132c00f943483430cd40d083191eb90e8e06c8fa70596238a12cc99312ba247c9c782d115f9073e6748f5c833b0814a60419b8b76503a095c20513c204ac0cd807b00f204c40af849d099e06743e58949127a25341e18951039e24e20cdc1310a021274536405580aa020a095c70f281e15ec2ba85732442535ca15807b00f2128c102819b01ee030406280c700be04ac26584cf0916463c40b88b104b214720cdc70f2442535c0cd827b01de503c2bd857300f601e410284cb02f2204c4f79435086e01ac4c685cc83371c3c077940f0af615cc91094d700f601e426584cf102627bca1a84371346066c1328ac5158e2af453a8ac907462b324f7c17909d127b620a841c83571dac08681aa93d701f4041470f840a27846528501894a06320d5c0990355095e9f9923304ae1c3c28049e7a8d639224f0c9e1031603ea4f2c11129c5278e4b5947504b127860c58205196d14766b5926b0a39277e56c8b2315ce2e6c58749dda2f2401c1678f7a93b339246e382cf1bc114768aa8f67059e3fc20d2ca970a3906860d281a093af404c7c382c321d1230646093b914ad275657d8ad30536281a288cac71592144456749d387aa36aa442cc7129110a5e14b8faf0b36421a408cdb510223812334ce791dc20b3c72e44f389e62212281c6e30a051646334859093a306f409b4181830200724d7c9af2159273637e890493932af45678abb05b22b324dcc41d05960b04a538fc6936b15242a6854f1759236671f8ee101ba4292008c0110d62164a386c8d9136a2a3228dc51b15662adc28c8ab08bbb05f42ee870c936b149c59b49ab827a505c4d54095812a04aa407c73d13791b5603e880e8a37149c28d43818dd20e02125c97d0495076e10c86d4804b076c01247178ede1c5a486c4fd121902fe2a780be8137081404d40638b56018a403c349100d0dfe2d8837e8a3b2ddc5b5851d153126be79582c720cd25a624789689357041426346f38de6407a488c911084e10a45124911944610ac5b947cd92221f32493c43d2322107246ac10d056523069dc88c08a3714c428d4811859e374202ed19310220172397c69b03951bce78682cf1f25139e18a84e70565183e006943f0afe481a025c3ff009517b624794468b9b183c204451585c20c5c0be44ed849213b21ffc18b00390c7637889268377235474f404b84d6012a078c2cf1231012e02586f5009616a42f685cd06620cfc18e404b84f203c422087b10a2a) (ReplayFast.packedGroup 6 0xf84875823f1fa20004811897f0faa1f84304874300ae410c13f822b21a652643134057a35a02749b78c9c800b09dc1b04001a0da001487680010cb2438472980568003015c8368059000a43b411f8fd10b3641b400090cb00fa18cc3eb878720b6434c79a895880030004877805720da535c70980dd1d65016687080e11d65015e11f8fd120da0014876859b00fa03fc709805721de194c02c90cb0c661f5c3c3905b00de434a02cc0ff1c260164020c0410101015e07f8e1329ae432c02b90eb07c23aca02bceb3047e3f44836807d000a43b407f8e1329ae432c31987d70f0e1f543c183d712b2438479a8057086e434c1f383f30b8a50741c6818712360dd207fc23f1fa20014876906d00fa366c8698c350fb21fec231827d053d001600280ff219505c63ec87fb054d00168368eb302e2384c06e823f1fa201f431987dd0f3a25641eb90e1042a434c0328004842b01441c7946282e350ac865801d256e3acc10a83e321de25642d483ff0c1205c2045c59b186a0e5404542998b360e54028829885cb0e4c451423f847e09e4170c00121dd08fe759921121960f8c1f0895921de43ac2da8842847301f4836400180023aca10bc5af2569081603e8bf083b31c1c0ec41e583ca0c9c10b41e5864e058c03e8025148e07944848c61157223b4199877d25d21cfc396801714ea047c17083d904fe1a120f2c16311da23f4104877d0e5a0b9410281e51261085e03e8acb14022b243bc8abd04270ccc53a8201832220320f2c8ff049d073e2d586e9093e073c9a841d3a4ca504a0e7c7330e4e154436041c5809e0a620c0c183003904f61b183650ae620f207fc5ad0fe903ce37693a6818f15dc2b9892d287d030e012844081830db4aa440bf8c120faa026c4c90bdd005e1d08209004a005c00e80f323b6030406181db017e042c0268925027a04ec199890c817f009400e820901e604dc3d4832f0666085c10981ce809b009400e820901e6030407d840b018e350405f80ff02320bd408581d30a061b8c0c0813b038a0794198804d00fa129484a41e5822e009455981e506460da4366830483cb01340d5815300fa42aa0c0c1d300420edc0c041d3804a007410480f3018e0bd408c801706020ea20e2c025022e074c8c781c483a7296c52182d127a229748d98a54838b07ec465883f0abe2a0c0e98a38827b13244928306817f03fc1d081190412009452b813d166a0c04573814503ca04ec09b867720522a1c083810b099202d406280c703e62b6458789b5038a2cdc198832723662b2457c8b2b15ee1c0c05f41c583e60c04573853125f6071457c8193064608e459541e58412009400e8333065e0c9494c8ac90402054c132413d9292009400e80ff0742082417a86c3060e07941b58333027a1cac89c86a1064a069c57c832f018a2b241288ad900fa08f481f41e596661dd4361802514ae046410481370cee40a45438107021602d406280c7124a07cc56c89b516460cec0a39457206222fc0c991b31655060601284d6822f045c3bc92cc822f2ccc3ba8b3481ff009448340f5804a007407d405f891e505a00bc0f50dda1b8437a83010efe005c20581810742046410482f5004a476c1be81e503d2031c11f84c9135604ec08b805f01fe0ccc35c88ab078508fe1048119004a134c18e8303094a238c9ef807d07860cc4197832306d252f411f883f293e1c6459d437d8302476207ac1810742009426c84db060e17b48ed84630fa208641db9028802f060401291ed002e17d426c84db094a1ec423183a10412009418387d10432042407a401783020e8410486f506fa129426487b10706005c00a80f4870708248fe838286fb1b8437a830103020e8408c820905ea0094a2784d30e560df409d875513560cbc06383c300be01f42b9954328890f0e0128a4715962aec5648145047d0ede012801d06d508fe216823e875300945278b0715c62c045828145083608fa1d0c03d04d50e26025815286fb003c010813c86d704b409a82090f5203ca1add1b9094e486a1a9c26503da1c6c159404d95962b1c53a94d9009a2b2219acfb5137e41d202ec5c900b90c66012801c8607277c58242eb8026002c040c01d004a0202002c5cf00090b860be82e10cf10ad6019821c853300b48c242718dd2018a133c00d002a020212fce410006369a12ac2e50465090e3f18d6b1c010816030863a8403329407980c50bc506ae22c87fe833b4dbc32189448333422c702839b216105e6252813a82e71d6434041518afa097a08dc6370e49045e197813a821b3d8413f82990fc903de3a98e6281e316cc02540efa01645ec1378ee081cf3e9c07888e2813f1f4c329826680f70d24028878480bb09fc029824280ab17d43f783530b5251844d986b10ca100960ce8183033a081402e8055004a03dc60880c5018e080404f91d100f6485c3a08d8b243e2214266894704aa0994086407b833a027c8e8805d00aa30444f082050ada03dc03d802506660c9427180e709a227ac93389c881cf031c0628ddf0742218425d8541022d01560ce805d01de01540de817280ab067402e80ef13c2009404f91d10332085c2c6892f00aa2104132409f865e017204dc31311a902662e9838680f31f449f3838880bb138c2fa805d13c2039c012820509a2054403c81830136304409586f1231e))))) (q (q (q (ReplayFast.packedGroup 6 0x1844a7426d84da214a157c2af080a0014204c2c3000110161628874861f064418743f580da2c121f5c88718ba22c21ecca2f16b202ac55143d5850e1a4a1e9cb0516162c1c1ea8a0907a62bbc292935707b10f4e1ea844d07a50f661918abe87ab2c245858b05004a293c1ea8d0103410f56582832515de0f541978abe87ab2c2c0128a4f03f61bec29289cc87a72c145858b070c3a22f21e1c2bd05923cf21dfc2cb00090ede0fc931a81ef4e542f0842d01ed0e5e00583968753166c49a4397803613b21c9c41d284e078a1c8c26705710e2e198816287074a9c38f413987de04e2111c6731245017e0c2805e818f031c111437d9bc6078a1bdc61900090b6e16d92dc837302b453e40e583ea03940dc4379951202ac56543759e123bd43298f0683cf42842e2908c8247294c0928a428173127c05c80c309a502e621b83f707ea01cc24f84bb098613040f381230171079e0f386c486d712eca334361830a05e21afc6ed0e210c7624f80f2821b03740864215979e0852184c34700a20e3c1af430589761224233801b08c90c0e48f8b0a855b00540068080851725ec248919d001600342b7407f8a8a365c03f426b893e107c39987271b2e05f2122d20b1d2d06ce29081b283ef07dc29380b1165e2d3a0f2c6972a1106ce0fd81b283c32554509419b8d1a29d40568a0081fb19ac07e83bf089503f648e8fee81c3009400e91db01c24e72078c0f10c4d0386198846081ab1864025408b977a076a03dc2cf228d01264d4865b05b22752002c0051ebe01247c783e31ccd01ce1f78436809b16bc3fa4049800a3d7c0248f8d009a0e347b58f2f073601bc6e5404d80e63dfc0248f8d000a3d7c0268f0b0076169c797807d043a1f5c3c387dd10361f543c1898100f63dac2e2808b09660dd41f3843681175074361846f09a101ee0028f5f009a3c2c0398f7f00923e3403d8dcb01163cd44d2407b80de3cba039c00500e63d7a024c0051ebe01247bf807387ae399a024c28b1b9600147af8049071e1d9c7b540499ca63cbc03e80051ebe0134785828b1b9616a401d85a7043a1f743ce910300e63c4c02480510ba21b7c7b58ed703c1014e0f28152809b399c02680051ebe0f2c7ba827923c901360cd8dcb1e5e00147af802f1f1a0e6c02682751cce3c6c06e820f011a34441b08f1307960f847ba8f891e6a3dac028842300f63b9c25980fd089211bc2338f82809b16d40028f5f1cce0f2c31586091ee9001600280e1051601347bf80fb111501361358440800b03841458dcb0b5a0d8c8cd8009000a01447b585cf009a0e1a002c0e10516372c73380d50b5a466c00692211e16462c03987970f321fa43eb8ca91f1e014c2b185650606001478d834b048a0ab4184800105720ed419884ee800b03842d680048607096c131830480a703841458dcb00a63cba06ac0d501be11047bf40e19cce03846e594d71f1e0c0c1f28f8886070384a758dca81c33cbc7338f8d06063e3c2d980e1063a3dd2070cf8d01ba01f41b080a51ed6366c070436180ce3dfc07d839d0cb228d2181c4af1ed60f741e883031efd0c761e792e31f110c0e0528f7485330574040419b9bce3e3c73383e303363d7a145d42b1ebe08b47bf83d507a63e3c02a8f88845b0c64061808481c34884785408b9cce3c4c181808b01c20a2c7c7822d07c63d7a116c0a507a23dd2045c5c7009e00b419487d50fc208b43ee879d0f06019c7b58299072a28cc045837b1b36238449d428b805a3c4c18183290faa1f8402785c705163cbc7b082771e350a2e78983030b3607147af9519001600b419487d50fc2171c027889704fa4ea418e41c58b8e013c01683290faa1f8411687d70f0e1f743ce859b0736531403985e7038a1dd414540e1805a3dfc1ce8f130b8e0384797433b857a000218ecf1b1ec23cba182c3611e350c0e03e8f2e824f18242788be11e32006c23581270aee1cdca1641e9865e146a0a1c1e905de050a172c77311950b864c88a048533372c14c8f6a84ab143c28c8b36847f03349d542399b1649fa083c10713a108ae71282c51c0d05c630488c681ff047ca74405b8d661afc18340598ebe1d64120825480af120c2d1405380fa228a000c23f1fa20004811805921c2014c87685c700ae384c016839d01fd015e02b805321da01648708171072e0e44865805b21a505c611f8fd102e200cc75941718002408c02990ed0b8e08fc7e8805901fe438202bc31900a643b402c90e11c260e7402b40ffa0da038603e85c10f45015e11f8fd101aa0004811805321da384c0278239239d014e02980572195014e8cf805308de015c95990ca80af016487083d71d65014e836805300b243840009023047e3f4402b90cb0b4e26140378e1280af014ca15805721b6016487083c51d65015e709805921c2038c11f8fd11d6603ec1aa83f921de19540b88ca880a708fc7e88f41006e016487080012046434c2e4805320da01f407090cb01fe1684877942b1c26038c1c980730f2e1e0c3f083791ec2436c02b904281ff08fc7e8805921c2434c836807d0002408c07090cb00a60274a158e1281c30e2c7f5409d80fa038c1724059a0da0b8404e80592195027611f8fd11d6600cc000902300fa16cca6b92e32336384c97790eb0016013c24583cf21b633f49f9871d0ac2410a02cceb312b2) (ReplayFast.packedGroup 6 0x152468f83051a4e0d3433393b5109e211c3c587f1104210dc1f78d1b056a32b403f806b13b62f04662949b0c022fa42b8827d0b7e08ca03fc2751a3e001c01a8305086e0fbc1f883f301660f9469582b70a9213e40e3853318322ab40568a3b004a01fa0e3c3e51a5615342a481c706122f1430e8bc28613526c26484a10996315c16683071a09071e69393b5108e208468d82b5195a1e2c333834d0b3a15342a48545138a2edc5df949b0c36188c2b88b6104e6071c2df82910a8d0c1601a830507ca34aa182c2751a3e02cc15dc54b0a9213c42448bb8856f001c641803507ca34ac1678c57059623bc682427587a200d2059c46f000e00d40598275086e0adc15d8d2708f6315c01a843704c60fcc1f881bf11ee072403f42bb84c613c41f9853d038e124a15bc3e300690ad62a7854d1d1109d60598151006a0f8c695426387a20f8c68f40b388de50a40a88007006a46941318beb088650a48d2828b04ea0b3c059427587a201c2131c00708de50a48d2826308f651f2137d4231a7d098e3128c6682a30f9401a40b387a2317a01ac053006a34c400391a5244210d201ac053006a35241e580731ab900d60298035071e08b45ff403580a600d400383cb256235746bd80b301c30f846c240b38a9615242788b9c80e3322c64b828b192501562508553124213cc928405380e2014c02a80b301c2347c8e3813987c23552070c05500a601c405983cb079e471c69540b3984630ac1e391c7186d028e2ae8557079617f2038c5b300a652e40388c5f180e0f3c9718c6a80e3001c029922126722fbc1678c8b079e325a029c055000e014c2ae807102e217f2038d1e50b1601c41f087430b0d01c601a860907c2161c3178c710b6a15e405180b30a12180c03887db1a71028e2418477008e52442a140718f164ed405140538c12015400394df00a6478c2da85b32932305c6758c7b19ae336c019838d01664ac4237847d19c6049c673405380a6015602a8071012716cc09c407180aa001ca5c922117fa01540039221297201c4047cc5f059e322a038c055000e0f3c2d994b924424bbc237807109164b8c6ba4071811e096c2a7854b276a213c42487df1066024c1d8856300e20ad46234071859e09dc63b405580aa001c02580710b01028e182854280e30b2c13c857880ab09e4131805502a2012c03880a30796038463f8d0d1a2e0adc1c680731a110386131815107960f8413c805500e2096c003826f1b06356464d80e10faa21149da84231af109be1318151079609e400386c904de0b2c6458073190d098e02580071a0a09e4131405582a201c400382750b52096c13c8055190634ac07083cf0faa347c422942d276a0cac69382c5118633d213ac1510096001c1f0827900aa344c1658c9682a30aec13a86050c0e054215dc04b183e308c03880a3000e30ec364826f184e09d4304860b1856304c049881f102a21cc0378bd884eb001c0258c1f205e16d41658c0a84df0e344cb9436842b15742c383e10bf901c623780710e860cbc2a24071800e028c038804b1a0a0854131c2cb1905085600380a300e234ac61183cf1a3e16d409cc331285903862d282b480e311f40708c3708fa11dc6ba807108de161c1e58d550272350c085821517aa2fe210ac0dd042a0dda09cc4bb0271038623b846f04b6098c2ae8c33024e30ac1ac80e11826024c41a88310fe22084433827f181e0aec6139437187616a43fa40e181c21102131c477090611bc13c82630af2011c47782cb0b01098e3a183cb04c6049c1058c6684c71d0c62f820b83921512051c279014502ce1c68019014f4724a1b40a3800e305c63d80a319ce0f8405340a3a672028a053ccd70b660d9c62740a380960b2c669407188fa120c635400798860eac6af850d0892028c65092211a6a0f846c483470756357c2308c03005209bc6c98051071e0ddc413879f0f4a029c667820f011a001c105825b08ca33c46bf80dd0202040c03880b3000a00040af81ad1e2d082e1378d930b6a478a053c5b50c12038413a80970c9e18ba051c26f1b260eac6af8461180614341058263199e50e46a683091a6a0d2405180a71b36364413b91e486130eac6af850d04c6333ca1c8d4d08c2300c2d3841684c70234131820b0756357c2308c03069234d41f085a71b1211946bf830908b21184601826f1b26143479a871307de32fc0099237038a3642184c3470756357c2308c030052143423c810108960c24027841b1a9911961378d930a1a108e244812686930eac6af8461180600a41378d930a1a52e497780a5000a11bc6a6834900a2108c225c44f02021e221d5c26f1b260f2c69a94b90b664bbc002846f079e3624a8b8d7f089e212441983ab08951186116850c88b3353420bc41719e1112e0498cce88373cd465f426f988609bc65083e3244234d2137c26f19e10dde2a7854d00a20e3c1bb426f8a1a09bc69a83c91abe106c2d08417089301cc6a6443b80fa0872137cc4304de3644959919f08de001465487d5108a113c211c48b1afd09be137841b0a1a153c61a87d50f063fb41e88d4d014a357a20dcc031886106c1f18d348837310c1f294eb1b11105e03e803b0a9e1534028838f043a15ac1bb409d80a202721fdc38707f6212a20ac7611e6e1f9a0b7c06d03f221b443787b70c5a05bc0eb83b6880b)) (q (ReplayFast.packedGroup 6 0x3dca10cce5f1cf60b3c772421592e63ef2105c8530a2a15520f8c2cf1f0d07ae60a8995059e39f406e8fb6838f0fa44db41bf85920efa0a6c2c91e4d006e30c87410e7e044c1dc8327037e00940e386750d361d0410c88c305721fdc00d86e3029a0fbc22d41bf88821d0439f81bf0771071e1939426837f19d419382b9001a09720d7c5b709461a8a0c3c1af1e4d05ae2d584510be105461208234829b1cd439484b50f861d2209cd327001a519a081c27d052a1e4a003c0070e2d035e00380d681c3001c9a940bb800e21f2059c7351225024683a8f2703ce37f48469421179e0242053c1db0299028e919826480ff44447ec82c5217101c657482f9167101ae4fb81fb028a0bec035886d00e228a41998a75023e05ac3d98801064e0b7c9844071930629d419282d9143101ae3bb81fb09bd018e76e86531dbd014e2469466808f398473e82cf1dd100d6246836a80631ba42fa4007806a152c2a48053173a0d642a5854900a62ee42a5854900a62e7401a803107c2018c023854b0a92153c0298baf07de00d4003849f0a9615242a68bc11a860e3c5fc84cb0039018e029807100fd014e0238441008e10dc012806300a6011c003806b07e209aa035c031006a0f8c1e58053000e357439e841e80c701ac003807f00c60ecc201405380a6018c02980070b621cfc197862f0c1201fa029c00700a61cf4464800700a614d4407405380d601c429a853700a6011c01a83570062001c2a483cb07c6357463783ef09e235242628b95071a09c46c64071806a001c2a58549173a0d641fe405380a601c403f8007006200d41e583e31aba1cf4105407f806a00c41e5813880e301c403f8062811f16c4398862680ff001c39f80070c123f32038c007008e01ac1f984ad037e23dc6e4406b886e011a031c03500620f8c0704053894e001a023c031006a001c1f185590b62011c39e83cb285a155a023c03506ae085201ac0070c32001c0238d2f0b5601ac695803100a60f9401a8d3080a700c403580631a55011e0358d2b0062001c02380531a6216c403f87db079e347c30480710c5501fe695878b000e129c2468c5700fe349a029c61700a5011e018806b1a56011c003873f137901fe23a844e80a700c4035805280e309e4239406b800e01ac69885b10e7a13bc548920f0c0e1cf424f82a30d3901ae03584370bf901ae018806b04c617f4012800707e2127c7b482a30e4e24ca035c4410bf9018e1e78d1e80a734ac023c3e51a6100d639f942c8063001c01a8c070062468c61140318aba001c0238c3f07be30dc05c8c2700a62f640178377071e209c3cf803102be514a018c047187e0f7c61b8035180e001c0188c3b0dd249b2018c0070aba011c61f83df186e02e4613805317b20ddc411878b0b3e00d460384a7006230cc03184d5293620bc60d866d02061152031c54d0d86163a029c007008e30fc1ef8c37006a301c0c18dc8808f001c01a8c07094e26f439f8006806b00d42378007008e1e2c227848d1865011e0238c2300c630dc1ef8c3f0fb6014c60b80471846169c03e81f080a7001c0298c2b0c1216c460582790c55018e01a849f000d014e01a800700a6127c61b4053808e0f1c6114047806a128c0034035800e00d461b8047187609c439f8c3f07be018a023c035186e011c6138053184611fc03840538c32001a023c035186e001c023847508fe30cc611867309764a8c12e404780a62f6401a8c37000e011c031c6191845011e1cd804680a700d461b8007283e308c23f80070aba507c611854f0a920f1c61583ef1755011e2ae854f171e0f1c1f78c2a806b001c01a85f7184500d601a8479186600c60038673101e30fc1e48c2b006213c4a2a801b0a7612f439983ba806b001c01a8c23008e2f640298c2700d630fc39e8063187601c61c6807080c716c4907806280e3029c05d406b879230ac2ae80070a96152421b8bb907e613e427b81871ed20fc4151406380c6452c30381ea808f011c61380538aba02e40034047806a308c2a4838f172900d62fb8007806a014c603800717de48840234053a34a011e023806b006a014c61f83df186d01ae01a8c22808f00d4611806b180e00d40298c3f0072001c24183c91856011c2a58073184e0aec6198a3f2562211c167838f1042302c5ec82b506325494607406b806a01c4605803500d6001a038c03500a630fc023800700e230cc23b93b5108e0f244108c2b00fe2f641bb8073184d01fe0e48183250101c624a807080d723bc1658c1e808f157401ac03500a6156402383e50b0d011e01a800700a6156403585430912011c2bc807f0bfa0f2c2ab85cb058a160a03fc06b0a860a2c1e88556808f00d400380530ab201ac2a18489008e01fca1485fc80ff01ac2a1848906ae028c2e582c70b05011e01a80530ab201ac2a18489008e01c60858bd680d70f8c2fe83e50672161a01ac03507c601fc0358275006a001c04780b300e20f946354071800e09d4035922100fe110c0a882cf00e102ce24c946e811f4884221850b287a0a2c03882cf18bd01fe0358275006a001c03f83e51aaa50f4910808e80ff01ac13a80b3006a001c052807f038e48841f2849d094a2faa0e3c54d25664d243128d7904de2fd203fd22110461e2c9da83e500e235d4167943d18cd01ae13a80b3000e00d42ce854b0a9a) (q (ReplayFast.packedGroup 6 0x6d43bc8abd01760ccc53a811f0a261b3205dcac70a224f5c9c1405980fa058c0da800709c6291c0fd81450d5e016440282d30902191455e8325064e02ce53a86cf159d01663bc887110b6541c2af84b91402102c06094d8802f06d43bc807d000e138c523877f002e1adc3708abb2a16488c5008a750866298200bc07d000e138c5238017158a07ec3bf81b502c605f48ef84130df22af456780590a5229d41019223157e47ac17a81a506422aea02cc33700fa001c2718a4703f606d43bc929d120a21a4324865501764e3c3578a750c7e2aea00bc07d000e1dfc0da81630d6a477c2098abd159e2afc21684c926ee2b0a003c07d00b22af4915807d00b22af400b8ac9152a001c30682d1178d001e03e801714022b240fe81b5152a10cc98c8abb0d0e001c17f80eb138e29d2003c07d00b22af40da80171592280421981fd152a1d340038327159e08a40e682f50c1a03ac53a40078ea21d3c3a6807d00b22af40da801714022b24a83886d114221a454a8205000e48aa02cc1b5002e01f45008ac9152a1dd402c86fd04262b3a02cc059066e06d400b807d14022b24a838869101210cc0fe8a950eea32ac05d86490c9a18d4365897915820b0418692b880b306d400b807d14022b24a838869101221b4450843303fa2a5465581630e9a1aac562866300b2064453a8333159e1a1c9bb80b515860814265860d0da1016603e81b5002e2a543568abb0e9a1aa45008ac92a0e21ac44d886d114221a40fe877502c601641998acf0d0e1c7c070820505ea1b4202cc86b0e0e21a40fe8a751f8a038456782ff0826291c0cb8ac6802f005c476807d159e2b245668025036a0164a5f852510f50166012801d23b5005e0b180c502b601642318227004a06d4a5f82f5041201f45668ac9002e227455d82dd044207b4122954929b22094059801e83db06d403e8ac9004a52fc566840b282621b445085f51ad62d520adc025036a058c06294bf067e0bd4104807d022e2b34564801703f62afc6b5842d034a398c5a0886d10d21aa43a686ad158a2284404883702fa2aec3e8815b05e60aa43cd81ed157a478437884db06da0c3c5638385112907b619f82f516820cb43698ac515761aa43e8826f098d031650d802525ba03143258306836b01f456541a5885a4cd20aec67d062a10120a4c34303be09c2098c131037e223a098cdd5162e36ba061d12f087d02d61f6877307050206a96800b172101c60f982fd16d9010600e820706861df42718025016a0104a06902d003e492403880c30262020415a83af26d60c8c2db923d06a61eea098c0250899030e65583230091020600e8041281a030c0f14071803a00949b7919104ce10fc1be4041816a0074271807100820c8c0d2831325720a52020c01d040e0d0c3ad807102ba02d42718131034a0524265808125724dbc13985f500821eac15781b50d8d06968e882b08263007410382b5016b007410383430efa1d5c3ac84e3004a4bdc93b81a500e211340984071803a081c1a18759004a07b4191807125ee49dc97a857f072101c600e81ed0646081c1a1877d09c6009415a8275259201241e0861100e202d4363404980920b8213ac083055e0b8417c865a83db007401291d11956020a0a4c01d065e0c8c13a4081803a00948c881ed003a00948c88131040e0d0c3ad815d0efa138c2658295065e0c8c15a85f5029202044cf80cd007e06d215ac02509cd0a5600e802523a2249a0f6c01d040e0d0c3be84e3004a44e400281ed06460c948e8808300fa4e0454d41ed852a0072098c01d040e0d0c3ac82b50261069600e8025281a4a1c90b801f0d4219d49b592f5091a1a6c133876b2586141415c884d03da03440d28d6b122210fc8b842b5803a009419188a723a24ae4041843f00fa106420e4275840e0d0c3be84e30d421db40129139097e00144a58125164220e413a4295840e138c14a82d48563020c157807d0f750a5610383430efa138c3508025052a0cbc8e8841d010610fc03789a319550a5610383430efa138c350876d004a44e44ce800512960494590827595e64e3c2008b1a826349dc97b802504ce54948ab8441083903ae13a820706861df4271832f064a03ac5648acf159a2af40fe86870dfa1bac56184cb158a1aac6b586ca81d70c94197820706861df4271807d052a2bfc0988aed01d60aac83082b126fe509c0414131840e0d0c3be8295166e138c59e807d04ea04c489c83030cc104c60a7820706861d6493b8325065e009409888fb23a2020c1339156852b0c9410383430efa138c14a8b350c261a1c2c285e116090a5613a852526ad09d610383430efa138c0128a13141e28543438275140e4e3c37e89fd065e28042c285e1141109d61918325140232c44fe40eb967a0be457640b5840e0d0c3be875b0eb2045c01285e10606284c59a829527c621b442880b509962c7c884937d088635ac197895311a102d62f08b351426045c9f1886f0c5a21b442c81fd089a2c9c13a836f072a2c4c07580b510ad0a562f08b35040e0d0c3be8303022e464c1b680250bc2284c9f1886910de20dc44985e916264dbc3f58adc84eb2c9c9818aea829b053483a427184e60a32091c525165503fe07f812280d701ac50b426f8a2a230a135cfd3059e43f2131c02d27d509067408e65059e3bba119cfff059e) (ReplayFast.packedGroup 6 0x488400d90a100723c9c032801b24ae4282017c02f00ae3ed44a080651bfa015c7da802d005e429402c90a10112061407982c50652419412d872b07d503ce02c90a1005e429484e80651bfa1f7440d91a51be24202044c02f00ae0cd202cd19f12da259c02c808680af022402b861712d9015e85180571cb23c9a044c05701f23c9a02bc02f00ae50a401c4057805e429484e847b00ca4284a14801a805f42740448057005e0504793402fa34600ba02bc05720ea3ed40798f2702021ba42d593a7057a4192080c05123464202079cfb500ae04640a640578112427490e8f2708ea015a044c0891e4e468c062d21d01821ba490e9075070219d43509065057a08947da40c1a1020194850801b00a1022604486e92566509433a9065057e41d4a7d89668113046403290a1016e420400d808900a102de2db9429014304647da88bb058641d4079906480cb0ffc03240898dda52348408fb51e4e427c16190650cea48641ef90a280eb5234a7f406580ea505403290a480eb0604793815b21020144032940d214901960c0817b1e4d0146028818100e901461ab80751f6a169c6fe944500a23a8c07d896703921a340dc88a280a337f40278051203a42348c984630bb601941ab80750112259c050817f029e021c304866f0b860fec10840a1920e01d2044c35712d901d645d90748037006c793802f9cb225b200dc1190036419405b82bf20e9006e08c90811bfa21cc40e879f005e41d49d185d5203a42343d582cd214a19d400d80c10992543a017d081018a21cc40a88450f060e6c2ef802f214a01d484681e700a250844328167213a28fc3338089041a083c80e80a12071022608083e7108a0dc44038089075a114c8494167a3ba1d8c1698439203903162dc831d02c502de79390811bfa21cc40a88450bbe511439d80c480eb21cc40e879f102a21143f082f5005e0d1c15491f302ce407484e820d02fa013ca668101147e1d74773878100ea02dc0fc819482cf47748f982d3220e4072062d081214a031424f8162818b4294111909d0b32111c33288ad0966088c84e819702be03140b341978dda13520c3c96920ca4294160907482fb25944394163a13e3a8c4b3921104f2058a0a0c47928524202062c119018a015ea46909e80734274852817b03a204040ad8dfd210200e41a38141042e37dc8468ea300ae014440a834b04e640e20adc3ff20ea00c40ad417b859a41d20b8c2bf20c9058e1f290a282b70b34852413d829e3452093c2f5013a3b42091c01d0316001ca028277051d03be075932d01ba3ab41628e7081d708ac6ea40e3837a070c08e40df80761c8a01bc039006e4b2a062c1871d45030679382cd11760afc852817b20c902ee0fd87770abe21b442c93f70f6e1aac97583951cc502ce0fe8a2a814b09540918b308133433c59b852b163500a67a88029222d011e30c9221008e02ec04c849d0c4a4bbc8d280b28133469405d80472442186405285b329ae466c004800f0182097c04c80c502a607ac1a0832f0646530427040c5814a16cc8cd8009001e026406240c1814a16cc8cd8009001e030404cc7390e5a0264260859106620ed2062d0bf069e189a060c0c1014a16cc8cd800f0176159c85f878d03d103060a980a5a34a02ec02392210c320294059d183201a0b3c7c040a58c4a129402392210c32090430c9221008e030431284a5014a0f3c1199168814b011c0609221018a02941ed80b2818b3a041e78fff014a0f6c80440c18176011c91086192026461c8be8625094a07c205dc4bb091604f2023c61924422794023862506c615cc1b28009070e12eca3780c10c3248844f280470c4a0d8c2b9836500120e1c25d80c528de029405d83d110ed03168b78ee5014a0f448b140c19eee400c167916e8177488410c40478c324884252849d13ca030402383d1017603140528646818b3dc4167916681830f341f280c1018a0b3c73b80a51cf1031677080a51db1030672e80a51cb502ee80280a51ff502ce30c917b016612941678f7c81670d8c1b286250ae60024a1d916c813b0b2c19d4033843603bc8bd8ee1006645e419486530fb21fec6a383e522ea53ac46c82a68127138c00e4073a3d617d2014c2cf1fb9005e00b8f510052395200bc093002e4ce47a140298126005c7a183d11e8e0a2c19c8f4a802f005c7a880291caa024c1e58f4700b31d0c40540299e9e3c7c00b8f5100b236e472a80291e92024c06e83cb1e8e1824548809d1dce0144039409d80523d2404980171ea20d5c23781271aed01ce0398f44812739547a680b31ea202741e78f47012605c204ece55013a3d32059c0bb1ca902761f08f428053395401480591b7100a60608f430052488477c402981823d0c01485a506f500a678f80b31e9e102c07a835501be00a40608f43087602741e287d91e8a3d1c3fd83f91ea2195415340b381823d0c20585df01663c7a060c3d71ca9016600e802500b102ee1f28f4c816702cc7a88f4907ba3952059cf4f1e920e7407187a114110166220844d1e91005e1f18e54800f01f456480070efe06d40b1807d002e2aec41591eb09f612d46558a0103be080c1548317052210cc53a8abd04760c2a00bc07d000e138c523877f02c60b4c2408059158a1ad40be8017064a1c2c0594017800e138c03e82d3148e120400b8ac703f6)))) (q (q (ReplayFast.packedGroup 6 0x1cc019803d001e005407d831e801f00cc0218045001e36b44d682cb13161cfc25689bc801f01140198043007a009c007800d001604643898609042233f41f383f100ea37447d880691f7101d614b82cb057a08743ea878300ea38146f985b1011e46fc136407580ea41f47f6908680eb3fac237807521621cfc0478551291101d67f681c521221cfc0478077291101ce6fa8fad20ee0ca43ea896313121e0c3898211253e41c2035c629013a13d47de405985c60a1408e404985260b8c08e403380b201240038043007a0114005832f066201ac03980fb00ea113403f827b07720c8c36b899f00aa1c544739217059600ca03fc075000e012403f85d708c609dc95c4075807a01cc07d804300d6001c198832f009201141768987089a01d430b936b13321c5447382cb019d01d60248073008a001c19783b9250212840954073809201cc1768cbd081601ac0038331065e0c8c0048075294e15fc1c34073800e01cc0438463011309dc3c74087881601fe035800706620cbc024832300eb010c01e8045001a267c1d191b922ae1f22039c043000e0124005827b06461b5c02a8073029e3bb2039c00d0086001c024803d00d6102c13d800b06461b5c02a807306861d64198832f0476263c08b899f008a002408c82ef294e21342bf83a3046a175c1fb83ef23b60474089818f0a1612844ce94f31296139458d8b370c260dca039c2070682071c469406b8092010c004807303ba01ac02a85f480d71d943ad876128c20bc4390815080cb1334382405f813a215406e821500af0b047374049800e010c01e811900b20cbc198805f04f60c8c11d804902660194a85844d06d201ac03a84c900ad01d611d8075028a01fc3678a0f01ae2be203fcaff01ae285203acae715da2314570406b86d2237c17b8aed15c2231453c406586620cbc20380650816489c07d81e080cb101c4ae8369131e12fc9cc86cf15d90126032803d0086016402f800d000e0c8c159827b04760cc4197811902761f3401284e30092045c350936f2322263c03584bf12aa064407782f915c101ae4ae84e5097d019601e80090462476c11b857d008a017c005844103520a9202fc1190012011401e800700b2010c02f861706620cbc61c8065004a04cc22686a1064609dc4cc80490f1e0e8a032c009000e01641978119008a00f402f8407066230e4005890f2502036438a87130621017e19884e32a164f6413b81df115e0a3422689a905c2270c28b814505ee098202cc007008a012c1d08007008a0cbc9ac84410771015e5438a8305ca2a32008c695002101563bf84fb096a0c5c1344053813a197a028c12700fd00e610588248037001c3b9803900a2006c01a8a00803720ac00d4051805600e40038773006a057c0358a17144e10840038773007200d40a28281143e1b3c53a8f9510da200c19284c914321914510403985ee2aec17e8039159a20ac50040398ee6001c036842f27c61214434886f14ea202431683b703aa075c0b482bf064a4fa455e4035885e05bc9f1402f8dfa1ff493a402b8412009400e94c080430cc4191832f06d1006e0128ac9157e291c5668acb03f603da00cc007002b00bc00d8891005e0064237801b002a00c4852908108fa427c01085f31c1a021a010d081003200bc00d8031214a120c7938ea308fa427c377805528c225ba00ac02f00560064237801b002a0034010810b022a055479380352a3e541484094ff0906429465781ce805700bc00c846f003611a4015810b0bea00d6832801b0dd2429401c87ac80570064237802f0056006a00ac4bb28320054015d23f0aee19ec2f9895f0bfd006e00c801b005600d47da8f2708de00bc25d8469138100d600c846f005e00ac25d846900363c9c01c822302e241d2015c01b003200ac01a80399e4e00648528039133500d600c801b005601946fe90a1211a0e5401782230b720244259941100a500ae7938fb5059241d44a08f2708de02dc03a401b80363ed4015907500a2420402280588057006490e90a5006a0114840847d11de427a00dc02f0086017c8ff90750036061c017401ba3fe429485080650b2e010c017801908de37f48468929096612a49204019805e0064793802b003607bc00c8f270056006c0228fb500ae41d402cc2cb04ba429202bc0191e4e00ac00d8045006b017c017401ba14200bc24780652102006ca2280c11f6a48740c28feb0e56217c12d83ea80570064793919f0056495c83a802f091e3ed406289be8057019400c8f27233e00bc247849b0dea42940158df7030a04ec1998b96805717cc610401980ca37f400c816520ea35f40328119214200d401580651bfa428484683951f6a00bc4a0848d160500d6910801a80570464015906505863ed2015c02f09764284032811508d200d4245801b0505006608c80191f6a250401585b10b6e428c84083e31d4500ae017848d014200660178019091a19cc11185b924421a8c37480c08033019401c801b214216bc9e680651bfa00ac8528039003220543c1801b214216bc0178df7211a0b1c832805708d229a425984cd23ae498480e4057805e12240b1401980ca420400d8019214237dc2d793cc807307bc017c02f00724294251849f12cd00e601780391f6a015c252888c80af00e47da8683005e2504250896680731a0c017846f00ca) (ReplayFast.packedGroup 6 0x54c0d5907880eb29741018b4504a60bdc576832500d613ea038c70d0662142c04b80a111ca14b458d80b100e2283c056800700ea4ba424683271186162203acac908ae1df4193863900ea4d1c051895a816301c450780ad24fa17ec1988ac904ae02c49a380bf04c902c600387090a0a068c3be863925d216241da923a80e3009452b8331159202c408f80b908ba117c22b8b23028e01c4193923b15f213ec0c888df258d01c652b84571646051c01780b710ba1ef403840b996660cc456486210162009452b81f30e1249f42fd825727e6141457c818f03621f143f98159047a0b6c56c40b78886115c25b8b2281432a1c04bc50b0a4e245c4758709012e290c0fd80a103ca00bc3bb8a89084e4cd4436882911420bf453e8993016e02ec88283df150629e41cf845724a5028601580a0816f21bc4498a8913261974059c331000d0286544842714fa27f45448a4300da110404280a10992264c2fa8e3a81431de44fe8617148607ec0d2886f11264e4453b8a83110608fc53f409791d6149c01289fd03fa133c0178777012e185c5448a7d034a482443786350996224c0508a7e812f149c53e85271512142c48b88eb004a27f421484cf005e1c244c985f50882025c8bb868307be18647e48660814329f44fe8993151211049fc823f14ed025e3be874481230cbc0484095a70a4bda048c129025e05d40ff81bd023a00941aa80cb000e010a01ec03d05e100463bd8010810703c40a94075892e04e201dc03b04c5017603e805c80e701d49a2807307fe00740c180070105023e42982e9127d01fe16082cd1ded01de16791148003001400082bf055d01d6039801d004a062c0c18441089a09e420e40738e7e054c39f83ff045a16c403986e504f20ebc07a844d2512078a039c2d70039015e43c809d00ae3a0a017cb35005e2ce202cc6d5183a07540db886a805f016459e802f151601cc0038eda80e72ce4213802f1516016459e832315fa1f0459c4059864e2bf459c802f15160cc40fb8acc805f0cbc566832506662bf459e86fd0ee6188c2929401116e21c402c8a13004a00bc52d81fb07d901660fe842925e500be2138b38804300ac17a802100ee00bc59c8a11160e01d403f832f0666001c181876f006a2cca017c08f00fe00840d0807700560bd40398a130e9605b401787b50f721c1c31680590a620c0a039c0210bc201cc19883d280e700ac01085e11412021403b808f034207cc03f85f505ea001c121809700e60c9c5778191258e06c40eb87c50c5a11340744073834201cc181408f804201dc2fa802b010a0bd419783250666001c12183030c3e023c34385e114122bbc37e8345116622d4450889328821d4c21585ea811f001c199874b0cfd01fe03f802080e7001c01585e100e6282203bc07714b101fe51881a1023e01de52d85e1149d01d6015815f05ea00842f08a11011e4a0c3da87b90f6e1c1c316886d00b20c0c03a8b3280b30ccc19881a112ee35aa017c02b02be02140178db5120e37fa017c021000e0c8c198832f06060684017811f03e6194c32b936d13622bba017cb3914b228c457d81f3005d00862fa8021003a3804003832f06620164721807700fe02444ec808b91e2002c0454091a6d60d7c72383df1c550166003801d242a4a0403b89d880430164015808f0122008202cc02b0e9600ac047877505ea113402c87530da62294438941307ea283a02cc02b089a023c01593b905ea016450781d314561a1c0038331142901660368b0503a602cc3438259000d0086183833d067e00ac4fa8a5b149e2924218805914ae02cc010800680b31dd417a87530e9e18d43698a51113e4ae49b7819d101208ec18d805926762932048c02b011e02444fa8d8714ad024601582f50122284c04a8331065e28544fe82d1141d025601580911426023c13e85f5000e1f8c04a8687142a0c9c1998a0713fa08f408f903b1e5a2ef412840959412284c17a844d02350246015808f1b0e0fd2047ca59142201b4583408784f248848578ea707c6421a03fce111bc2279c161835b1b8d01de13c92211b52391c1f18e2a80eb1dcc9f1407384b6187c055935c80d7529c3974069a75a0dfa02ac2cd05963c2201ed2690d76529a005c033008a002c02a803c808710fc0214055808a012c0054043a322005201ec8ef0539003e22080148017003c0198045001600f491e84ff025e04cc1988323172e268201ec0450066010c039800f007a0034a45806900aa26dc33a82cb03310156039803d006601149ef80550dfe0bb202ac03d006601cc022948b0016010c203813306621a84035400b80e6003c0198043007a011402a93df00160cbc032400b8016002406689cf070d0156004800d008a00f40218033001e01cc03a923d00aa01da03ac27b0eb61d843fc884d00ea48f403b88dd050e054203bc4e309f901d604a944480e7010c0078033001a01cc3ad8761017a05ac03a407380e617d203ac9b700d501ce0198043001a1ba437786dd00e5003e013800e80e724fc0354027866226ca007c00b004e011401e80430066096c039800f037651149ef871300d201d484a80b90596422a03ac045006600f4005944527be1c4c0dd8075079637ea03ac045007a00cc005944527be1c4c1cd909680d33ebc6e8839b1f71003e0058027008a00f4021803304b6)) (q (ReplayFast.packedGroup 6 0xcbc27183230efe19041a1824f0cf2077c1398293137623c40004019800e00649b7832f09c60c8c3bf8149130e463c01880c30726013c029404d91aa0a2433c4019809a1dfc00c828707aa279403f808880331dfc1a181df03ba001c271832f257202840198097177a0062050d18f006210dc20e40198ba20284a8980190d6e050a050c28d052222bc3b280a680e300ec03883dd1c5900ee03883d722e500de06f803b006d00ae95c84370141003e015800e815300ac054401b8056006a021c02b0085036e01587ce81af00ac0cd408f80562752008c08f0021035604785dc81a700ac4aa40cf8056270a065c02b1351031e0158516818b023c49540c1811e22a205fc02b074902f604787ec8177023c31840b9811e052a05bc02b13f902d60158a06816300ac50740ab805627d2052c02b1429028e015843c81431e3c041408f80560d52046c5e5015602c2042c319010a062c051400f889a003a03fc02b08810116022807e811310740298109011d020e01280748103278c13d824d28f101d6015800706460cbc198844d133d01760a2805c80e705843ca406fa82621ac44d886d11420bf434384eb0ca6074a02ec11f01ad013e0199028807f178401740358c320292016d1a50029009e041953a8033002c0ed4015802a009c7f280350031005687a8d7d0029009e00a8027005a085c87a402d814200560138019002a00b401f80891f9100fe016802722623b0c3c7827d002a00fc1508fe4807f09cc00c403586460b2c16482bd226a3d64a5490c2805b44c401380f50032005403e806f08c638a4813804f0b8e01647e4865306620cbc01a8fe5005a0ea414d832309c100d602780811d8604348234027802a009c0468031226a009c00c80bd1afa43d4191803f1371009e01a8027003100d601a80f5002a00940ab8a08807f00c489a82cd05823d64861810929ee0ee201ac03f006a0ffc7144035807e00e400a808d006a00fc00c8031226a495c7ac8ec3007244cc16390c300ea09cc02e9046807f00d407a80151d8600fc71480dd00e643d4050d2571eb20b34018913480e70094504403f806a005401f924d1bce0232025c207031900d69d58019006a00e40504035816a00d42fa8024806b005476180f5006a012c7144035816a00549d58073006a16a4930812280e7005402c80731f9102d67f290f5016a03d400c84e3065e0c8c198809311820da4714816500da1f3c50380a9142a0af45c640b580320cbc1918331133d02367e4805880bb409c300808d0476005407a80dd00ba09fc88d878f140502c61a88fdc81570b2415e8f3e814b488497780a5297200e424e80ab00923f62055c0ab059a012480a40ab80923c12052d4b900720124977849d014a44441648004814b0b3c165801680d30e9c1474037806e3bea01ac0a1000d006e58d8a0d00b210cc2718a53006a01a41938323014a02ac5228b6516ce006c1ec40ab80b200d450684e314a601a41938323014a1de403e9305015603b45cc40a5955e29d49d9935680d32a0457980590ef2080201aca0d1636016419981c109c6294c197843303f22c845618007014a2c0c30f803500d20b349b9874f016901a60fe842f1f2a01a40b440af859e45e2041c0910ad1012e06e8a08807300ac220803913ca005406a80068073279401c80b3002900e64f2804b0712020c2d9919b06ce1814006833f007102b6a0d8669059e269a054c9fd141e14a450a404ba5d2488402540a5960628340368a5281330c64069406b9592291c567801b157d01660358059163a026452c8b33014a2b2c51b832315f5029604c8a5900d6016458e81b310d61c1c0158a11146e029457d83251511029629780ab29a501ae59d83331512016458e8b330a46026452c8121005628440fc832706622bec0038379032201ac054931101ca11c43a381170f7e036c57483010d6e038204cc0a51512026402c8b1d014a2a245998521005628440fe832515f61bf498e40a580b22c740158a1103ea138c01780a515f62ccc291855b10d61c1c05440a589c600bc02c8b1d0d1204940528b25005628440fa81ad1666148c2ad886d10a2121c1938443088a1af459640a596660294266802e814b016458e81250a4600ac50881f50ab607644354059814a2cec59980590a5202b4017898310d6226c34389750e022bec19181aa80b3016454440ad814a2cec0158a111666016454484cf084a296202cc32f1666029459d8773005628440fe8acb089a06ac02483ed00b221ac544889b28020c9457d40598a520162052c0a5066200ac5088acb015e001c0248ea4814b2ccc0158a110a7214cc2268a89165a02b40c9930e81330ccc59d40639c6203740314025804a1ec404c80850147060c0204025804a00743d840a191ea09ea04cc3ff0f61025e07188f080ff0424252904f012204fa03ac0c70012183a038cda113a645ca035c1fb253a47bc7b6406983ae4a92029c65f00a64f1a000c2af00020b2c03f404980e20ccc04c807100921494015850b014a067c10181cb168a283c1aa8135025a067c192938d065e001c564821f0c4602bc2c480691d51012603880a5081a01c4052819f0a1600ac1018a15166e10a40fe8b45167601d41978325000e054c0d58acf15fe01ac00a906b015e1e9c21e82ab15be0344321804915d901d603a832f000e) (q (ReplayFast.packedGroup 6 0x2c00240038006004c2fa80870026005a001c0130bea000c00bc03f00890056022801504e6488400c800e802b005400d801d002e00e40c4896b067e0bfc013401b802617d401f87d2802f005400d8085002617d491080170069006e00a80130bea00fc027400d801a10da00bc273002d000603f8000800b0a640024001800203f200bc78f000900460668004801b4dbc00240039f72000600d8001001a005410d800100b2000c01080168003003c008800f0092016400080030436008c90e9217021d008e00a8059001e000c10d809e804300bc329808c802f000c021400d8062000c04e80330055000e001801d004a003c003832f0019000e00b8021002a0cf419f803d0076000c10d8023000e20443738c35003a1f740af82ff09c61e740ae803f11e61bca011c33d067e00e4001821b0646009c255801c804319d40168037035d005e00a80170052523437680310cea1a6c19e81cb0036086c01082ff00460152014c0170cea000c00e813d0095005e0148d7d002d00a60228029002e00e410d804707360e6403f89dc808f000c0284029802e35f410d897100ea0134000803e802f006c10d81bf0052005c167804704d5014603f807122e500ce1678408800700740c580150006086c0194003802a000c00d821b001e001c156884c8007019c0df8002808f0f8c75e40438436250c15e82c91e3900ce4f2807f03c500be10d83c311010076021801d005e00cc4f2800f000e01d4191804700da036c05280b1271e02d2023c075000200fc00889e500bd010e01e802f065e01aa017c03306660cc4021811f005d010e199833101ae001c00a8e50806700f45238033065e290a019c0590646293452b80ab08664e3c1988a5c805f00f453a402b802a005a002c005001d0056007800700560cc42719289030a0c8c0bf8343001e00cc048919703060054017800d00ba034c02b8173008e03ba015c03b002a0cbc00d8907001e05e405f827b022618540198137020a0c8ca25902911e22ef409d91b9020e0cc42de802b067a0cfc33b8053050a0a2406083bd0086016c06a402b802a003c0288057005603740544015a4ae021400780f900ea006c03f81110029013e0278fdb00ee005a02fc07f1c75013e0df804e806b017c06c4029806a00a202fc8f912310176197800d0f91015601e800714ea35ac2fc40538016190c068936f034e0184353404f9e0e0b3480c404d80f63d6a023c0dd00be40f4098404580ea003a01fc03f00b1010e002800126de01e4183403d80fa003a01dc011001d00d60df80552035000e042803b1c2a000c01a8e228007367c01d8e1500060f940224003808600ec70a8047000600f470e4047807617dc70a40459f2e387a021c3e51c3d00f614583d11c3100ee46b801b1c4500de46d86950d1e02ec1c58042805b16dc25186a480572154075402784f6013404040159a8a00541cd803a804b1df444c401b8036001c007401b8036004c19889ca803701fc00789e5065e0c8c009807504f209dc01c8053083a006c0c0802d01164dfc26585f50f5e05d4207803c8037014c20e800b004d004e000800e801b00ac00380050036091c0008059006e004c94385f30572529c006924d13ca026405688d8802701644f2801b006e00ac003801304ee001c002824700c60074012820700820cfc17f804c805708b40154037800e0014123823b016202dc0528073016900ae00d840b000e0014123805900260094015803706d212ac3c88207013500de000802f05fa005c08f8a8d00de2a1a015c007000a006c123833d067e013416e8410804b001400380330116076c084937f017208bc17f80948037001495c918f00360164000800700ea17d43c780a3007e00948038357005a3dec13d936b015d006e9108019800a4ae400080750bea1e3c05180248027001406480070492004c1cb88af25720b9c00080750bea1e3c05182eb004a01142558936802300042fa4005800e004400280588023001c1988323019600040178687011e1c040634001800e00042718059019e004408f81f30662032c19180c70ee2023c294936d0caa4e3a008c00100b2001c002c32f14ee0a6c05b4001800e001400086f5002209cc0154005800e0cbc00086ed0dea00440498019000a132403a80cd01cd001600080070646004404984e3003200dc02c86f50dda190401c817705ea09f403e801b01fe00141ba868b043a1f643fd8331053e29745768aff00ba2a3200cc6f500ca013a008c001060200446be80008023001c000832f06c21bb43bf83230126011c910803904f601d419e804d27b50006044800100221a4434c810305450046008808909c6000400c8007065e0cc407f813b1b1601641518643267a01a420882771f150046044800100320a8c00893890105004604480010dca004404b894f0012097204bc0190112000436c86e50b260a8c31e80bd018a16dc4b084fa802300640008089000e092c008936f09c61b9404b80a1119e0d0c0ee87c681430004372801926de030c04140898eae1d84044835d0525025e25184c9086e03340414089803200040448097094623a421b8082812f022405180890166000400c86710eae08e4352933d0b6e020a044c0b30002001c95c80d1049201fc9d588e9137a011c20a83b8809f033403f8082800300643fc86f7000e) (ReplayFast.packedGroup 2 0x3c00380130bea00540018075003a0cc400f86a1000202148ff92212816132c2558009046e003443f4001802a004c00e83310d42000c03a85f500020ffc00a8013003a0cc4350800300ea17d40028001899600440004005803a081c1a1875b0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33643 : (runProg 6 (evenMask 217) (s33643,get4 s33643 0) p33643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h70 h84 h88 h90 h94 h96 h100 h102 h108 h112 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33643 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7271,(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z4768 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2024,Z6024,Z2024,Z2024⟩,⟨(R u49 Z2707 49),(R Z6803 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3774,(R Z7524 u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨Z1135,(R (R Z5066 u20 20) u84 84),Z1135,Z1135⟩,⟨Z2155,Z6188,Z2155,Z2155⟩,⟨Z2961,(R Z6915 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R Z4084 u100 100),Z7657,(R u1 Z415 1)⟩,⟨(R u96 Z1427 96),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2342,Z6447,Z2342,Z2342⟩,⟨(R u63 Z3138 63),Z7046,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z605,Z4424,Z7841,Z605⟩,⟨(R Z1812 u100 100),(R Z5615 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2532 113),Z6672,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7161,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7322,(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4793,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z2041 38),(R Z6056 u70 70),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u38 Z2769 38),Z6826,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z250,Z3860,(R Z7549 u88 88),Z250⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5128 u100 100),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u108 Z2175 108),Z6231,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3014 u90 90),(R (R Z6951 u70 70) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z472,Z4164,Z7740,Z472⟩,⟨(R Z1499 u95 95),(R (R Z5297 u20 20) u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2360,Z6540,Z2360,Z2360⟩,⟨(R Z3200 u30 30),(R Z7085 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4512,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1840 u44 44),(R (R (R Z5783 u100 100) u112 112) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2548 49),(R Z6721 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,Z7193,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7413,(R u65 Z65 65)⟩,⟨Z1039,(R (R Z4898 u112 112) u120 120),Z1039,Z1039⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R Z6096 u70 70),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u127 Z2850 127),Z6870,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,Z7589,(R u79 Z328 79)⟩,⟨(R u26 Z1292 26),(R (R Z5200 u20 20) u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2223 108),Z6292,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3063 127),(R Z6993 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z4224 u20 20) u84 84),Z7764,(R Z511 u90 90)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5325,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6580,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u94 Z3222 94),Z7106,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4648,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u38 Z1926 38),(R Z5853 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2595 49),Z6741,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,Z7217,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z7489 u88 88),(R u65 Z128 65)⟩,⟨Z1080,(R Z4949 u120 120),Z1080,Z1080⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨Z2884,(R Z6897 u70 70),Z2884,Z2884⟩⟩,⟨⟨Z369,Z4028,Z7617,Z369⟩,⟨Z1371,(R (R Z5235 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2301,(R Z6376 u88 88),Z2301,Z2301⟩,⟨(R u108 Z3107 108),(R Z7021 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z567,Z4288,Z7804,Z567⟩,⟨Z1758,(R Z5399 u112 112),Z1758,Z1758⟩,⟨(R u49 Z2509 49),Z6628,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z7137,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4704,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1942 38),Z5968,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2664,Z6761,Z2664,Z2664⟩,⟨Z3498,Z7248,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7276,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2029,(R Z6032 u70 70),Z2029,Z2029⟩,⟨(R u113 Z2732 113),Z6808,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3800,(R Z7529 u88 88),Z194⟩,⟨Z1171,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1171,Z1171⟩,⟨(R u108 Z2163 108),Z6200,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u26 Z2981 26),(R Z6930 u70 70),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4104,Z7670,(R u65 Z440 65)⟩,⟨Z1447,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1447,Z1447⟩,⟨Z2347,Z6459,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z7051,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4452,Z7852,(R u108 Z610 108)⟩,⟨Z1817,(R (R Z5669 u100 100) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2536 113),Z6699,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z7169,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7369,(R u1 Z36 1)⟩,⟨Z936,Z4798,Z936,Z936⟩,⟨(R u38 Z2045 38),(R Z6068 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2801 u120 120),Z6841,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z258,Z3866,(R Z7561 u88 88),Z258⟩,⟨Z1235,(R Z5156 u100 100),Z1235,Z1235⟩,⟨Z2179,Z6244,Z2179,Z2179⟩,⟨Z3018,(R (R Z6957 u70 70) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z4180 u120 120),Z7746,Z486⟩,⟨(R u94 Z1534 94),(R (R Z5302 u20 20) u84 84),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2364,Z6548,Z2364,Z2364⟩,⟨(R u94 Z3210 94),(R Z7089 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4574 u100 100) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1874 38),(R Z5788 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2568 113),(R Z6728 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,Z7201,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7450,Z88⟩,⟨Z1052,(R (R Z4922 u20 20) u84 84),Z1052,Z1052⟩,⟨Z2087,Z6104,Z2087,Z2087⟩,⟨Z2863,Z6882,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z340 79),Z3922,Z7594,(R u79 Z340 79)⟩,⟨(R u26 Z1302 26),(R (R (R Z5204 u20 20) u84 84) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2271 108),Z6316,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3086,(R Z6999 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4238 u20 20) u84 84) u112 112),Z7768,(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5347,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6595,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z7111,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4660 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1930 38),(R Z5864 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2610 49),Z6746,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z7221,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3758,(R Z7498 u88 88),Z146⟩,⟨Z1088,(R Z5014 u100 100),Z1088,Z1088⟩,⟨Z2133,Z6148,Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z6901 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z377,(R Z4038 u120 120),Z7628,Z377⟩,⟨Z1382,(R (R (R Z5244 u20 20) u84 84) u120 120),Z1382,Z1382⟩,⟨Z2314,(R Z6388 u88 88),Z2314,Z2314⟩,⟨(R u108 Z3111 108),(R Z7033 u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4308,Z7817,(R Z587 u44 44)⟩,⟨(R Z1762 u100 100),Z5406,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2515 49),Z6643,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z7143,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4718 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z5984,Z1978,Z1978⟩,⟨(R Z2671 u20 20),Z6783,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3517,Z7255,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7287,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4781 u20 20) u84 84) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2033 38),(R Z6040 u70 70),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2743 113),Z6815,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R Z7538 u88 88),(R u1 Z206 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5078 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2167,Z6208,Z2167,Z2167⟩,⟨Z2994,(R Z6937 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),Z4120,Z7684,(R u65 Z449 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5289 u20 20) u84 84) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2351,Z6472,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7066,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4468,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1824,(R (R Z5764 u100 100) u112 112),Z1824,Z1824⟩,⟨(R u113 Z2540 113),Z6707,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z7173,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7381,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z4863 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2049,(R Z6076 u70 70),Z2049,Z2049⟩,⟨(R (R Z2805 u102 102) u120 120),Z6849,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z267 38),Z3875,(R Z7565 u88 88),(R u38 Z267 38)⟩,⟨Z1277,(R Z5183 u112 112),Z1277,Z1277⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨(R u127 Z3045 127),(R Z6969 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z498,(R (R Z4192 u20 20) u84 84),Z7751,Z498⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z5306 u20 20) u84 84),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u38 Z2368 38),Z6563,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3214,Z7095,Z3214,Z3214⟩⟩,⟨⟨(R Z692 u30 30),Z4624,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1897,(R Z5833 u112 112),Z1897,Z1897⟩,⟨(R u113 Z2572 113),Z6732,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,(R Z7206 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7461,(R u1 Z92 1)⟩,⟨Z1070,(R (R Z4929 u20 20) u84 84),Z1070,Z1070⟩,⟨Z2107,(R Z6116 u88 88),Z2107,Z2107⟩,⟨Z2871,(R (R Z6887 u70 70) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3984 u20 20) u84 84),Z7601,(R u79 Z346 79)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5209 u20 20) u84 84),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6352 u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3095 u44 44),(R Z7008 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4246 u20 20) u84 84),Z7793,(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5356,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6603,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3240 63),Z7116,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1934 38),Z5874,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2624 113),(R Z6750 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7226,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z163,Z3762,(R Z7503 u88 88),Z163⟩,⟨(R Z1100 u30 30),(R Z5038 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2141,Z6164,Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R Z6905 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z397,Z4052,Z7643,Z397⟩,⟨(R Z1392 u95 95),(R (R Z5250 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2326,(R Z6399 u88 88),Z2326,Z2326⟩,⟨Z3115,Z7037,Z3115,Z3115⟩⟩,⟨⟨(R Z591 u44 44),(R Z4332 u100 100),Z7827,(R Z591 u44 44)⟩,⟨Z1783,Z5411,Z1783,Z1783⟩,⟨(R u49 Z2524 49),Z6651,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z7148,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨Z2006,Z5996,Z2006,Z2006⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6792,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3525,Z7262,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z7291,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4787,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2037,(R (R Z6048 u70 70) u88 88),Z2037,Z2037⟩,⟨(R u38 Z2756 38),Z6821,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7544 u88 88),(R u65 Z237 65)⟩,⟨Z1186,(R Z5084 u112 112),Z1186,Z1186⟩,⟨Z2171,Z6220,Z2171,Z2171⟩,⟨Z3005,(R Z6945 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z459,Z4132,Z7733,Z459⟩,⟨(R u94 Z1481 94),(R (R Z5293 u20 20) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u38 Z2356 38),Z6492,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3189,Z7080,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1831,(R Z5773 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2544 49),(R Z6714 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7188 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R Z7404 u88 88),(R u1 Z44 1)⟩,⟨Z969,(R Z4880 u120 120),Z969,Z969⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6088 u70 70),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z2826 63),Z6862,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,Z7574,(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R (R Z5193 u20 20) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2214 u44 44),Z6280,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6978 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z507,(R (R Z4206 u20 20) u84 84),Z7756,Z507⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5310 u20 20) u84 84) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2393,Z6572,Z2393,Z2393⟩,⟨(R u94 Z3218 94),Z7100,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4636 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1920 u102 102),(R Z5843 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2576 113),Z6736,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3436,(R Z7212 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7485,(R u65 Z117 65)⟩,⟨Z1075,(R (R (R Z4934 u20 20) u84 84) u120 120),Z1075,Z1075⟩,⟨Z2112,Z6132,Z2112,Z2112⟩,⟨Z2878,(R Z6892 u70 70),Z2878,Z2878⟩⟩,⟨⟨Z359,(R Z4012 u100 100),Z7609,Z359⟩,⟨Z1364,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1364,Z1364⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6364 u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u108 Z3100 108),(R Z7015 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4264,Z7799,(R u79 Z556 79)⟩,⟨(R u38 Z1723 38),(R Z5375 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2476 u44 44),Z6619,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3249 127),Z7130,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4692,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1938 38),(R Z5955 u70 70),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2635 113),Z6755,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,Z7234,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z172,Z3767,(R Z7510 u88 88),Z172⟩,⟨(R u94 Z1120 94),(R (R Z5060 u20 20) u84 84),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2145,Z6176,Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R Z6910 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4060,Z7648,(R Z404 u88 88)⟩,⟨(R u26 Z1398 26),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2330,Z6416,Z2330,Z2330⟩,⟨Z3124,Z7041,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z600 108),(R Z4356 u112 112),Z7831,(R u108 Z600 108)⟩,⟨Z1788,(R Z5415 u120 120),Z1788,Z1788⟩,⟨(R u113 Z2528 113),Z6663,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7154,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4738,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,Z6015,Z2015,Z2015⟩,⟨Z2700,(R Z6797 u88 88),Z2700,Z2700⟩,⟨Z3546,Z7266,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7272,(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4769 u20 20) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2025,Z6027,Z2025,Z2025⟩,⟨(R u49 Z2719 49),(R Z6804 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3793,(R Z7525 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z1153,(R (R Z5067 u20 20) u84 84),Z1153,Z1153⟩,⟨Z2156,Z6195,Z2156,Z2156⟩,⟨Z2965,(R Z6916 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4092,Z7659,(R u1 Z426 1)⟩,⟨Z1430,(R (R (R Z5270 u20 20) u84 84) u100 100),Z1430,Z1430⟩,⟨Z2343,Z6448,Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z7047,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4432 u100 100),Z7842,(R u108 Z606 108)⟩,⟨(R Z1813 u100 100),(R Z5616 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2533 113),Z6691,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7162,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7331,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4795 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z2042 38),(R Z6063 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u38 Z2773 38),Z6827,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z251 38),Z3861,(R Z7550 u88 88),(R u38 Z251 38)⟩,⟨(R Z1205 u20 20),(R Z5150 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2176 108),Z6232,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3015 u90 90),(R (R Z6952 u70 70) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u26 Z475 26),Z4168,Z7741,(R u26 Z475 26)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R (R Z5299 u20 20) u84 84) u112 112),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2361,Z6543,Z2361,Z2361⟩,⟨(R Z3201 u30 30),(R Z7086 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4560 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1843 u44 44),(R (R Z5784 u100 100) u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2549 49),(R Z6722 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z7195,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,Z7422,(R u65 Z69 65)⟩,⟨Z1046,(R (R Z4904 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2083,(R Z6099 u70 70),Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6878,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,Z7590,(R u79 Z331 79)⟩,⟨(R u26 Z1296 26),(R (R Z5201 u20 20) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2224 108),(R Z6296 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R Z6994 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z512,(R (R Z4225 u20 20) u84 84),Z7765,Z512⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5340,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R Z2399 u102 102),Z6587,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u94 Z3223 94),Z7108,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z709 94),Z4656,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1927 38),(R (R Z5857 u112 112) u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2596 49),Z6742,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,Z7218,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R Z7491 u88 88),(R u65 Z129 65)⟩,⟨Z1082,(R Z4981 u100 100),Z1082,Z1082⟩,⟨Z2125,Z6143,Z2125,Z2125⟩,⟨Z2885,(R Z6898 u70 70),Z2885,Z2885⟩⟩,⟨⟨Z372,Z4032,Z7619,Z372⟩,⟨Z1375,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1375,Z1375⟩,⟨Z2302,(R Z6379 u88 88),Z2302,Z2302⟩,⟨Z3108,(R Z7023 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z576,Z4296,Z7807,Z576⟩,⟨(R (R Z1759 u100 100) u102 102),Z5401,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),Z6631,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z7138,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1943 38),Z5972,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2668,Z6762,Z2668,Z2668⟩,⟨Z3500,Z7249,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7277,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4776 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2030,(R Z6035 u70 70),Z2030,Z2030⟩,⟨(R u113 Z2733 113),Z6810,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R Z7530 u88 88),(R u1 Z195 1)⟩,⟨Z1174,(R (R Z5071 u20 20) u84 84),Z1174,Z1174⟩,⟨(R u108 Z2164 108),Z6203,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u26 Z2984 26),(R Z6931 u70 70),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4108 u112 112),Z7671,(R u65 Z441 65)⟩,⟨(R Z1468 u30 30),(R (R (R Z5276 u20 20) u84 84) u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z7052,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4456 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1819,(R Z5670 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2537 113),Z6700,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7170,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7370,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4803 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z2046 38),(R Z6071 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6845,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z261,Z3868,(R Z7562 u88 88),Z261⟩,⟨(R u26 Z1236 26),Z5173,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2180,Z6248,Z2180,Z2180⟩,⟨(R u63 Z3024 63),(R (R Z6958 u70 70) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z489,Z4184,Z7747,Z489⟩,⟨(R u94 Z1535 94),(R (R (R Z5303 u20 20) u84 84) u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u38 Z2365 38),Z6555,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3211,(R Z7091 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z669,(R (R Z4576 u100 100) u112 112),Z669,Z669⟩,⟨(R u38 Z1879 38),(R Z5819 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2569 113),(R Z6729 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7202 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,Z7458,(R u1 Z89 1)⟩,⟨Z1053,(R (R Z4924 u20 20) u84 84),Z1053,Z1053⟩,⟨Z2096,Z6108,Z2096,Z2096⟩,⟨Z2865,Z6883,Z2865,Z2865⟩⟩,⟨⟨(R u79 Z341 79),Z3976,Z7596,(R u79 Z341 79)⟩,⟨(R u26 Z1303 26),(R (R (R Z5205 u20 20) u84 84) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 Z2272 108),Z6336,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3092 u44 44),(R Z7000 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4240 u20 20) u84 84) u112 112),Z7775,(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5348 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6596,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z7112,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4664 u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z1931 38),(R Z5865 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2621 113),Z6747,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,Z7223,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z148,Z3759,(R Z7499 u88 88),Z148⟩,⟨Z1089,(R Z5020 u100 100),Z1089,Z1089⟩,⟨Z2134,Z6155,Z2134,Z2134⟩,⟨(R u49 Z2929 49),(R Z6902 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z378,(R Z4040 u120 120),Z7629,Z378⟩,⟨(R Z1388 u95 95),(R (R Z5245 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2315,(R Z6391 u88 88),Z2315,Z2315⟩,⟨Z3112,(R Z7034 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R Z588 u44 44),Z4312,Z7820,(R Z588 u44 44)⟩,⟨(R Z1763 u102 102),(R Z5408 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2516 49),Z6644,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7144,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4720 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,Z5991,Z2001,Z2001⟩,⟨(R Z2673 u20 20),Z6784,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3519,Z7256,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7288,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4782 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2034 38),(R Z6043 u70 70),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2744 113),Z6817,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,(R Z7539 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5080,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2168,Z6211,Z2168,Z2168⟩,⟨Z2997,(R Z6939 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4122 u20 20) u84 84),Z7685,(R u65 Z450 65)⟩,⟨(R u94 Z1478 94),(R (R Z5290 u20 20) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2352,Z6479,Z2352,Z2352⟩,⟨Z3175,Z7067,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1825,(R Z5769 u100 100),Z1825,Z1825⟩,⟨Z2541,Z6711,Z2541,Z2541⟩,⟨Z3335,(R Z7174 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7394,(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R (R Z4864 u100 100) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2050,(R Z6079 u70 70),Z2050,Z2050⟩,⟨Z2806,Z6853,Z2806,Z2806⟩⟩,⟨⟨Z268,Z3876,(R Z7566 u88 88),Z268⟩,⟨(R Z1282 u90 90),Z5186,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z6970 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z500,(R (R Z4194 u20 20) u84 84),Z7752,Z500⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2380,Z6564,Z2380,Z2380⟩,⟨Z3215,Z7097,Z3215,Z3215⟩⟩,⟨⟨Z693,Z4628,Z693,Z693⟩,⟨Z1911,(R Z5834 u112 112),Z1911,Z1911⟩,⟨(R u113 Z2573 113),Z6733,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,(R Z7207 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,Z7467,(R u1 Z104 1)⟩,⟨Z1071,(R (R Z4930 u20 20) u84 84),Z1071,Z1071⟩,⟨Z2108,Z6120,Z2108,Z2108⟩,⟨Z2872,(R Z6888 u70 70),Z2872,Z2872⟩⟩,⟨⟨Z349,Z3988,Z7604,Z349⟩,⟨Z1341,(R (R Z5210 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6355 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R Z3096 u44 44),(R Z7009 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4248 u20 20) u84 84),Z7794,(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5359 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6604,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z7117,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4680 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1935 38),Z5886,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2632 113),Z6751,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7228,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z7504 u88 88),(R Z164 u20 20)⟩,⟨(R u94 Z1107 94),(R Z5054 u120 120),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2142,Z6168,Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R Z6907 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4054 u20 20) u84 84),Z7644,(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1393 u95 95),(R (R Z5251 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2327,(R Z6400 u88 88),Z2327,Z2327⟩,⟨(R u108 Z3116 108),Z7038,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z593,Z4340,Z7828,Z593⟩,⟨Z1785,(R (R Z5412 u112 112) u120 120),Z1785,Z1785⟩,⟨(R u113 Z2525 113),Z6652,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7150,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4733,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2007,Z6004,Z2007,Z2007⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6793 u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3531,Z7263,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z7292,(R u65 Z28 65)⟩,⟨Z864,(R Z4789 u100 100),Z864,Z864⟩,⟨Z2038,(R Z6051 u70 70),Z2038,Z2038⟩,⟨(R u38 Z2761 38),Z6822,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R Z7545 u88 88),(R u65 Z238 65)⟩,⟨Z1192,Z5086,Z1192,Z1192⟩,⟨Z2172,Z6223,Z2172,Z2172⟩,⟨Z3008,(R (R Z6946 u70 70) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u26 Z462 26),Z4140,Z7734,(R u26 Z462 26)⟩,⟨(R u94 Z1482 94),(R (R (R Z5294 u20 20) u84 84) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u38 Z2357 38),Z6535,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3194,Z7081,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R Z4500 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R (R Z5775 u100 100) u112 112),Z1834,Z1834⟩,⟨(R u49 Z2545 49),(R Z6716 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,Z7189,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R Z7408 u88 88),(R u1 Z45 1)⟩,⟨Z1023,(R Z4885 u112 112),Z1023,Z1023⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z6091 u70 70),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z2846 127),Z6866,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,Z7575,(R u15 Z315 15)⟩,⟨Z1287,(R (R Z5195 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u108 Z2217 108),Z6284,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3057 127),(R Z6980 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4208 u20 20) u84 84),Z7757,(R Z508 u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5311 u20 20) u84 84) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6575,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u94 Z3219 94),Z7103,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4638 u120 120),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1922 u102 102),(R (R Z5847 u112 112) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2577 113),Z6738,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3437,(R Z7213 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,Z7486,(R u65 Z118 65)⟩,⟨Z1076,(R (R Z4935 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2113,Z6136,Z2113,Z2113⟩,⟨Z2880,(R Z6893 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z360,Z4018,Z7611,Z360⟩,⟨Z1366,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1366,Z1366⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6367 u88 88),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3101,(R Z7018 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),Z4268,Z7800,(R u79 Z557 79)⟩,⟨(R u38 Z1729 38),(R (R Z5378 u100 100) u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2477 u44 44),Z6620,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),Z7134,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4693 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1939 38),(R Z5956 u70 70),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2636 113),Z6756,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,Z7235,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z178,Z3769,(R Z7511 u88 88),Z178⟩,⟨(R (R Z1125 u70 70) u88 88),(R (R Z5061 u20 20) u84 84),(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨Z2146,(R Z6179 u88 88),Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R Z6911 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4064,Z7649,(R (R Z405 u70 70) u88 88)⟩,⟨Z1404,(R (R (R Z5255 u20 20) u84 84) u120 120),Z1404,Z1404⟩,⟨Z2331,Z6423,Z2331,Z2331⟩,⟨(R u63 Z3127 63),Z7043,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4360 u120 120),Z7832,(R u108 Z601 108)⟩,⟨Z1789,Z5417,Z1789,Z1789⟩,⟨(R u113 Z2529 113),Z6667,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z7155,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4749,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,Z6016,Z2016,Z2016⟩,⟨(R u49 Z2701 49),(R Z6798 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3547,Z7268,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7274,(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R (R Z4771 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2027,Z6028,Z2027,Z2027⟩,⟨(R u113 Z2727 113),(R Z6805 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3794,(R Z7527 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨Z1167,(R (R Z5068 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z2157 u44 44),Z6196,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2977,(R Z6922 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),Z4098,Z7663,(R u65 Z434 65)⟩,⟨(R u96 Z1439 96),(R (R (R (R Z5273 u20 20) u84 84) u100 100) u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2344,Z6455,Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z7049,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4440,Z7850,(R u108 Z607 108)⟩,⟨(R Z1814 u100 100),(R Z5650 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2534 113),Z6695,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7167,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7354,(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z4796 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z2043 38),(R Z6064 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2775,Z6828,Z2775,Z2775⟩⟩,⟨⟨(R u38 Z256 38),Z3863,(R Z7551 u88 88),(R u38 Z256 38)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5153 u100 100) u112 112),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u108 Z2177 108),Z6236,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3016 u90 90),(R (R Z6955 u70 70) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z478 26),Z4172,Z7742,(R u26 Z478 26)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R (R Z5300 u20 20) u84 84) u120 120),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u38 Z2362 38),Z6544,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3203 u30 30),(R Z7087 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4561 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,(R (R Z5785 u100 100) u112 112),Z1871,Z1871⟩,⟨(R u49 Z2550 49),(R Z6724 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,Z7199,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7444,(R u65 Z70 65)⟩,⟨Z1048,Z4905,Z1048,Z1048⟩,⟨Z2084,(R Z6100 u70 70),Z2084,Z2084⟩,⟨(R Z2855 u120 120),Z6880,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,Z7591,(R u79 Z334 79)⟩,⟨(R u26 Z1297 26),(R (R Z5202 u20 20) u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2229,Z6311,Z2229,Z2229⟩,⟨Z3073,(R Z6997 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4228 u20 20) u84 84),Z7766,(R u15 Z518 15)⟩,⟨Z1659,Z5345,Z1659,Z1659⟩,⟨(R (R Z2400 u102 102) u112 112),Z6588,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3224,Z7109,Z3224,Z3224⟩⟩,⟨⟨Z710,(R Z4657 u112 112),Z710,Z710⟩,⟨(R u38 Z1928 38),(R Z5859 u112 112),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2597 49),Z6744,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,Z7219,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R Z7494 u88 88),(R u65 Z130 65)⟩,⟨Z1083,(R Z4988 u120 120),Z1083,Z1083⟩,⟨Z2130,Z6144,Z2130,Z2130⟩,⟨Z2912,(R Z6899 u70 70),Z2912,Z2912⟩⟩,⟨⟨Z374,(R Z4034 u112 112),Z7620,Z374⟩,⟨Z1376,(R (R Z5241 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2312,(R Z6380 u88 88),Z2312,Z2312⟩,⟨(R u108 Z3109 108),(R Z7026 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z579,(R Z4303 u120 120),Z7813,Z579⟩,⟨(R (R Z1760 u100 100) u102 102),Z5402,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2512 49),Z6639,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3257 127),Z7141,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4712 u112 112) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1944 38),(R Z5976 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2669 u20 20),Z6763,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3501,Z7250,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7281,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4777 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2031 38),(R Z6036 u70 70),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2738 113),Z6812,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R Z7532 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5072 u20 20) u84 84),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2165 108),Z6204,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2986,(R (R Z6932 u70 70) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u120 120),Z7672,(R u65 Z446 65)⟩,⟨(R Z1469 u30 30),(R (R Z5285 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2349,Z6463,Z2349,Z2349⟩,⟨(R u127 Z3162 127),(R Z7054 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,(R Z4460 u120 120),Z612,Z612⟩,⟨Z1821,(R Z5703 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2538 113),Z6703,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7171,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,Z7376,(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4836,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2047,(R Z6072 u70 70),Z2047,Z2047⟩,⟨(R (R Z2803 u102 102) u120 120),Z6846,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z262 38),Z3873,(R Z7563 u88 88),(R u38 Z262 38)⟩,⟨(R u26 Z1241 26),(R Z5174 u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2181,Z6255,Z2181,Z2181⟩,⟨(R u63 Z3025 63),(R Z6959 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z492,Z4188,Z7748,Z492⟩,⟨(R u94 Z1536 94),(R (R (R Z5304 u20 20) u84 84) u120 120),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u38 Z2366 38),Z6556,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u94 Z3212 94),(R Z7092 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z671,(R (R Z4580 u100 100) u120 120),Z671,Z671⟩,⟨Z1886,(R Z5824 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2570 113),(R Z6730 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,(R Z7203 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,Z7459,(R u1 Z90 1)⟩,⟨Z1057,(R (R Z4925 u20 20) u84 84),Z1057,Z1057⟩,⟨Z2104,Z6112,Z2104,Z2104⟩,⟨Z2866,(R Z6884 u70 70),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z343 79),Z3980,Z7597,(R u79 Z343 79)⟩,⟨(R u26 Z1304 26),(R (R Z5206 u20 20) u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2278 108),Z6344,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3093,(R Z7006 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4242 u20 20) u84 84) u120 120),Z7779,(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6599,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7114,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4668,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1932 38),(R Z5867 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2622 113),Z6748,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,Z7224,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7500 u88 88),Z159⟩,⟨Z1092,Z5029,Z1092,Z1092⟩,⟨Z2135,Z6156,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R Z6903 u70 70) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z379,Z4044,Z7631,Z379⟩,⟨(R Z1389 u95 95),(R (R Z5246 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2318,(R Z6395 u88 88),Z2318,Z2318⟩,⟨(R u108 Z3113 108),(R Z7035 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4320,Z7821,(R Z589 u44 44)⟩,⟨Z1765,(R Z5409 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2517 49),Z6647,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3264,Z7145,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),(R Z4724 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,Z5992,Z2002,Z2002⟩,⟨(R (R Z2694 u100 100) u120 120),Z6790,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3521,Z7257,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7289,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4783 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2035,(R Z6044 u70 70),Z2035,Z2035⟩,⟨(R u113 Z2745 113),Z6819,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7542 u88 88),(R u65 Z232 65)⟩,⟨(R Z1181 u95 95),Z5081,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2169,Z6212,Z2169,Z2169⟩,⟨Z3002,(R Z6943 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4124 u20 20) u84 84),Z7686,(R u65 Z452 65)⟩,⟨(R u94 Z1479 94),(R (R Z5291 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u38 Z2353 38),Z6480,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3177,Z7069,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z633 15),Z4488,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1828,(R (R Z5770 u100 100) u112 112),Z1828,Z1828⟩,⟨(R u49 Z2542 49),Z6712,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,Z7185,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7396,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z4865 u100 100) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2055,(R Z6080 u70 70),Z2055,Z2055⟩,⟨(R u63 Z2814 63),Z6854,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3877,Z7568,Z300⟩,⟨(R Z1283 u90 90),(R Z5188 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2203,Z6268,Z2203,Z2203⟩,⟨(R u127 Z3050 127),(R Z6972 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z503,(R (R Z4202 u20 20) u84 84),Z7753,Z503⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R (R Z5308 u20 20) u84 84) u112 112),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2381,Z6567,Z2381,Z2381⟩,⟨(R u94 Z3216 94),Z7098,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4632,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1918 u102 102),(R Z5835 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2574 113),(R Z6734 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3433,(R Z7208 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7471,(R u65 Z115 65)⟩,⟨Z1072,(R (R Z4932 u20 20) u84 84),Z1072,Z1072⟩,⟨Z2109,Z6124,Z2109,Z2109⟩,⟨Z2875,(R Z6889 u70 70),Z2875,Z2875⟩⟩,⟨⟨Z353,Z4000,Z7606,Z353⟩,⟨Z1362,(R (R (R Z5212 u20 20) u84 84) u100 100),Z1362,Z1362⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6356 u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R Z3097 u44 44),(R Z7012 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4250 u20 20) u84 84),Z7795,(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5361,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6615,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z7128,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4684 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1936 38),Z5890,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2633 113),Z6752,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7231,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3764,(R Z7505 u88 88),(R Z165 u20 20)⟩,⟨Z1109,(R (R Z5057 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2143,Z6172,Z2143,Z2143⟩,⟨(R u113 Z2947 113),(R Z6908 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4056 u20 20) u84 84),Z7645,(R Z401 u70 70)⟩,⟨Z1394,(R (R Z5252 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2328,Z6411,Z2328,Z2328⟩,⟨(R u108 Z3117 108),(R Z7039 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4348,Z7829,(R u108 Z595 108)⟩,⟨Z1786,(R Z5413 u112 112),Z1786,Z1786⟩,⟨(R u113 Z2526 113),Z6659,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z7151,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4734 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2009,Z6007,Z2009,Z2009⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z6794 u88 88),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3536,Z7264,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7313 u88 88),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z4791,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2039,(R Z6052 u70 70),Z2039,Z2039⟩,⟨(R u38 Z2767 38),Z6823,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R Z7546 u88 88),(R u65 Z239 65)⟩,⟨Z1198,Z5087,Z1198,Z1198⟩,⟨(R u108 Z2173 108),Z6227,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3012,(R (R Z6947 u70 70) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u26 Z469 26),Z4144,Z7738,(R u26 Z469 26)⟩,⟨(R u94 Z1483 94),(R (R (R Z5295 u20 20) u84 84) u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨Z3198,(R Z7082 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R Z4504 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1837,(R (R Z5779 u100 100) u112 112),Z1837,Z1837⟩,⟨(R u49 Z2546 49),(R (R Z6717 u70 70) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7190,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7409 u88 88),(R u65 Z63 65)⟩,⟨Z1025,(R Z4890 u112 112),Z1025,Z1025⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z6092 u70 70),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u127 Z2847 127),Z6867,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,Z7576,(R u15 Z318 15)⟩,⟨(R u26 Z1290 26),(R (R Z5196 u20 20) u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2218 108),Z6288,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3061 127),(R Z6981 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4214 u20 20) u84 84) u100 100),Z7758,(R Z509 u90 90)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5312 u20 20) u84 84),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6576,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3220,Z7104,Z3220,Z3220⟩⟩,⟨⟨(R u94 Z703 94),(R Z4640 u120 120),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1923,(R Z5848 u112 112),Z1923,Z1923⟩,⟨Z2593,Z6739,Z2593,Z2593⟩,⟨Z3439,(R Z7214 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,Z7487,(R u65 Z126 65)⟩,⟨Z1077,(R (R Z4936 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2115,Z6137,Z2115,Z2115⟩,⟨Z2882,(R Z6894 u70 70),Z2882,Z2882⟩⟩,⟨⟨Z365,Z4020,Z7612,Z365⟩,⟨Z1369,(R (R Z5220 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2295,(R Z6368 u88 88),Z2295,Z2295⟩,⟨(R u108 Z3105 108),(R Z7019 u70 70),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z562,(R Z4276 u100 100),Z7801,Z562⟩,⟨(R u38 Z1730 38),(R Z5393 u112 112),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2478,Z6623,Z2478,Z2478⟩,⟨(R u127 Z3251 127),Z7135,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4696 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1940 38),Z5960,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2645,Z6757,Z2645,Z2645⟩,⟨Z3495,Z7236,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3771,(R Z7522 u88 88),(R Z188 u84 84)⟩,⟨Z1129,(R (R (R Z5063 u20 20) u84 84) u100 100),Z1129,Z1129⟩,⟨Z2153,Z6184,Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R Z6913 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z4072,Z7651,Z406⟩,⟨(R u26 Z1410 26),(R (R Z5256 u20 20) u84 84),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2338,Z6436,Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z7044,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z602,Z4364,Z7838,Z602⟩,⟨Z1791,(R Z5588 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7156,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4751 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2019,Z6019,Z2019,Z2019⟩,⟨(R u49 Z2705 49),(R Z6799 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3563,Z7269,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z7275,(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4772 u20 20) u84 84),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2028,(R Z6031 u70 70),Z2028,Z2028⟩,⟨(R u113 Z2731 113),Z6806,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3799,(R Z7528 u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z1168,(R (R (R Z5069 u20 20) u84 84) u112 112),Z1168,Z1168⟩,⟨(R Z2159 u44 44),Z6199,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2978 26),(R Z6925 u70 70),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4100,Z7666,(R u65 Z437 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R (R Z5274 u20 20) u84 84) u100 100) u120 120),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2345,Z6456,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z7050,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4448,Z7851,(R u108 Z609 108)⟩,⟨(R Z1815 u100 100),(R (R Z5668 u100 100) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2535 113),Z6696,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7168,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7355,Z35⟩,⟨Z917,Z4797,Z917,Z917⟩,⟨(R u38 Z2044 38),(R Z6067 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6839,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z257 38),Z3864,(R Z7556 u88 88),(R u38 Z257 38)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5155 u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u108 Z2178 108),(R Z6240 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3017 u90 90),(R (R Z6956 u70 70) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z481,(R Z4176 u112 112),Z7744,Z481⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5301 u20 20) u84 84),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u38 Z2363 38),Z6547,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3209,(R Z7088 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4572 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1873 38),(R (R Z5787 u100 100) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2551 49),(R Z6727 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,Z7200,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3699,Z7446,(R u65 Z71 65)⟩,⟨Z1051,(R (R Z4921 u20 20) u84 84),Z1051,Z1051⟩,⟨Z2086,Z6103,Z2086,Z2086⟩,⟨Z2860,Z6881,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3886,Z7593,(R u79 Z335 79)⟩,⟨(R u26 Z1298 26),(R (R Z5203 u20 20) u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨Z3082,(R Z6998 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4232 u20 20) u84 84),Z7767,(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5346,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,Z6591,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z7110,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4658 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z1929 38),(R (R Z5863 u112 112) u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2598 49),Z6745,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z7220,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7497 u88 88),Z141⟩,⟨Z1086,(R Z4992 u100 100),Z1086,Z1086⟩,⟨Z2131,Z6147,Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R Z6900 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,(R Z4036 u112 112),Z7627,Z375⟩,⟨Z1381,(R (R (R Z5243 u20 20) u84 84) u112 112),Z1381,Z1381⟩,⟨Z2313,(R Z6387 u88 88),Z2313,Z2313⟩,⟨Z3110,(R Z7032 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z586,Z4306,Z7814,Z586⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5405 u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2514 49),Z6640,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z7142,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4716 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R Z2670 u20 20),Z6778,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3506,Z7254,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7282,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2032 38),(R Z6039 u70 70),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2739 113),Z6814,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,(R Z7536 u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5075,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2166 108),Z6207,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2992,(R Z6936 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4116,Z7677,(R u65 Z447 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5288 u20 20) u84 84) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u38 Z2350 38),Z6467,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3164 127),Z7055,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨Z1822,(R Z5761 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2539 113),Z6704,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7380,(R u1 Z39 1)⟩,⟨Z960,(R Z4861 u100 100),Z960,Z960⟩,⟨Z2048,(R Z6075 u70 70),Z2048,Z2048⟩,⟨(R Z2804 u102 102),Z6847,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z3874,(R Z7564 u88 88),(R u38 Z263 38)⟩,⟨(R u26 Z1242 26),Z5177,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2182,Z6256,Z2182,Z2182⟩,⟨(R u63 Z3037 63),(R Z6968 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,(R (R Z4190 u20 20) u84 84),Z7750,Z496⟩,⟨(R u96 (R u94 Z1540 94) 96),(R (R Z5305 u20 20) u84 84),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2367,Z6559,Z2367,Z2367⟩,⟨(R u94 Z3213 94),(R Z7094 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z689,(R Z4584 u100 100),Z689,Z689⟩,⟨Z1887,(R Z5828 u112 112),Z1887,Z1887⟩,⟨(R u113 Z2571 113),Z6731,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3417,(R Z7205 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7460,(R u1 Z91 1)⟩,⟨Z1063,(R (R (R Z4927 u20 20) u84 84) u100 100),Z1063,Z1063⟩,⟨Z2105,(R Z6115 u88 88),Z2105,Z2105⟩,⟨Z2870,(R Z6886 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3982 u20 20) u84 84),Z7599,(R u79 Z344 79)⟩,⟨(R u26 Z1308 26),(R (R Z5207 u20 20) u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 Z2284 108),Z6347,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3094 u44 44),(R Z7007 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4244 u20 20) u84 84) u120 120),Z7781,(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5351,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6600,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z7115,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4672,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1933 38),(R (R Z5870 u112 112) u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2623 113),Z6749,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,Z7225,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3761,(R Z7502 u88 88),(R Z162 u20 20)⟩,⟨Z1095,Z5037,Z1095,Z1095⟩,⟨Z2136,Z6163,Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R Z6904 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z386,Z4048,Z7632,Z386⟩,⟨(R Z1390 u95 95),(R (R (R Z5248 u20 20) u84 84) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2319,(R Z6396 u88 88),Z2319,Z2319⟩,⟨(R u108 Z3114 108),(R Z7036 u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4324,Z7822,(R Z590 u44 44)⟩,⟨Z1770,Z5410,Z1770,Z1770⟩,⟨(R u49 Z2518 49),Z6648,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z7146,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4728 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2004,Z5995,Z2004,Z2004⟩,⟨(R (R Z2695 u84 84) u120 120),Z6791,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3524,Z7258,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,Z7290,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4786,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2036,(R (R Z6047 u70 70) u88 88),Z2036,Z2036⟩,⟨Z2753,Z6820,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R Z7543 u88 88),(R u65 Z233 65)⟩,⟨Z1185,Z5083,Z1185,Z1185⟩,⟨Z2170,Z6219,Z2170,Z2170⟩,⟨Z3003,(R Z6944 u70 70),Z3003,Z3003⟩⟩,⟨⟨Z455,Z4128,Z7687,Z455⟩,⟨(R u94 Z1480 94),(R (R Z5292 u20 20) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2354,Z6483,Z2354,Z2354⟩,⟨Z3182,Z7079,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1830,(R Z5772 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2543 49),(R Z6713 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7397,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z4879 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R Z6087 u70 70),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u63 Z2815 63),Z6855,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7571,(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R Z5189 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2212 u44 44),Z6272,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6974 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4204 u20 20) u84 84),Z7755,(R Z506 u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5309 u20 20) u84 84) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,Z6568,Z2384,Z2384⟩,⟨Z3217,Z7099,Z3217,Z3217⟩⟩,⟨⟨(R Z695 u30 30),(R Z4634 u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1919 u102 102),(R Z5839 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2575 113),Z6735,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7211 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7472,(R u65 Z116 65)⟩,⟨Z1074,(R (R (R Z4933 u20 20) u84 84) u112 112),Z1074,Z1074⟩,⟨Z2110,Z6131,Z2110,Z2110⟩,⟨Z2877,(R Z6891 u70 70),Z2877,Z2877⟩⟩,⟨⟨Z356,Z4004,Z7608,Z356⟩,⟨Z1363,(R (R Z5215 u20 20) u84 84),Z1363,Z1363⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6363 u88 88),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3099,(R Z7014 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4252 u20 20) u84 84),Z7796,(R u79 Z555 79)⟩,⟨Z1712,(R Z5374 u100 100),Z1712,Z1712⟩,⟨(R Z2475 u44 44),Z6616,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3248 127),Z7129,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4688,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1937 38),Z5918,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2634 113),Z6754,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,Z7232,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3765,(R Z7509 u88 88),(R Z167 u20 20)⟩,⟨(R u94 Z1111 94),(R (R Z5058 u20 20) u84 84),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2144,Z6175,Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z6909 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4058,Z7646,(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1397 26),(R (R Z5253 u20 20) u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨Z3119,Z7040,Z3119,Z3119⟩⟩,⟨⟨Z599,Z4352,Z7830,Z599⟩,⟨Z1787,(R Z5414 u112 112),Z1787,Z1787⟩,⟨(R u113 Z2527 113),Z6660,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z7152,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4735,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2010,Z6008,Z2010,Z2010⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z6796 u88 88),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3545,Z7265,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7319 u88 88),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4792,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2040,(R Z6055 u70 70),Z2040,Z2040⟩,⟨Z2768,Z6825,Z2768,Z2768⟩⟩,⟨⟨(R Z244 u70 70),Z3858,(R Z7548 u88 88),(R Z244 u70 70)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5117 u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 Z2174 108),Z6228,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3013 u90 90),(R (R Z6949 u70 70) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u26 Z471 26),Z4160,Z7739,(R u26 Z471 26)⟩,⟨Z1490,(R (R Z5296 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u38 Z2359 38),Z6539,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3199 u30 30),(R Z7083 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),Z4508,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1839 u44 44),(R (R Z5780 u100 100) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2547 49),(R Z6719 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z7192,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R Z7410 u88 88),(R u65 Z64 65)⟩,⟨Z1037,(R Z4895 u120 120),Z1037,Z1037⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6095 u70 70),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u127 Z2849 127),Z6868,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,Z7588,(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2219 108),Z6291,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3062 127),(R Z6992 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4216 u20 20) u84 84) u100 100),Z7763,(R Z510 u90 90)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5323 u112 112),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R Z2397 u112 112),Z6579,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u94 Z3221 94),Z7105,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨(R u38 Z1925 38),(R Z5849 u112 112),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2594,Z6740,Z2594,Z2594⟩,⟨Z3451,Z7215,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7488,(R u65 Z127 65)⟩,⟨Z1079,Z4945,Z1079,Z1079⟩,⟨Z2116,Z6139,Z2116,Z2116⟩,⟨Z2883,(R Z6895 u70 70),Z2883,Z2883⟩⟩,⟨⟨Z366,Z4024,Z7614,Z366⟩,⟨Z1370,(R (R Z5221 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2300,(R Z6375 u88 88),Z2300,Z2300⟩,⟨Z3106,(R Z7020 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z565,Z4286,Z7802,Z565⟩,⟨Z1736,(R Z5394 u120 120),Z1736,Z1736⟩,⟨(R Z2479 u44 44),Z6627,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3253 127),Z7136,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4700 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1941 38),Z5964,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2647,Z6760,Z2647,Z2647⟩,⟨Z3496,Z7237,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3773,(R Z7523 u88 88),(R Z189 u100 100)⟩,⟨Z1130,(R (R Z5065 u20 20) u84 84),Z1130,Z1130⟩,⟨Z2154,Z6187,Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R Z6914 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4076,Z7653,(R u1 Z414 1)⟩,⟨(R u96 Z1426 96),(R (R Z5257 u20 20) u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2339,Z6444,Z2339,Z2339⟩,⟨(R u63 Z3137 63),Z7045,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4368,Z7839,(R u108 Z604 108)⟩,⟨Z1808,(R (R Z5613 u100 100) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2531 113),Z6671,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7157,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z785 79),(R Z4758 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2022,Z6023,Z2022,Z2022⟩,⟨(R u49 Z2706 49),(R Z6802 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3569,Z7270,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33643 ok33643)
