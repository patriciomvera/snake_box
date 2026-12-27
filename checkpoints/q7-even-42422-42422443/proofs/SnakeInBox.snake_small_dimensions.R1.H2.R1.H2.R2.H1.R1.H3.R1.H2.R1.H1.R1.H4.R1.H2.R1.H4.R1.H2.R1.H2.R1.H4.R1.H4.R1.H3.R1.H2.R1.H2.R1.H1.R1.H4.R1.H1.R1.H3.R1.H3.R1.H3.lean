import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 1098953083654569992) (lf 57349)) (node (lf 1368103) (lf 8855220860888101011472) (lf 7231970447087142141994) (lf 1368103)) (node (lf 139100905906333) (lf 8855364992568851546158) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772246187) (lf 1004410480183771174) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3449251) (lf 936857579513495564) (lf 1138699)) (node (lf 129205167055019) (lf 8043555121041219354652) (lf 7453367412465659838520) (lf 129205167055019)) (node (lf 15772246155) (lf 102261024358458) (lf 15772246155) (lf 15772246155)) (node (lf 13724936103172250681444) (lf 882810542942093372) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182836931262867980292) (lf 878297596391964716) (lf 846758100785922068) (lf 10182836931262867980292)) (node (lf 7583834157) (lf 783718699910938664) (lf 891820485338775620) (lf 7583834157)) (node (lf 14161584277) (lf 860278797419986952) (lf 14161584277) (lf 14161584277)) (node (lf 9445872513900345000124) (lf 1098992666073096272) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186389) (lf 8053588003) (lf 7674728330355460833316) (lf 103914386186389)) (node (lf 7010591510958326464662) (lf 94566053478444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 134148203995148) (lf 876647) (lf 876647)) (node (lf 3227925) (lf 6936723444023752441864) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3227987) (lf 882795691481792524) (lf 1335435)) (node (lf 6715398561535624495238) (lf 8855256889685120040976) (lf 909820590197129258) (lf 6715398561535624495238)) (node (lf 565315) (lf 100062001020980) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 882810541734133802) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605194) (lf 13086654499) (lf 120953527566348) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 85768349843484) (lf 9002920936257845018680) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 131948912230464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 135805928259766) (lf 945863686705791044) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 936830093333495828) (lf 5838921751)) (node (lf 92487031319405306755432466) (lf 8855256902879259574312) (lf 9002920943954426413126) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 936823495659749384) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 1098999263142862940) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 119859854442586) (lf 945846088681275428) (lf 1319063)) (node (lf 12416639145) (lf 94564442964012) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 7231925392399170682888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 93465468026892) (lf 11074084997)) (node (lf 3825541157) (lf 927820694518611984) (lf 846774593460338738) (lf 3825541157)) (node (lf 5302181895) (lf 113257751363636) (lf 5302181895) (lf 5302181895)) (node (lf 7584194665) (lf 1004410480989077554) (lf 7584194665) (lf 7584194665))) (node (node (lf 7600842263877932630150) (lf 89619862126608) (lf 6936723450620822208532) (lf 7600842263877932630150)) (node (lf 103365704237220) (lf 1134992876326354972) (lf 7674728343549600366652) (lf 103365704237220)) (node (lf 5436465169) (lf 1080977167783559246) (lf 5436465169) (lf 5436465169)) (node (lf 8389615675) (lf 1004418178912763974) (lf 8389615675) (lf 8389615675))) (node (node (lf 1515669) (lf 113262784528436) (lf 9002758795676143108132) (lf 1515669)) (node (lf 64325524299827) (lf 927833887987056680) (lf 990906274479308880) (lf 64325524299827)) (node (lf 68725718605853) (lf 122605478772748) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 891787497707765768) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346525) (lf 8855139796094808195088) (lf 828753598149492774) (lf 4362346525)) (node (lf 138001394393243) (lf 1080958476622889004) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369543845) (lf 1004393987374891044) (lf 15369543845) (lf 15369543845)) (node (lf 3309873) (lf 7231970428395444469768) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 101162317971468) (lf 13355901063)) (node (lf 101166412513444) (lf 1134986279257047056) (lf 9002947954557074407474) (lf 101166412513444)) (node (lf 7046995977) (lf 981884780365217846) (lf 7046995977) (lf 7046995977)) (node (lf 16577896691) (lf 1099000916571226162) (lf 16577896691) (lf 16577896691))) (node (node (lf 114359947894926) (lf 783718705078321192) (lf 6936804515414115024916) (lf 114359947894926)) (node (lf 1071961176664227982) (lf 6420241649148895789096) (lf 8117504244514963456060) (lf 1071961176664227982)) (node (lf 12470512453668972421186) (lf 9298239996915272777818) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329366109) (lf 1004423676739420234) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 7231952429390097743908) (lf 12550627475)) (node (lf 1499191) (lf 6715398563727063498796) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 122608834625548) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 666607518889443336) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 6715389541134645952528) (lf 936839988938145830) (lf 1351717)) (node (lf 33539064438813) (lf 819750797746552878) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642281) (lf 990882084351082532) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 8117459179931387346952) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 828743699054886924) (lf 548869)) (node (lf 88859811120685952419553314) (lf 837748699420852240) (lf 846770195682263082) (lf 88859811120685952419553314)) (node (lf 1135011022429847708) (lf 95665565384750) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 68727060930605) (lf 1004418176765280294) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3219847) (lf 1098987168514752524) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 9297933718055750565916) (lf 882806689282687032) (lf 8633913990596238000266)) (node (lf 14832722117) (lf 1080966172667199546) (lf 14832722117) (lf 14832722117)) (node (lf 13724936103172250566708) (lf 990895278490615868) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931262867980292) (lf 837764099630121004) (lf 7674728321559367811092) (lf 10182836931262867980292)) (node (lf 7583637521) (lf 9297942731852075089960) (lf 909834884116725828) (lf 7583637521)) (node (lf 1810581) (lf 1004400582565707784) (lf 1810581) (lf 1810581)) (node (lf 1056891) (lf 115461539561554) (lf 1056891) (lf 1056891))) (node (node (lf 846764701413228692) (lf 138549404860480) (lf 9002893903664964468772) (lf 846764701413228692)) (node (lf 9076653868811560468630) (lf 7600878308063751618604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 860278798225293332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8117315064743311228936) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3424599) (lf 90166933094412) (lf 1089541)) (node (lf 8486322024707295297670) (lf 837748701971038224) (lf 945849387216158762) (lf 8486322024707295297670)) (node (lf 1614019) (lf 102258876825652) (lf 1614019) (lf 1614019)) (node (lf 16175194319) (lf 1004411579963850794) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 878296495001272336) (lf 134148204101644) (lf 3154255887)) (node (lf 4094009357) (lf 819740898383806492) (lf 9002947957855609290808) (lf 4094009357)) (node (lf 131405666967751) (lf 1080983764853276736) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926621122665) (lf 107764958167108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 107214061355054) (lf 990873288862040084) (lf 12282159251)) (node (lf 133603213598867) (lf 7600896320263237877800) (lf 945864780378947654) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 1004423672310235144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 134153237332072) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 138551552344160) (lf 90167202086948) (lf 1269911)) (node (lf 67624059232307) (lf 927836087681400876) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315726437) (lf 1004418175557320724) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 801715507710803976) (lf 3424553) (lf 3424553)))) (node (node (node (lf 882795696851320965) (lf 3162467) (lf 882803388063301644) (lf 882795696851320965)) (node (lf 57728185999397) (lf 981863889644470288) (lf 7674728338052042227762) (lf 57728185999397)) (node (lf 113263053914246) (lf 119853210615860) (lf 113263053914246) (lf 113263053914246)) (node (lf 111225898279995991999184976) (lf 936853737799548978) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140957193) (lf 107212048367632) (lf 6789167512429386874900) (lf 1140957193)) (node (lf 3154468879) (lf 981870486714236956) (lf 9002893916859104002108) (lf 3154468879)) (node (lf 7584096337) (lf 9298239990318203011150) (lf 7584096337) (lf 7584096337)) (node (lf 8255135803) (lf 108858631249990) (lf 8255135803) (lf 8255135803))) (node (node (lf 1515657) (lf 131948911951907) (lf 765702103586127908) (lf 1515657)) (node (lf 33538930286629) (lf 92365419888680) (lf 1098992666073202768) (lf 33538930286629)) (node (lf 1567320846287716380) (lf 122606686879756) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8657969217) (lf 74774038544392) (lf 8657969217) (lf 8657969217))) (node (node (lf 6510092321) (lf 6420223621556246741008) (lf 8117414160427787976742) (lf 6510092321)) (node (lf 9224227824150620029098) (lf 837765192095268910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 860288694903832612) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 7748479262460251439112) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1140924423) (lf 3285391) (lf 909830483788398604) (lf 1140924423)) (node (lf 1400875) (lf 6715371533333206204444) (lf 97863783481394) (lf 1400875)) (node (lf 1477237857751449608) (lf 1135007169977516086) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16577880275) (lf 882806688410271800) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 92364748423203) (lf 7674674278363839266836) (lf 3422724115)) (node (lf 3154485265) (lf 774711499179786280) (lf 8117513251714218213436) (lf 3154485265)) (node (lf 16309248211) (lf 138546787582048) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672658419804) (lf 111057922941002) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 1080966176089964602) (lf 8117396144929766834212) (lf 14698373275)) (node (lf 65424767508519) (lf 783720898934194220) (lf 65424767508519) (lf 65424767508519)) (node (lf 778319) (lf 122609505796108) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 6567779555349635563528) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 774698307187736592) (lf 91266713714726) (lf 88255274378863047984037892)) (node (lf 35738221977629) (lf 837765194645454894) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 105014367191076) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 8117477194329896861704) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 81370839941132) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 981863889644191760) (lf 882798992432857130) (lf 100617059377319)) (node (lf 516155) (lf 1080959575597514798) (lf 516155) (lf 516155)) (node (lf 13429788193594314407980) (lf 105014501376038) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624369291) (lf 3441021) (lf 945870276460675084) (lf 13624369291)) (node (lf 4094009387) (lf 783712103512260636) (lf 891813888269008952) (lf 4094009387)) (node (lf 14765654218) (lf 113255469662272) (lf 14765654218) (lf 14765654218)) (node (lf 8121147507) (lf 891820491177246788) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312403) (lf 1080958476085461027) (lf 7453376399873705295892) (lf 10537312403)) (node (lf 11216124825265393434640) (lf 92365419610152) (lf 945863681135755332) (lf 11216124825265393434640)) (node (lf 16443482309) (lf 882810539452432392) (lf 16443482309) (lf 16443482309)) (node (lf 1007727) (lf 1098993765584724050) (lf 1007727) (lf 1007727))) (node (node (lf 990895282651873428) (lf 113262784675918) (lf 891802893421166628) (lf 990895282651873428)) (node (lf 66524279136309) (lf 837764092986343468) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 6789167505832317108232) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 846767993437601804) (lf 4630585349)) (node (lf 22542605918217) (lf 927820693310537744) (lf 1098971775352274986) (lf 22542605918217)) (node (lf 1613893) (lf 113254932676660) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 105014769811498) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 107212047810576) (lf 7231862348601457147924) (lf 9731956871)) (node (lf 59927477723173) (lf 8855274910680699322396) (lf 990893080071340088) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 8053850176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955258445950943288) (lf 107759388057668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237141) (lf 107214061633582) (lf 1098959680724336660) (lf 1237141)) (node (lf 1089973376418857106) (lf 837761897721184296) (lf 108858899759174) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 105012488142856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 134148204101727) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 6198808649475800924176) (lf 765703203097755686) (lf 1237135)) (node (lf 94905178124558541550665770) (lf 1080958476085805100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 105013293416468) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 7305739390291907379208) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 846777889042399244) (lf 4765048839)) (node (lf 7046766601) (lf 981863890047156240) (lf 9002893911361545863218) (lf 7046766601)) (node (lf 5436399685) (lf 8053850164) (lf 5436399685) (lf 5436399685)) (node (lf 140753663541456) (lf 1004423675128807474) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 2214731785) (lf 107212853116956) (lf 6789203541226405904404) (lf 2214731785)) (node (lf 91277957943849737030778894) (lf 8855419025868775440412) (lf 891816087292264508) (lf 91277957943849737030778894)) (node (lf 12396716473473078771728) (lf 131948912312406) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980598971) (lf 122608834936902) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378251) (lf 10939727924) (lf 7231925407792333471780) (lf 1946378251)) (node (lf 64325255864357) (lf 981877085797302312) (lf 120953527664732) (lf 64325255864357)) (node (lf 14832853149) (lf 122607492284428) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 6567707497755597504520) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 7600815242275805528080) (lf 7305793449980110340134) (lf 303139)) (node (lf 1548349) (lf 95663954493486) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 882795693293994020) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 9002857859474782650376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907719) (lf 3506545) (lf 103361072824332) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 756690505747988508) (lf 7305757431078695960632) (lf 90068884478223274941366282)) (node (lf 12175328519692063694914) (lf 1080963973644025910) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 1004417078461595704) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 107213658783784) (lf 828743702544842772) (lf 12013707411)) (node (lf 7583686697) (lf 774711501327269928) (lf 990895279094595644) (lf 7583686697)) (node (lf 1089990970752647314) (lf 14966128703) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105067245789) (lf 945870277333106768) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537319477261) (lf 13086933056) (lf 7231970443788607258660) (lf 33537319477261)) (node (lf 93696104730989123407855638) (lf 9297942734051098345516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12986944728738600452128) (lf 122610311200780) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195149) (lf 7305649318299359805448) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 783705503489703952) (lf 9002812842170206535722) (lf 125905692598437)) (node (lf 68723839311901) (lf 927837185984954414) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 860280998456541222) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 936823496532164616) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 765702099425329164) (lf 1597573)) (node (lf 127005875314855) (lf 1134986279256490000) (lf 891806191687614506) (lf 127005875314855)) (node (lf 1564855) (lf 9298239972726016966702) (lf 1564855) (lf 1564855)) (node (lf 7584211047) (lf 1098983323579875366) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3441023) (lf 1098992666072973324) (lf 15944059559941)) (node (lf 24741897609229) (lf 837755296490618908) (lf 7748542339243313807416) (lf 24741897609229)) (node (lf 61028197556295) (lf 113257751363648) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798647) (lf 909834883244310596) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 94568939716652) (lf 9002902902068126203924) (lf 10537312389)) (node (lf 30240126951443) (lf 6863008542915004121128) (lf 1098986069003403332) (lf 30240126951443)) (node (lf 1098999269451923604) (lf 1004411577682149384) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2105591) (lf 120959097733212) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 10939531350) (lf 9002920925262728740900) (lf 221207)) (node (lf 35737953542185) (lf 9297996777246626889772) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 882810540257738772) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 765686710423339016) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 91266713174028) (lf 2483200005)) (node (lf 7046766631) (lf 1080943082922835984) (lf 828760195219259442) (lf 7046766631)) (node (lf 15369543813) (lf 131948912050228) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 1099000916034355242) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 107212047908880) (lf 8117306064141126238228) (lf 13892706443)) (node (lf 103365704237220) (lf 981870486714056732) (lf 1098979471933636664) (lf 103365704237220)) (node (lf 8781650092016033906830) (lf 138546787582016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710125199416) (lf 1099000917779185732) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805747849) (lf 4295393315) (lf 7453232293481722200100) (lf 10805747849)) (node (lf 31339638579221) (lf 92365419708456) (lf 111057923014730) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 1098953083654496264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 747672307484426248) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 6715317483540607893520) (lf 7231952430489609371686) (lf 1826959)) (node (lf 103916399648939) (lf 9298140892434703007788) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 122605479493652) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 8117396129536604045320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 936849882931986444) (lf 13355786375)) (node (lf 92919941079177) (lf 79172891050000) (lf 909824988512075826) (lf 92919941079177)) (node (lf 5436399625) (lf 138546787582004) (lf 5436399625) (lf 5436399625)) (node (lf 7852679251) (lf 122607492759602) (lf 7852679251) (lf 7852679251))) (node (node (lf 114909770817673) (lf 981891931620196380) (lf 7674647256766074994708) (lf 114909770817673)) (node (lf 131403384938639) (lf 1134992876326617116) (lf 909830485801779260) (lf 131403384938639)) (node (lf 16174948497) (lf 1135039055815114838) (lf 16174948497) (lf 16174948497)) (node (lf 16846250171) (lf 936859779543466058) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 100066497396790) (lf 801730900605157412) (lf 10537361555)) (node (lf 64325524299797) (lf 1080956277599633448) (lf 64325524299797) (lf 64325524299797)) (node (lf 2072797) (lf 107764957872140) (lf 2072797) (lf 2072797)) (node (lf 3227907) (lf 7305577260705321746440) (lf 3227907) (lf 3227907))) (node (node (lf 1351843) (lf 756683910288834576) (lf 8117459196424061763622) (lf 1351843)) (node (lf 68723839311931) (lf 6863008546213539004462) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108016365720617126) (lf 909832139095752740) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522871) (lf 882780300735184904) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 936856480001851404) (lf 92918464454789)) (node (lf 129204361732267) (lf 6420241642551826022428) (lf 846777891995222072) (lf 129204361732267)) (node (lf 14698537163) (lf 1135007169977974838) (lf 14698537163) (lf 14698537163)) (node (lf 66528306159669) (lf 105015709368376) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161240211) (lf 92369916461096) (lf 7453331363877431509012) (lf 14161240211)) (node (lf 4362444841) (lf 783718697629237288) (lf 1098981670956892220) (lf 4362444841)) (node (lf 1728661) (lf 860268901815189512) (lf 1728661) (lf 1728661)) (node (lf 141304224522429) (lf 114356189388880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569869) (lf 6442999872) (lf 846766896878944292) (lf 51131384569869)) (node (lf 101717107957911) (lf 94563771777068) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 12818677772) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 9002749773083725561864) (lf 3326221) (lf 3326221))) (node (node (lf 1026915284316102818) (lf 7600842263873569800208) (lf 7674674290458467172394) (lf 1026915284316102818)) (node (lf 68723570745373) (lf 1080959575597252654) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943819) (lf 1004403883113906214) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 990866691792273416) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 1098953083654602760) (lf 90117)) (node (lf 30239724216359) (lf 783705508053106704) (lf 7453331375972059414570) (lf 30239724216359)) (node (lf 103916332482716) (lf 927837188803641390) (lf 103916332482716) (lf 103916332482716)) (node (lf 1126030764498567338) (lf 1004411579695415334) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1006739467) (lf 3506553) (lf 990900775847247884) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 774704904257503260) (lf 7674728341350577111096) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 1080966172667019322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681396) (lf 882808887433527356) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1243008891726479364) (lf 94568939159596) (lf 846758101054357524) (lf 1243008891726479364)) (node (lf 7583670289) (lf 783718700582027304) (lf 891820485607211076) (lf 7583670289)) (node (lf 16443400341) (lf 1004393985495842824) (lf 16443400341) (lf 16443400341)) (node (lf 1153060609606779068) (lf 1099000918584492112) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730843) (lf 10939727936) (lf 8117450188125295378468) (lf 121508719730843)) (node (lf 9076653869361651925158) (lf 1135001672419278892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 134155384815628) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 7231871349203642138632) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3277139) (lf 891802890870751244) (lf 1597579)) (node (lf 8486322024707362447522) (lf 819734305072136208) (lf 8117504234619358806058) (lf 8486322024707362447522)) (node (lf 581699) (lf 1080963973643681844) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997285959254020) (lf 878287698908119056) (lf 1098999263142838284) (lf 9887652997285959254020)) (node (lf 4094009381) (lf 1080949679992504348) (lf 8117504242315940200504) (lf 4094009381)) (node (lf 114912858300615) (lf 8053768256) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440393833) (lf 1004418178778546244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237139) (lf 878304193596047406) (lf 936830093601931284) (lf 1237139)) (node (lf 102816619585683) (lf 819747499211669544) (lf 936857581124190278) (lf 102816619585683)) (node (lf 51133398278219) (lf 1004417075240370184) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 1099000919389798492) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 131952334995552) (lf 990882084955062308) (lf 1319055)) (node (lf 12416630952) (lf 1080958476085624876) (lf 12416630952) (lf 12416630952)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 7305712368694143107080) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 93465736462348) (lf 13221568645)) (node (lf 2751766537) (lf 8855364976076177129488) (lf 846774593728774194) (lf 2751766537)) (node (lf 56630687883271) (lf 119852807929908) (lf 56630687883271) (lf 56630687883271)) (node (lf 8657969261) (lf 891817741525762098) (lf 8657969261) (lf 8657969261))) (node (node (lf 1187857) (lf 107212048171024) (lf 8117315071340380995604) (lf 1187857)) (node (lf 12617883812) (lf 927827290917290012) (lf 8117450201319434911804) (lf 12617883812)) (node (lf 62128917192783) (lf 113257751511118) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332443) (lf 990900776048754758) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416458889) (lf 13086933044) (lf 6936741473815424745508) (lf 12416458889)) (node (lf 29140480991253) (lf 927833888658145320) (lf 9003002014245277368400) (lf 29140480991253)) (node (lf 68725987057693) (lf 105014366601228) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 936823494652559368) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 702640714760290320) (lf 7231970444888118886438) (lf 6509830173)) (node (lf 102816351084699) (lf 9298239971626505338924) (lf 102816351084699) (lf 102816351084699)) (node (lf 134155788124324) (lf 860280998322323492) (lf 134155788124324) (lf 134155788124324)) (node (lf 3326257) (lf 7305757404690416893960) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 1098979471933243404) (lf 13356032135)) (node (lf 92919873962120) (lf 6346436651858344083484) (lf 9002956961756329164850) (lf 92919873962120)) (node (lf 7047094281) (lf 100062001102902) (lf 7047094281) (lf 7047094281)) (node (lf 16846332147) (lf 860290895269298232) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233928) (lf 107213658423336) (lf 7231952420594004721684) (lf 936836693155233928)) (node (lf 8781505959233624260750) (lf 774711498374479912) (lf 936852083566051388) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 1135026961187274842) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329366077) (lf 111063493050442) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 102265520652346) (lf 7305739405685070168100) (lf 14698111123)) (node (lf 31339772796967) (lf 6862972516317008347180) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 111063492804620) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 9002677715489687502856) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 774698305040252944) (lf 936839989206581286) (lf 29140078370853)) (node (lf 68723570860077) (lf 9297978763947629002798) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584161833) (lf 1004423674189283364) (lf 7584161833) (lf 7584161833)) (node (lf 3522875) (lf 891787499989942280) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3244363) (lf 846758097832804364) (lf 90119)) (node (lf 88859811084653856798556166) (lf 79169132593168) (lf 9002857878166480322602) (lf 88859811084653856798556166)) (node (lf 138551150084252) (lf 1135002771931185198) (lf 138551150084252) (lf 138551150084252)) (node (lf 13429788193594314408036) (lf 990896932522786854) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3375485) (lf 936859778536783884) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 783712100559470620) (lf 9002893914660080746552) (lf 8633913991695749628042)) (node (lf 14832771269) (lf 9298140900131284402234) (lf 14832771269) (lf 14832771269)) (node (lf 16980549875) (lf 105015977771068) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243022086335799300) (lf 94568939257900) (lf 882786897804951572) (lf 1243022086335799300)) (node (lf 7583834129) (lf 819747494782468136) (lf 936856481612562500) (lf 7583834129)) (node (lf 2007237) (lf 860288693024784392) (lf 2007237) (lf 2007237)) (node (lf 1056887) (lf 122609640210514) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084564) (lf 138551552344128) (lf 7674737337554715590692) (lf 990879889489084564)) (node (lf 1515577) (lf 819749696624312364) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 747672311913824264) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3473751) (lf 90167201529868) (lf 872488965)) (node (lf 1384489) (lf 8855274904083629555728) (lf 990885383489945642) (lf 1384489)) (node (lf 1630403) (lf 1080966172666970164) (lf 1630403) (lf 1630403)) (node (lf 16175194287) (lf 936853737262678058) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 783715955024183312) (lf 6567779561946705330196) (lf 5301739535)) (node (lf 7315365933) (lf 819740902141902876) (lf 8117513249515194957880) (lf 7315365933)) (node (lf 114912858267791) (lf 119854821228608) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306077753) (lf 107759119622212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 107214061436974) (lf 990873289130475540) (lf 12282159239)) (node (lf 837769598262853778) (lf 837761895439482920) (lf 990900776652734534) (lf 837769598262853778)) (node (lf 121510733373595) (lf 105012488110088) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 134148204068959) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 131954482544752) (lf 1098968476817358884) (lf 1269903)) (node (lf 67623924949035) (lf 8855364991469339918380) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 990896931314827284) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 9002812823478508863496) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3228003) (lf 97863514603532) (lf 1105927)) (node (lf 57727112224777) (lf 79171280355344) (lf 8117450195821876772914) (lf 57727112224777)) (node (lf 1035941177349128326) (lf 1080983764853276724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140753663541456) (lf 1004418177570586674) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 44531361882121) (lf 1135014318145765392) (lf 6936741465019331723284) (lf 44531361882121)) (node (lf 7449468971) (lf 85768350122012) (lf 7453376421863937851452) (lf 7449468971)) (node (lf 6510223377) (lf 119853210615894) (lf 6510223377) (lf 6510223377)) (node (lf 16980599027) (lf 122608834904134) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302433935496) (lf 131948912074804) (lf 765702103854563364) (lf 828750302433935496)) (node (lf 33538930286613) (lf 1080956277062549544) (lf 115455969525842) (lf 33538930286613)) (node (lf 1567320846489067548) (lf 105014769303564) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8657838145) (lf 6051198663690790535176) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319069) (lf 756683905725431824) (lf 846767996390572070) (lf 1319069)) (node (lf 9224227824150620029082) (lf 95661807009838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 1004403882979688484) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 8117414143935113560072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1140924421) (lf 3441009) (lf 936852081955274764) (lf 1140924421)) (node (lf 32438747504683) (lf 6862945485923151052828) (lf 1098976173398753330) (lf 32438747504683)) (node (lf 1477237857751433224) (lf 927841585239539766) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16577880243) (lf 1004410481391730744) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 92369916182568) (lf 7748461254658811691028) (lf 5570207763)) (node (lf 7583686701) (lf 7600833269868454576168) (lf 945859282820808764) (lf 7583686701)) (node (lf 14698569875) (lf 1135039055815180400) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672658288700) (lf 1098989372571549770) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 113262784528448) (lf 828752498369429540) (lf 8043618171440365453450)) (node (lf 30239992635415) (lf 783720899605282860) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 115461539381260) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 6789140484234552836104) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 8855211853688846254096) (lf 1098969576328986662) (lf 88255274414891845003001860)) (node (lf 68723839311925) (lf 8855274920576303972398) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449976939) (lf 122606553235492) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 909801898499457032) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 81371108376588) (lf 1106053)) (node (lf 96218610196615) (lf 79171280076816) (lf 882798992701292586) (lf 96218610196615)) (node (lf 516151) (lf 95665565466670) (lf 516151) (lf 516151)) (node (lf 13429788191944845590572) (lf 122606687420454) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624500363) (lf 3359103) (lf 990906273405468684) (lf 13624500363)) (node (lf 3020251149) (lf 8855220867485170778140) (lf 891813888537444408) (lf 3020251149)) (node (lf 14765605060) (lf 981897974504865856) (lf 14765605060) (lf 14765605060)) (node (lf 8121147495) (lf 891820484734795844) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 1080958479508570156) (lf 7674737328758622568468) (lf 10537312389)) (node (lf 11216124835160998084624) (lf 1080956277062271016) (lf 990899677141106756) (lf 11216124835160998084624)) (node (lf 14832672917) (lf 882780300131205128) (lf 14832672917) (lf 14832672917)) (node (lf 974959) (lf 1099000918718709842) (lf 974959) (lf 974959))) (node (node (lf 990895282853224596) (lf 1080977171206242382) (lf 9002902910864219226148) (lf 990895282853224596)) (node (lf 35737953558569) (lf 837764095133827116) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 860288693830090772) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 6936741458422261956616) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 936839987327189004) (lf 1409392645)) (node (lf 57727112241189) (lf 79170609086480) (lf 6936804531906789441586) (lf 57727112241189)) (node (lf 1459221259480481796) (lf 5771886644) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 122606955855914) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 7305649324896429572116) (lf 11745239183)) (node (lf 59926403915789) (lf 9297996768450533867548) (lf 990893080339775544) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 138546787385408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872528070710259515448) (lf 122608700719172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416376969) (lf 1135014320159031342) (lf 1098959680724369428) (lf 12416376969)) (node (lf 8929061901273685835922) (lf 927833887450071080) (lf 1098987168515031110) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 74774039224328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1827007) (lf 134155384815724) (lf 1827007) (lf 1827007))) (node (node (lf 1564823) (lf 6346382602065745772560) (lf 6936777503711955402790) (lf 1564823)) (node (lf 94905178124558541550665754) (lf 94566053756972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 122605479460884) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 7453313342881852227592) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3457383) (lf 882806686598234124) (lf 9597689991)) (node (lf 57728185999369) (lf 8855419019271705673744) (lf 891810589734125618) (lf 57728185999369)) (node (lf 7047012421) (lf 138546787385396) (lf 7047012421) (lf 7047012421)) (node (lf 140753663541456) (lf 105015306682418) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5435957257) (lf 837759151358033948) (lf 6936777493816350752788) (lf 5435957257)) (node (lf 96218744414351) (lf 981870488727535644) (lf 891816087560699964) (lf 96218744414351)) (node (lf 16174948559) (lf 8053850198) (lf 16174948559) (lf 16174948559)) (node (lf 16846315739) (lf 1098987168514957382) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 8053612596) (lf 7305712384087305895972) (lf 3959660571)) (node (lf 64325255864341) (lf 1080956277062631464) (lf 1098999263142936668) (lf 64325255864341)) (node (lf 16980353243) (lf 105015708942348) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 6789068426640514777096) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 756683908007133200) (lf 7674728331454972461094) (lf 319523)) (node (lf 35738222026805) (lf 1080959575597154350) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781959) (lf 1004410480049553444) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 7305793433487435923464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 103361341259788) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 8855193845887406506012) (lf 7453331383668640809016) (lf 90068884532266470469812234)) (node (lf 12175256455500754599946) (lf 100063611977782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224480056519836713138) (lf 1004418177973239864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 1080956277062172707) (lf 9002839851673342902292) (lf 12013723795)) (node (lf 4362461201) (lf 8855211866882985787432) (lf 990895279363031100) (lf 4362461201)) (node (lf 1810643) (lf 105012487356424) (lf 1810643) (lf 1810643)) (node (lf 139105067245757) (lf 990906273606893648) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 119859854393408) (lf 7305757420083579682852) (lf 33537050976269)) (node (lf 93696104730989123407757334) (lf 819749693805723692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 12818645004) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 7674584199774221926408) (lf 3244301) (lf 3244301))) (node (node (lf 125905424130181) (lf 6715398548333900709904) (lf 7231952432688632627242) (lf 125905424130181)) (node (lf 33538661785629) (lf 95663283503150) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449960523) (lf 860285396503117862) (lf 7449960523) (lf 7449960523)) (node (lf 3178821) (lf 9002947931467330224136) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 801730896981164044) (lf 1138823)) (node (lf 127004935774343) (lf 819734301314039824) (lf 891806191956049962) (lf 127004935774343)) (node (lf 1564847) (lf 1135002771931463726) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3473791) (lf 990907372917112844) (lf 24740957921293)) (node (lf 59926403964965) (lf 85766202359836) (lf 8117477220718175928376) (lf 59926403964965)) (node (lf 43435743043599) (lf 1135020364117164096) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 1004413780731969604) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 107213927415852) (lf 909808495569223700) (lf 1237015)) (node (lf 63225878454323) (lf 819747495453573160) (lf 1098986069003436100) (lf 63225878454323)) (node (lf 12618104422856248672326) (lf 909832137216704520) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105583) (lf 120953527591004) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 13087014998) (lf 936838889426518052) (lf 188431)) (node (lf 66524816023605) (lf 927836086473326636) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990891) (lf 882786897200971796) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 765686710691774472) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 828755793682972684) (lf 4630683653)) (node (lf 31338833174537) (lf 79172890787856) (lf 9002839868166017318962) (lf 31338833174537)) (node (lf 1630279) (lf 8053588020) (lf 1630279) (lf 1630279)) (node (lf 7584211053) (lf 860288695843356722) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222791) (lf 927831143100301328) (lf 738671709728833556) (lf 11745222791)) (node (lf 103365704237220) (lf 85768349941788) (lf 1098979471933669432) (lf 103365704237220)) (node (lf 1712209) (lf 113256140816462) (lf 1712209) (lf 1712209)) (node (lf 8389615731) (lf 909835989198389318) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319061) (lf 10939269172) (lf 7674593222366639472676) (lf 1319061)) (node (lf 64325255864371) (lf 1080956277062369320) (lf 1098989367538286666) (lf 64325255864371)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 828737101985054728) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 702640711002193936) (lf 7305739406784581795878) (lf 8191210140627507527822)) (node (lf 103916399648923) (lf 1080958476085887020) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778560549) (lf 1098983322371915796) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 828737105206640648) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 945857082320945164) (lf 11208351879)) (node (lf 101716168335497) (lf 1134986279256850448) (lf 9002920932959310135346) (lf 101716168335497)) (node (lf 7047012361) (lf 837769590544482358) (lf 7047012361) (lf 7047012361)) (node (lf 7852679219) (lf 1098976173398417458) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 107212853477404) (lf 801722104512135188) (lf 87970662170760)) (node (lf 855780147877691534) (lf 1080949680529866780) (lf 909830486070214716) (lf 855780147877691534)) (node (lf 131955422773392) (lf 1080983764853325914) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846119099) (lf 945866978798223434) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 107214598045750) (lf 801730900873592868) (lf 10537361547)) (node (lf 64324987297813) (lf 9298239969427482083368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810589) (lf 107758515421196) (lf 1810589) (lf 1810589)) (node (lf 3252619) (lf 7674512142180183867400) (lf 3252619) (lf 3252619))) (node (node (lf 1368227) (lf 9297915697060171284496) (lf 891803992664358950) (lf 1368227)) (node (lf 33539064504365) (lf 819750793988456494) (lf 33539064504365) (lf 33539064504365)) (node (lf 8121032807) (lf 936853736860024868) (lf 8121032807) (lf 8121032807)) (node (lf 3359035) (lf 882780301003620360) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342520453) (lf 3375481) (lf 107759119400972) (lf 11342520453)) (node (lf 102815948431499) (lf 774704901304713244) (lf 846777892263657528) (lf 102815948431499)) (node (lf 15772278987) (lf 927843783054721082) (lf 15772278987) (lf 15772278987)) (node (lf 68727597867109) (lf 122607895412792) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 107213658980392) (lf 7674692292762348781588) (lf 14161436819)) (node (lf 3020234769) (lf 6715398561528040243240) (lf 1098981670956924988) (lf 3020234769)) (node (lf 16443482323) (lf 1004384089891045384) (lf 16443482323) (lf 16443482323)) (node (lf 139104664395965) (lf 122609505992784) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 13087014976) (lf 846766897147379748) (lf 85837127663781805736280084)) (node (lf 135802102669491) (lf 981879282806980652) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 7248535564) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 6272640657369000624136) (lf 3457297) (lf 3457297))) (node (node (lf 8412490009117514285188) (lf 783705505771405328) (lf 8117396148228301717546) (lf 8412490009117514285188)) (node (lf 103916399599773) (lf 95665565204526) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040943787) (lf 860290894061338662) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 990866692060708872) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 738671705165299724) (lf 155653)) (node (lf 30239724199943) (lf 9297942718657935556624) (lf 7674692304856976687146) (lf 30239724199943)) (node (lf 138551150198956) (lf 95663954772014) (lf 138551150198956) (lf 138551150198956)) (node (lf 68726792478765) (lf 1004413778718703654) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3539321) (lf 108858631045132) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 8855211860285916020764) (lf 8117450199120411656248) (lf 8633913991695816810658)) (node (lf 14027415749) (lf 102262634971194) (lf 14027415749) (lf 14027415749)) (node (lf 13724918087124272316468) (lf 1004411581171810364) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1243022086335799314) (lf 107213926858796) (lf 9002857866071852417044) (lf 1243022086335799314)) (node (lf 4362412049) (lf 8855220874082240544808) (lf 9002902928456405270596) (lf 4362412049)) (node (lf 1810629) (lf 860280996443275272) (lf 1810629) (lf 1810629)) (node (lf 1139548161054572732) (lf 990907373118521426) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914654638229) (lf 8053612608) (lf 882795693897973796) (lf 103914654638229)) (node (lf 9076653869361651925142) (lf 6863008545114027376684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 860277698713649172) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 7453232278088559411208) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3293523) (lf 936838887815544844) (lf 1597587)) (node (lf 8486285992611741450374) (lf 837748699823554576) (lf 936842187961401386) (lf 8486285992611741450374)) (node (lf 614467) (lf 100063611633716) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 1004410480452206634) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997286160605188) (lf 774708755769425936) (lf 7248609292) (lf 9887652997286160605188)) (node (lf 3020201997) (lf 85769960456220) (lf 936849884542795832) (lf 3020201997)) (node (lf 131405666967755) (lf 138546787303488) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440393785) (lf 990899676537126980) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237127) (lf 95668450885678) (lf 9002947938064399990804) (lf 1237127)) (node (lf 133603213631667) (lf 9297978760649094119464) (lf 936857581392625734) (lf 133603213631667)) (node (lf 51133398278171) (lf 1004418174752014344) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056415) (lf 12818677864) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 131954482479200) (lf 990882085223497764) (lf 1564833)) (node (lf 1531963) (lf 94566053576748) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 936830092729516052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 7674647250169005228040) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 828760191729549324) (lf 11074183301)) (node (lf 7046766629) (lf 927820696129224720) (lf 9002857882564526833714) (lf 7046766629)) (node (lf 98531217821735768159698950) (lf 131948912230452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194641) (lf 1004411580500721714) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361898509) (lf 1080953530431176720) (lf 747678908983590932) (lf 44531361898509)) (node (lf 1433647) (lf 8855364982673246896156) (lf 882808888037507132) (lf 1433647)) (node (lf 53331750412305) (lf 1135020364117311566) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332411) (lf 1004423676470984774) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319049) (lf 119859854393396) (lf 7305676355290286866468) (lf 1319049)) (node (lf 64324987412517) (lf 8855364989270316662824) (lf 114356457898064) (lf 64324987412517)) (node (lf 1567320846489067610) (lf 122606552645644) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658034753) (lf 990866690986311688) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 9297861653864642740240) (lf 7453331373773036159014) (lf 4362346513)) (node (lf 138001260109979) (lf 1135001672419835948) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 860285396368900132) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 7453331357280361742344) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 882808885621522444) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 6420223628153316507676) (lf 990889781536456754) (lf 101166412513416)) (node (lf 1477237857751449668) (lf 1080963973643763766) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16443662547) (lf 1004406083345154104) (lf 16443662547) (lf 16443662547))) (node (node (lf 114359947894920) (lf 92369916002344) (lf 7305739396888977145876) (lf 114359947894920)) (node (lf 3154485289) (lf 6715389554328785485864) (lf 936852083834486844) (lf 3154485289)) (node (lf 12470512451469747699730) (lf 131949449314400) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329235005) (lf 122609103339594) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 107214866481210) (lf 7453313358275015016484) (lf 12550627467)) (node (lf 31339772796951) (lf 783720897457799212) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 111057050353676) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 6125057697579801018376) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 7600833256674315042832) (lf 9002947947960004640806) (lf 88253503491431971867082756)) (node (lf 68723570860061) (lf 837765192497971246) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121032745) (lf 105014367158308) (lf 8121032745) (lf 8121032745)) (node (lf 3350935) (lf 891787500258377736) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 882786895388639244) (lf 155659)) (node (lf 88859811120682653817520134) (lf 927820693310439440) (lf 7305793452179133595690) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 981880382721572910) (lf 1564735) (lf 1564735)) (node (lf 110016824881924623630630956) (lf 990883183862710310) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3391869) (lf 990902974870536204) (lf 13624270987)) (node (lf 1417261) (lf 6715398554930970476572) (lf 7674737348549831868472) (lf 1417261)) (node (lf 120960239354052) (lf 1135009369001033786) (lf 120960239354052) (lf 120960239354052)) (node (lf 16980549861) (lf 122608163815484) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312403) (lf 94568939520044) (lf 882786898073387028) (lf 10537312403)) (node (lf 11215908652483279650832) (lf 837761893560385576) (lf 936856481880997956) (lf 11215908652483279650832)) (node (lf 1613973) (lf 1004403881100640264) (lf 1613973) (lf 1613973)) (node (lf 1056879) (lf 115455969452114) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939732) (lf 113262784593998) (lf 8117459195324550135844) (lf 8117414157133615939732)) (node (lf 35737953558581) (lf 8855256905078282829868) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 747672312182259720) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1098968476816801804) (lf 1409359877)) (node (lf 2751782949) (lf 837748703581650960) (lf 93465736970282) (lf 2751782949)) (node (lf 1663171) (lf 102262634922036) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 990885382885965866) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 6789140490831622602772) (lf 5301985295)) (node (lf 7315234829) (lf 9297978754052024352796) (lf 945857083797553208) (lf 7315234829)) (node (lf 131405532717255) (lf 1135026961187029056) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926621024313) (lf 122608700686404) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10134659209) (lf 1080959579020197934) (lf 9003001981259928535060) (lf 10134659209)) (node (lf 1089973376620322978) (lf 837761896110571560) (lf 990900776921169990) (lf 1089973376620322978)) (node (lf 120410684874907) (lf 74773770788872) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 134155384815720) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 1135039060579942512) (lf 1098968476817391652) (lf 1564827)) (node (lf 67623924949019) (lf 927836089292013612) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047258181) (lf 990873288258060308) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 6936804508817045258248) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 97863783038988) (lf 2617319431)) (node (lf 3825541129) (lf 1080943082923016208) (lf 882803390479368242) (lf 3825541129)) (node (lf 126457193447558) (lf 119854821228596) (lf 126457193447558) (lf 126457193447558)) (node (lf 17181843694) (lf 990896933328093234) (lf 17181843694) (lf 17181843694))) (node (node (lf 44532435656717) (lf 774708756574732316) (lf 8117333085738890510356) (lf 44532435656717)) (node (lf 3154436111) (lf 1134992876326535196) (lf 7674737350748855124028) (lf 3154436111)) (node (lf 7583965201) (lf 1080983764853276758) (lf 7583965201) (lf 7583965201)) (node (lf 16980599019) (lf 108864469827654) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 131954482479156) (lf 6789203550022498926628) (lf 1269787)) (node (lf 64325524332597) (lf 92367030501416) (lf 1098993765584797778) (lf 64325524332597)) (node (lf 1810651) (lf 122606955347980) (lf 1810651) (lf 1810651)) (node (lf 17249050865) (lf 6124985639985762959368) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813393) (lf 6862945479326081286160) (lf 846767996659007526) (lf 10805813393)) (node (lf 9224227824150619963546) (lf 927837185984856110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118569510) (lf 1004406082002976804) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424565) (lf 846751503716155400) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751602697) (lf 3457393) (lf 945859281344233484) (lf 2751602697)) (node (lf 25841543503883) (lf 756690503600504860) (lf 1098976173398786098) (lf 25841543503883)) (node (lf 1663051) (lf 100062001283126) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 891817741928415288) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 92364748644392) (lf 8117396136133673811988) (lf 5570453523)) (node (lf 4362461225) (lf 774711500656181288) (lf 945859283089244220) (lf 4362461225)) (node (lf 16309182611) (lf 122605479125012) (lf 16309182611) (lf 16309182611)) (node (lf 114852675792889672121417788) (lf 1098989367538212938) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 5771886627) (lf 828752498637864996) (lf 1286173)) (node (lf 93694038668630720082395158) (lf 8855220876281263800364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827023) (lf 115455096930316) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 6936714436824497684488) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044026257412) (lf 774698308798349328) (lf 1098969576329019430) (lf 88255274414894044026257412)) (node (lf 35738221912093) (lf 837765196256067630) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255283307) (lf 1098983323445657636) (lf 8255283307) (lf 8255283307)) (node (lf 3506497) (lf 909801898767892488) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1098959680723648524) (lf 1138821)) (node (lf 127005338443943) (lf 1080943082922737680) (lf 9002893906963499352106) (lf 127005338443943)) (node (lf 516143) (lf 1135002771931267118) (lf 516143) (lf 516143)) (node (lf 13429788193594314358828) (lf 105014501408806) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 909820593553129611) (lf 3383707) (lf 114356189265932) (lf 909820593553129611)) (node (lf 7315234859) (lf 783712105122873372) (lf 9002902921859335503928) (lf 7315234859)) (node (lf 14765654212) (lf 113256140750912) (lf 14765654212) (lf 14765654212)) (node (lf 8121147479) (lf 1004411581708681284) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286293) (lf 1080958476085649452) (lf 8117459186528457113620) (lf 1286293)) (node (lf 1466419) (lf 92367030222888) (lf 990899677409542212) (lf 1466419)) (node (lf 16443482261) (lf 1004410478170505224) (lf 16443482261) (lf 16443482261)) (node (lf 115457138689183988937637950) (lf 120959097700444) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 113262784872526) (lf 909817291662245924) (lf 270359)) (node (lf 66524816023607) (lf 8855274919476792344620) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 1004403881905946644) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 7231889363602151653384) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3244381) (lf 990883183660941324) (lf 2483134469)) (node (lf 3825541159) (lf 981863889644290064) (lf 7674674294856513683506) (lf 3825541159)) (node (lf 1876165) (lf 119852807749684) (lf 1876165) (lf 1876165)) (node (lf 16040714415) (lf 105014769844266) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 7453223277486374420500) (lf 13892722831)) (node (lf 59927477723149) (lf 927827290380304412) (lf 9003002001051137835064) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 131949449314368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872496543863466164280) (lf 1098986074036666436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237129) (lf 107214597963828) (lf 6789149506826970382372) (lf 1237129)) (node (lf 33538930286643) (lf 92364748619816) (lf 1098987168515063878) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 122604674187272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 666607512983797768) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 6420169578360718196752) (lf 801732000116785190) (lf 1826967)) (node (lf 94905178124558541550600218) (lf 981879283209945132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 105013293449236) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 7674674271766769500168) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 891813885987192844) (lf 10134560903)) (node (lf 89464347826474012186542088) (lf 9298140877041540218896) (lf 9002902918560800620594) (lf 89464347826474012186542088)) (node (lf 4765294601) (lf 131949449314356) (lf 4765294601) (lf 4765294601)) (node (lf 17181843664) (lf 122607492726834) (lf 17181843664) (lf 17181843664))) (node (node (lf 82209907356971112272592904) (lf 89620667170844) (lf 7231925398996240449556) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 1080949679992864796) (lf 9002902924058358759484) (lf 131403384971431)) (node (lf 14027448465) (lf 138546787385430) (lf 14027448465) (lf 14027448465)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 13087211572) (lf 7453286336677250744356) (lf 6107144219)) (node (lf 33538661720085) (lf 92367030583336) (lf 1098999263142969436) (lf 33538661720085)) (node (lf 14832853149) (lf 122607894986764) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 6936642379230459625480) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 756683908678221840) (lf 882796793409601574) (lf 352291)) (node (lf 35738222026797) (lf 95665565106222) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781927) (lf 891817740586237988) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 7674728314962298044424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520455) (lf 3277173) (lf 1098981670956531724) (lf 11342520455)) (node (lf 102816082665643) (lf 756690507358601244) (lf 7674692312553558081592) (lf 102816082665643)) (node (lf 12175328513094792527882) (lf 1135007169977778230) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 105015709335608) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1080956280485314600) (lf 7231970434992514236436) (lf 14161207443)) (node (lf 7583834159) (lf 774711502937882664) (lf 9003002003250161090620) (lf 7583834159)) (node (lf 1728709) (lf 74773166129160) (lf 1728709) (lf 1728709)) (node (lf 139105067049149) (lf 1004423677142073424) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 6442975267) (lf 7674692301558441803812) (lf 51129237020685)) (node (lf 93696104730988573316399126) (lf 837764092583641132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106390194929471084095471648) (lf 6980100108) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260685) (lf 738665112659066888) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565637) (lf 6862972500923845558288) (lf 7305739408983605051434) (lf 125905692565637)) (node (lf 68723570810925) (lf 981880382318706734) (lf 68723570810925) (lf 68723570810925)) (node (lf 8255266891) (lf 1004400584578973734) (lf 8255266891) (lf 8255266891)) (node (lf 3195205) (lf 8117513223126915891208) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 828752495148040204) (lf 1204359)) (node (lf 100617059360903) (lf 819734302790434832) (lf 9002902914162754109482) (lf 100617059360903)) (node (lf 4362575929) (lf 837769590141796404) (lf 4362575929) (lf 4362575929)) (node (lf 7584210991) (lf 860288695306485802) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 115455700910092) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 85767678754844) (lf 909828286778523704) (lf 33538124898317)) (node (lf 100948774286038799349235726) (lf 119852807929920) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880247) (lf 936856481008582724) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 1135001675037114412) (lf 9002920916466635718676) (lf 3691175955)) (node (lf 63225878470707) (lf 819747496929968168) (lf 8117477228414757322822) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 1004413776705437704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105567) (lf 122610311331932) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 13087211606) (lf 936838889694953508) (lf 86441664369572614215221262)) (node (lf 66524279119913) (lf 94563771875372) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925315) (lf 1004410478975811604) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 6789203534629336137736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 846770192460890124) (lf 4630814725)) (node (lf 57728185999399) (lf 1134986279256588304) (lf 7674692309255023198258) (lf 57728185999399)) (node (lf 5839118407) (lf 138546787123252) (lf 5839118407) (lf 5839118407)) (node (lf 7584211049) (lf 1004403883919212594) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892706439) (lf 107212048089104) (lf 738671709997269012) (lf 13892706439)) (node (lf 11611226276) (lf 1080949679992602652) (lf 7305793462074738245692) (lf 11611226276)) (node (lf 6510223439) (lf 1080977167783477326) (lf 6510223439) (lf 6510223439)) (node (lf 8389615723) (lf 1004413780866187334) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416360585) (lf 4496818228) (lf 747687705076613156) (lf 12416360585)) (node (lf 33538661834789) (lf 92367030321192) (lf 1098989367538319434) (lf 33538661834789)) (node (lf 68725987057755) (lf 105013292728332) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 846751500762972168) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 8043483056850111528976) (lf 8117396146029278461990) (lf 1318945)) (node (lf 103916399583387) (lf 94566053838892) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547845) (lf 1099000914557960212) (lf 16443547845) (lf 16443547845)) (node (lf 3211569) (lf 828737105475076104) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 990893079265738764) (lf 13355835527)) (node (lf 101716168319113) (lf 1080943083460100112) (lf 936846586007912498) (lf 101716168319113)) (node (lf 7047094341) (lf 927841584031465526) (lf 7047094341) (lf 7047094341)) (node (lf 7986896979) (lf 1098983324385181746) (lf 7986896979) (lf 7986896979))) (node (node (lf 936836693155233928) (lf 1135014318951071772) (lf 801722104780570644) (lf 936836693155233928)) (node (lf 1071961176664260774) (lf 9298239962830412316700) (lf 9002920938456868274236) (lf 1071961176664260774)) (node (lf 1728595) (lf 119854821277786) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 990902981514461258) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 107214598307894) (lf 9002812838871671652388) (lf 12550643867)) (node (lf 93091568025198314593337380) (lf 1134999473396580392) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980353181) (lf 122608700391436) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 8117233999950018412552) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 6420241635954756255760) (lf 909818391173873702) (lf 1400995)) (node (lf 33539064504349) (lf 819750796135940142) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121032805) (lf 1004418176631062564) (lf 8121032805) (lf 8121032805)) (node (lf 3391803) (lf 9002893888271801679880) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342585993) (lf 3408249) (lf 107759387836428) (lf 11342585993)) (node (lf 129205167038635) (lf 6862963500321660567580) (lf 9002857885863061717048) (lf 129205167038635)) (node (lf 13893197963) (lf 102260353269818) (lf 13893197963) (lf 13893197963)) (node (lf 68727597867061) (lf 1098983324787834936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7748479269057321205780) (lf 7748434236364146507923)) (node (lf 7583670313) (lf 6862972514117985091624) (lf 7674737355146901635140) (lf 7583670313)) (node (lf 14832787605) (lf 860277697908342792) (lf 14832787605) (lf 14832787605)) (node (lf 1153060609606975708) (lf 114362027966544) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280076) (lf 131952334995520) (lf 9002857874867945439268) (lf 85837127663781805736280076)) (node (lf 135802102669479) (lf 94564442865708) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 14966161420) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 6567788562548890320904) (lf 3490065) (lf 3490065))) (node (node (lf 1026913085091496068) (lf 8043564121643404345360) (lf 828755796904312874) (lf 1026913085091496068)) (node (lf 139100906021037) (lf 1135002771931004974) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846250187) (lf 882810541465698342) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 9003001974662858768392) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 801722100888010764) (lf 286725)) (node (lf 56628540203047) (lf 819734300642934800) (lf 846770195413827626) (lf 56628540203047)) (node (lf 138551150198940) (lf 1080959575597432878) (lf 138551150198940) (lf 138551150198940)) (node (lf 68727060930661) (lf 1004417077253636134) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3187075) (lf 108858899480588) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 774704905868115996) (lf 882806689014251576) (lf 8633859947400709554314)) (node (lf 14832771275) (lf 1135009369000771642) (lf 14832771275) (lf 14832771275)) (node (lf 13724936101522781798452) (lf 990896933999181884) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1243022085866012676) (lf 819749701120606252) (lf 7305793440084505690132) (lf 1243022085866012676)) (node (lf 7583834153) (lf 783718702192640040) (lf 909834883848290372) (lf 7583834153)) (node (lf 2007261) (lf 860285394489851912) (lf 2007261) (lf 2007261)) (node (lf 1153060609204125884) (lf 1004423677276291154) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730837) (lf 13087211584) (lf 882795694166409252) (lf 121508719730837)) (node (lf 9076653869361651826838) (lf 819749694476828716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876611) (lf 1004392886789505044) (lf 876611) (lf 876611)) (node (lf 3326229) (lf 7674593206973476683784) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 990882084149297164) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 837748701299949584) (lf 936842188229836842) (lf 8486322021408760414342)) (node (lf 680003) (lf 1135007169977434164) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 891817740988891178) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 774698305241579536) (lf 134148204068876) (lf 1171471)) (node (lf 7315234853) (lf 1134992876326256668) (lf 936849884811231288) (lf 7315234853)) (node (lf 114912858300559) (lf 119853210615872) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440295481) (lf 1004423676336767044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1499287) (lf 107214061174830) (lf 9002956945263654748180) (lf 1499287)) (node (lf 133602945163411) (lf 837761893963087912) (lf 9002947965552190685254) (lf 133602945163411)) (node (lf 67626206978123) (lf 990866691188293640) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056383) (lf 14966161512) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 13087211616) (lf 9003001990056021557284) (lf 1826977)) (node (lf 33539064487979) (lf 1135001672419377196) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 1004417076045676564) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 801715507442368520) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 846774590507466764) (lf 13221798021)) (node (lf 31338833158153) (lf 9298086833846011674640) (lf 7305793456577180106802) (lf 31338833158153)) (node (lf 126457663250626) (lf 8053768244) (lf 126457663250626) (lf 126457663250626)) (node (lf 7584161873) (lf 909832140035276850) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140973577) (lf 1080971122617221136) (lf 9002758786880050085908) (lf 1140973577)) (node (lf 3154468903) (lf 9298086840443081441308) (lf 882808888305942588) (lf 3154468903)) (node (lf 62127843434513) (lf 1080977168320561230) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255266875) (lf 108864469794886) (lf 8255266875) (lf 8255266875))) (node (node (lf 1515681) (lf 13087014964) (lf 7674611236765148987428) (lf 1515681)) (node (lf 64324987412501) (lf 927833890268758056) (lf 1098992666073170000) (lf 64324987412501)) (node (lf 1567305453124927516) (lf 105014500835340) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8657969249) (lf 74773770108936) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830161) (lf 6346436645261274316816) (lf 7674692302657953431590) (lf 6509830161)) (node (lf 7010609527555859234970) (lf 819750793317351470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 1004400584444756004) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 7674692286165279014920) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3342701) (lf 891816085010481164) (lf 1122313)) (node (lf 101166412497032) (lf 756690502795198492) (lf 9003001997752602951730) (lf 101166412497032)) (node (lf 1477224662940811272) (lf 100063611715638) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16443662515) (lf 882810542673657912) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 92363473551400) (lf 7453313349478921994260) (lf 1204243)) (node (lf 4362461229) (lf 6862963506918730334248) (lf 9002947960054632546364) (lf 4362461229)) (node (lf 12470512453668770955282) (lf 1135039055815114848) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68726792364093) (lf 111063493083210) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 107214866743354) (lf 7674674287159932289060) (lf 14698111115)) (node (lf 31339772698647) (lf 7600842279266732589100) (lf 31339772698647) (lf 31339772698647)) (node (lf 778327) (lf 114355585286156) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 6272631650169745866760) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044227608610) (lf 774698306516647952) (lf 990883184466690086) (lf 88255274414894044227608610)) (node (lf 35738221977645) (lf 837765193974366254) (lf 35738221977645) (lf 35738221977645)) (node (lf 108807751488355205487820840) (lf 122606553202724) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 9002902895471056437256) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 936830091722391564) (lf 286739)) (node (lf 88859811120685952352403462) (lf 79170608988176) (lf 7674728333653995716650) (lf 88859811120685952352403462)) (node (lf 532543) (lf 8855419035764380090414) (lf 532543) (lf 532543)) (node (lf 13429734148749317144620) (lf 1004423674323501094) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476885643) (lf 3416479) (lf 111057654333452) (lf 11476885643)) (node (lf 3020251173) (lf 783712101364776988) (lf 8117459206319666413624) (lf 3020251173)) (node (lf 13960298692) (lf 1080966173204283450) (lf 13960298692) (lf 13960298692)) (node (lf 138554908754148) (lf 1099000917242314812) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220755) (lf 107213927219244) (lf 9002893894868871446548) (lf 1220755)) (node (lf 11216124835161132335144) (lf 92363272126504) (lf 9002947964452679057476) (lf 11216124835161132335144)) (node (lf 2007189) (lf 860290892048072712) (lf 2007189) (lf 2007189)) (node (lf 1007735) (lf 122609640243282) (lf 1007735) (lf 1007735))) (node (node (lf 990895282853224602) (lf 113260637192270) (lf 891802893152731172) (lf 990895282853224602)) (node (lf 31339772813353) (lf 819749698234925100) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 860285395295158292) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 9002758780282980319240) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 828753594659684364) (lf 2483101701)) (node (lf 31338833174565) (lf 9297996761853464100880) (lf 1098971775352242218) (lf 31338833174565)) (node (lf 1728707) (lf 1135009369000722484) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 1004423674591936554) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 89619861766160) (lf 6936714443421567451156) (lf 9731956875)) (node (lf 33538124849165) (lf 837755296893321244) (lf 945857084065988664) (lf 33538124849165)) (node (lf 113813078204559) (lf 131948912312384) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259515496) (lf 107764958199876) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416376981) (lf 1080971124630487086) (lf 81371109064724) (lf 12416376981)) (node (lf 1089971177395601554) (lf 8855274917277769089064) (lf 9003002008747719229510) (lf 1089971177395601554)) (node (lf 138003407790235) (lf 122604674154504) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 134153237332076) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 138551552344184) (lf 6936741474914936373286) (lf 1826971)) (node (lf 94902964506261946789871642) (lf 9298086849239174463532) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258149) (lf 1004423673115541524) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 7231952413996934955016) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 1098976173398310924) (lf 4764803079)) (node (lf 7046897705) (lf 79172890968080) (lf 882803390747803698) (lf 7046897705)) (node (lf 1035941177349128326) (lf 131948912312372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175186128) (lf 990889780932476978) (lf 16175186128) (lf 16175186128))) (node (node (lf 5435957261) (lf 878297595318222876) (lf 9002776801278559600660) (lf 5435957261)) (node (lf 7449468967) (lf 981870487116922908) (lf 8117459208518689669180) (lf 7449468967)) (node (lf 62128917192721) (lf 1135026961187029078) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980599003) (lf 108858899685446) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 8053489699) (lf 6936777502612443775012) (lf 1946378259)) (node (lf 31339638464533) (lf 981877084186689576) (lf 1098993765584830546) (lf 31339638464533)) (node (lf 16980353243) (lf 105015306240012) (lf 16980353243) (lf 16980353243)) (node (lf 17249042672) (lf 6272559592575707807752) (lf 17249042672) (lf 17249042672))) (node (node (lf 1319057) (lf 756683906530738192) (lf 9002857875967457067046) (lf 1319057)) (node (lf 9224227823600260169882) (lf 95663283404846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 882810541331480612) (lf 16040911047) (lf 16040911047)) (node (lf 3522869) (lf 846751503984590856) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 990895278289027084) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 7600815248872875294748) (lf 7231970454783723536440) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 1080963973643943990) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 1004411580903374904) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 107213658701864) (lf 828743702276407316) (lf 10403094675)) (node (lf 3154452497) (lf 8043555127638289121320) (lf 9002956967253887303740) (lf 3154452497)) (node (lf 133605361344659) (lf 105014501302310) (lf 133605361344659) (lf 133605361344659)) (node (lf 114852675792886373586534460) (lf 1099000918181838922) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025421) (lf 5771911232) (lf 9002839860469435924516) (lf 33537051025421)) (node (lf 93696104730989123407855654) (lf 783720901215895596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695248) (lf 120952655151116) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178765) (lf 7231862342004387381256) (lf 3178765) (lf 3178765))) (node (node (lf 95119098552453) (lf 9297933711458680799248) (lf 6936777505910978658346) (lf 95119098552453)) (node (lf 68723839311917) (lf 9297996778346138517550) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742795) (lf 1099000915631702052) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 936823496263729160) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 747687700647411724) (lf 1204357)) (node (lf 100616656707719) (lf 79172890689552) (lf 7674737340853250474026) (lf 100616656707719)) (node (lf 1564859) (lf 1080959576134516782) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 122606687453222) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3408255) (lf 114356457701388) (lf 15944059559947)) (node (lf 33538124898341) (lf 9297942725255005323292) (lf 7674755362948341383224) (lf 33538124898341)) (node (lf 1695823) (lf 1080977167783411776) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 909834889686761540) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220741) (lf 1080971124496269356) (lf 891794097059708948) (lf 1220741)) (node (lf 32439284441139) (lf 1134999473396023336) (lf 107759388131396) (lf 32439284441139)) (node (lf 16443285653) (lf 891817738707189768) (lf 16443285653) (lf 16443285653)) (node (lf 2105595) (lf 122610311299164) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 1135020368882270286) (lf 909817291930681380) (lf 270351)) (node (lf 66524279136297) (lf 837764096744439852) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 1004406080929234964) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 7305676339897124077576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 91266444738572) (lf 4630618117)) (node (lf 2751782921) (lf 79171280175120) (lf 828760194950823986) (lf 2751782921)) (node (lf 1613957) (lf 6442975284) (lf 1613957) (lf 1613957)) (node (lf 8855513644349823500462) (lf 122606955888682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 89619861864464) (lf 7674584206371291693076) (lf 11745222795)) (node (lf 103915460059301) (lf 85767678853148) (lf 101162318364728) (lf 103915460059301)) (node (lf 8781650092566125265038) (lf 1135039055815114816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872528070710259417144) (lf 1098986069003329604) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1515671) (lf 107214866432052) (lf 6936723459416915230756) (lf 1515671)) (node (lf 31339638579237) (lf 981877083783823400) (lf 990902975675990090) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 1098983321566609416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 738665108095467528) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 702640710196887568) (lf 9002812839971183280166) (lf 1564815)) (node (lf 94905178124557991190806554) (lf 8855419034664868462636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852564549) (lf 81371108990996) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 7748461248061741924360) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 909828284765110284) (lf 11208302727)) (node (lf 101716168335525) (lf 1080943082923098128) (lf 909824988243640370) (lf 101716168335525)) (node (lf 7047094343) (lf 1135039055815114804) (lf 7047094343) (lf 7047094343)) (node (lf 1990771) (lf 105015306715186) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059465) (lf 107212853215260) (lf 7305712375291212873748) (lf 114908697059465)) (node (lf 131403384971407) (lf 85769960816668) (lf 8117477222917199183932) (lf 131403384971407)) (node (lf 132505178595473) (lf 131949449314390) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846250203) (lf 936859785985917002) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 138551552344116) (lf 7674647265562168016932) (lf 6107389979)) (node (lf 64325524299813) (lf 1134999473396383784) (lf 134148204101736) (lf 64325524299813)) (node (lf 139103053766813) (lf 122608163454988) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 7231790284410349322248) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 8855193839290336739344) (lf 882796793678037030) (lf 417827)) (node (lf 35738222026781) (lf 1135002771930906670) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 1004411579561197604) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 8117450172732132589576) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9731907717) (lf 3309941) (lf 891820483057057804) (lf 9731907717)) (node (lf 96218878664843) (lf 9297915703657241051164) (lf 8117414170323392626744) (lf 96218878664843)) (node (lf 12175328519691862294538) (lf 1080963974181027894) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867123) (lf 122607895380024) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 1080956277062393896) (lf 7305757411287486660628) (lf 12013756563)) (node (lf 7583686673) (lf 9297933724652820332584) (lf 103361341620284) (lf 7583686673)) (node (lf 2007251) (lf 122604673400840) (lf 2007251) (lf 2007251)) (node (lf 141304224719037) (lf 114362027933776) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569877) (lf 10939531328) (lf 8117414159328276348964) (lf 51131384569877)) (node (lf 101717107957927) (lf 94562295382060) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450596896) (lf 14966128652) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293453) (lf 738665112927502344) (lf 3293453) (lf 3293453))) (node (node (lf 774711505958748292) (lf 783705504295010320) (lf 7453313361573549899818) (lf 774711505958748292)) (node (lf 68723570810909) (lf 95663954591790) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 860288695038050342) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 945830695518486536) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 846766893925957644) (lf 1204363)) (node (lf 127005875364007) (lf 819734303461523472) (lf 8117477213021594533930) (lf 127005875364007)) (node (lf 96718788228421268288241696) (lf 100059853537332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927759) (lf 1004403883382341674) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 120953259130892) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 981870486713958428) (lf 909828287046959160) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 6443155520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 1004417079266902084) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175943) (lf 107214061076526) (lf 8117504222524730900500) (lf 3691175943)) (node (lf 92487031301390908245950482) (lf 819747497601056808) (lf 909835983359918150) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 936853734980976648) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105535) (lf 1098999268176199772) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 138551552344150) (lf 9002947946860493013028) (lf 1319067)) (node (lf 66524816023593) (lf 981879282807078956) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 6936777487219280986120) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 936842186350477324) (lf 10000343173)) (node (lf 57727112241161) (lf 927820693847523344) (lf 8117414167024857743410) (lf 57727112241161)) (node (lf 6912860231) (lf 1080977167783411764) (lf 6912860231) (lf 6912860231)) (node (lf 62129722695761) (lf 882810542271004722) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892968591) (lf 981891930814890000) (lf 9002749779680795328532) (lf 13892968591)) (node (lf 12617883818) (lf 85769960554524) (lf 7453367414664683094076) (lf 12617883818)) (node (lf 7583965263) (lf 981897974907617358) (lf 7583965263) (lf 7583965263)) (node (lf 8389615707) (lf 1004417079401119814) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220745) (lf 13086752820) (lf 747687705345048612) (lf 1220745)) (node (lf 33538661834773) (lf 1134999473396121640) (lf 990906274210873424) (lf 33538661834773)) (node (lf 53332555816989) (lf 81370235961356) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 882780298318807048) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830097) (lf 702640713149677584) (lf 828753597881057318) (lf 2214830097)) (node (lf 138001394393259) (lf 1135001672419639340) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547813) (lf 860278799299035172) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 9002839845076273135624) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 101162049536012) (lf 11208417415)) (node (lf 828755251310133384) (lf 9298239956233342550032) (lf 936846586276347954) (lf 828755251310133384)) (node (lf 5436383241) (lf 100061330014262) (lf 5436383241) (lf 5436383241)) (node (lf 7718199347) (lf 1098976173398679602) (lf 7718199347) (lf 7718199347))) (node (node (lf 114358941237384) (lf 774711505823563816) (lf 9002812830075578630164) (lf 114358941237384)) (node (lf 1071961176664260750) (lf 1134992876326813724) (lf 7748569363040101335100) (lf 1071961176664260750)) (node (lf 50033618214931) (lf 1135026961187078234) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926889492573) (lf 990902975072010314) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698127515) (lf 107214598504502) (lf 6936804524210208047140) (lf 14698127515)) (node (lf 93091568025196665124454420) (lf 783720896652492844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16980353181) (lf 108864469516300) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 666607518621007880) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 774698304234946576) (lf 8117504232420335550502) (lf 1466531)) (node (lf 68723570860085) (lf 8855256906177794457646) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121098345) (lf 990896932388569124) (lf 8121098345) (lf 8121098345)) (node (lf 3440955) (lf 7674737322161552801800) (lf 3440955) (lf 3440955)))) (node (node (node (lf 756683911430455428) (lf 3424633) (lf 1098986069003108364) (lf 756683911430455428)) (node (lf 102816082649227) (lf 774704902110019612) (lf 7305793459875714990136) (lf 102816082649227)) (node (lf 14698504331) (lf 981886979388473402) (lf 14698504331) (lf 14698504331)) (node (lf 66528306044981) (lf 1099000916973879352) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1220629) (lf 783720904101576748) (lf 8117414150532183326740) (lf 1220629)) (node (lf 4362444817) (lf 783718698434543656) (lf 8117459212916736180292) (lf 4362444817)) (node (lf 16443400389) (lf 1004392885984198664) (lf 16443400389) (lf 16443400389)) (node (lf 1153060609606975676) (lf 114356457824336) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736230924) (lf 131954482479168) (lf 7305793448880598712356) (lf 85837127663781805736230924)) (node (lf 135801968418983) (lf 1080958476085526572) (lf 135801968418983) (lf 135801968418983)) (node (lf 827427) (lf 134153237331980) (lf 827427) (lf 827427)) (node (lf 3178773) (lf 6789149491433807593480) (lf 3178773) (lf 3178773))) (node (node (lf 1026915284114751620) (lf 783705506442493968) (lf 828755797172748330) (lf 1026915284114751620)) (node (lf 139100906021021) (lf 927837187193028654) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 882796792805621798) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 74774039298056) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p37644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0e20c8382870f10641c3438988320e221e7c417079d0f2620b83c8878f105c1e3422783b6089a111c1db044508a60ed822885130774144432b83be0caa197c1df065d13c621784f08443076c110444d885611321c0c41907010e1620c83848667077c199432d83be0cb2198c1df06610a2e0ee828a889710ac22544478856111a224c42b089114e62b585388a6b15ac29a45338ad614ca29bc56b0a6d113e215844ea8630774a1854878b7e4ff2a06c1d92819064e0ef8192a90b038c02d822485bf088411385d105bd520e24591a28f0b20e43c28106a903165c34747a991021ea2a3fc7d7105b211441647d591021f52a3ec62b0c9951ee0e780e2a8f305740c454778442088c009858b03f951d63fd8876a8e7501443b547182ce1952a37c73505b206ea227c0630bae113aa36c0bb016e009aa35c5630e9615ca9b2c16526c951a617d82fd1471519e0b380af03751e360e1884702f61fc43c65465a8ca271c18089d6a8cb0bfc1858af2a8c7073c0a554618da20f222bbc5630aed517e31386250b49517620c81270701516e41f887f910221faa2ccfcd1e8e05cc7af4f35a8b2516c0bb81791e69516e7ae81731e8951667aa8f3d02ea3f2aa01c5c12805515e38c87210df951563a686fea7c71d349f194410b49514e21686010b490f2e20b83caa8a3067c0d4814aa89f17c4042858904e221443d9c7e50f6551360d381b50295512ea1e9449839606a40c65447a882510aa22c71b0e05510e02b8226a88317542e88734a87f09d41e4431f83ae0c7aa1ec1cb029550ee17b8bfaa7c71d349f15439824e0e1aa1bc1cd07fe157ca1943cd882e0f32a1ac4170da20f32a19c15d031d50c63008093051150be39c867d0dd50b8620d82e083ff07642df81fea85b5074139542ba85240f414a9072a8530aac1489042a6eb0aa49ba426f83aa021413754278be217dc984542585ba508e319862f0b4909ce0ea808504e5503e150940ea843076412b83850451507e24184a5092950769cb876ea837033c0698f3aa833094411b9036a82f3e3411c8ffe8e771cec3755415806e5042a09c1d5011209caa08c5b30865503e2d985f108420754042803704e61eac21947fb90721feaa06c5c1008e07f2a05c5bf0d1d5026075803906b64ec4a03d3ab020d501641c87848f0f1f943c35403808e07eaa00c73f083d21562d88854a7ff10ac2b6844e8f8b022413840e5910e1f1206fc0e50346037a9fec1d9008a07f29fdc2f1060e27da9fcc1cf01bb02d406e53f78b7216d498d53f5a30e16c48c453f381f613c21b8c41306e14dfe1bb937e864f009c9c2832707094fc60e181c915691ed644a87b4a7df20f4366c88f0f111b2e36686cb0b494fb62fc863683f707640fd422583b608929bfc1db26fd4fae36785570e0512d62b680bf09694fa636984e90a694f9e3f68843908a210a9f2c6c902ae0eca9f1c6250e69064e33880fb065d06460c8819f03254f4e2c493d30c254f862d781ea8ecf22243b353df8e9a1bf29eed3c50f314f6e12581e8a7b31b8430948618056032c04f475b8eb6218430753d78b22162c22553d58b124f4e42e888710914eee9dd8798a7a31b8434353cf83a200d415981eca79b17bc30753cb8be20a8430753c98dc618423c1c7f90ebb1d743c18102a78f1fdc9e2c87910c14ef637186868f574ef43d553c3848a07a29e0c75d10ea1a1a9dfc5930b1e0ee4198480990124ef644387f2a7771d6c43093b98c82183a09cc809110e1e52096c139025a06ea9dbc5b7007610ca9dac66f0db60cc29d9c0eb02114ec62dc835b03d94ebe0e1819d0ae61e3c44a883aa75b04249d5c79b275321a43c153a79012221c3b753a582ea0292328c6290ca14e8e0d181a105c21ca41c34f378c560b8232ac6cf0a69185630a82a7054a3d2230acf37055a3dda308c6150af61842097c12f0375193e327871b0ca94e862f78612a73f076412b81f6896b18d425a539d88360b7a383c56d0c6a12e2382c7050e2e1c1a9b8c1df26e14e6e2b684b4a73316fc98c480f901e1eaa3ffc88710111d4e3a987fea72f221c3d548558dc6184a411c75d10451d5e3ab8854a72b17049c45393901621e441053918ec21ec29c7c613271b2024407c88710b91e8e44487a285b7106c16d47618ec2203a9c5c7a311121eb23d0c8870f411ebe43c87aea71307640ff477b908221bc3bd5387839a062a9c2c12b0252009a9c1c1250246009a9c0c6cf02be14d29bfc063044d4df63ed889511154dee078832e80e701cc03c8026871f0e3c1cd838d07322c8a1c7d37b18ce0e3c59e537b87220e7458d5379854e0a941479042a6ef46b4156902ca6eb0ab41499208a6e7191c32292b6a6e303c4333832ea6db06840d4818ea6d3068c0d5818e83d307440f4514f83b6165c1928228925f453c9b4892f22fa0cdc92253658e3e1c5c13d83cca29f4db41a6833506924572497c33b06a2453a463c8c712fe22e417b8926918f4d9449782f3118d4da69b69368a6df03c401385a106614db69b6834106ae45329b6d16f067a48ea9b5c2f513eb0c2c4fa5369a2be48cc1a2927ca6cf191432392f6a6cb0bd418588aca6c71c7c38e936180b6017c0dd535f85ea0c2c501535d84ae0b0a9add35b26ba00ac0179004a6bb4d6c7a580351e694d6e016803300723cda9acc1c9083d) (ReplayFast.packedGroup 6 0x19324a8cc2d184a30ec4aa895107b231340c893691e6e084c62054ff9026127aa7ec115031153ee311849e8cd719ac39a54f9808a07faa7bc045271153d63f688430aed53b60ae94eca9e71d843c854f1838a30eaa4fc275292e06aca1a462187ca1882552c5430e7a15d24a7c94f1549254e13a87170e360f340d59496929f314450b8c3b12a6253c62c874d293d254e50b830b18a9253e3a581bf184a254c4a783f10a860c2c2ba8c5505fe0bcc5c0862117aa30b43158275292e06ac1e6871728f953b613a949729b31c8c1e654b98d820ed2612d4ed29b2136462894b918491fa643a87e8984b3094a7654ef900a2102a76c64f29b1309650b8c5118760bcc5ea81c7184952560898c41821a009a612d4d918761d2c1e884d3188215dc41f884710521fbc3f8838b29b251f4a6c94950e323094108838703623cdaa75c8290a3d53a60af94b0a9cf04640c554e589b2193aa71c2db05c218bc14454e18f3e1ff2a6fc07d039e532ca6ec1b10295527e179949ea9b74e141c354d9a9a23152a67d4cf1875535e05684a0a98b3154a628c3aa9ab1b6c29c54d3a92a311e03e80de984b309462393e1887a1a6634d81210a3d188636081530822150c39e81c30ac620ec41e87db0d9a21d41da83b302f605f437686eb27c202142f8865b01d2183c42e939701ca2124138831f0d32188442654d198760c2c50b94cfa92a0bd45ea94cd8166532e03e94c9839e036aa63c127070953161858a16a93b186ca4e46d58daa058419483cea92f09d49ce5495962a525ca4a8a168a53055c29454c386460e02a60c28b057952fe0e780e0989b14ec62654bd80ae0892626c6c10e7a15546268157076a52ee3f0884328e152e62658a16a89f513c2ba54b782aa150435f8528a96b16d415993cf29674f7430954b1839604540c554a5a94a127aa57c479096952b60b486db0a6d52ae05a80e0a95302cc9ce54a7808207f2a52c46d0925526e34686fca92b2c54a4a8c5509b2526aa51c0b3291952869f38574a93f51f45ea549d8156127aa4dcb15292a193c62a54998c3610f42505497860a30eaa4ac3071875524e09a81baa92310f4234548f80aa01faa46c62b2739522e31a939ca8df204c250546984723dd2a33c8230ff1513e376944790ea20f2a1fc7fb0f2150e63d98792a853213441d405580a601540dd54258ebe1e42a10c19d10a1507e31484b6a82301040fb54098e7a150ca3854018c560b729fdc7e3108d4f8e07d867106614f8637585b10dd94f660ed93e2a7a3106ca3753b183aa513a9d7c42d283d4e96a108224864f106419353a38ac64eba16fc1db05bd4dbe20c9438a6b3106ca12489f83b6511a44ec2a9285115ce3a18572913700cc9d248998b624f4244bc5b127b122560ef936e911f0be4a34488d8ad6519a444c41b287d221e18493fa9103103ca00487983a25022437c42128211f162fb87c4908b06949d1483980724ec240cc1d127c107960e881e484e3075413845758ac615d21b9c41306e508360e9820c8413074c104420b83a6082a107c1d3041d11d6212847486eb104c1ba436f88260dba1b6c41306d90ec620883b085a3105416841eb83a207aa0f3c1d103cd07b60e881ec8643075c19047f1881e4d6220fc40f083d10ce210843289cb109c272444588461112270c42709c1138e21384e28a531594294449f8ad2127a3c7c7f10f1d1fbe3f887ee8fc71fc43f147d98fe21f623e7c7f10f9d0676422819c8f1721143c54807908a20623bec8450ef91f96422880680231f9400847c38fca1f0a3cfc7e50f3d1de63f287788edb1f943b6475f90721d7a40ec83910391dde41c8776904b20e441245cd90de1732436c86f10d9205e4378816900b21bc40247b990de1ee23e6c8810f9920a64408828900722044014875911e22323eec88f0fb91f2e44787ca909b22544264763912a1d8a418c8951061209e44a88269027225440947db912a1f6a3e8c8950fa121a64348874906f21a441b483590f220d2405c87910151efe43c87be8ee721e43b947bd91121ef2424c88710911d464438750903f221c40f471591361c52449c89f0e29214e44b871490a3227438a484f91321c52426c8930e29173642985cc8b1321342c4484b90961622424c8490b111e4e42885888f23213c2c4419d8f2206723c7c79303391d8e3c7819c80231d8c008475f8ebe00423acc75900211d563aa80108ea31d4400847898386158c2ba883d111e1e240a9817b111a1b04375883b112a1f6c1a383b2a913120c2518494876f10441db43af88220eba1d9c41107650ed620883b48a37159c28d451d8ace147228fc5670a3d12762b4849c894315a42504473884a11ca23bc42508ed11c6212847089cf109c27354718ac615ca2b7c5630add15c62b18570a8d715aca385461839251aaa29c41728c119562b58654a88b1c8ca22544383b6510aa09c1dd28a54dfe2eb937ea7e717dca0953e98ce24fca9dbc421276d4f3e2da93cea7af01649eb53b583be4ed29f2c41127c94e062b593e89e6f106c79b45578aae4e029ccc5c127314e7e022939e85bb106c16e42e388360b8a0fec1d903f907de0ec81f683f307640fc44b98ada12e2141c1dd05050a1e0ee8286850b077414245318ad614c2241c42d09054dee0ef937a896715b425944b18ada12c225bc56d096d)) (q (ReplayFast.packedGroup 6 0x56daae5c41708320d6419f95b79c3237cc556c6670659061e70a8187155a386420c84172a7237cc393871f2b6e37ec37f83410dc630f455395c587ae30baadbcaad1c3216c40c38419082e54e46f995b31b7e0c7c20384030dba0a34adb8df11a8e17c4042861310ca1ddc04f80c91a02571412e833b1bed571636e85b10be2184c43188690cb61a1a705c85d0c19061e5568419082e54e46f995b31b7e0114393871f0836382c9c4858d050a38546f895c5030e1bf42024e0b9c2a106420b95391be62ab4adb8df1051a05b470c85f12b8a061c6a38e0b010a572644b95c792a2028aae2ce190e4e105c38f8dfb0dfe0d0437183a7185d56de70c95b31b7e1c9c398871f08360adc70a86ff1bf60d043718c3d17ae0bd43268c56ab5302140514aad9c2a56dcad98dbf008a16fc9c4828d0a2e37f42d9886f0fee4f1455682b71a8e37c404285f12b51570e064809eab6f3854adb8aad9a8e37ec20c84172a7237cc55685151c1557061d385f104e52ab639384170e3e06940d684190a7605e4373818f0e062ab45598317154d56dead98dbf008a16fc9c482b71be20a3470a85f10ef2219cadb860f0b66145c6fe55b78c823842adac7730f3156cead98df32b6e0d0c6c483372b6956fe5e982f3142956ee54d8a9907b22a9aadbc31f03c256dc131431d863a2122a68c5df29a156de70895b7063e08ac09e8d892b7600e440cc10727562062adec0392b6156de18f81e104c156ce18f822b082e1064196832b2a72199c0738d891c320d6c01c85b92b63501c0f555af90d21e6a18fc31f1b7e56cc20c95b7183e2c2c20d95bcab53105c30980a30f0b1b740b68406863f56dc20c841b2b6256e46f9940d1bfa56dc70c95af1b1256ec01d95a90cb60c7c3c287c6ab73105c20c832d0656163c00b81fcab5356a41a38df2ab5f386420b84192a7256e46f9833b2b5d56c6ad88c1f161656f61768bc6ab77105c20c80e701d20cac6f955b7ab6e10644a783a31bee0e541cb8b0eab73386420c8e11129e0e8c3558df6ab6f56a46f995b31b7e56c470c834706763624adac1411bed56cead48df308320cdcad755b1ab5237cc20c94871b120ce4ad7c3a31bed56b602095ab8b7e07f2ad4c41708320cb419595390b1e199c00b8d8903fa38641ad8dbeab4f106420d80570441507e26b941eab4b0fac44055a388221b0442655a1834606ac0c4559f87b2048434d8317071a0dc444087d10fcd19be0ee81db05b919ae337866aab3b1a5c18b839106dd1bb636086ecab3743a4954835b22cd545e013946d2a2d566601c81e4ab2f1a2c3469422ab2b1a5435754fb815a53eaac9c7190e521932a99c53d0d7e1cf40e18aa507ee54ca415c1c7015655142bb4817839a063a386c0ab1056209c40b883b09421c34ac0559182d21b6c29a55358e7a54d2ac7c0af0162009aac6c15b02b22f5603b8bd4ab17054c36083b2ab130ff4a1a558787fa1c0aac2c73d0a7a15d2ac1c74b2b014d8e38d936305c156060e384cb0aed55fe3ee8852aafb55f4128824322d555f67dd82451ed52b1626484bd158955ee34b8372aaf30ab41539028aaef0ab4153901caaeb4184152916caae746a415290a4aae30aac15191a897731a54ab68883108620b42bb81950a392a065408bb90a7e2a22540c53d0a862a02ab7c5df16b9513e35f944eaadb1a5435940f581f203d40dd556b882e05740dd556982ba0f32a73c55b29ce54fc0134cc39986339452e84c5198d330eab484cf098e330aab4ca5909862912ab3c635017e12daa90c1212a412e061ff8b808a531b242945565899612f452255638abe1c0aab0c38d1445557e2c680150906124aaaec1210d3606743eb8370aab702ec10e82e0aab3043c08b8026aaaf208c273554faa9e058c1955555809a0832a92c6352a49554e16d81b10711553e0c9954f0659554635f8caaaa9f19bc29a554d8e424ed41c2554b82520e02aa4c2db04fe4e12aa3c32328d9551624f9543902e2102aa0c3810d3a0cc2a9fc1590222062aa9ec31727c954ee83a80c91fa154c60909530aa7303c4195553790ea1edaa9ad4712a67511c37555318ace104434d831706e254be3ec8892aa5b02ac0548c02a89f1cf4a27552ba8da0b82a94c42f085a14caa93c1150321549605f82e0aa47156c0d494b0aa431a6c1b8447f88fe059c29b54eba9d6205240dc78f1035547e090869b284154760b181baaa371c5c38d853703564e6aa8cc7190e36543a3c4c5430f11545e13b939caa2b10443ed87630766046c18a8384aa271f6c40983b3093e05342368536aa1b084416e82db0e525432a88c4a1093e171ca798476aa1f0844170950d83620e1aa85c5d700c61132a84c275291702fca455507813e54163bc87fcaa071d7c3d84c5590161d624a7d4d118aa253ca80c4bb0c9d53c601f8055004d534ea239470a99f06ac0714297852e4092a62c5bf03f152e62c68286989b09ec6264c2da0d60ab4972494f929e30b4a694c598e46525a628c83b0aed30b64a784d91859313619180269883015c0134c2582a6309261dc15902b6009a616cc55299e253a612c3e529712f56038802697030574a1a4b158e321c843814a178c2625463bc8866929f285ca78894f18a2531461d830505fe0bcc58a8b8117aa18ac61282bf058609a413a827703de254462c89558e9a) (q (ReplayFast.packedGroup 6 0x88600380090b5e061c7088799278a0884afb84532bba39b419b8ecd1bbe4eec11142218f324f14110486190c233e600382a71b25218667c81870012001c2d78d172b4e08ac43081e69a2f001c017803519e533e6003802f007a078419b834519f256fc68885171a6d33e600381872bba399c6c785171cf92186003803500121e649e28cf91af1088600380090b5e3abc9dc85f10bde4fca004c8611e4a002400385b51a2e061c11095a70456079c20c841b00ae08a42e281d11c223b1c211879510925794729865b0cbe3ca427b8f089a2f061c11095dd1cea001c19b95f490c3061c003828d051e2182110c2211e4921866fd8e30844335cc0038d2b005e16d415980091a2e3b8c04382210f2a1e743cc87ff0eee4f1423b80a310c2184c2a08ef71e2a122c71a8ea88443001c15985b5030e00bc0f493cf0456091c1108e751ca60d0c0a08db09a2f001c6b982b30b6a34ac01795d91c62215c12181e890af02143ce87772b8500262f885ef1c6257647714007830e358c0038de51ae657cc0158d2a800f37540c388572be6001c2f885ef2c05001e0c388572be6106420d80570452165c6b18d4300663614af68dc5006e373c6ea80672bb616a400480071bbe2174424865b0a2e37b242bcd6310ae33f40158d4290af358c0c38e1110ae00ac6af4cf99bbe17c42f78d1e90af061c6b18e3b0b8233cc0198cf92b96384468b84311baa1cc40db871f034a036c32696070c82376c42b93c51bbe17bc68d960a9bab358c6f481872be6375271dce3b006200ac6ac4e3b9a2200dc6794dd59af200ac6984dc385d20bfc5fc4d63ac1a58240c38731036e1c7c0d28dc32be6036c3268d631d5234ac7928d7301920ab471d86451dee122c2428f151dc617bc043809f0ef2219c44b850b1e51358e398871f030e19340db81a52be6036caf58dd50be217bc68f86411a35347e6a595d91ac5346e0c395f31c7603240678d111a3e121468d4e3b84ae106451c8a212bca57fc50a838d1c7557ae0c38e111d9a116c6984dd59baa377e2d481870c82183c1468295055a37ec6a54ddb8b52171c6ed86410bcd37560c382572be608ac708886510be1ddc3ab95fd1abe37542d48641055a377c2e38ddb0bcd377e0c38e111a2e389c06495d9013e021c75d4ddb88b6142caf54dd590be1d5c432877710ba4e5c0c38085054209c404f85a904ae57cc11584190c820bcc0648c652bb6342c2f383911871370e398871f083637946a18de90b5237546e185f105420af4326864116da2e8c30782f31bb3583c4324dd59bca1904b048dcf1bca061c7088dd51bf60a34aec8dd90bde115c6ed848b1bbe021c2d4860f10ca1ddc051817508b6361409f8cfc9abf33cc22d8d5eac1f1ddcaef560d830e582c6f28e111baa569c22d8cfca8ef076ca3b4e919a22116c748560b830e076c20d841928ed58260c38e112c1257cc6f284531ba958260c38e111c6a57dc695560783b6106420d822b28ed38d60c38e1108c211547634d93830e0a346fd828f1c69363eaf28d8f1b260d0c71d4d8f869e363aadfc0392b7e33e2b02c0eb020d580e6e195d91bb158062cd828a9b1f0cdcaf28d8ea873021404393f39c42576474b45f78bee50e49f955ff882e106450a8a2b062e2882afece111d2257cc22d8d10abf70e9c5c855f993be2d7c1798b76abef114c2308d16abeb57947294dfb882e106420d82851bf60a0aaf9c2592b4d57c657082f315d157be3ab85e6abdb105c20c80f1066557ae69b86ab1a1557a6355894eabcf166c34755dd84b6569aadbc4190745088eaee85f12bb2389a110c4170832106c1108223003a56daaf2c4170832106caf1c32d0656165c00e8228abc3105c20c8eb5155a38faaefc085013d577670884531d75576e7088419083617142e3822900ae345a9ddc5ef007a4eec0f655d9882e106caebc60101260a2aaead5af1131574e2f88848ab9f17dc23a55cb84ae4ff2adfc02f005a3612adbc597066556ce2b480ad0339206607483431031386632f88489c2b1c9c0d684f50a0a14d2708c419083637f62eb8063045137ee2ca801b0451351e0438d469bef18fc3074df380b211326f8c0890bee11da6dfc087014536263fd84329a8f1e743bb80a29a03105c20c840d81f619c4199431fab6a027a164c3950367041ca398684830f105c20c831f2b6636fc0c381b31a8e00ac01b80331a0237f46c4825d2a7237dc6f9833b0a2e38620d9c7310e3e106c70881b30592385432686412b7d0b260d987310e3e106c5e58a0b05ee193461c41b3881a0c7c03e8264830f061c6c482c91bf6572c0d942c9830e573c70a8d892b6636fc18f8731036e1c7c0d28d47055a06ccadb8df704ba340406d8e110c9a032432089eb056e10041648df083673854398871f083606cc708864d0c82574661c82f317a506ce70a831f0e621c7c0d98e110c9a1904677c07d142906ce20681b3034a052a206cd471c2a56cc6df831f0e6206dc38f81a504ba340406d8e110c9a03243208a148593351c70a8d892b6636fc18f8cef082e1cc40db871f081a069420c841b2b6e37dc12e8d0101b6384432680c90c8228ac51c8a01138228840a982c903820c5caae8a4cab9f3854ad98dbf082e101c202816d051a0adc6f88d470be256a43bc88671c2257362d493b8ab6f105c20c833906a6) (ReplayFast.packedGroup 6 0x1fcc3fe8ecb0ea21e1c2218107063621222a5cd771886152c6d98f27197a3c5c6378c8a999b0f3c2034c8b9c661c940d7856b022a333474683cd0dce05e46458aa707a62b02666c115054217c46678f2d112e21749cb8ccd04e5333e08a85171d5a503c666c3a5080d31be2a58db3197a1c9438e8c6e997b152c64ec5091b65322643287fb2829310e2b5856d158b024c30084828f03199c198454b9e4e00cc07580ff18861e0c756850b02061e0441a84891e5a1cbc38e81a7035e15b478b818b0dc2152c2428efb0c962b123c1c03301d6109c3c19414988705d478b8489090e3ab477d8a9d08a23b2a565c3b908092b262b595ea953b15ac2b684470892165400d848291df0ee420148ed807a3612474d4730d0d055e0ab8ac91d5a35dc79388ef090e3b943ac8421282a1ff43bc80370ada57d447641579e2e2a746d9815711d22b2c475c1751aed23a60d794b082af06bca588157153a51346d98f1711d239dc0da872b11d60d2c1a9834f06723a347968de71caa1a3434594a7008207fc12c83fd070e0cb254ecf17022a32244748a9d0a1e3cb254ec7250e3a19d437e48eb8ad6310c29f8a9c91d323a42b588ea9913045478b87250e3a15ac6658acb0a823354637c50f0df92d260dc81a70ada2d0606d84da91df1cbc38e88ee95931cbc38e848b11df3bec3258cbd2bed23b61568ed691d7333c29f8acc91d315ac29e85431591055e3ac81568fa7136432947598e5e1c7432641578372069cafe87591942055ca978a4c82af15ac666872f03720bcc1828c0716964e741709497042209a41008c8918de335c622959d02ae1b241e987d30fba0ed23acc28d19e21cbc0dc81a70ad615b45a48c9d2afe0c1c17a8b4113a623ac47788e911da2c0406d939d05c209dc13c8d77027a113c5ea84831b663b2c0738ee500661104043809f0ee61d62abfccf1169232740dc81a7146654be0a480da993b0c241858b3496932d243a3872f037215842b5856d0742532cabf82f706162fcc6488c9d194630cc62f82e1292e186c34b82012a5e31f2abfd57f05ea28caabfc72f037215842b5856d147e283c52489fb143a293c30d82e1292e1a5c1008a272a5f5674364952e969306e464f830706162d24a658a4aaa7b1b24abf953cabfb57f45d88d77055a3c9aafed5fd05fa0c04175872f03722cd45f982e104ae3c9c1538de6abfb57f40dc89e7173a0c1ca658aecabff06542bb55fd86060c2c5ce55f78ada32ec25f8cd0997b13242b684bd197957d606184daabe707243a586bf0a7a0facad287e90dd557b6163820a90b321a442c55eb885e4fa2af2c35b03d557866b0844f1a91577602c8448abb715b42298d6108c2112402c8cf6ab7f1cf437755b98bde37562d98dd4a80f076c0ec8260a7e7516c35953bd87420e1a9ddc0d909b54e3e1d282889ed301441054f51856620e2797cf2f068a0d1c7a54f2f9ea20d6c7b44f198b0a139a78ac8111e131e1c0814efda7aa37da77bc357055e07b2775c597044d3b9e20082c29dbb125c7484ed7810e027a766c1471d8f04dc0dd4ebb87720cc2748c0870bde11d26a7c3591a9e05cc43b9405276509ce2f882a104e539f61bb82269cdb1724aaa4e578f461d52724c377065d391ea0393ce9c8700f40f64e35810e17bc9c784749c57082c18887bf0f49389ea3384329c2308b40f44ded8f3a1fec01e85bb086537a63a2841f191a1aca6c9ce21058e001a6c7c0ed0cbe139a111c22303d935fe2f886129abf0f645bb4c8d8fde2212645cc8b191a14fc5594207800e074c393871f0832106c33a86e30dfe2f5c9e98207184d352e1a385b70076352c3fe84329a9703a46a1c787020d34f629184e68593357c1648d429a6f363c4328612859335e46bf841708320cac196859b0836007c145865701ce346c69b80071b2634f46ac8d4b058e00ec1a9841908362f1c1648bca9b2756e46ac8d5304ba33cc2308d729ad71e841054d379a6e16dc2d88eae9a6f105c20c8d370b662ab47974d5f862a357c2dd85b92bc1357e6c98d591a3634f46808d6b007a376c6af4ddf8be2183a6edc22d000d37562198dc5a78e183a6dac6570659364e6bc8d7e9b1f1fec9db4d85844607a26afc35b1abe07aa6bcc41708322ab26b1c01f0655357e07594069a9f19649de4d37862a578268dc417083254e267cc2c7061d1d6e3558684844736243ce4221856607a20c3c5f1112d001e0c395e5000d0026043852308ed001e1108009030e3844721800708a638fa003cd370442346c1118007001216bc67c848503d2395c72387990c8217bc3ad4d378442001c01a8d4e844708840c38e11044657947214d1f83ce21869ee860e8447002422b818704425794724422199f2218400380090b5e061c70882231a3607a41108799278a377c2f885ef1c4e576475d4d1b8012091400342218012088c67c8861000e16bc0f48799278a115c6ef86410be217bc30882211c56576476b4221844212142458edd0dc2142c7754d17814615049d042239af2061c7088ecd19f208844308007001216bc12281e90f3a1ddc22b8efd090a122c7738f19010e027c05180c902ea34c409f8db48443001c0c38221051a37ec111828f1a95088e1528006844300240c38e110442019c71a8e908443218400380090b5e061c708822103d208acad395f71a21)))) (q (q (ReplayFast.packedGroup 6 0x3544306885d0f4205046aa8ce11a92113c12c8d8c99c31724163836304113226293846f191233840ab872f03721c742b58d711afa1b843738d831aae16fca7c82b72b964e746a6864d1a920b1c3208c0f0a7a3042670c1570e5e06e40da871d0e5633841c38d711afa35546a486e10dce360c6ab94f926e20adc6a8939d1a9a19341b182c70c822f7a670cce1290e09642b6844f02ae363667b845b1ac133866c18d710dc235f2644c52708de055c397871d0c9a33846448d7099c315ac6c68ce09913363408a8c889b1b19046be4c899dca2b722a5cefb15b9149e6a0846f88de055c714854b1c5211bc6218d8d0a4e055c6d785f10542362c2d48c891b7a13dc2858da91b463672644c5f10542075464486e11b3a13d46d484271e59152e244854b1b3938a60ab852708de14347148e331da213f475186590a2a3ae2719c4fd0b52310c7688e251d5a3a8c0ea82a10be2109c77e84871d3d38a62868c431c663894621815708a62a747144e338542075428681570b52310c27c8e3327864ee475184271e2e217478553b982ae143427c8e33278616a49dc86570a1e3c4c32f940f1cc20e946bb53c382ae17242e3850f1ced4ee621085f103aa4f0a719c5f103aa16a49dc8421191238cc7838659278750fca0a53b98be20a840ea85a91d463ab475384270dc23cb632c93d29da3114c2308a9d027e3462644c4211912061a6dcc2c71c55149e0ab846f0a4e36e26cfc22b2819149e54e8ed108b6149a2a5c54b08a6367a793c7fd0ef2577a78bc5f1272e2124139865f0cb20e947208d8f1d713bee6708ee58a7e339a71bc1571d961e649e282a50b5e11bc6218e371b1a3bec6dc4e379886078415e872f0e3a19340ab8ecb0f324f143ce8777054a00d42d785091e2e38dc77295de9e2f15ac32093b90c222eec5db85f10a7a38ba785ceb31c4a3bee2f893b89dcb03242934ecb806a16bc15293c29b8b320c17b8be49b831aac5d24da7886654140514527827e34d2237c46f0a12149a6d1c4270c823714a0a4cfb8b92013411f820a99db16bc9ed4ac38b5e07a2354c5c90b8e17ce6e0844f1bad149e23785270be6367422981568be7122c0ab84571b4d149e293846e8ac318e426d454b8ada1184224805919f5149e0ab8d9f197a33ec29384611b39149e2458eca88df055c2a58ebb1b5e368c77d8dbd1b5e36742d5803708661fcc3ff8087034e06bc0c5846f1dca11da237cd8b0b5600dc21987f910d21fcc2128ced0ac215ac29185271b5210bc9f48d9103ae196c78586a30d5221242f9846f10a220b456184530a352b0e2b68cbb0a7e2b0a6c5c56d0b92171c6c5844f1b3d3c2e32d86810dc236e277dcdbd02ae16ac27a8da90cb23c2c6cf85c71df53c2e2b684470b8a3bee0078ee58bde36e2765cda708ae367c65e846319f53aee28684929037206c24f400f8a461094004880d0ec2208c3c8800f09cd3ab62b685c90b8e3a36700844f1d2939de2b68e1b089e3b5272acd291c8732f47624e338ada17242e38de79c1e113c7624db3829239aa68bc5a90bde00243ff885d2771152e6d98daf1b4636e404381570ad616a42f7854b1b5213fc3328d9d09e200dc21980170fe61ff43fb87ff0ef24f1423b8d17051a0acc0ff8d868a9717bc212815700121ffc3f9885d282a36742de8de7051a0acc2a58d869bcf17bcae64db38a2e124a6c7c6671aef03c41984d17810e345a697c25d294d33c62dd8e42999f16fc6454c9d8cce3aea645c041271123ae15095a92a0a21ba309c65911d24eca26fd45b0d6d0c6e15095a882af0c6c7728f270bde33c475681571e2e137c7858523193a184c796865909ce00340028477101221ba309c4df1e16055c78b831b1dca148c6788ead1e4e32746c78e5511d636cc9b88c8b0c26379a64ec5ef1042208c40587f908ee000c4374c8b91d636cca438cf11d5a06d4395856d277a113c12c8ecb08aa34ba309c8eb1b6633c475681571e2e137c785831b1dca148c79385b30bde00f443787f30fee1ffc40f93c508ee363c0448e551c66199c078833107723a3437382b10c2523ae6788ead02ae3c5c26f8f0b06363b9479385ef007621bc3f987ff199d137e0ab8f171e4e33c4756856b085e4fa472a84f91b6600ec074886f0ffa1e1c475810282af0c6c7728157010e35da0abcc9d0ffa33c475685091b6600ec0ab831b1dca3c9c2f787f30ffe11dc6458f0b09be11d42128e77087a3b2a73bc56d089e1124709804b03a60042645ccf11d5a00ec64e87fd0f0e15ac21793e909f639546458f2c9a8701649ff4c9d9e4e33c4756886f00763272678c50b1e5a13d4785865906363b94282850d19e23c5c6d9880d0a4603acaab4cf189ea3c2c18d8ee51e4e17bc2828f17199f00246bb4cbd8ada5772645c0e9068e041a637c597065d152e02393888637310c719854b1e160c6c6d9850109fa140c7568f171e5a16dc6bb803708661fdc9e28f27030f0a840c3475d8b3613c218dcf271aee00cc6218e33010a15ac216854b1e164fa472a80e905420c6c75684891e2e05d4051875d0ee90c6e6bb80330ad610b42a58f0b27d23954074856d08420c6c241801f09e219947969415068e110e6a187fc863716cc2108c431c6617c46bb8033010a15ac216854b1e164fa472a80e903aa055c2ca859b09e20074a0a940f27fe) (q (ReplayFast.packedGroup 6 0x88aae9d57d0482093c7ba55cb810a17c413843718d2e0dc2ad8c5752a861282ad7c15f0a6956161a783531ef155fe0308448aaaf06a40d0818aaa5f51cca9784c1099a3302a97d473148212fc52b551d8bf2120aa39c4cb099212f4521543f8b9e112aa07c05d03754ffe10b8386a7d30934abe53ab898232528edc0ab098a12727efc1cd016206ea7e9cfd31fbe4eac22d91da9fbf3f4c7ef8fd508ae3f627e9cfd327564fa48ed4fd39fbe3f4a9f4d3ab08c64bf28edd1db26154eae22f93aaa317114c22e918aa7b74f6c2298451268d4f6e999845d264d4f0e2e4820aa7734ee41a1835b24c14ee6892834521b1435e86b83450686446286bd0d706b649529d6d3ad24d60d6c86d53ad868a0d0c89853ab88c2115499151db88c611649804fdfa3b63fbc2298fdea3b711742288fe29e5b118422a91da9e33001c119822f1ce93c5e33583309e1715b405a81ba9df714fca384ebf906a2082669c5630ace334a329c65304c6189c1144ebd8c5a1692759c0ab098e186c2504e8d9d2217bc24b85610c1d088e01e82229d0b1c6c39186fc9cef073c4468e2917a938de0a983dd0e86070c29f9471107e20ec41e887f0fb61b3435c93e5068e05ea714c56b2a3938960aa8e069c2f070c0bd4e09838e1314ac24e07838605f2702c301061627a2701c7432ad938061ad83471b8d34f60758d3c9bf303ac0748e4a9b6715ac33284f085bf340c28582df1d65368e333868e9a8300e49d681ea85bf340c2858d5d1a06142c0f684231b4636cc6e985af1a8237e4712803909ee3a8c15381e90f2a03ac0e880850ea2013c68a82df2b6137e601c84f71d460a9c0f48795103e1ffc0758c431d3635746c585071d4d3506293813f1a8136ce2858d030e6607b47728d409b47340c3998da31b3e3b941288d149b47340c28582451ba53676413887a9b1f0d3c0f54d4984b201fa399c1ed1a921cca6c5c5231e3200226a4cd8b1c12160c28585051c36383c2d586591b1e35242428e051c2e003e2f7800e9b1f07b422b8e069b1707b427a873388a6380216fc73303720d6c1aa834f0686362c70d8e8f1cfe398402b825b06ee39f42cb82de9b170d3c2858db29aaf114c6a0c45b1a29340e22981ec8be70d6478541ed9b1613d46d185050852363c73b8df903da340c6ce85f30c1a00b407f940d1a82095ca264d419aae380c7078d41153a1dfc702881f1a7935066ab810302ea35026c5cd8b03da118468145f38ada17ca6cecd8f1cee07b4681802f049616bc2308d8b0a1a149c6ab835b2b61363e0f68d0308c2142c6c54d8d87fe1c026c5c56d1d19355e07580e91c52368c3388d8a9a9b4eac6fa41ed997a35346eb81ed1d7e355c0618d41054a3b2c3ce877708de00cc44d8ed71d8a121c75e4d57997a07b475f856d0eb2136a6a6ccbd1b3907b665e8d4d1d0a380c6ab8ee51bae07b46a04d4d9b1a32f46ab8e031dca375c38e84bb0e5e194c02b8d8f0b2e1ccc0dc8e3706860d3c6c58d4d06ee096c16fc32d07720b7a71bc6470ada30fc25e8c4e83db363c2cb85af1c6e38a41aa8039055e05cc9d681ec820350140804e298ad6039c07584f11b45355e65e8d569bf315ac32c865b1b464fa46c54d579b1a36746eb8e7706b605246ab4d9d9c06363c2c58259294d363e6a18e031b3a362c7148d4d1b1e375c3068ee51cee36a61a995e89b1f350c7018d8f1bf236326c7cd9d1b1638a46a68d431b523a542858d8e9b5336746c58e291a9a09242d7803d03d61e743fd803d0b5e10ca6cecd431c06015c0da872b062a05246a68385044e08ac12c8dd70b5e0cdc6c680e92b79355eaf48d4c8d532d4c25e8b448b0717142e485c71aae340c6a18d9d0b92171c6ab8d030b0617147018df90d520964a538ee50b1e39dc1a98359068e35346d48d8a9bf30d0c1a78d8b1bf23532772c2592b593ab600e832e9b531cbc0dc8e031d0a0ddc197832d003a0ee49ce82289b1715b46d44d579aae11847564d5780ce362c76885c51aae171c2e48ee50a1639da772c5830b8e17241ad8f170d51160e2e385c90b0605246818ed10b8e17247728ead0af200b479686a91df61e74a02960509ea368a796c5c90b8e160c7728ead0b8a355c78bcefd1c053c2e0bb86e50c253bf612b940c9df7092c0f54ee58b8e17242c184610292340a768c1410a4d38cead781ea9c5332f47018df984b6015c73e4df58072041a6d7d3c50c1536a6722844f1be9160e2c18d8b9b1636726d1c56d1c12113c7604d9d8b92171c6c64d8fabd239da6c5c0ff2899160e6c78ac90b8e32f4760813f1b16367407585c91a9a15e408393a9280a1fe443b85831cee142c6d145838af2160c3ad4d9d9b3a00e43544d9d8b92171c30680331a81363e2e485c70b8a06d439583851b1e362c6d48e031b3a00e401686a91a320964a214da98b8a355a6cecd8f1b39368e2198eac9b3b362c0da872b070a171c2e485c5289a32f47018e45288608ac12c88190d51363e2e485c701fe36362378d409a0715b468c844f1a05355e2b684469a9b15b4737844f1bf135062b695e08d5315b43544ce1848a055a42cc37706591a1634288590bcd1836306846f1a82055c28995db1ab932260ea85a92ba5183623781570e4a1c740d7856d0a4e322436e86fd0e06521ca7c82b704560a34ac48d4d1afa363c2f885a90c82) (ReplayFast.packedGroup 6 0x45cc4f795a789aa18da616c58d0b161c8c38d85c10b7e095c12e86ff185a121cad391d720fa3f6c98480c90056021c04f876f0f4233ec162845b0c6e12a498155a788c20504b0e4c2d845616342c58493094a18dc1628c2d2b4e41f47ed9315263603240bc86e52c3727bcb0d8a88ab4f1724230858f0b4e58747a495a720062e0c1a095f71f521fcc9bd87a106c20822afed1872bfa098c229939f232157f612d961ea387116c8c85173858a0b543e2914a985b475c2308f8c91ef1c8c38d88f70c8230b480f91c304c645cc8b885bd09161bfc8be91770dc22f0a8b9d5fd095245caafed3d722e7114c8b951c38b1a162c12d8f6d019227ac26a86370426116c2259172985b190411587230e3617042df825704ba1bfc5e18c2d090e470c2e495fd1e7a3f04b158fc4abfb16342c5804d2bfa03244f58e2b09aa0b1431b55fda0ca41a4a27c0312b71470e8e184611f0130b6320858d0b16124cafe8c2d094a17240268637058a38ac0648aef88c2419247bd17b0b8223da479c8f3258d23de963917b04ba23ce2308fce8c0b2bbc302889d913a0aac154902a913b407c156917a8c0b17042df96090c0a0aac154889d20fa42a4809925f276e40e43f982390f4258b467d93c31e9201449cf90868c0b58242df85c10c0a08e4128944f055a50ac92f90308c0b1c8c38d86ff0b4e58b4b178641055a23dc5ad88f3160a50ac83a90652016181416a93b720621fcc3fa85c90eae179c33b8848ac5f41cc96392fb22064dd49db925f0fe647343d09464ac5b16342c582c505d20bac31b84d513ad519667d93c31f9e0144969939f89524f5a92fc58d0b16497a577caef273e5194b148239227e19042f28bc0ac5700dcadc562995e6177c57a54658e461c6c2df86ff28ca08e412896250c822f0cb13c6e328223e3ab12d4111f195196b0487230e3616fc37f85c115e62bdc320946528225872b04c04503ed569e80186e51ff5519657986410b7e17042c6858b28ca121cad380c9005611844e391d7261213542e4804d010e18dc04f82c51ad61dbaad3c46120f95196230931b0dca4c529cfcaef2c1217049cf823904a250447c0539f95e619049638461289d2bbe391871b15de4e7cad386ff0e0616f42af946504a22e5c320962396fe2a141f48ba2972f16342c58f7700ae52f473e82d52c26456c8a583a7172a17845cb546595e61904a329621a30e587e2308f76ab4f4e7c2c7858d0b16587c12896210c82569cafd56218b1a162c7bb8057297a39f416a961322b6452cafd83a7060e2e42b0fd39f0b1a162c5798641205651947bb80c9138e135431b82d901b60734b0a54658b1a162c02b94bd1cfa0b54b09915b22960e9c573539f8b1a162c391871b0b8216fc9cf94110dfe5194128961d0c8257ecb098e7d002607dab0ecf4920063f6c7b08037276e05cc1ac87fd0f0e1de4084960d801a028aa32caf315ee58345318ae905ea5194570961b816658660e680da95df162c391871b2c2e16fc37f8aeeac2f45ec80f864115e609447b694bd058a0b548a185f12b96203cae64aef8b8216fc577864115e62f0c12894111f823cf46168037090e56e47e24aefa73e2bbc128944fa8223f3a577caf72c2e156c2a68af114c62bbc0e1944eac2f440c839819125e605d4531561595ee298cb06c3f115d158268bd91370c8208e457955fda3921b848e755a7ac2648161bb8ead1cf9471e4f58305174530b67e886e11f95227e44f8c2d240a0aac8e35205ac12471c3208c2d23cb2f0c5bf83eb1745478e98784611fe5471e8ce85c104ba4c342308ff0985b45d42e0825d258211847e3489f913e30b415582a9212d227e44f87230e36481411c91e32276471c32085bf0dfe4792902caf30c824b948ce85bf269207dc571804506b2448a44fc58d0b16227c902925f85aa089400d8286913f16342c587230e36583412895a7113e584c92f86ff0b7a16fc247919d22ae50c432095fd228d227e391872f0e360ddc73e889f002607dc7b956138e460f241e582d52c23023c143560d95e6190484b92e5233a17049cf8495224605cc2ad8a62a4bf1634b03960d2b4e497cb07c2d50509497e92f86412bf72f0c5ca83d91745497e92f9227074e57ec5ca55a784a245d47e380412b4d58365798af715ce1904972960b87b22ba28f2cbc30dc64792b04c7230e36526aafdc641060e57ec92f56078b1e162c1bb8e7d003a0ccab01c15901f957f61d38b94ab4f07dc8ba5205a40a0aac1489226a40b4b9414a92049a3f16d468f4e47806a391a2fbc4250bed545e3379516aabb159caae53b185424ec29d7c5f9275d0c9e2d083268eb716ac3ad4d4f8b62353a6fbc5a91bed513e29e944e8e1b1304386481980722062415c4c5105555ceabc95728f130f7c3c4489fab4e227a77dc1c31df5389629f8e24844300d41104d8f8072363a7a8c1d11ea157de01b8432ab671054ad955c1853e57029b1c0bb26c553b61fd94eca9371564a4d5499897e52622b9c5630ae5572e15095caa7ff04ac9ff4ced805e33b2736c23f1cd94ef609393bcab170f94ac54aa583862a92a0ac42128291f160ea87c49073074441c47f18e961fc2a0fc0ff0c19384e05a941e8aaf15ac2ab47338e66384aafac19f03560382af0c45708ba45faaedd5db05ce0bb446f55db91ca0b9448542238b76))) (q (ReplayFast.packedGroup 6 0x96c9eb913d2052463c028843f04161e9c3bb948302f2000e052800301412e661558ba705ea2dc418589ef01661c8c13182d501b658940e683cd15120f5c5cc51e585564794155963f2c8f1b8c8d5564591e645e2b21c1690a71590617f82fb167558fe57b8307174d589e2628baaac3753444f18307138d5346184830b15d123ceb1b88f2a2e7117c97148f38e461c6c37f88f304ba53448b996270dc6586ab13d4d111e60974b13961aac7b516c2bb561b97062e9c17a830b07d2586cb035627a73223cc12e9001006219149a394d104564004b1d82f50616589cb03563b8b1a162c5bb83f7214e032405289e30ee213543de8637058a0c32a68d2f929a22f0c5bf867d178153462e088f304ba4be41c586450c86534417a830b11ee27bc5b880b301b606f420f94f5177d23de97c86e125e2142447b48f391e658de15682ab20e123ceb0485c10b1a58ccb1d88f3060e58dab1dd2f9258a440401d963b17862bccadc86e1060a0bb496c92f116da18d483894150ffa15343bc84830102027ab1dc64506160c1c47b8af6ac7347ac11b9000ac6717045d18ba715d2191418488f70dce1b8c9a99131214e05cc2ad8a7e91ef4be4962910125c61b8401d93b725e21ff4243877920e23b5c96c489f8c0a4bdcb19889f26ae4adc1a6841d11ee2ddab19c5bf2351227e30292f7113e58cc8d4486b8d2e192435b887f10d558d605982daac671c8c38d86ff26ae23dc12e82570b1e1cc4391872f22e6357ca6882f50616581cb1982d72c4e2e0c4f783e906b20d04544912f24d205740e6937b06f206eab13c3eb2c4e277ab19c3cd03560b6ab03cb5f07d62dc2a68cba716432ddc33e8ba4913f181497b889f11ef0aa4852489f8c0a4bdc44f91a890db21044368648913f1c8c38d86ff2c124d5c897835916fe23cc183889f23d208dca088ffe913f497c47b922d2c0e2e441d392688c0b181444f963329a2227c30296330e461c6c37f8b211139480616a826096430a5415582ad0c82170459096352c720bfc173963b24020994677ccef073601f452e520184b20b54900563b982e30648138bd2a4033e4c2309200ac7341d465b8cb50cfa30e2590c729052a0aac3209635049e2cec5ac83950d562c84905812724be0e1ab1ac2ab055a4142b19c641174658cc2df963522be46965bf83eb234a2f0ab1bcb7f07d62f0ab1ac5bf049e2bcc133826116fe0e345c6807d042227ac1798b6cac67190438d8ba30e461bfc5e18bc12c661074371917322dd58ce320963196fe409e33e839b24f9227e44f902729a316fc44e5027913e1814813917b22da46b4148824f083a1aac8a58b3d196a098416a962ea04f1c6c39186ff2c62409c18094d107ea177c65c56318e5216442c7872325f649ec355824f188207cc4a7833b06a6490c88180f11aee0cbc9ff802702ca0f3413f962f196a0b9c60b562f86020bac5fd4c4196b20c0459e489f8c0a227c8bd916d049e10745748ba304ce191c8ce939f232231042de8dc188a6461a620d16d1b8246b244fc7290e3616fc39186ff113e31048b994d12bf60fac2ef8bc4abf7177c5d24d5f9abe47068e083eb07a62e628e0cb9107be2e9a620d2fb24f61aac5e08ba5129e0bd41c68b6f171e08449b7489f8e3616fc39186ff2c5e57ec44f96290472093c8e0489f8b7e1c6cb1787230dfe164492f83cd02ca058444f824f04a23ef40208c40abf757ecb1885e1060e2e92b18cae915ee0f64573562fa5f649ec355824f15e9584e2c7858d0b161c8cb098377065e00740b0822905aa0f32b0ecb7f2c3a2e52b16ca7905ea29fab13c0b316ee036c1f881cd14f558960cf81ab01b5588e079832e9abf2e0c6af8b74ac3b0f4c5d1561587a62ba2b05c1cd03112e5e229906691e72bdc57183eb15d1227e57b960b15ce0574b0a46058c0a227c4798b97113a10d432396232c392e5e2e0825d2c4a0aac5cb562584ba17043239173172f11742318fc091e7191c479889d172d585e02c844a972f191c479962322f523ce391871b0b8216fc12e86ff11e6409c8b9489f8c0a227c5cb96170556191cb11d1e5234b1c8c38d91a50e05585e44e86470b162bcc11c9617226d587622e9170972f191c391871b0b7e1bfc5cb82ab15e657ec5e1823904a223dcb134b97972e0ab42e094112c3d2e5e3238af304a2504425d80df1e7a033c4f5489f8c8e227c44e917b15e608e41288b97227d227e32387230e3616fc37f889f204e1c8c38d85bf0dfe2bccafd823904a223dcb1243218cb603a419048f78b1e1634391925f2c260f341bb80f7065d227e2e0845d258d181644f860511ee587415682ab113a170412e961fa0ca118479e561d913e23dc302889d0b82097447982a920fa57f62308f48a04f409c1fa83ef1871409e62b83e7196d30b631a943e91ef181447b8c2d0c8245cc8138263273e57f4391871b0e062f0c37186e7234e46342de84532305409e8b990272bfb47948d2c55f2c45409e2c7858d0e461c6c38195fb1786584c3738377204e4dec0c890b902e62a128b9c7230e3616fc37f91e4985b23dc6169173091657f28b9c8f7185a40ac391871b0e0646940bc917304c658742de91ad0dca2a2409e8190ac3b461c24984a527ae114c8c8517382f216342c5825b1eee032401580a50ede4e5c23091870b7a12148d691970dca) (q (ReplayFast.packedGroup 6 0x2f041cd93992571181605086a316fe16fc5e0964904ba0e845c686970c0a12ec06f864313d518165d18bc1071618143a281c509be2eea321c0d32c764002068d0a701924002050c0d101421a8c32187ab039e01f45cc47ab83ee591c020889e8c8716fc394871b0b821c8cae096370f562f1432192b8978b586c9de88588f5758dc7d482c52b82586c10882d510b24a1c8fe905f2b961eaca0a485987220e6c5c340d181421a8cb26825d0c8a16fc0688fef10b24004391871b2c6e5704321c67d29362f12068d64d04ba3d8403980a10d465934b29838b0c8619141e880d1061659540e489e881a3278c06883a1170e1a5c1c586b71106210c2bb8ba0acab0c2cafd89e8aca75934ae08ba505ea53345b7564f887a147ab26c1f700823d84b0d5647ac8e0bd41838ae0ac8f2ba41788b648d872b8c1838b768d4702842df85c100e60f4432086c3178259345bf96472c9e2e8c351807d1f5e2eec0e4845d2bf51a8e3208ba30e8a103cb238911122a169c30b89eb05e607145b6841f0c6a1fb43f38bab0efa201c2b496530d462134a97849eaca74a2c7df8075287e114c94a56518d2e1acab27c64117462eec0e484632bf559365e0964b8bca2bca361c0730142592c12e864117462f041d08b8d0d2e3d843614849839257ea361c7450c822dfc1c583d113d6071420f87eb10fe593224fc5ed0156035424f84a1010e171c307885d0ffe21243618476ac9b58ec359564b8c8259260fb8041283b2bcc5d183050c0b3d844f540a18142181495b941d17822dfcb23c39b174559161cf8ba2a83b181495b85bf0e524d5c2c8964503e65074b23833b06a649a489780f12b1e532ab23c94f16ee0bd41ca8b5f11e62dcaa0ec5bf26ae4adcb1b95c107365072b22d2b703ee0114020912f1ffe0d4c1268ae28c0b18145bf85bf26ae2f04b1dc7230e364e6633e949b178518169cc860504ba3d829ccc5bf26ae1c8c38d95c1273258de4ef830b16ed18162df93570b1658240fb912f002601048528fff019218147b0c1cf173118164e389df046e0d1c8f48e7d24d1028630280a11ec1469694484611f793d862df8bc116fe1c8c38d8ba30736469495d40a18c0a16fc03983d10b161c8c38d838b014209747b080df09762e640de81cd1746102c5dd86fd0e961fc429d94a097332e64b19c1b101b558c622d8461260551869fc8636a7cf51849f387f0abf71d2ca7a87f0a34b19f49b48bc29ec32e8c5e089eb0b1616fc050825d071617041e881c50e8a107c3f68843234a15dc5dd40a196fe582457981f704720944009804120063e340508f60a34b034c22e8fda8c0b1814afd91a50bbe583e5d2830715e957ee2df86471f5218d4ae084db290557065d294d1861627b2a41d2a70d564d227f8d09701923fc247bc4d501c51816302825d0b7e170447b91a5a99a469247bc7230e3623dca0e830b13be4e644f6541d8e461c6c5bb8ba5273319f45e293698ab21bf28d2d1a505ea57ea8d2c5df16dd3ea67d482f705ea278a7d4cb65061627725e2cba7175f0c2c4f746058b7e162cb0481f7002601043024b2184a2505a47bd31b08c2400a302d61b0c0a0bd41838ae1113f02cca64460595d22ddc12890031ec2505c050c3471cfa3ea2039c605113e58dc302889f014201cc47b8ba322f210748b544df89be15da47bd1790e360284391916b083a23dc5d3868d0dfd23de8b5841d0c8a466c37391a30916121c8c29029232a00dc47b826722d62ddc1a5813f217523dea688ae91dae08d4178876f227a4e5c92f95cb229123ce10893bc90b316342c584d5299a18da039c71b0e4616fc37f807317462f0c5e08859083a1b8c95c48598b7e58c2039c5bf0b221c8c42c88f32c7e2e9c20e82f506162e0c6af92b916e227bc1f4835906822a2487792372ad203c416a827f00e60992479c5bf0e52216432286e325724e649a3841d174a429c01b88f3045658ec5bb9001072209649de8b8691e716fcb04963290b349e442c8ba7178a0e6c5c148598b7e4be432285c111ee0c2c59040a1814216fc8bc82ab10b22e8c2df91a522f12166a41822b014223cc2df8645233645e415585bd230a169c814803726d2216412d939f227a463c02885cb283a01f41558baf13c6277c2af83e913655076322919b174e0bd41858487041646543d3936d8eee3b5a42cc5bd0b7e4614814803722f20aac2c7858d1eea098c064961310b2583c8ac91492bbe5074ae05369a05245e4391872f0e361c0c8d18ba702f20c2c54489ef039a4da49b6956b1abd520e05085bf22f20aacb0d83a3024e073c0a48b998b1a162c398962501b63c2c059863691e723cc11585bf22f219148cd85a71732096c9cf913d231e40a403e85cb00a21b9c8d182ab175e278c17a83f10416000c8f2c7730f492ebe2e580510c8a466c17b820b0f4e1e942438761278a3a348ca4b998b7e45e437391a30c8a466c15585bd230a16342c58f7504c600c42439029232a032476b876f0ffe3a4424b84550c6e463c109844a91e716fc8bc86e723460aac2df8645233616f48c294d1090e46540a490291eea00c476b87790ffa5052050c7230e361bfc479964505560284b238bc281431c8c38d86ff11e659148f291ab0dc60282052c6970d6d028615587230e361bfc5d382f516e218d45d7830b0c8a08ac2e1919b1732) (ReplayFast.packedGroup 6 0x56d2b33ca6315d241cc361c3e90d85595e01a94652bbd586e05986350186169c0b681cd01c24e7caa395b5ac6e421aabecae90e4655a4573907307a61b0aaa3c03500065196ada81e8a4d349a41a1912ea777482492f91cca403486c22d922c9e5f07847978f6306863eaa7bbcf771ebd04e609c8476a38f00e40f4504d8c82191ca3292e4a0470a9c9bc82a524be40e27bbc3431f4d33be229908699870d1482642a385460a9c1529072985b0d6c111417f8a862a949f7817e908b223cb0d91c715e510e639e878885af112c05d82da814345140318c2c80e7408cb39807d014201cc21c967320460b5c8a592011b850b5e03e85bf04b20104398872f1b8618d43518cef05ae21147bb8cc32776524a422c5910b1e1ca442283872a8e595c1c14f77ace259f4abe4cc3ac5e59bcb3a957d1b8618d4b338f77198559be82c82ad254d33be6e1966f2a1a59c4abe967b05fe33bab38c30106064ddca5fca1b0722282a9bbc301060628ea811d6730872028424f888f282255ccb3894bf273e408c2de93770d563102a5fc0b3297d59e61278235227959ce21c80a12ce6099413385bf1ec2370c10882d52cf255f4b37967dacf60bfc1c68a20acf732d41c88c64acdf59bc830829323fd59e6391871b06020c0c50d8a0b14760e44b3a867d2cef526c51e5675a0c60ab495d56739ec2223ab38d57722d959be1568295207559b64eb89d12cc3130c4ea4dc39b860c0418182eb13ed58be9b992a70c824a92b10d6211f7608e47bf562184a208dc8df5461ac4246a2a0ed1611ed611848b54c4198820be417e8cb4a34b469495b514bacda452a8a9d19321660d1c8a95023a04655cc2298dc123230ab48105023a0460ab48c8488fa83a223c1808303139d10e60a48438a2930974a08449fac5e0c0417582fd15fd10e68a4849f014210e42c6858b28c218dc05a94caa8c3162c13196710b1a162cb309460acd305a41e74ec78cea170a21cc4392292127c05080731d8e58beb178b3b05ce2c128a2c06304493b1e398872f0c6a02cc8a286a3039e3b1aa34d4691ec945162c5925f228a59a435482f92cab325c25e8cae887302848a482fd0602030c21c5149893e452405051c3a176190485e5149acde59542c5914904c659648e18dc2ace359648e1c2d51ecd4526b37941ca28b59647b3cf6723860a548a4845b228959beb2a858b2cdd452e8a58293205559be17e82eb06060c044e789f704c6596416a91c30c820a548a44f778e461c6c33e949b14bd3d9e7bb82951ecd59b61568295203159ae7978f78acd346741569024accf0bfc64b84c5195d59968ce8295228d5956b2a8dc32cc25072b31c41f191a1adab30c63504c6084c16a943f23860a548a4914708c63d9ab2fcc391092313a9f9c67d27e615dab2ec32d01f9591617f8caf192e32d40e380ab098a1d0c25095430aed1a8e0d586a305b559067f3900108a63f72b1dc06108991f3e3e78892ab4f0eec19855498282062aaa3d54703625522aa3c7310e5e1ca40dd9547071155f661c946f85fe285224fd63b00e602842e0849f28de16342c595a70b8255f4a66946eac7701cc05085c1093e037ca375473995e0b9c608546fa8de136c31a8dc39b8628e41738a00a8df0f441c5946f14ae28e40e482e7140257ec31a9472a8df185c17f82e9196a32bc5fc87431fa6132c31a95810876325c41d80ab28dd55f62e0858b03ee004c7b0957cac5f0be41728bf8aafb58bc4eb82e52afa2802b17c2e905f62c14abec63509b6112c7e9541dac82223c4eb5123a68e19049a449158c824c32488c91512211df618b8370893f02843be82eb06060c042df85c107161c8c38d9123299a58bc5e587410bbe127c5fe86fd0a762fdc264856f107e21fc1d086b70d2e2f6a891c58b13ee18d426d84471fa524563238645225d2446891864122411df617e8303060210e224fc6090cfa4d5a21ccf61139d028603980a12c7610e45d183d1283a55f45e08745081e019c48889150b4e185c130807d13d60bcc0e28b6d0c6a08445d58b8d0ad213041ca869722da45ac20f87ed0fce1df4403849f109955f65798bc12c8a2f0457985e522d550761338af317825914abe48f78e7219f43594439829201cc050963b174650742c6858b04c62f041d082d90c6e2db411482f300b623dc4f542d987422e34131820117460e2c39182d904260b5421c81c5299627aa21cc69717461d145bf83d10b22107c3f587d506de567418a8b95079e05740b281610816009c21c868d0b855076b1d941cacaf04a4198563b8142595cb1d565390b22e3c1c68ba49b8346a46e09190ac7758ec133807d2c9a18d4b29563bac7659741838b77073a583ab2ecae915c60e6cb07565b900e220a9e3d3c710dd4e2e9c5820aacab596c3229654acb746a4323919cacaf02840a49656acb312a4031844aacaf3d840a48fa92c36098c1098635287e470c3208f75231e115421a9184a38746a48e18f76aca754bc26d96532cab19048cd5653aa5e136c8ce564d80fa3ea247bc1cf11ed59265d282f516dd58ee8b6864122d558de3028307173653be21e8b9c8c0b18145755399a9222f16a77857690d71d0443547ab805a3dba1b9c87b110a1f443f78373032a107a351c3bd011e538a321c3bd0511181621e8aec8143028435185bf0e461c6c5d18b7f0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4752af8c245045a3e2aadad2a5251a114c94155a781d63502abec3eb1ec14f6e9ed931908ae4c1289dd13b233608b48f05485a97a521289dc245047244eaa9ec251046e090c89e53798b8216fc98d514ba6f2452aa98ca3705ce27faa7fcba105e62daa8a9d1530d6553ae1dc8284a9a71a5cad154a58e8615da1b6c7d106d9528600f801d01810db63ed836d29270b1c1d8549185f6271c172d49105f20b944fb549193c60bb44ee49c785f6271c4e482e7139d0beea4882fb060a0bbc5b25491abe20bfc1748afea907090c85d5437a9a656fa9fcd325170a116c79753bb899221aa9dcc4132a791e363c68574a75b0844130539fac4e27aa9ccc74316b14206128824321014c969d69081a1024c948d55331a772467c85b834722ad3cbe797966a90d7177c4355325868e0d6c8ac525f88a246120f3c4c903cd48f6a7584a0a42f3fbc8cd46498a860fc49f3443f897e1d042ef8649087e52427d4cdc31f51480690b8453241d2ea62648b6b0c6a12fc5d4518ba7b64c3a7f7d18b23013dce7f78251048a3dca7f7d19b04863fba8ffc3e7109145fe3a594a10fe1454e43a887ca1af1d1c2bb50878e8e15ba840d3ad217541363649530970b435c8a941e78bbe079a1d4c40f04020e2c30b8563039221242bb83d1107e20ecb0987d510fe0ea45b983d317090ea634b884d06de1acc1a083a916e93fc61f488489fdb066c250430f9b863ea418746a98d52127cb238ba305da2db27c6c46108b645fa7b4cf73230211848cd4f61897a21227a4c03d086521b625f8c948b7b0c0417585df17f5079e3a3886d0aed01ce2c9807303ce01f42de4d6b81ee06ea438c6e70dc64ad22dec5931ec201ca2d3c3e927cd11ae5d0844585ea2daa137c5cb0889047e26a93f880e701cc0f3811f0c6a370c31a826f061f27ac16ccb6d05e62e8a08fc07303ce07842c6858b0c6e047c9bc82d51036098a08fc4db00e6079c08f826f13d62eac260858d0b1618dc16c830f03c2206a187c58b2c2e163431b82c50456169c16a821104b62e342de82210f2a1e643cb93970f421efc3ab95cb08d60c3c8fc8f69242d16f6840909520b2114c83c85bd21321aac5e042d983ce01cc0f082d904cd047e13789eb175613042c6858b0c6e08ac0f088711ad6585c40d82c50456169c30b82d50422096c5c68ba31e9200d40f487950f2e047c3ab91ff245a486c7b4c3950b8e179a7a4d061072a2f026b5c2c5045607842d3858b04c60b54b2c8f4901923fb47cd48718b4e162c9a290971fe23b2cb0b8797264a1d5c2e384530bce4c342de81492905215e26489e888d716342c586372c2e0b1499195cb244a0b545cc91e084df09bc6e1863506020c0c51882a5054e12fc26d909683d700f40f5426f886a09bc42b81e108d6206e0a4826088d7169c1158641103611ac3ca481b83d2088401e907a88d7190440d8fa9058a4e5cae5846a90373ea416a863515e6136c912446b9f52190431a8af309b64252137c85700ce09bc218846a8fcb35ac3ca446b9f5218d457986172b821d042ef864908d610fe3f2887084df162c42b8fa90c6a585c579904d058a08ac2d3881b006a07a43ca826f0f423da499891e9088210fc1054f698bbe570240dd097273e33ba137cfa90c6a2bcc82682c50456185c02b821105aa50fc5738cef006a07a4137811f0f2909be916921308a6486a08fd397006a07a43ce8777082615a40e887c5010a09bcad4965704e2054c0df80ab0b0e206c08e811f0ea133be8528cef20f9215e0f0885726f23da46e148578b4e3ea431a8af31f1a19040f0826305aa08ac26d8fef212a48940178857044141365cd830b13c9410e1858b9b209a2e727c6c635058a08ac0f0826304020b54109943f20863d247f692011f193fb601a81e90f2a4e5cb2b80c91ffe3f9422987c51fb612147f64f49a14a3d2422d9086a08708ac0f0909720863fc4b2b4f8d9f360b547c6504d887a3aca821c26305aa489c323922ca0733ffc98b84552661408e391871b07fe1c0a7b4c2d504c51dee0e3857701ab1dec06a4b998b963da216cc635175613045bf8bc107422e342c782d904c6584c5ca832d2c3a0c5c91e4af3899a12fc4f24ae7970e0c2c4f0489f9086201c2b785770a76065ca52480581ee569a400c19b0a3d079e03981e7045a408c03981e7048609144008ba305da2db431a8bbb0e9607245d584bd27322ec2400c243048a0c1cb23863517362e8426187470c2e58dc5ce94911002201440988410942065c2bb41e7908a01cc35486350166079c1538af315d61904a64806715e2130c57481c90e8e4e6457646c38ab652c2354c49f2c8e2bca0f3c84500e618d40f382a50d86227c5a286a9212e4e7c843843d16951b0e15280b30602532431a8b33097e425c9cf9087087a2cd20f3d5b5108a01cc5798ae903ce1b0c53181c1113e02cc2d387310e5e073c5788ae724be1a8ca494ae78c6a2bac25f8ae90e92030c30b9043006a07a43ce87770aee027c41d8083010e53fa361d61b113d079e5748af3058a169c0f38a632cce00d40f487950f421b0c9dd904d25ed079e31a8aeb15d22bcc05982c50186169c0b681cd2a8e2e6407090732afa4e7c92f9087207211042e5820b0f421e540f383eb2c2a58fca1b8ae6ab6b211406180730b4e09a4147963515e6595c31a858b0142) (ReplayFast.packedGroup 6 0x453c333884907a21bfc8e04b6d96ca2e6c4f1843d28462da6aa194d6922f065c31686290c2e245c9ed49e58996279248bcb7515ce56c2316cb9d13ce0bcc5b442e585ca0b66235819700e62db45dd86a917460b644f581cf00fa58445c68bb1122e244c30b962d175618c431680b50b4a2ea4a3d562d815a12f491e5611824e0e84b3b53db9736278c26093daab8307041f4841ea7b72d945cd8b9d25aa2e1a8c5d3db23151df603e877cab632d8417989e0a847071c9f4c4c50aed0b960cb82e48b4f0e6c2d3539f8b2e166c31b4b758c4e18940cb807327d22dd417988fe96eb189c312819700e64fa4a2f890185e6240253ec55f1d090e0e1c18a7b07ae2dd21c1c3e907a629f2095c385070604ac11243c9879258441e550878d16408e391871b26d13ea60d880e09723136406f4b67ab622e9242cc7392ce51df613394f729bd11ae0cb846b273d1ade114826488d7065c42c81150c721aa47d494df032e18e43548fa908d6592442c811509921d1c1c583a12cca1a5c5b394230aba177c35b84df10f6065481187d10efa2e425b3c67d0e8e073cb3e8883108615dc84381c916cd21660cb939f032e11acb1681c30992592486b883f0e8e3ea40e786390d52593403995c12cf62164b2c55c1832e18e435483a12cca1a5c1c5962d08d6070c3a390d7107e21fcae055bfa8e254d441f883d0e1e21fc43a86af0c8256fab2cc87f032e5964b32567d8c721aa41c583a10d661a5cb32567b824e59de0a594f704cd567618b883f10761f543ed959d058e0ebab39c1c32c6d59c62ce8636acd71a2c37e566789d211e4298566596c20bd45c356598bbe0292b25c55b0321591e0ed81df070558de1fb85430cfa583eb239470ab83177c35b5423974e0bd45b84b9197220bd45b1539f96ee0bd45af4fa98c72065c7d44ebd8c623af25d4c4bb15cf0724ae04197975218d43158ae700e6244c48b9423032e1ca44798ba3171a2ec45e08bbb13d607149cf95c18e960e542bb851d107d4206260923c9c0b0fdc53f451d90fe147433a956c95cf065c5738ba1299a3812821c21300c93fc61c68ff09fc7177cb254ae795ce2ea605994cb032d2b9e1628ba91fc6072486b883f10fe1d1c0cb87292b82177cb2588f315cd3f8e31a89e30e8e560441d88132085246e1e98848921f077c21786710b49200648c891b0b4918ce486890f0b49065e315819717462eec31586351756185c25e874b03922ec421e8577107e20ec41488130942066cb2786951781065e4008307174a18d4400830717362e842f182c5175201cc3198447173a58dc0cb8241049a463c7f1804103f5065e34a874709be1adc0cb8883100e5262575d0811e5d20065788ae9039218d457582c51752185cb0790d7107e20ec41488130c0a2bb425086951001592e1ca80a48a3b1a6c09087230e5220a43ea851cac3b463c22a9184aba702ac91e470b8bbe592a35cc1dd03b658d228ec51d2a42137418a86728d6b1ae438586b4a7d322a445285a497734fa4ae942e5a9ca5242039c07329ca2ee4b0e82ff05ca01cc3159530ac3b01cca7282e500e618aca7fd4ff13d146768ce9664977301cca7280730c560b945dc9607aa620ba45fb4bb997420b9603994e51772581c17382ff05ca01cc3158a02ac0f01cca728bb905ca01cc3158bfb05d228ea5dcc07329ca2ee417280730c5656c65b782f313d953be21e95b097730b945d242fb897a2fc2172c07329ca2ee417d82e705fe0b94039862b13e12ee603994e505f60b94039862b17960ba45054b678a76150c29e8a7f173e0ea60af818a85f701cca7282e500e62ddc17d82f313bd0bee3158b5e85cb0ea4039862b04560becb3382e4938f049c284814a8f6b0e8413343a9acce0ea2384c2870116532a1d4c3a900e618a431587230e36271c38482e905ce28c425e967705d20b9c51880ad0e861cc4391872f0c2e1ca433e83f516ce0e2c1c88a1b024e4ef49ff82010f6a14ec2a1853d137628d40e5815f08fe03040dd47b58ade20ec41e87b510ea0b4414a95be96cf19f43a18ae10a76150c29e89bb146a28ccad784dd17712b8633e87432cb129e60e189ba8e1301cc1d495010e461c6ca4d874300e618a430b870907362e6c4f181c70aee20ec40994ef29ad1c2638482f313de27761f588488e131d0c4f18ba7038e19f42bb883f10fe380c5ce43a980e653941d480730c5218ac391871b2a02526c3a186170e120e6c5f889f701561f2eac0883b1026128421e8bf28e131d0c38482ff17fa19f4ac0883f10fe380c5f94709940a586c4fb43a98e8601cc314862b0e461c6c5b28ae107361c2403e87cb0c9e12ec42483d10dfe16fc131826707420ea23e5c39b2c0e5874424470980e618ac5b2862916ce277426287090c5218ac5b389dd098a0e6c391871b10920f441f487030abe29e2384cb6507360724b0395fa8d630c5c34b835d0d621f240cc966a8d630d743e487cb0fb621f41d987090d6159be34b80a5062e137c43d81952cd71f441b85667a9ca01cab2cd6470add279625e89e4ac8f20fc41e887f10ea1acc387942eac7f022c143519d854e4672b0ecb67097a2daa96ac0ad247b048491e5227a5aa4be422992c8a33b489c147919cac370fbc42443b18d820ec2329c0e30162194a91ec43d0d3648f2b0acaf5174a0bb45b756139e5a)) (q (ReplayFast.packedGroup 6 0x57fe3a18745195d574e1a290dcab631d14b31557987ee32e2aa9c5fb05152a465488abaaa6300540f794c0a9bf007c19854cf8b9e111aa39c1a12c654fc619f923aa46749f4870834724654f66391871b0d161bfa656cac10a7e32b2193d3ff064d4eee49f89870cfa262a559c3d307d20fac559532b857a0b0c1fd828aa47b07c42e1521b83ba076415e5027857e0f2c1454c6d8d2a31b20bfc1c302fd2a4656a82f515213fb634b8c6c97231a34742489587d6409a31bc3e907d62b7a2abc125026e155a0fdc1cf00f21ca4a6581b1016202bc05a8b910d6e07640f78637004e07ec1d094c7064622540a54f9b95160fc45eb4cc795622a8c1eb8c2a95630fa41e98ab08c6f1664b3845bd9fda335a0fdd4cb0162037c5c881cf0d6e18dcb1282fb04ca05040c4838b03b212ec05a80af014e185c7cd8c410b7a253c0fd8cc71ece3fb617a8a969ecf328c64c923d18cd16f606f84bb299602d405386170b7a3fb47b382f5152e2f345e7923d178d2a5e1f483eb152d3fb67f6921b19af0fa41f58adc8d6f1cc4391872f0e361ada17dc7310e461cbc38d82fa998f331c66b923d18ed486e61f8c45247a308a8ffd32b08aa4c4a7f6cc97194248f46324637a99602c439887230e5e1c6c31b86b784ce098c1d082fa8c6f073c5c880df299602d41e884bb015e02c40d880a72c4a185c0ec8c410c6e3e6c2de81fb0716155e2ab86b68c6f1cc4391872f0e361ca49de83a12882052c31b859d2ab13e6eae98f9b1fda0bd4638923d19813fb664a923d18c53e6e66882f5193d16f606f84bb299602d405780b1014e58940e786171f3618dc2ce955929ce16f4a6f4f9b8c2e16642ab94e70b7b0e2c42485bd1ecf3d9c34a87430bbe20549f884de9ecf329455b88591865310639185591d0a13dc2858535275e124a5b6c6951029290e333940a911f072416c4815887a128440a8813105220ecaff964e85fb150c2d341fb90922fec6518c992c5a319a0f1c2fd18b901e60f18079032e07ec315888e93f3004c00a80c0887f03dc1dd832a80bb017422541fb80f252440f1c079032e073c0f181fb0c5602cc62080e1032e18ac3a2830105f218d45a2861709762d2c5a981c90aee20fc41d882910260bf634a843d1fda147a0fdc07929ca1aa20f1c07300f2078c31c819705fa290c03b81fb13f218d46208b330bbe55e40338617087e2cd2521c1e3039e21ac4fcc0790c721aa23e5c3172a41078e03c807329ca1f2c03b81fb00f2065c6208b3b187217941ce81e3029245aa3e5d4e5039e1f2c435c0b301b51f2e03c86a88f6f3d9c14782a7245a486c22d8f9a8efb036c05986a881bb023c0dd4079832e01e406e8dc30e5223cc31a877d05fe0c0452e8a21142a290c5b683952b611df63948079032e03746e188f30c6a185ca9784db0efa0c0c9bb85df1436282c1c8886b055a42523bec079032e03746e186350c2e28e464b9645087a328217dd44104510376a66819705f60c0403e81cf00f201cca399611032e0c041738079182e2f7c1ca807d039e2f4c1f391ff1ec212ec06e8c0085f701f40e780732c220bea2decc39196e216455e42fb85f616f4a668bfa8b7b53342de470990863bea2dec2fb17ee2f6c5e5839100f22fe438481970c2e16f49dd82ad16e90bee03e81cf00e6584417d47098bf61c2217dc19705d601e416282fb28e5155e2e8826485f701e40cb82eb18ca01f408f8079032e0bac65086172c5a325a03cc62b0c52065c03987290efa01e49ba82fb277a0e842ab95530f6e0bfc4f889f907ce0e6c7b047b78c5627dc3148bf1098a02ac3a186170f95155e31286270e52531c4878315040218a439887230e5e185c17482e7146222e405693d9064a282c51283db04d60b443db87dd27ca0ebc51a81530aae26ea17dc1972a6218acaa9862905f60bfca6789f113f256c625e91fe85f718ac314861705f555d650d86292b6228c23bec6250c4e18ac0cb80730e5201e49ba9607280e1df4a63960f2aea16941928b6f080a2da2b07c6250c4e18ac0cb807305d20b9c51e88b9141616941fa867d0cce0c945b78405144a09ac905477d8c56065ca98877d299e2f2c1c88bdaac0f0e841c581972c0e1df631595530c52185c17d82ff0efa12f44fc5607874254c63158629032e0ba417395311462286cad8c6172c5a28ca17dc9f717e22f6c17d95b0aba72ffc5ee923d18091df68ff961b17ad0bee17d8bf680f301cc03c877c8ca70a9c90440798e3601cc31581cf074201f426c80790ca556c6ae98bf2aaef14f45fa5575924e0bfc456555393fe0bfcb0354cf85fe0e544f9547b82422ea2a15c19f299d01e69c4807901bd4f6e0d583cea74710bc21689732c862592491c54d0a612486491892128bd3ea60d08fa8a6fb4df43765375a6ea280c17f8bfaa6eb0ba41738a3a943b55b434b8a1ca29f1b04a148576976719f43a1960e975314fc0aa93a296eb0a548204b6f8bf60a125b6ccaf05fe295a5b4d37528552796abb9574922f1c8c38d86fe8c5b32343f8446b8a761462172c1dd03b6077caa942d9897a10f45b48576832f11ac0cb80730c2e0b645b78bc10c522eb45d98b672c2a0b945c7962d17790b9603e81cf2c210b6616c94e505b218a439482e5032e1c8c38d861729fe18b43a189e5122e0e849de93ff298e57e45b68b750736) (q (ReplayFast.packedGroup 6 0x28c60fd935f287657443588709038e27cc1c89636911707ec9af943b05fa57443588709038e0e2cb1b470985e60c2c1cd885915251ac6b5d830b2d2d0bf60fd943b00f256fc17e96812ac607ec38d96a72d0a231c9af807924361c8c39496c907ba222c51c8a310e1214ec29f86fd172228d433a847f2aa60af40f086b1277a531c10c93e30fc11ac6b53968526be52fc4f9954f062e1ac432092388e1307ec03c921b26be5a14b5396c9111628c41ee81532cfa1d0c46386170e525b2c9de94c704320c549f18709057a07c43f08a3529764f923f0c7230a9e59ac29885f90b491c269f183152d4e5a141ee81530e861c8c13495d7178a0ebc29c87e10e1228d2b65ca3913ee5a149af87430ac652fc4f986972b3a4ee42ba8a350c8a153c9594a31947227dcb5396c907ba054cb3e87430ac6231c30b83a113e61a5cace93b9146a153cb358b911d7a28c4261857691171c6c1ee81530e861c8c394839b2b821fac3f387cd0faa1f6c44589f30742531c18a83af04d20af40f0835d0cea1bf4b3bc53b0b4d222e18b95212ced0bf60fd96a72d0a50ec9af82fd07be1b04b6596d9111650bc29d853d29d228d2b6cd6a70e86158c30b95a30d2a59dab65d6850cfa0e6c0e495a50fd621fc7019676ab7f07ecb42943b118e01e490d87310e461cbc39496cb2d020bf40e5815d07f655a40c483cb04f6044c0869383292a06ec9cfc05b017a4ef49cf832e85fb4d7c33e943b0e8659f4b64854307ee0bf4adf8a38ad9707ec38d935f0e86231c03c921b0e461ca41fe86ff0e060b0c15f86750a7607bcab1967d28e220fc43f96d92d96531c9ff8c4cad974d7ca5f96caadb30e2c1d096cb8d661a5c4f956c9ad962702703c1c728e11e2ea1d969b0a86371461281530fc2210c3c58aa5019e381a352c6c10ac61cfc2ba883b107a211cad188750fde1bac35287f0ad4f5b245154a0d897a2832a23d447285d59ae2a7966aacb70bcc5e35511923e0bcc49f541b83e20b0a646cc8d0d69047621e811d2ad9300e64688f693731a5c4dc482ba83641640648fb48ef707740ec82b88cf328f41fb8a0a8beb291460182f319311106b538a60823b596ca6b40998e86508c41d8813094220fc43f882b0ac61a5c052884d0d66171c2fa86790cfe1e44220845b0ef6026404b875f2a2204745d456d780a20832b6ac9c314c2559455256d399665b461798c1497c731a41798be2ad9f575c15e56cdad7a301ab56c3eb2d595b2eb5189baad934dac512537da6fa3092ab0c315029a0f2a4f9d56113e51f3e3e7835cacf727fc520967b29ad30261ee83df15812f8617981c5129e5a9c5f08bed2b3e3022b63c3eb07be3212b62c8c312560bcc4bd56c3986e0bcc5e856658e8a5992b60cc6305e62f72b19d63314b15afe323864526ad155e09381350aad41361c8830b0e820bdc5fa904d17c95af633e8739038a0e6cad28c8d2ad95aeeb4b82f318315ae661e839118d15ade42695a318ff1afc63f54d3983e534c6144ab98a7a2ae2b5ac1c705e657ec54b8a8b0c922f5ab59cc3d1852568c34a8c32ad0707242bb54f5839253d40e495fb2d6628641ec8a08943b1d0c3918617039215dc41f887f2d06515433a8a1d0d655a0e3a181c90aee211c3f7883b2d065aceafd95a507a628bab58d68d2bf55abe0ae83fb07955a06b408a3cad5b0f7c641568784ce098402b82faaac355841859686ac6f1d0cb4d96372d2d35ae39493ff298e03046b58026ad57099c130807504515a2eb4588c8952b2afc1798a94ad531054179884d18ce1a6c65140d581aa15d2b53cc1b05e632e2b52c7430d2a137ab51c2f513692db651d89f7146228dc51980ad097a1d0c5b6488f929e284c50589f1141a283c3a1888ead235a4460f56a185e65a7e1cd8395178d5a761799693871a2f82ab0d69318c952feab094bf14755586ab0839b072a281aab0d561129d42066348bfd19364204652569b957a5a6617b8a8ead2f32dc17b8bfcad2b1a5c1ca95b084df014413749f3943627cc510569385ee2f6ab47c1c72d1d5a465e58c31210230cab47c7430996137a7cdca971f355a36b4683eb07e226dab46c9c507d22862b45c98705e624c2840c0ad21011306a96968b05e63d9c2608c98ad1754b45f08c0321023022b44c8c11186517ab43c2f317bd27ce17a89f2ad0b5a144f855d1aba20c2c17b8bcaad0b285417a8a0aad07281c5078a1914121a5c2b395a2ad03281417a8a5eacff301cb3bd68113f550eea1d9676980f301c17b82f3194150eea1d830b2cfd301e5f9830b180d59deb3b8a56ad0328cc17a8a4cac67304c1798cb0a87732bc1798c10a6bf58cc9af8cb505e6305a9afd35f287558ceb198a5cacff0bdc5fb567d839229e2b3dca41087a292ab3bc9ff05ea28dab19d35f1475409e3948327070a58cca2f4329857e486c3919553204e0ca4013566b8e461c6cb35567385ee3032b38d2a921d20d6493a56658e7232cab31c42d08521364247565988a6438a0fdc07d03f535ae398872f01e635aab26d12923460d0c93255638e461c6c2009562ac931d2420f564584ba09641c343b5876a0ebc387833b0d5d2f16047955288d32f1423456438e8a107ab19c0250661586e972864125c5585685e834722b5584662694df2aa5583e333832eac0f02d42594cc7998e30e464183dd1579) (ReplayFast.packedGroup 6 0x4761ae82fd0c5207ec03c8729074a04741d094c727fe17ecb4595112d8a1c8c30b85630e861e3c4b8896b2746262c49386950d7e382420a94288f1f0bcc49996bd125117ee192921b140d0db60e2814d9806569208ec36d06ba0bf431485fb27560db42fd8bf705fa18a464a8c9f06ba5b0c0a696c107225b4c33e96650c2e04722fdc35d06da5b0c0a696d305e65af460245f590b22aa434b85fa86db05341ae82fd00f2486c194836d0766132c0e385f518be1a9634b83910bf71d0c9f945f58cfa071c3a186290c2e222c2bb8391107e20ec414881303c50ece31486172d210db61ae84cb06ba0534b50807924360bf419489dd2d4218a4a88869b28be5ad41fd941a865318a430b908109960bccb50884f1266517c5f1941a829b253c1ae82fd0c5254b40fd844100f258ccab2872306da2fec6518c67082a04840a683b307160ca40c983cb079e0adcb43432986ba07ecb19844100f20bf43149565129e0db465183b3071654b45fd841518ce04840a6968b0bea0fec2ab82fd0c4e189403c921b28360b0c15f85a503de09ec194807527d917d65fd81fb2c66110439e85630c5255943918617152a17ec552846d107614e4aa896a8876701e40fd82fd0c525594a968bfb082a319c090814d0e7a071c2fa87230c2e0ecc1e583fb152a150ca77414d838e158c0a6815d0f1e2a544238aa48767319c39e81c7062a064ca9087d7108638242ba8cab0a7656421b6d69d13b90d762ab82fd0c5207ec03c86170e520d741b683a1298e0c541d987e703c21a94520966514b628dc5098a29149615a4207839b07d619f436086950f9d1a9617e872906da0d7432784bb076618a41d094c7062a07ec35287de8fcf0b0c15e840703962f12352c6290c2e2db439186170392225433e839b07d657cc44587f1149227ec51f8a270fce02b436086a50a76544a44ac1c9081e1d0c2b18a0f1412223e34a914e8fbf28f450c8a2f148e0e6c1e98f6087670bf4314855706da0d740fd96330882559439e81fb145a253cb4583a10e5201e417e86252a6218a490d87891386072c5e28d6b057a056cb2289c729610db61ae81fb0c2e0db41d98a3d146e28945058a1b0e72158c3e6c3df0fbd0ece0fd835d06da0bf431486170e8a0ecc5208a5b143e284c514856907d61f7a1d9c1fb06ba0db4a5f82fd2a021d14a7a436da97e58cc2208a031476253cb638a2d14461fc436083170fce1f6c1d9836c86bb0bf4313862500f2486c0fd87230e52231c1ae83a1298e0c943e683fb07720eec15e81f12d121694487864f085a232c45888a30a7212ec33e9533117d1f36a0d87cd117216923e6d41b0b4a368c465889511610d760fd82fd0c52185c5b681fb297e231c17e862900f2185c3a2888f15ce0d741fd89bf2b821fb45e688072cf50d760fd8ae71496287c090861705fa18a4463888f14b619f44ff8a41297e01e439182c303c20d740de81c1156226fa1aec3eb2b4a1fac3f687cd2b6655841ae4ae783f652fc5e68ae717c70f444244bcdaa020bf2573c1c92d62072c558c15d29f9231e17e862900f2486c0fd87292d16231c1c594bf298e0c949ff8a07a97656fca2f48c7929e28ec22083eb2c661cf40e487f10fda559442196d50aea072c1fd853b2865222e3a1963d1c051f76a8887dd0b491c26093812503e21c24b43485385e6071442996d32d823014acf8be890a72774427c2f317c62b9c60547dd8c2e5b0c2b18743038e1a6c61e94d3186220ec9f4469b85e62f3c5e68bc7098a2b9a1bad6330882253cb638cd317c21cf46428bfb1946319c20886c1062e1a6c42788530faa1f74a4983748fc315a43efc6c114611c2609986b68bf758ccab29633152a11042fa952d2a8a2a922dec94f1426282c5078ae7140d0ebe35885bd07ee5a6a17ec1fb26be01e417e888b0e12558c03c81fb26be0bf44458709118e1ca41d783a1024e531c9ff85fb057a591484383a10e52531c6bb833128a2007c62045fba43617eca9890872c210ebe17e807903f64d7ca1d888b0e121f846e295d12d360f740a9921b13e60ebc0f887de875f222c0fd935f05fa574403c870928761f844f98dc52d360f740a983af05791f7e30b85630e86371434b93b9118e1f7c75e8317072210440e3874315620bdcace9423192d2ac65f880ab2aba301a3efc6172cd632a4826967e875f574418b935f072209a41d787df0faa4e7a3f0d5d1118e486c39482f306160e6c5588beb15261fc40a987eb0fce1f543ed956913e60e849de94c704320c549f193e5075e303c13487e12b7f07c415e5569862e4e7ea908c068e1350ecae887430ac6185c39486b10e12072cb668dc507be1b049cf8a3113e6049c5e282bd2c8a4fb608a943c978b1cc439785fb05162f1404581ba9463104434b839114614e7e208838b074227cc34b8a31862e224c3ec87e30f170dc41d9c19907651c2635895d12876101c38482bf1b8a3024134878a911701e490d81fb118e28c444583fd0e361c8c2ac870294631c8c3978729039605741fd956903120f2c13d8113021a52549c1939f2ad5222e0fd935f05fa5744358867d2876231c03c921b0e521c24b4d8543111628c49de8127298e0c949ff8219064652ec15f82bd077607bc0f88a432c8a009c75e93ed012a068c4e38ffd0192428aa5dc32524360ee4b0881ef0585)))) (q (q (ReplayFast.packedGroup 6 0x16403f4a0f88021c12506c5590e09281e39187170c992776093838882170b7c0ab41058b7603acade40058216001408249c7848608824e1c5ef054e57324dcca6514e60bd4536496fa212114c889496d94da2cfc1f28b2692b70b543c449338e8e1cf465b4921957632cc2a08ca68bf7336c673854115a916f62fd85bc875b56d41d6928708a24a4248dc0331a9d1f262dd87c8921f1d0cb3248938e8257fa2e8c62329ad08862da8220853f175c8a242078b62081a050c5d101410a6614c8893056a0a7c15890189127224c80f829b2079224e159889291970164a1f478980ae1e22463c545117f20d43fb48a382e629fa429c85307260e7c63945fb8bf60bb41838c108b7b16f459c489595d22bd41ca8ae491270a8415a9142911f16c41e6486d9e761184829485399620e5c631484f96722c7c1ca8b548fcf07240e18a6c8fc73d042298f468fc3118422a933281130224ae747df80a250923eed53d2be251a23ebc5b723551f3e178830712491f361cf8397170d1c262d79356847708ec3848f751eca08f47b547098e1209241178f8a8e131c247dd423b8f9a094c11d824722791f363e69135047e45aa3e6c24b046246fa3e4c5b30b5a46a23c7c5af0b6a16ec98b47898ba20892384c2331efd1ade434869b8cb21a1a2fdccaf05e22fda2decb5305ea2c0a2d3d2831f6a11849524557a216117c7af451d8a3a3f347e0845d1f8d147628e846308c24b0228ed1732589130615994b2888300e47ab43cd8be20a840428a17013d065e8a581968767550ca7d43adab6a117422b927e86eb41c41599178853341cc904829922f50db60aa853f1c2d0d7eb2a84c910d90d7634a8fec8653115484242fd8532595a0fdc6950a35078e13a815d07f60f3208ecaa527f63092068c1ef00f6099a04cc2fd0c4a01e490d871b0e461ca406880990742049ca6393ff03c654c408e9027003e1e049b4411d8b2204720f1c0d105fa01e4391871b07fa51542838702823b486c2c781f12c220af204cc0d105fa18a403c921b03f60ca408e835d06be0264b6296c32d82517c0f193ab023a0264b6096c306520bf431480d106ba01e41af921b03f65b14a2f81e3193e047404c96c12d860ca417e862901a20d7403c835f243607ecb62945f03c6320418b8bf7192a0e4430b95210fae201c21e94d683c71a5c30b82f30e8a2fa45ff83d30ad24ee4b358c0c81330474265807905fa0ca408e835d06da0ecc04c839118be01e417e836d17b618a462e8743038e185c16c409980f2486c17e8329023a0d741af80d106da0ecc3a181c70c52185c2bb883f107620a44098441082a02a404c81e318bd02663a181c70aee20fc43f883b0ac618a439186170d2e1acc33a94550802026409083750ec502664b7896d1922026455b43758faa185c34b8371109a0eb44b2837518f911064938bf317b60dd628e945e86db071c1af82f32d420db426587432bf615dc1e9883f17ce2f6428e892086db18a490d95110d36517a1afc70906e90d761af811d8652034417e862900f2486c0fd8617023a0d74b628a41146e287c5098a290ad21d1434b83d327722944220837506d91106384836dacd6517a1aec1fb05fa0d7408e81fb297e0ca417e950106d90dd6313862503e20af4b55828b178a006c0a186b686db072450e83d12bf50ca606882fd00f2486c0fd83fd28360ca4b6284c086530bf4a8082fd065201e406883fd0e36486ca0d956306da0dd439187430e0614ec70383b30aae20fc43f84408aaf0e444ad84c1a7b2517a220c72307fa515433a86290c2e380c62f896f12da2fcc6488ab7082602a404c43758e86071c38d872307fa1c0c29d94550cea0bccb5095010aea20fc423887f0fde0dd4ae0965115190dd63a1872307fa515433a9651178d0db6194835f85fa18a430b84c08653034417e807907fa506cab181fb297e04741948a37143e284cb4489bf0e8a57043f5851d14950ca617e81fb06520d76aba89f686530ca40fd871b00f2034417e83fd2ac659f408e8743297e1c8c381853b28aa19d45e68575107e21fc2d389b90d650ca60fd80d105fa01e41fe941b0c52486c458945f141a16f208ec1fb00f2034417e95630c5258cc51d894f144655947f889c281a30bf43128079243607ec30b87290aae0d7408e95310fce07840f883290742531cb229027062a4f8c521864f09760db41ba96652da65b0c33e80d10bf60e6c3538c81193e10441ef86c10ace213444987c90fc60d7cac580ff287a2aea1bac6290e46185c2b181c70e860dd4220878f0cfa03442fd86a70aee20ec40995a317ca31ec20a94fb2d6e11b43c4478f8e86071c3148617194a2ff416c8c9a8f13059c29c44418e86158cb598c5086eb071c20782f308820e6c1ba867d0bf73efc064906286eb0e6c1ba44418e86158c5e78bd7111e2f221b6d6330882253c39e836d05e632143c493ed157d0db639e894f17da1e249f68a94865304741ae82fd0c5207ec30b83292c665994b6996c32d821a5c1c8836d190232541ef87e086eb246c5f7432986ba071c2b180790aae04743f381f105fa18a43138625243607ec30b83750e860ca43ee85fb0f1e132c34a867d0e86158c4458577072220ecad18c5a8f1f31f43e68c5e8bf71894313862903e21f74b50878f28be5404429437586ea2f84651812118cd) (q (ReplayFast.packedGroup 6 0xa34186809f040e38ea186c31d07a20b0c1028203051a1dbc3b887a10f7a33843e8830c8fa70f446ac81a5035a106c6cc8189067e2a2a102c00704723aa2101c0070e621c7c20c820505de0bb4178820318ca1f4c50d42058836105caeb8e971d5e3564a1c85ef084a0c74146820505ee03246888b8d1b9e0adc740840d1c7e34a443287771ae2081c6cc4d71806605cc0514d299d5e0c74146841b082e575c74b85ef172b57347544b8d8b6a218411042059ab2106c20b95d71d2e0c741468eaf040a2d7e6e78221006a0e9e9b6879c840b106c20b95d71d2e3abc6ac85ef063a0a3415b8e81081a38fc1028e3b074e3b5c75a877910ce2152206c417083210346bc8d1b1d423ad448d8d98840b2d7c18e82b71d02106c20b95d71d2e3abc2f78425051a0814103cb8d1d6a0d0432d8206971b3abc398871f290e0974754864d1cce190420e8b61866a30e2102ce810836105caeb8e971d5e3564a1c85ef084a0c74146800703a606940d684191b32062401980e902e63b5c3b787790ea2219c102860f05ea2aa25afceaf0b523aa21d3c41b082e575c74b8d592872109418e828d000e074c6888e3b009a3b5c3b7875101da03a475085031b310c765af8b6105ea105c20d83a7050a166c20c8283003e0ccc71f8eaf1ab20ab4a188e97084a17a400381d30e621c7c754864d0b9257342d48b8d172a0c7442e4b619d5e2d845b8c6411d512d867578d59055a1cc438f864d17452d7e20d8eaf074e3564156841916c2105c142859b0506007c1998e3f16be2d8a1d3ceaf1c42364c14a83a71d02106420d8b61082e2d8c5b88e3f16bf0c5c5af4b718e4e105c38f8d79080a100c2ae86fc874f106c20b8b6316ca1c9c38f83d107b20e9c5b88e3f1af21bfa545c17315153386003825d1a2233ec7544c4382e62a6a3efc3631ccd1f4620e8e668f27188c96a475f81c254ba3aac9512b5113c60ab84f108ae118c72a44f19dea13c43e88ea68cbf0754042875089e3055c78e84851dc217bc6b88087084a1d7c6f185830b521834821803309e234a465e8ec50a163c8c826865f1c1e0964a06465f83a61f7a278cd710ebe378c306803320863c742d48583090a3b842f78087084a15ac2b68de708b63b140f681d3088e11243aa80110b2e00743d1879309e239b478383610cbe0cbc72847d18fa238cc69447d182ae114c721475f99c235c46c28ea70ebe3b8478e82210f324f146218e2f0be216d484084850c1e191477a475fa10a35c404387d11a5200d484081d103d211bc3af8f2320860d6cade475f8f3a32f4762842308de410c3af8051021536166b88035210216ec6c247d19ae21f44762845b02ad42162da8f1c8fa3090c6f38035210215b42278e0f210a3b846218e2f058e1f42842c087019200d4840809f0eee1e744e38f1c9bcf15b4026804f1bcd38ce23081568d3716e4719869aa1030a9c78e504381d603a4821504d8cb61964821ce5115923c1a81ec73d286d409e075901b8cb2139a3e8c0850fa215ec2bc87e5a71609c23e8c1e90fa21e542c0939704e11f463f281e88f170e4418b86970d821e2c43d88f68f171f443ed878a9a5b0a7c05f844e9333154c23f416782ce266256acad5099a26fa3f4c6eb0fd2590a665c4bb091d292e0b486db079526660b18026924705a4a6a464b8ace158c25d8ff10ad232ec2b28ccb1a5a248c9cd80b514961334668854d2a36192a491c5670ac626642b48cbb0aca332c4cd87231d7a13a449146d78da61b5c2d25019816a12da802c5650ace158c6654ff18aca159c2b18ccb0ad2159c2b1847919753fb61468ce69f2b20dc2a34f8d858a37f2734c1491cd11d6e1a9875a9a5b10d46964f71827e36da7b2c80d104613826b5c4711ad615127b0c2b5279138462b485651c213b266b684f91a7d13862b285670cb21382696c58b1ec2117c22e84511a5a37cc7644f618b163aac22b84631d2637cc6894ebf8aca159c32c85451d7e13822a2c5650ac615127a0c5650ace19647a0886e8a8b1b842a24f41a8ce1382238c5690aca17bc2384e178492363a708c08708e538269c98dc49c0f05d42a34dc58aca159c07584e29ad71ffc4194a0f8abe283a6a7c5ef08ed35262dd8e1099cf011c9ca4cd3a94e162ca5e4ca9839245fa648c04100ae3522114d36104513146628835b068a435263ed20d2422116c7ca4c7b98f63e34b0e4c7b9eea3dbc2298f7098a342c41a39150958f19ac196466d887a2b1a334c66d0cd21cd2331c6630cc21cd2620c6d32ccd046636883ce8223044408c946c984b3b5c9d38e90981f1d1c0e384cf0aed303626c849089af073426b94aa981740141a3901a97c718444a880028a7313bc29c4549a76e22fc2a44b0597c62c144eb82f31675301e22394cf1807174c39a4bff84ba50325f7c58b03f92fb61c889f297cf5744b424be397c60c2c17a89c897c72bfc17b89ce97c3542c1708635299d2f66089810d083651b40dd815b29292b9e573894e979f19bc013946d00ae0b825e6cb3d13b22db61858b5895cf17942ef8b1295cb08b412091be9563076c1714a9580ea410a546c30b1879292621684290925291e093814a92df25bc8904a4194ba0bfc5e04a3f974a4ddc65a4a2f8d2a593a513ca27145b28b461c8303141528b6180946e944f2ddc4ef830b16fd28762cb805c942f) (ReplayFast.packedGroup 6 0x7ae2dd81ea8d6f1adc431498782ba0f1a4bfc5ad0c823c1a476c5bb11d925ee1978361041925ce3b787ff001125c69d38ab292d74ed42984861805e16d443081e8924f0324043809f12031dc43b3c76700dd235e2dd81e89173172cb6b48518e421bfa30bc2112a1a517413a83308aeb15d4524898a8aeb185c4288574913f134c97f485192f625cc46b853b0a7a240230bc429085a332a2bac97b0e7a214445c81c70aea20ec4bd893f124e1cf42b193bb082a185c4b8884c90a325ec39e8563277624fc4938415085210b4b31897f0c3a123c26a896b113e21444b8c971130d4bfe215842d25fd25ce4b9897aa77710b421786c127d125ce30b89870e7225c449f8927082a10b421785630386150ca38883b10862144ad193e88c2f24fc493842b085a185c30e862312fe4f244b5496589aa581a49fc93f27ca25ac4bd84bd2866292446b842f085a2594491897313164eec4bd4965a86629244b2898b11ae10a4216897b199610e2524c559149150ce2ad8a4886fb157c249422786fa089aa14c72905b950963a1856ea83710b421795290a6206ac391939ca10b0f9484248db954a10e431048d991b215042a189a091b3236c29e88d8a7f709d415f53f389b6123a4b8c69512e124064808972a7774eeca9946ed87ca1bb29f2c63527c94fa64b286bf124625ca386c43d0e1a4f829f2c42b085a02fc25c52ff8c5212c2480c15f2a5122b622d92fe9153240445482e71159240617f8900a793134c25853c3817e1c1a9dcc4bb09193bee87c90ff0a4643f20bdc15303861d0c77d883f107620f443f87db0d9a4f940bd8339068e55b2571cae915ea0e6c57153ab839655aa696cd2d27394e9e1f88aae95672abc55995c48753072c1d453a389a6113a9cfc55b080d4e56227939389a6193a9c5c645023934a6694950b2a4a57729bbd18925160d3c88751bf86162ce28bdd10322f60d6c97d517f8ab2146280bd525287e0b8274bc4d5089d395e42195809cab09d420382c29a5345fc9bb8887053e45fc02c807f00824ddca4882c30c7246fc14680410086395474b878f057a34a4aeb85e90b2a395c3079617010e405c42e51bfa2fe524414f937700b201fc0208ae502660e8c8df838907720af29becb0713b20bcc59e5377a2fe2c149b6c64f09a657729b4cb0305e62ce29b3c39b27cd4d8626592d587362122906c3fb28f148261c391bf8ba637ca8c3c12d031511a63a385df08d12e4e5c9878b17151e360e1853f0f1945fe8bf84d52bb945fe0e780e1016a57722ffc09109050efe2ff83bf051539460a48ae595ca59e472850178ffe125c23a4e55a02e08b472a5017a06e091480b4c5195fe174459947d798a21f5a8a8d151161d45ce47a88e105ea23928a8cb1305ea2be28a7c6491361451658789cb05e62be289fcb7713be0c145714bcda27e30e45e68a14a27f44fc5058309161d44fe183830b139544e659e8b3107b22d7265bca5f060a32da89ac305195d444e51d89d905f227b2843c7170ce5421639e854326f942064f59627177541362c695e6a0872d142628b529e472af478ec9c105e62a4a783cddf101e1f123e4c6fb09291e3e3c787c9230e16a48c249159e0e191c48a4f07a616191498b4ef788f6112a5e6c305162529065e68a4106120c1c51d4a4194ba0c1465a4a3f947e29049bb94d09deb0fdc6434ee1a6ce586a762c2b703fd3ad615b91489d5f0a5416385f12786002c1384ea984ba56b2753d415006e541a750c59509053a5e74b8239048a44fa74bd1a9045a47a2740c2ab279139b606781730005399e85d833f22b1395e72b8245045a477272bd195047244e23d6c59b0f59395611c9028910f221c72a82ef05da28e272aca01060a2fe2728cae5226a08e48b54ae5848a2b92721c62b0131022604493910f8938fe8148175217538ee05982e09c5f02aca4c9543181d38861cb8c1e9c1f071ca524cf98e9a51f23ebc7d723112bee2ef8afa8f5b09e49ac47a38f5a1ef418842098472190415685c90b52338416387ad0f461d5c3de82090bce0e5467c4de7858a572a6f1c4a3089d373ea0280049b330d6c7234d9384220b826c2d38d1a9d1bbe1fb867d0ddd35660a983e502f934a600a80412981344668889db06162cfa688c307061228f2557d5bb156630245574cfd858e33ea670c2c72b952f7e20b8406888700ec2214b95823a12ec07041b38cb203ac0d94b7182c613ac2994b5f8b723bda57dc747099259ba558c007046e33f2374c67b0c0e1ba2545c74328f51e2e1ef878a81bb0a0c04580dc8fbf429435590a88faf078462892510686443a3e9d50500051f462dd85af250d10362d985ad0b6e4d5a18ec5ad0fad0c360ee8ab0859330ec0c44207a8be1932102ce570415080e10282c91c7e080c6c98eaf082e1cc438f841908363aa4326864117d62f7c18b8bd2840b080c7108eaf1b26572c9cb885d0be20c741468b9484070c741468eaf082e106caeb8e97084a17bc6ac8203061a032468882051b9e0adc740840d1c7e081c3e942059ab2081420d84172bae3a5c75785ef063a0a345b88b8c861b08146ac841b082e575c74b831d051a3abc1868e81056e2d7a186c2050406356475780070832106c2068e3f061a2becadb87de861b0c7410183d105863abc6ac840d1c7e1f4c20d84172bae3a5ca1c85ef084a))) (q (ReplayFast.packedGroup 6 0x46c1b5890707420e0232ec2af0ef62134485459385ce077c0ee829b28a61dec48442e783be077414d945305ce164c4b142e783ba076417383e10ca50b9e15782e711a9164e17382ae8aa30abc17382e9116d0a6e0ee85930aa207640ed829b0b2615440ec81dd0cba194e32991428cbb0b1c15745938b26154414681df03ba0fbc1fc865d130e23522c9c551055e0b9c4c4455183be077433d877b123a164c2a883f1078e057446645938ef6168c2c989030d1e20b43e7484d85e6229240ac2af03b2076c0ee88148f9f0abc0ed81dd0f9d20b639f82af03b2076c0ee8345102b450c16391368f9f473c163920a8e7f0abc0ef81db03ba47bc16391b28cf71dec48545518cf6242a262c15f0aa252c2180c4c5060225f415782c50f9d131615782c522e5130e40394fa86030bb415742f983b2077415d95db055d0a6e8d7913705364732157c2f903b60774b1a82ae85ff0f4c48142e5a17a0ce48ad42af85f20bfc157881509b50abe17c882d05ca1ae426182af098a205446242e5905a0be439f81db03ba1ae433794010e52231417288b7109a0c04452484d916e22cc42688af071a2122426c3d10ef51cfe426873f11ca0be4426866f0e520b944ac82f90cde076c0ee9401109a20b44be81df0e460b6c0d583cf12c6501c49d838b15f6260a426c82d0e7e0be4426830b074a07640ee881511ea21ec1e882bb061921ee424838b280d213617c830b03be076c0ee866f28020b6c39193db12d10abe17f81db03ba50044c9429d83b2077414e82af228d20b617c881513461ae4460830b12ed20560ed81dd28011cfe17c81db03ba500439f48018232100a39fc2f905fe1ae439f8801098623142628992900307640ed913a8e7f0be435c89a306122302261c2f905fe1cfc26188c08e7f0be417f84cf098e263a35fd15722ce0ce485b44c3898622ea33dc3d9121119de33b88cd07ae242233bc3d507da234a32ec90b13120f8c4b1430d922625f41ea896885ff02fc31a830c85f3486c47f892505fe0be418088ab11c224b426c8c46853307640ee82988c6710f4409882709421c4cb27462d8e860292311c2951b71187e11988188c3b068c0d5818a8c37010c03f461787ca30f22fbd06b25c205d487d45a1838607040df8a368b3b221c58245998b323f0422d92c48b3311542298fcc8b23116c93f45758c4658b226fd6131e5a116c8e8449d9f62114c7dd446b88aa118494842b984ea0ae2217c7230e0110b6230921888571cf4a384429839606221b9cfd71fc2114c7fc419b8bca0e5cb47419588aa4c1a00cca49003105ee2ac8492815b1d34721864c804b0f7429f817a804707241cd888a803300644d789570aea0e6c3a2899f0d2a10a421589a90392008c42496831116137c1f4883f06b20d042f288dd0faa548447e811512c20e84b2c90e48047265c26489ac8033008c00c80250e7a02b40ca899d0aea072416c82f3132a259446441958d2a066c0ca88470fde15d40fdc3eb07361fc20cdc42b085a12ec26584bd117a581c4c640ad8046006401285a10b221a3c056867d0336220c4218195097610a4215918a832b1cf4b418574815b008c00c80250e7a26740ca81fb0c4602b440a41fb803226544b288c905ee227c4d54195885610b425d84cb097a2324b038994804b10544d3899b13421ce42b38195004a21ec0cdc19b11ed06564d3842b0c36188c4d289911c26230cb5e8574804b10b4217884d2b461afc4b34019804600642d085910d1e10a4215842f004a07ec39c867d032a24fc494892b2ada21648c58883119e12ec421811508d615ba0cac67d0e720fac0ca93e5125224ac316956c832b0dcc4d0899b132223dc4418885105a1fbc51781952b490dce1f58429085a4f9c424853b277107ee49889a727ca24fcabe8994804b1684012838b033624c449f8399071a23ec30b895e83370e6c2ba4023803216842c8868f004a253c39c8943128e008c48f93e5127e25040e484bd0aee20fc41493e1126a066c1c5839f0c2e238a0cdd3e5128210f449f81c90e7212f42bb883b102620fc4148a2f033612749f0893506e6159c2cc8ab3109a187c0fd88470fde21fc450828d0856220444584df0cba0f6433d85e5126e17dc4718275074247d2011c9430ace251c2cc83730e722acc01188d10a86070c16c9471128220ec426861d113e25322ccc42d085e1b0435f8937124625121b9c6951285006600c857507d60fbc4824023822a10a42178676803315d42d085910d1e00649c48025085210ac216842f00f2008c45483730a76146497f813f0262045446c840b124614c4a9483312a9a06aca15892f126a12e425d894312821e4c48f43738b320b9c495891f26ce24c2011c0790b42164434780230b320be417f83728b3316842c8859d0b3218cc48293671001008e011859d085210b4217853b0a32045446c89230512506a1b9c373129e251c45888e327ce02cc6c9839512690dce1b993e707360e3447d88c912be02cc6c943738e7e269c46188f113420e6c0598e3b1b2623dc100837312b94bfe214842f028214624cbc4bb097a4bfc4cb4f0780fa518a16cc62305b1268634a899a92cb10ac21689648cef156c28c465d8cba19dc35949679342248c4b3461b8c3618744c893e51255332e35f873f0dd52ace2078415127e247a4c5c1af0e69) (q (ReplayFast.packedGroup 6 0x32f473749618b7e003c39581b5070e076439781af0ada199c197832d002e00740ff84490bb2169413e95891b45257e08180e701d203ac6d9960f1c9525661b188b8926f24dc2938157001e14344ac84611cd5256649b85270a1a1834287815712b2257c1a884611ba5257e49b85270a1a143c4a3815692b3055c4a786ab128d24de0d381b500ce003c07f814a920b1ffc40f8d8a8ebb24142a1853d153d1d666fa80e7065e37e2336c66d0eb236541a48d968eb30d3c1aa8e648cdb372c6c3834b1b99187e2b6866d15990b7e3ae8482801f052416f820102ae07b430f875909ea116c16f820103da160c69d8d250b56196467b84571a46121469a800f1a391d6616f820102ae355c0f6461f8402042a16fc14905be24dc67f87590a1638cc6e942df82ae1d64285895f0b5e1d6416f8233126e1cac2b5856d09ee052430f89611d46256468a80eb0cce116c23195bd1d2a0d542248a9d003a3a6c1978523277a2d3c59b92d516a125862d782df0466160c2b684531e9211843f98d191a121e842248667009600744bd495f8eb22576287852692b3374c30f8e4092af2dec5be853d170525366a7800d20351d7e32c865b0ebe37724a2c56b1cb257ac787491d8d0e161442a41eb9e9253840f54759926e1ccc3ac89448ebf2b246e347598eb2055c48e853b034e06bc11c875f08de05d407f818b12ae0a944a649578a761c9438e86fd1bd619043708adc8ebf14ec39281b90e3a069c2b6875f09b61bf46be80db0c821b8465e8cd9199210f46b0475f8372069c2b6875f1ad125360ab846f006a05d4765835b0f3a35043bb960c928b055c48e856d1bde09143ac8d8308de05d415295470186033c26d8f02926f1cbc0dc893704ba507c30682e11289251e2308eb8928b06e40d3856d0eb225145a080e38372069c2b680e32a5e348a4a2c53b0372069c0d7856d0316036c26d952f1ad205d44a1c0c92d9125064e289bd0a7a26fa49dc4db092924de29d8725036a1c74395893b0b7e07f449b801707460e2452195870f0124ee39581b5283e24ec1c483a2927f177c2f18a74927714ec2b595eb281a1462221c443276d24dea06853b0ad615b40fc955f03ed24d66f681ea926757ac739493188de3552497c1c90d2a0532496d47f0f9524ae00d807e92530d146e549259cb20d1c799491f923e36f46c383451b21247e7008e61068637ba48ec5ab0b5e37ba48ccac91c8119ee78c867a921b58541ad95d292170bcc1828b0292130d4c0d949078326248a482caa10a823122481c1df03b60e84a2e48ff8d2a56c247ece91271a4f3247dc35b21a12296267888a8aa30e4457d42e99afe4e346f842bba4360aec2a888a485770abc17482ba80c30184a074885910a062a47ac1cd0ab623c6462818a91cb024c300828691c7072ca288188817b02f401348e180b2186a46ec4c72cc10e9e15280c9005e0e9c4e347a385261e8cae543c18782101a412c82510c923665e58c31183e1e4c61948d7992a2fdc6318793193d23565478aa9156a1e4c55b48d388020642468c2b719cd233e2e78c02919b13b433380fc829b0e6c0a64019803254aa3d6c0190f591b5e00c86d6840f006410341678032059a164c0190591232600c8bce8223006408848c5803230ea461c01917b1230600c94da917b006462648bb80323af245bc0191ced22d600c9596916700645ea48b180325632457c0192a2d22ae00c958e91530064a4a48a18032556244fc01929cd221600c94f091030064a2f487b80324d62365c0190d95213600c9384905b00649c140278032009a2d2c0190b49205e2ef9594902b302c81647cf8dc218420cbc2d5057a065a3bdc2a5054e41f239fc655080d06760ce848e8cf7001c6f2823d1b9119de0d6898a83371a5c0cd465d87fa527a329c03d1a91168e05d8a948533168c14c464b807a235a2ddc74b2d05167e6ed8ab08b2700d45af45398b6e57da18ec5bb063913662d78e1689af0964669441f82c614e220ac74b12650eae2a68c4086d7192c6d243278c963a72186c64b1a410bfe3258ef885f3192c77942eb8c96359a173c64b1dfd0b2e3258ed88583192c778429d8c963c0214dc019058a0abca3640d5838e035214cc69d064d0a5e3a28fe2852357847f7426b8826557212fc3d31811067624a8555090500860ee81d904be0abc14b802104d6194a010c77b00420b9c452402185360a443a6819d27d6157c010859f09ae120c60642918ef60a4414e8912852f077c0ee829b28a6076414882c112110a4614c825f852212ec12f819d0536157cafa881685231dec1488297053b0abc17a890a852f0abc17582918ef6077c0ee829b28a60a5c148830c852f1dec0ef81dd0536514c14b890905fe242a14bc1d903ba0a7414b903e8523136412f428f816a4e6a12fc25f051e0f541e9877b12050a3e12f877b12160f6c49d425f83be077414d9453116a258c17982ae833b1dec0ce825f05220a3c40a425f855e067416581df03ba0a6ca2981d903b62424486856305ce229448595db0cee1d2c39f83ab00fa097c1d08907120628c448c42e7855e0aee179890a833b0be417381d903ba067415d890c833b1dec17385930cba158c0ef81dd0536514c157841503b2076c48588cd0cee07243a58153235e47bc166836b033a1fb420f838b00fa097a1b5c1df03b6) (ReplayFast.packedGroup 6 0x22aa442c16502c2009a43bc02b2b850ece1d98aa4903304a407e478d899216ea3bfc1a329b91d7e20c812702151d6638c947c8e6b5464a3e4733817202bc26d472f839e02cc08544bf8e5e132425f89d520322d0a397cb5313ae12f480c8b448e57504c247472584fe0594a6c939c8ce30ee49f1405f80be016c08540fb81f619c4724471d814234b414f466d8c52134c9cd84b52c7d19ae047810a80c30e3c585894f072a2c3a007c00f00c119a600788ce8cc7003c442461f801e2b1a306c00f230d170e00793aa8b07003c76640dd801e03722b6c00f1e2d15ae00788c28a4f003c33444f1801e198a26cc00f180d08a6007822888df003ca47412d801e04b218fc00f1fbd09b6007866a81eb003c07a4055801e01520ddc00f27a106ce0079440825f003c0974157801e1cd2085c00f0375041e17682ef1465038e31f93ca801f06cc0ab856d01c6577422981070a4e042c00784f10a0e13cc76a81b91d8107461f88ca8836707440d9423da7ba4f320f6c4cf1685075e9e78035063d06ce07181b31d720524735810b2bd2055a0eacb7727ce2df20aac1550f1906e60758442834f30cc21e8c308217042c0a480e383a21cbc38e864d1692069c0dc80db02ae15b4a9780e308c23a7a0e8c00f0a0a13c20d7d3c51385042e08581b31cfe06bc732835706b207420dac08503aa01340da41af821606bc71e815703ae07b46e58d55047a387c73d810b036639fc2c1856b035e38f4af58e730cb2109c00784f119120a842f887f310ba37dca0a8e71091639aa11ec2b7159507b608581b303da39fa0ebc10b036639fc0eb8dcb03db0d6c49841d7821615ac0d78e3d2bd639cc0d98e7f03da39ac73d81d702ae160c32c84271aaa50543f98c891c3e0adc1dc9389002a005c144859b066107b60858e7b0dba06cc73f81570b56160c2b581af1c7a57ac7398659084e24c41ad8dcb19ce0a3415b8e1f0c8232242f88e0a83af06cc0858e7f035e38f400784f103ae372c2e1835b0a2636520ebce7b0b1a055c2c1856b2bd639cc32c84270c1a170473593b70fe6322470f82b707724efc00f8288835f042c0d7833f067a3b440e8c60d1b9506be0d7834703a206cc74741d1835e07440eb41eb802607f20ebc10b068e06cc73f41d1835e03fc18a800f09e20744283891e83a306bc0ab8583068e03a40eb872f0372074412e8ea91d6a5034a53939d1c723ae42c58d8309ae0214210803b1a86386c76a82c70472014410241d1835e003c278850702ae0d1c18a8d3b03a208ac12b8e1b1b0603242308eb919ce0adc71c8925058e19043d141d182ae0d1ca068946835f06bc29341b5aa0633820d7c00f09e21454085941f028224a473f410b835e1cbc0dc81570c1a0d4c1a581b502161ccc0f68e8f03a20adc9ce845b09ae34ea0e8cce708a63ae20dac1af02ae18341a981b306963a3c0e8872b07161c740da8201070e507c39781b905c20e3c783864d061d074615b8d831c72082479941b3801e141c27841af820e003c2788507035e37bc1a98d86835f0d3c1a88dbc820f003c28484f0801f041c285800f036606bc0ab8107021608cc0f588191c7a03fc0f085af0ad657ac73980eb2b7a19b439581b504020e1c333832d0772387c2138039126e34340e88e6b1e9232f43f987fd1cde1e843cf8051173207a4136801083d706cc00789308367041c4ae800f0e5606d4083810b04020e1c0ab81af046616bc6c7834f2b7a1e7407394051b6637e43338758820f055c0d785af0a7606cc0838249047a03fc1a788190a3207ac48c423d820e06bc49b8527047a0d4409f8d3a847b055c0d78107049206cc2d781eb2bd23ae2083c937001e3434083813f0a4d041e0ab81af0b5e003c0d98e6b1e921ff43c3803d0a7603fc0838519159238f20d9c1af001e143429381b31cfe355449993a90f363d4473d41b38a1a149c0ab81af0b5e09241a784d9103256f43ce879b01d65014434800502ea360c35586890dc225120d7c00f036a069c237941f029606bc0858157001e258c237860d036605d42858e6b047a1cac0da8201070e00cc4af877f0f4232f44b08e9512b239020d9c1af0a16258c6ae41af88de18344b18157001e06bc7358da91d7106be0d7861f0ebe360a0d7c61f10ee32f4306941f02ae14ec0d381af0ad605d40c581b30e4a16ac355835315a62b5c29e86888e4b3b544b28f02836714ec0d7941f034e062c306803302ea187c38e81570e4a121437e84f512ce1aac0d98ade92cf00cc0ba8eef1e663c4c2f780eb1e2a00220d9c1570b561aac1a986e103663c3a30fccbd0c1a507c007853b0e4a1c740d381af1cfe39bc6aa818b02ea1bf473d86e10c3d259622b815690ef18340078877280a25943af8d551267003c2b581750066040c08380eb126638f24b2c877280a18342b58d8302ea00cc081810701d63984af58f128ebf18346d481568eb70d4c4a7446f92c6055c0078dcb1ba6142c6f7875f1a8a11bc0ba875b06a6373c43b4963926e055c4b1803b0c1a25924b1c157126e258c4b2ccff197a114c6eb496382ae340c306941f02ae16b421987fd0f0e10c4007853b0402258c28c8ac9289a32f408384531c89041e00780e9020e0ce41a38e7e92c7003c39581b5070e18340ab85ad08661ff43c3893712be05d44b08d5101d2041c22983391a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42b2181c3030fc611841944707801e1122306c7070c1928be8b68a2f21e118361468073108a02cc16282af08362f3c0e78a950abe5864458860c952b0a8c54a828d08052f3e1468073108a0a8c2028a95839e02cc20d83bd152a042c03b9472945b0494032493b838606fc4ea4303a0ee41ec22d8f3e80e70c0c67c893b051a28b4039914a945b0c0c49d948d2802016c05b82c5055e0a8c146840b11521dfc12b877a9193004c464499d933a32c249dc3030e0f33e4151828d080a0ef430ac2a3051a170e361840a8a4f1c34651437d8a4e1462181c28d0c2a0df40398302852b10b414a8aee80e7010412c82dd00e64e22181c28d0c2a339c1be87072a1a01e4a548a2d051a28fc18185c28e0f0a3430a837d04ae01e416e45c390da0ab48d2437d8c2a0a8c1468ce71276170c1ff943106f9170e5ea893b299a0a3430a8ce7058a0abc1518405077209fc1de85c32a4a09940208075105a009c45480fd179e136c24785551589170e13f893b299a0a3430a8ce7058a0abc12c821504260b4c45485c32aae58ec3834bd59276072c1468615058a0abc15182570d4601e417081b1017615ac2ad818a92775334516828d0c2a0a8c20183b912762f541328041271216fca2e828d027e300a5eac615299a24ec14682a308060a041dc840b145a0b14157841b042a084416a8c07008a07cc2d28a3f060630045ea4c0785a6084430a94cd12760a8c1468403077228b49c48a950b7e0a3409d8c0397aa28fc181c39107360c0a49dc2a3051a102c67382572a4a24ec2a98ac527e524eea92893a97ab59d45ea834724720ab48224c018dee13c25eccac502f52f5680482ad21e12f3ea9284eb09b62b1424647079fa6136c24387069733414c14991f2972f47f4149905e96e719a42254b6996d2442c7af8455222d2da65b4846108a63d625b4cf5708b6441a585cfb5254a116c946469d8d3e1a742d24a95858a0abc20d827f077a20b408546d78dae14de0b385368c2b18548a58a9504c2084c16982c5055e106c151828d00f604d40a2810b077a23142014ac98b360cca2fec5fd02ad2a560a4861584c6452c169821304ce0b14157841b05460a3430a8583077a100c21b88c4945f0d0c91c477ba916113c3db4615aae61854230877b23225182153cc7b054e2bba4f0d16122d6114c8b1489d858a0abc169827f11391f7e3eb8f2f08c24c92181ca1b06063192155c0fd05350a8e151828d0fbe504415547df85460aac0208a9504ba0a345b493890b1a0a1c56485bf0fbe2e5c00d8b7309aa2782155c28d0546339c51782ab05522f5254acbd9051a0a8c6738b991616010412c93892a4a162cb0b8bcf08a62a5415692f696172f6414682a319ce28be5178b0a97bf587c8384bd985520aac8528bd9051a0a8c6738bdf04ca549402093890b16585c6774bdf85560aa414682a319ce41f412c95fc97b30aa4155828d0546339c12e8bd5a0fa57f48524bcfa5a60ab48334b99a58e0ab48324b9780ea370c32784d313c12dee04580c093c30a8c7f68b7b055a4bdc963844913c12dee2248a9496e70a8c7f6828d16d223942474b5f8a0a12425a4c71f0e621932474c8e902112d16900922495df40e4b188fdb08a63f92216cc7d15de10b47cb4aef88a611547cc4a95952a41c2517ca2f055a2bbc8384a2f945e4bda54fcb451f9a2a7c7e34b45968a4b4422c92e2968b2d1454fc45708c63f0a098c1310276042a2ccc599153e4af25a2c45b259921b6436905e9687122c3274b41ac4a582a585cfcf055a3cf2580cb0120d52c16211842525952c0606780c91f8d089e2ea822695f71d34566c0790c991f7e15482ab0fbe42a41a6894e8fbf0aac15487de95932b2415582a920c126b64d6907095934144156927a958f193ca9748c9803a232255bc1ab03460632559cf6915663dbc23191849567117422f8f74956312fc85b4a9fa5a211847e14a9da4fa0d6c8704a95972e4192524c10d0319227641685c285470a8c44e4a31828604cc0854a2f88c24b1a4f0c45325a5271e1bb8dfc937b132c61b49af86a645f24d6c6ab20e926ae0a28135021526a681486ab2059269e462810a81e303c401349a5934a40ac2d49028934b16bc2da90a4934750b4aef49a182ba062a4cfc59b065926761c88c629337594c5b98b77132f0e544a749959a9a56624c9c9e313c20e544f6499182ce14d24c7c2dd061d26360d281b701c1262e13e860293131b5c29844bf869e0d4c8cf435f86be12fa4c3c2ef060a2f2a494c1d31251260e4ff82ed146d25f615e83bd058525ee955817520b525de01980870bde57224b4c5b9007257924b0c85d279912f6146914b097a50c2152c2a512c1259e1108965a7ba1f3a4b1c5850bd2139c290848289c71ffc40f8d4f001a138a4b0c0cf12bf00d4a32895892bb19143e74959806a3b5a0ebc2b303ad253615985ef171904e62f78138928f4e04241494585e62c0225ed59115890d7e1af85bd05da0c1c25e8c008a5f14bc49bc5fd090524ce95192750dce4a9a35bc5b10dc21adc3e7493185de0c145f949298bde10942d8865910974f549e646138066184a0ebc08703ad16262d885ef084a148c32c884b0b12202c411894c924b055c37e8bde923f045447a491992320d3c19b90d8923343a41a19234919f40748b481752159230e07095f501fa) (ReplayFast.packedGroup 6 0x447a0f2ccf116560792391c72319b20c1c4dc433387865804199472b8b2a1634395469f8d3e52f25f1c6e702f22f8a677c69f1dee1a7256dc30915b52cae01a8039201926264c495d696532b14249472399de2af2339c7290e4619cc45d498994962b12274c4e913112bf65958b2905b22bf256dc307146d24fe0d2818891bb24fc56d85e514e507b6b3690432cda23740f64d03a4e249e4229926e99ff556c4574cf78bc6177c59e4cef93720bb45494cd993720bc45474cd58d3a2302669ccd306aa0cf486d4cd3a4820d0c8804b75a32a495c1a1911a952b1f149c88df092ff564c46041a183420622071c5a901c5205e039897e85930084164456b839615aa1c1c81707050fce1f98b74902f0f9c54a40a185a60282337c741102d006633780188f5b16343d648eb806e23aa664c0732b9921ee35c887a862701cc189431180e60c42397c1c328111c9605b87248da7106c39741298252530a263c4c72939194e03986528b4704942d1441f8da6107a35cc6b9057533161dc858f056e1634a6f8288836708040d94cbd8ace547a102c1d3040932960398e2a88d3132423442a9855239b2374c7410dd12a2e2098a8a8ddf1ce43774b8d85662e3245ec1df117932361aa835721e5152ea7282bb0a9531f6045808f02591cae2cd872a897f12fcacd452b8a56123a620c48f090630fe2a68494925700544954aa1987e31041f583f1154131d659a843d166531be5f996a517f531a6487873d1971314e1c296471099313615e8c4705153126abc8abe988f0af41dc82c298870d2c6214c45848a4a92620cc3707ee2aea61fcad919660fa4629431f863e32ca3f4c7390fd12306b2388c098770adc66643cf84f60f3a606c0f70215302e76b895127990e5e55f839715512d5e93c82511f592cb60308b1f10922c6e59e8b1b164e2cfc3c58b0e8c4701342e4862296332c9c58c839516612c760e096952b621a5458e4b1f963e2d5c5888b550f162cb226fc4df1f05302616387a297d331d46628c150f2633525e8cc1517ba304c5e8878b17d1301e346888085f7554c00d82fa8c2f185c614425f84be3bd2601c57507ee23622a5c8810a9525b64b8896c9803516c31640d981b2035c0854b2596ea2c925eac67d191a07ea5c7cb83171e2dda5bacb751c0a2e9a592cb2516f92f4e2ac87038e9a1c0a5e7cc7b16d20d542cc4b99873a2e5c5d2481989e6142440c4947928e16921b7c6970faa21fc1b783410d6502960528b86972f0e641cf894e971f0fc453d4b8588ae3f9a5bac3eb07d22a22129cdd92795091e5ba825322f2091c7e642538492094c7b64b75a4f2457c1258fac96df05844594b2596ee2e0c3248a7a95a31d7c402945c9003200420547cd8f9a2e941c98b8e9573105c55c4a6394c62ba20d9c0070365298e5788af70c92298a55cc8851355059e0b38532956306a404a884c95330fcc54d83ef154d0f861f08a9a952b0f541f68a9891873ea44614575993631a4652857517f929a62a1903c871f105c0854061871e0182484ca7514d20e5453645a78b4e2424231845f250d24267d7845d1f7514ae241852b09291ede048816709051ed604789aa8ef700b44844643a58e3f3c23092f680c301844a7839f1c4118965928b3f072a2d721f9c3e707e60fd456044bf956212fc1a891248c2b1a74a6344f1811e190a1bec6a109e20df22a5c6030b49127e3bf94c885472f4c6118c3f0f263112149cb850fae11547974229957e2a6c1c88aa88233152c2a1853d15a1037639087b480e70374039828d2922037403994e5093d03763db811900e60a8c1468b490452452c149864d0e32052409a814504c203741dc83bd298e02844d542938c4a2dbcb1f83bd135508a63db864f02320a3402082930452134c9eb93888527046430a87b70c9e0a341518073028a04d403a8b4901ba0ef44d5808b09a60302114c1190c2a0974020828d03fe01cc9ba822919ce1dec3558292913f150c55c47b7823201cc146807d061d1ed6301869c8db71b6cb3442938f6a1edc22990a7052648ba3dbd215052641fa3dad089052648723bdcb99172e114c82a829323e90a46148921724be463a30ac07d02330a3408c8afb05460a34205840502ba1852225c1472a910c7e61b867d19610a160d281b701b50a0e1418285002a16349c442ad802e07fa153c4f1281508a61148b75214908a614982ad24590466146822919ce046403987b5093d08a608c80731b86037c24f877b04523a5c13242298742127a08cc28d0232339c0398dc32c4a127c14682631bfa1edc05094c8823301cc6e1849f05460a34153831f0ef608a4b1280df09aa112c08c84032c32157c02e93870b1653da225c89f2712004c00b8c6f0895227e2c5858f1d5a112a114c28d0546370c06f88e50452100c20b86d1113e124c26a86f916e5227e009801b29724e2218fc073093e0a9c0398dc305460a342058405082e5894b0c81cd015e51cc18f81d9113d1dee57782ad06050a9e03982631bfa0a9a306c193262108a6a399619039a0ffc0db80dc814337ec0d1963f0b2a08a2039c60d014201cca0094a31922452a039c0730c1a0a34422807929510286050860d28021834a458073051a113c3bd40a18c1a01cc1468845295258d4050877b8ef6500c14a48c98d3a055a3f1c01b11910ca68b7914d068e)) (q (ReplayFast.packedGroup 6 0x2a1418589b2948f01e44c748c193d22eec1858ba087c30e0c61483e116ed1ca61d08a46843b556c10e8729118126be17b8a2484372a7410d8c8d135e42ba646c34d069642fa54eca9d191a45bc1ac90ac9c0b071c5054a79838e29e210dc34f06920d448824065843601926d9cdb324653806079832a8c6f18dc4a74dfba1fe45dc1ad92f49bf30c2cb4c461b80ae186a6fbc0b911764e6a6fad3252662118c7974df1a6ca009a6eccdd9006600e48124dd9a16e00d480745f79bb217da65bcd11196e2d6a457c213115d326e00b8e490b2e39f25e2cbfd29f6326a586cbc509710fe622e83f8863b2c3418e93f49bdf071c4454deda1ea0d6c9644cd999b246026f5cdeb142a132c6274deb899a13245094ce984ee33a21e0c407082e0f02685d10b068649322e7c5cf1be5232e69488cb2a4a0262383cf0b0e0d293e2cc830302e62da2522c35b16d1288e5018a23148a1e4c5274be188a63e8a1e0c10b0782055a30bcd0b0c2e117422f90008d631ac4b4042d7a9160b5a43dcbe1017602fc22446d590f61b546744ddd889e16626edd109224211847ad4a1d9ff208dc8f342d7943a113c2c582d6920f241c19644b3abae12ca6ecc17702f2403a28fc6970242147c6ce862c905b20b40134aeb8fba0ddc5754a2994b228a45094dd782ea05e48804ce985360b6a66eccdd19d1374e11c82511f1d373e0e185769453296c50f878b14511ace3a186b2875f2f9c1d786789b9b00c401d8f4a9b9730dc1858c4e8c4f080400381dd05a6084c13b86269b93098c1d08dfc94d70f4c5354a1da916113c43d8a1d05b5364e108826291a7157446942ab85b606ac0d882aa98930a6c9ce43c5915653221bcc37906f60f1433b810a955f105c12f46378c6e31224b8d001046247aa125c24b04663e3a30bcfdd08c64c6212fc617155e25c412f461792e2185c55749d7899613244eb40bd8ab6549a05cc0b90179362e08a88d29a17478c9a3442f8e3610ba4eec9dd074531460a084289807107c19543c582160f146a0484d909a0e225b9c173213d2c3618e93f695c73f2c961846125e12aaeab78b5a94df3de48d5823f22810e3e1c7832e94c745dc8578175203d1cbe3978ae2921322a4a1e486d961a299c1eb8b0e8fc3300c46a47cd86a619a6b2087e1260a116c98c465185e629921cfca0728a908ee2c8823a872f5ae465c423b94c60e5c1cf82650ca2134c6288265051a1d3436e863910da11ac8d2861110ce1e7c334823b140e1f349ef439387262422531c559072d1f365b981eb8b7e07aa11dc23b04425072334c2031cea118468546518e9a169c7e986510cd201821cfcafb072f0994ac9936f00c209941cb864f09a612eca72962110da11ac6c580c908763dfc1cf87cd280209d415b8d928f9b362c9be8a6f1b910e7e0648faf234a5074329879d0ff650521cbc39f04ca564c1cb439f84ca58840398a62872f4dbc03987cc87270e5c1cf8393155537269b48d8a9b2725b46c94c51ab264dbc0304a6f9c1e20ec4098c5114de0bcc3248b089b8f072ca28818a98370bcc60d4dc381923092610cc37187a2a6c61883b3179526764ce894f186e0e546104dbd8e861aba6d9cdb306a60cec8694db39b6644126dcc94f11b20e54b2d4db3867249126d7cba1177a0e545c54c739f820324832499d933a0e341cd8c728b23072c2c84b019602033c0698f3c905b20b4032469d8d3a4dba6d2d3c70c21365e416943c8cd7022c335477b9b5e1e622c8c1152a46052a24ec6ab0b561dea235c59108d61272407c80f279526f64de8a0a90e3141c0c846e590e24aec37292b29b2b11848804d93a4f249bc2308fac92af1ddc00141d59abe255c0ea442b838e10aa6c8c9cf109227526c5c9cf13aa453c4ed4679ad1a19e44dd4d87819230226c1c5c91251164694385911f5d35f601b8dd49ad317c46ea4ab183622ac2088c1a30222062a6b3d2b521da0d6c8b44d61832253e43824d5d86820d648684d57961e2c9c1ef8b3e99bb150466e4d558d161a342d24a6f94de17445324945928a2cd26a8cfbf06b63d4a6a6c62b19fd352613e85a4960f2cf41798b0692cb18ac00c48958b6a25940f4405f803a017a3e6c7cd11292e662f18bc08cd3113c334472f972e2e645bb46218c421cba344c535158919a6223957f0ba60e1a171c635017e0b8a0b5c1570cd21a8202fc01b02d6017a341c3c302d515f6344857d0d0535162a08a509a873ee43708fbc953b2a748af4d4181e60cc22fed5910bf934ee1ba92f69a6b4c4c11191a29a5b49741a1919a9a4b156424a4d23a0220d0c8254cc3a152330c8154cd9a61e0d149244c0d99a645e20d0c1a903410abe03982ae92271064079954a81bb1ca406e48df8b165202157c2af11be0bc44894627804e03ce0798c0c8bb3189c2ec4b11961e212458841838776060c2034b2b99b22caa690d0ef22d60d0c91b4d1d9caa0af249bd0b523320d1c8aa46f18de21b3c49b84929a33201419883c3057d3456a5693e2871f03dc079838f065917f6ad784068bf317e42fe4d0d958a0af2684c58d294d33de2f889a288a3093c120919a839b073490643f988a2445a1f6c3f907da30f2622cc4522cd12ce25984b12ace068c0d88bc499e3311c3c04ab5956a53ec5474cd98bca33dc65a4b2b99ee2cea464c419119126e6970909302e6) (q (ReplayFast.packedGroup 6 0x515c28c93e313ba4e942c581fd00522bbc33485b105bd0ab60ed81cf01420ff436e8137050a589438382b710d60f440ec838b074207bc1e282ad09ee1a2cb2e42ad83ae073c06d80b5014e037c25d94e5018610b41818aef0cd218f401b888e83b7076c2054295852a10b41818cf715dd076e0ed80a103ae073c1d080db2c4a02cc2ac82ad10021146472817a855b064c28c82ad2c1d02860e780a110d6075c09b804901b6589490d82bd078a0b0c05a83cd01fa311c20395d702f50f3627984eb16510e4e297904d0bfa17fa16fcaef06060f3421640a1814200840ef81dd2c4a2002149c6e315dd03ee28c849301f203ea050c1cf0efa028427b8507023e04dc9ad81d70092073c1d080db050a58941e280af01661c1c46680fd065a56441d280c3092601cc47284830bd20c0c4d1842c814302840edc1cf0ef903ee048852d05bd02861d0811f026e0e2c0eb81cf01be036c142962504c612ec05987070142076c07d85190ab20fd4205859883b70a4c40088d900e60f1c1c18cba83af075c0ed81cf29ca0d7c038807700fa0454282830111e10d7e08a8a710a0a555a0ebca8100fa10d4a5381d6854725b41af41d78a16076c54081d70a0a143427a82a3039e0e4c07080b308a112f695890ef02ea417a228cb5f188e5b3a1c9c50b03b62a040eb85050a1a13d41518077039e486c46142a3826a12ec06b84d5090a25f415182c286bf53943f38b190c4a0e4c5ca884e854701dc038921b02ce0f4415e807d039e539422882a31c0219ec1af42a388321d7c07982a288a301dc038921b057a5774146807d29ca114433d87b5004e039c25e8ae71a0218145cb81a68c0b43bc8b5905f1c8e4ada25ed325049e0914194445187a2101ca2b94c706bf01843f341d783ae2a040ed850b0a0a143427a95f5039e04d44c6870701c202d405994e500fa030c5af84bd0c0a2b94228878906bd075e242848b1502035c03e807700e2076c285850d29ca2a4420194e50186086c0398a0d15ce2c940eb4a91855e2ae2545c1dd03be20040104a81839e076ca398a708e7f564439f4a718a1a052a48fc3b9159253aa3f0d2b11f72116c947479387223182341d5f50d85076e341807703b601c403e94e50602247a341c1db0a0a58942254533888a46a42d891aa888b16bc2d585a92359076e0ed813d021e045c2228021078911160ed8117021e11140ed813d021e045cb1283c503ba486c4004445827a077c1e243bfa67a465c1a292588547023c34141d7a13e468c9a881d7266d076e0a480df054608aca0684f5029204dc1d187dd03b60ddc21b83c52c4a03f2151c50b0a0a13d422284bb029204dc1c58431039e539406d82852c4a21ac05380af016a10dc2428533243622ac07e83bf0e0a0b0ca0683a1052f18f455087e10b7620fc43f82a305ea2a5c4a78297178d0a8e66b82a2877f0e2c21883d10f2650341d18b11057a311c1bd83bf2aa6055c39185bd0e6e070c4248afd166a2cf40128b368f270f441c583a10c7b29c442488d50f26070c3a390d7107e200c31e8c0108ca328c21e8c988c7b177c31e8f6694e32a4446b8a7103820bd460985df18bd267e623899f1899111625d814919ce5894242853308891816b1486051a0111160e780db01660e2ca7284450e0a01cc1fa8e211bf62a045b58ba105ea2eea222c1cf01b602d405994e50efa0f44053838b074201cc222884911aa2e945ce8b8715162e7a222c07311ae11145384793992e2fe46328793194129c66608c1118e21e4c66847e794e21f9c4248b1c8efb53943be4b1d966a2cf459596a494e32d545388b3916a6177c58e4e45856a40a2720d0011ebe0d6c7ba4333821603cc1994e3d8da61aa2680d3332652445c43c918e8307077c0e7840703060c8c455875e98db102c6238406911b34044464b4f937217945558b4f11b922360ef95eb039e13ac44688b295a72a045694b6f82ca2dba4bec41712fa036262fd69518da56c2600d6a5109215dc6008c5e9c2706c407e80b8969f15042a18b4e930f261c70947e9829a1c3c3f44e3b8e7a15da71cca35146e14f451e4cad913e32b2719d213010a41f2701c1ab2919287650e825104723e225b3c07316cd2a66108952487db0fb454c4bbd80f20c3c20d815697272e4c5de4d9d8d32367470143f587e60fd2715c0732bf138865bb8cbb90922df2622c5630ace15a465d445188a2311270fc2ef17f5386e8af824524f138167028c369c2f3f3411b91ca93f7041c4fd43b782a60eda557c419155e01847314987930e4512709c9cb14160bb44f84bd797ae0bcc61e4c7d98fa2282705c24504a23d2a6f8c2d316f5362e6c58a6302ea0d0c8234d8ba2ee0d0c91f4ce3864637c266ec085010e487a311c2370c4532f611c8eae97ab15746c54333811e0cca1edc3db238102860d580a08f5b1ae43d6452f812214ba078c1df01e10df638c837c86bf12ec1af46858b561a12311c6410c450dbe1c8836e836b00ac0da4ad7882632f2429c39b17a9213e429884e8f6b022c3da4ad3977e2ed42a08a82937326e456b8adf0a7a2b4a5d7cba7175e2f0a579caf32101321e646817902ee40220c7c8c5031d2c965c18a7b0a862df21facb251c162a621edc3e707b60fd464349b999ba150c29f8ce28bef17dc4dc4e0b87da2c92646d0e124ee05d48284a9d94fe) (ReplayFast.packedGroup 6 0x49ac400923b083a0c4c427c64124d920661648c4282e305c435694208fcf0a3493687e7248a49ac400923b083a0934064802b0c822f8c18992670f821ddc76b848924b5200693581491f5649b42d4846108c649449308ce709ea1214245828d0846498c92d904f24ce190486f80eb120a25823f3d26b08c249423cbc221171a1e5c3f2c5812bdd1ed604889aa8f131e241fb83f1161d1e2653383eb14d91df66e996388ebf1d3442247239aba4fc48794529985214a461a471984b20b0a385c8d30a2e283a383c10d2c051c0638c88508da706b449f46bf88023b9c50794870bd11aa67ed823723ad1a8645f843283d300d46a381e88d3f56a44a88d7e871f1c7c393870086f30de41c746898b1e162c902468383265644aa7463da5b61b8496e46259a820cc400f852e87eb2a0c1fa8a7f005226cc0e38625151238ec42387ef15122a1c0fd8a7a8c4b189457d8a848c4b00a431c8a9c8c3f196c07488e887eb2a0c1fa84cb29ca26ca302c6050e8e4e62302cb530e822d52277c4ef132101462e580508bff53944e994e513b227543a185ff13b61d34326947d139e18a44e481c905b227422ffd4e513aa273c4ec892f139501fe014807e8bfb055c1bd861e83d300d40f44321868e0c822f4c55f0321175600b801d00fd14be02980c08a5b06ac709447f88fe2eea0c1cb21030513e670b825104723e02275cf45213e116c84144c19fa24b2423092f8893f157c382447f90922e8a228c719210d108e2848eba816302c47d2925d08c24922206d121268e0d6c8cd43f589922a121f6cded22e10f861f0846317090f86999845920010f367f9934708b64c9a1e2ca450cd10f0e3208310878305cc83e4051858e01443f2420588460b1c028820485d3148c174438383a616221c0cc3b08150c062e4820c825f060409742df87723802157c3810d3e531a156c5b509820882151c5b50a650a5e224844700262fba14ac5f101c1075e12f8598839f177c35a41cd921a49b48d68343226501f620685a90b624c6203bcb6906961662038c395173500a6014868329ca075c03e813500520a5c03881cf022a01dc16483d1039a2f5414a84bb01ae0a8c18088b085471d7c0858061165a001c11c8e74852f075c03e94e5055e075c0388029022a01dc47a42958292075a0edc34725f1075e01496250d8506e6132950b0b31047e08f910c83530f0c70041839ffe08dc8f4411f86b24c6a070c5b11a6d036e1f980e0816b118492540b3871a0e6c63b40b181623e9c22e8fa08163118c22f924c815f265c61140a19d42111a014c1cf29ca00a406d8021014206c405780b101662284a318f0701ae22cc05a811f06461aa415f82c31a120a2a05ac0a1036200a406d8021016202bc4509463016a035c0db81d7052d03861f68b8e8143060ca7294c900fa01dc06d802100e22ae409a813f0052075c0e782c3057e56b4a53858f01c210646a087b5070a22cc38c872101ea1bfc12f8db315ce0282070d4c900fa036c0c182c3294e162c2c7858d2b5a073c07084bb057e00a4a728077004201c455c8135027e075c0309443065a06a4369952501f6283427981db15ce06e20d4c28b0f6a28345574183a9ca532403e807701b600840388ab9027e00a40fb8073052a1cbc877927922d60d541f0411f87020e142ea948481db246435f40db81b601dc0d481cf01da1d7c08f921b115606a406d81350832036403b81d71a4a12540c1881881db036c0eb80ed036e02bc06b80b5052f5394692848f18821d3c2ca859b0d4217e2076c1cf03ae00a406d807d023e06a44d580e10976105c0768269056e576433d817b054503b608f921b039e038406d81a913561c9c03e813f03ae0af4ad680ed090e0a5c28c847f09d622ca076c0db035226ac398871f0e5a04d40eb81cf01d90a5e0eb82030e4e1c7ca72807d026a04fc28c86fd111a0a5c5a78dab1e3e352c72642979e5236c46a58e52823f036c03e81a929ca04d471e40db852e00a424f8117021e036c08f81a903ae142427c84930e7e343214bc1a9052e043c08b8a8b07890a5e014849e852b0a54b1441a98352589403e95f5294e16340ec8b6f00ee01c40eb84d50f6e05ec20341b9a50e4ae495681b921dd076e0ed92b921de0d1c91b42958e162e620d4d5f509aa589403e81ad035606a40eb94e506022dbc45b8403080e2f6415e41db91ba076c2f185e519d6323c21c8ce483b72c7c555843910b22cc2076c17b0781029e6698e67181900a60a48029021e045c05380db83b20f12053c029021e045cb1283c503ba077c01082bd1001028688092c525f2490497580ed088500a6a7280a1039e21ac0eb8029014e293c39140a7874610640e781372c4a1c1a050c1cf01b621aca7281d7005204dc05081d907160e84a6581ef01be0a14b1282bf014e02bc05a83c509761c1c07383cd01fa076c521859916d219a414b83590885076e506817b0ab21bc434440db805204dc1c581d7039e036c142962501661c1c0ed829507ea166214ac4512869076e181859916d201cc1c188a2805304dc05081d7039e076c15b82852c4a1c1c01480c3080e0e941818b6900660a52014c1cf0142076c09b82852c4a1c1c06d80b1056e21ac0eb86dd07fa1564156852d2b5600a4a7280c306062da457782df0e4616cc2d48175262514b636e82850186)))) (q (q (ReplayFast.packedGroup 6 0x116c894481d9ebe3e9c19090008fe31664334835916d11f662d88c0a8e0f010c0b746df805232422cbc01d002e01fa274c70b19cd0f0e01083c2827316d409c43cf8b664f3217dc59709d1048e091870685ab0b5417d416582ca0f3a318c05b1be107260e4802914f117b607b8d1889d3163c27445eb856a2f8a0c7c0210396063a2e9c2c301b50f8650394e505761d3437e868b040d0f361f083cc88b3174c94884591f75174e22b84631f6114963c48b3f162e0fa453b451f990e323482e817321d912d60e588f089633d7c22e8f5686e30d6c98c428f8c620a3c25a83710c9e16721b8c64f0c6212c414784b50bae174c9de843b2cfe50ec9af89f3059e2f9c292889302421a6428f882f104e177c3ec87ef10760dc4ac083410fe228e2292d67f28764d7c4f982cf1b39139e8b5845722c50d7e0e5835e818b1a24a53402380463d8c062913089cb0acc47640c5818a22aa011d01510d644cc01190bf05660314476910e89a3128cb0b41dd809a03360398926818b405401488b11ec6216c89280c5223a44c401190bf0b5e22dc15240c5a2660314244912c818b44c44588f63004642fc122913110b6449431f88b11ec6008c85f82b3006a010c1108457171a1e543ce8799223217c42f685eb0f42207c3bb881d278a0164867861103ba024c36f802701ce16142c084f5224e258c27284e7092e150429e852509a2542c05180c5019a431c0058ad70419216e44788b11ec6008c85f9133116608843ca87ff056644c42d7885a916700a445b4139810e08844598138916f22c47b18023217e44c411582330c36431a459c5ef056607a42a082ac9163405489891330c8216a4064802b00e6302c88e848508c64492129c5b304a522ae230910e911f121488e486ba262008c12290be8047223c892802310d6134caee9118911f5404011486b80e644c422b8453224a443c245848509ea44cc80a912d223a345c8934023a26621ac12e90f300523244898802308ae446409a920910f60b3a011c04110d6097489288a3226200a4648888f21e601d486381d91b7604d40a28023221e114c88c9209095627cc0858363110a38040004023828a21ac014913100823244892888f17ce228c24b85a900ea01cc0ec848b090a13d480a912d11e244740b3943b2cfe4d7c71a8023113d228e01484da911f00a4446d52509b521ae8988d292232114c435910e91130e6c5bf486b8b82529a42dc5ef010e07a415684770916150489648518326241c4918c0290370f6440d484f97ae286240dcbc905e6282240cce3f2345200682c817521d11f9e5bb899b19751f060c883f48bf7593469a4119823217ea3dfc5431a8919ce33984b88f7736e4a5f47b9957a37e44dd467b805216722cfc59f027a19ea38ac0291692106c2ce8141027e001c10082648dcb105c20d8beb13ea2f92356c6e524fa49dc370927a8d4f261ca7291508cdb313ca728a128aab292c12f85550321194e4a78c27072a30f21f7c5a507c7086434e43db806e369a1eac3db07c630f45c183d5185d0f8e36e8d5f07c60fbc61444f1a79a021cae343c990f6559a1e0c3c122190de6136837887872214a1a4369995a24821b3cadb14ad0bf662c8888849b2d5c127824d1f990b3e9af8bed17cd037655880dd070d03660b983f481070d4c221400181b24984935800108c63eaa000c0290002020c93580d924c2117422b925124aa206c470423d8052285a0d7c5b500e608f432940d9a4d6020c8db800122ba08b406c9251090a49b4827925b0c82253206cc083000211842298fab24aa206c6944083a4d6213c93680d90106496c2f7800122ba49ac1228b8d209d020e041848524c2033c82740d98002457493582450b5e01cc928864b0f324f149e6845324b64954935845d1bc64982041d26b0106494422981af24a9020e935926d01b23eac02b82010002457472f8e5b008601fc12d923b209e190412285af00e600d476582fd0f2e2e343ce87990d5a1a9c2f585ed0eee1efc38a809f07861ee404182d0835f03647d580570bae113206cd26b01b2496c936800122ba49ac0398ced035e1e620b7c05700fd0366230846324a2121493040018002036414682b724da413c8f885f102de3eac01580c92bbe1de44338cc924d505be00080d924da0adc8f885f1209e200491d926b041233248db885d09ae4e5c6f340d9a09e339c928926b01b211847d540d9a4d6339c9288001100248ec72e8c8b282209642c5858d24da46dc10491f108ba13c4229926124aa585cb1d952509460364336830e800300049228801247605bc0398079083a2ddc1a590df2c1249ac93686411746564ca87965282df00049228801247601cc20e8b770696437ca7b926b24da16343208ba3140e2bec1e48d5e8003413c00087e71f5649140679261100248ec20e926b00820a340b7925108a6495402c813f21be051440c417185922a6a0b7d26b090a122c936925b24ce16a432085ef010e4f3442e88650ffe1ddc0048d7124c6140486f4001a4d6200491d824f0fce3eac935828d248a200491d8e5f1cb60004435825910a246dc3dd87c10f8617243d0877710b6219c105820d059a0b3c1b3836924da16a43208cc90006179c2f6816f02e121ae3f38fab281a4944935804100fe0164229925480030a34922800b0002027c3b887bd10a3) (q (ReplayFast.packedGroup 6 0x3e487a80292206115c87b850b0a0a283401190ff0dc221ec35840f9a20203e422e90fa81f300a46ca8f5501f23244857910101f236547aa910300e6190412284530c9643dc3cc85d709a24f141e790f881f343046ca8f5522064404320845321ee03e485781af21f2117487d828389465772138d3970f4232f207cd103218203e486582c72202205c87c845321ee117413884a321f503e60038d951eaa4304880845321ee34a412e804100b21724881864100e6074c2d98421004209c4a92845d21f604d40a284a30956482433590f902160ccc01385ef079e03e4869885d1c3243f2138cd951eaa440422995dd21ed08b611d859c840b215c4f5414b80ea052a101c2750da907fe014952e835b09f413d8cd4834b09d41e381ab05f9062603a807b110904063558022818b05d4002400782022d24014841b17ce10644f980070e4e1cc438f81ad0e5a4d7c34b943b0d8607242858e150dfa249435880c5029a227a080c505000f00a40c480070836105caeb87310e3e04043268203092614ec24784bb061e0adc20c89f303fe0694229813f0da650ec0e48571107e20a434c967e836b1a5c359400783fe001c10087310e3e106c1308029036907fe0a48101040607fc2308d3083ff080c20d84170312001c100810108320e8c13187310e3e193414182b7035a19042308d0f18a2331a0c4c1891692106c20c81b700e604041018e1d1aa639e401b86411ad106d6326859c834b001c100841b04ca08ec142859c83130404101814903121184682418982921cc438f81010c9a001c16385c9040616b421084170832106c1428be70dca27cc18b818919e634c46838db5276106260808461040505de1ee8a248203080c0bb8e311ae6106c20b95d71dc601cc398871f1e4a19342d981010dba38d424b802927e5040608084171d16097c10181771c623c942d9841b082e575c7718d73010e01cc0b683da82ef1c541348007058e01cc0808417034a06b420d82bf03122d945b183f507ae3a2a08fc07500f6009a080c203000e080420d8d73023e346c729810102ee37942cf814104c239d419b86a682ef00dc00394f91e4a0adc2d98e3119c236243d84101823e346c7298d730406108400387310e3e106420d81771bca193479281ff020256dc15b825d005238c469589f317ce0c640da41ff8832106c73a81b780520b3a0bbcf29023e346c72980070402106c0f0822d068a050413086a6823f080c08f8de51b6201cc0bb8f291af2394c1a1822282ef080c08f8de51b6201cc616411f840635cc01b8073000e105c08f82b71e4a38c42d98ce10f624e5c3bb885d2b521e146bf411f80e61064080899b1ce9040639384170e6206dc38f872d2292100cb0c864d177903a601494be818b105c1c7825f1d0d02764599103202605e48954051829203147ed907d019241f402892c702e603fc7ed809d262e09442ff88c306b20cfc08f9379249e53146d188d311b9027602892c7262e08ac12b825d23ae3f6c039804d0b92031407f809d01d20b1410587a720fa0f044ab40e98202484c04e825d018a095c8eb80730456014407f92c7078241f47ed802d262e172402681d315de118c98680030ede1e84aaa836102ee4c2421280870ea203a4075860d249d05de0498601090e128ca4486831311040604e825d1fb6031498b825723ae17240268073045601449638269058e33f465287a5122a1ebc3e29309090e4c540bb810120f9027612e8fdb019241f2028c0c5013a0adc83e805102da05d498a81ff0df6102a0ffc09d1d6a3f6c83e80c900e60adc028816d263600a44ef834711de493a04ec09d02923f6a04ec073013a475c12b80670e3a2bba04ed07d1c660804015806724260324354405180a209747ed825723ae01cc98b809d263641f40648101056e0fd40ff801512ae1e9c67d82c505060a1c1ff904c813b41f4028802900e609747ed825723ae08ac98b80c902020adc4ef83f5114e02740439309286227b41ff867d13dd027601585c9009a074c04e876f0f421d4467d955501ce0b141b08319123e493a080c02b019201cc9098e3319fa479404e405180a203160a0910c80a30524028924f01d241f401980c5056e07e40fb858d26f200541448347074a0c8408087c6818b3f6c028924f01d241f40199317242638cc03980c9013a1dbc3b887a10f7a33f48eb80c5058a0a7c57740c5a62e484c3d08cfd23ae4e5c064825100e600cc13883110b0e509c48a865f009e378c9814051a0fa01448a481f9198a484c719807311c1014683e803304064c5c0ec828d056e484c71988e1008234bc0628d290b1e475c0998143260617b42e4823902160814028805501ce509c046802691c300cc98b8fdb019202743b787a119fa475c9bf8aee9187299c5a089ca8ecb583408143819c060e02354d1d70d520134163806f0eca4e5c3d082710b0257b245fc5c727a922de15a85ef010e21544a88d70916722cc0bb8173214122ce839817525e522c632088ab8192302a447c88f02ee05d4838488f96e64bc2435c17321421b8c851485b892a124c2698ac48ca32ff459f82ef1479066e0cd8651136a0bb44d8419b957629b44dd8abf03362aa2328c3050ca1155e37185b11239038642d858501c112c66ed85571bb6118c258485b8b621a1ca3a9414905f034c52f4827a22a) (ReplayFast.packedGroup 6 0x9be01b85b108661fe441b85450ffa1e7c3f98753272e138c76f826f279e164c1a28e891c9e4f8c33883a504e638b229cc28308e6026c01b85b108661ff43cf8f510ff220dc2a287f30ea614e4137c66b090e3b0c6f0845504de349c36f8e0c8a7300dc2d884330ff220dc2a284e309e63b7a04dc53909ea14e404d84730506159c76d84e1104220d42a2848b1dbd159e242853981363fc474c409b850611cc2d885690bde3a4440887ff0ef21e7c42e853901363744159895904420c24307409b850611cc2b48e91101a20dc2a285391d4a11b42b2856302f6156c2a68cdf159e32fc37184d309aa3a0c66d809b14a22ed415b948b2ce514e624585691d22203441b8545104613842d88f050a7237842808dad006622dc7448ce70ad23a443ff885d10221ecc2f7828d056e30943078e2d05ee1f1229cc5691d2220443cf8f510a0236b2137c5690ace09ba04dc6090136295a239c5391d62121477480870a723ac414185690aca11cc4068823106e138478685011b6e197c2458f1a8a730a0c2db85391d9e19ac2718ee88cd7128c6224539806e0a0c2db85391e1a389c270453988aa34cc29c84f31e3514e614185650ac614e43fc88370a8e05d47b84663856633b2186c13f0619197e2b285631c0d18963fc81751f2918362b28563118e14e2271ce11101257da1e7c90b16720bbc5fb428385063cc214ec02b00e6370a141cf2b053a15a46c082831a72118475b848509ea3bb478884231d22382401142839e5616a4271829d0ad201cc320860d1d6e0f3c1418eec879f3a449c683ce8c1b0a742b4848511fa3bb2271c29d0aca159c2b18ed31e56114c75b84850a0a143427a8eed1b023c840118f1102ea138c41985468aaf02342ab45fd8d8231fa2fccbbf19522e9a2f6cffd08b64cba2dec029057601ec03a8234801f003c2244177937605dc505459f8cfa4ae22c1c079273a0c3a194c3290b06008c2c3c3430001160e1a288fa8b03032444d41bf87ea07040df89e28ae316f49b485fe8adb36143084007800e28c22abc0070f6913e6003866a89b3001c31244d1800e17f21bcc00706f104be003812e8353001c0d442df800e0b7a23bc00718f905ae003816a80bf001c02f40f3800e03ca237c0070bf10df6003837c854f001c1534131800e04c222cc0071355003e003800e8837001c3314419800e160a20bc0070ad90f6e00384d8878f001c23743c1800e38a2096c007025909b6003826c81eb001c07a4055800e01520abc00702ad042e003810a871f11645854341827e099a19ac54303862a949f78d5886670cdc1a790da86430cdc1a790d486330d4401142fd800e19ac14542f193ae27542668b52859f00a418742a988f24f0a149c305060e27bca728bc2851319a41498598849f5b0c3364239802a007c00c420f802a083a0d2c3fb034908de12b81f103de080a11ac0070396269a107c01f19d10066457801881db12fc55680ec83a3150c0e841f9a9063d7a0c1c04304790426aeb8b0c81cb00a44c3409f813e05241158ae5281a001c04f8ae50082039411595ad294e50442c7807f00a6042494392b9027e26ac87785ed1a9648da084c00701ca027c11a91d523d604fc4d590c50bda352c8da40e58472093c115809f1a5239440a491bb08a650348dc409f84561f7403982fd059e00dc11b809f047204240c18641282a56e43f98d691f0a03947bd82b72c1253140fc94311e9a1df466283a506423df2084c09f04720bf42d68237059e00dc03987dd045613e40c18641282a56e43fe87f90fee3e143bc8869278a0a24308877d0dce521c50e8f4d0552121c7c3409f846e0b3c17e87dd0632505c27c8f8b006e01cc11594150fe61ff43d087870ef2027c3be94872b563d7ca2c80171ae2000c005800d05de0c240848d7d067e16047d3820f06c2583a04fd4150fee4f143fc88690ffa1de43f987a1006e01cc115855701c23a0442a83411ebe0c2417885811f4e4ff404f858f00164dec1b0820e86331f7411b8f8b059e0bf41158183282a1fcc9cb80e519c23e6415b9609298a07e40fb858d198a00549c7881c846f0bf4167803700e61f741158251019208dc199877d298a0c6415b91e923623c9ca0a431984a208dc0648319218a01cc27c817323d21f4ca0a433384a208dc3ee82fd059e032418c90c500e60ccc27c91e901c30d6437180e0866700dc8f494150fe61ff407287792bbe3b5c8d891dd056e50c41d283b9064246d218cc03700e608aca43960923d21df4a0a87fd0fee1de49e295df00063b5c8d891dd056e13e474081790c8a287424391e085fb1f7411582fd04a208dca0691d485fb1f7411582fd047250347c142fd8fba08aca068fd8859f50647a3941904723ce2144c6e310aa18442c285e10d010a1e12b868903f906be0a094f925060a1c15b9079258210740d78fd501be03241449249066a282a144d48729f201142df81d90cce35dc0d69370850f4a0ca43822b241e245483c930d050e3f540648c0923a64c2c22d950b25f90a1e772930b0412474a142c02917cd06b645e8217035906bea4383d1004209743278915250610740d78b61249106be772948704ba53e402285bf0cce35dc0d6937081f344040d790fb220619042d4807301f243d4242848b21f2402c2f793cd010e21743ff847709ea3bea0d7c4bb0c9e))) (q (ReplayFast.packedGroup 6 0x8ac0b7809e859743bc87490f12012033c28584f5004643ac32c84270b52191c28290ed0bd610bc37090e110ba219c431879f10d2088434090ad0bb6339c15b8c8921910b06877846321d10a4e01482cb08fe01cc1498af500e62bdc1608aec852711fc039848105260c144f3807305830b04497913e88ff01cc5d2807313c62e840e38ae908fe12ec2f2872f2d4a2e72149c07305262e9a240c07322260c145d2447f8c9e2112239c4c921ad11c623882df1aa111c67b595851e9507e670581f888df14f459b444592aa0f865c883e0879f0f3c4c189d48883191c32290a4885f01cc4ae43ff80e616021eec02905e1065e0cb8098877f0adc16d43b985be42e41a991a687534084806834320910e9602984b8870f1eb466a437f8b6a25a4370877a86fb16c4455437b80aa368a1b5c79b0b0a4f02017c02f08810c9e97092e725be0be48ba43198a1614149aa42f980720be2186c9050ede36fa17fc9410f7e295429f8a5a85f325a43ce94050f2a207c1ad869b204e15049d942e7894e14ba16fc34f06310ae66f1849284ff32c41798a58840f134c24a41df919a1a3a0ddcdf92d4506ce58383051c3d05de1e881b30302331c184830702ed06ce42282b90b3906365f38275144d0606436818114da0f74593418187d229aa02ac0290cce1bec285849304fe06cc37b86f303be01542df8181040e136a02ac055002e327437d850b092609fc0d98667100a1bdc379812705be068c25389f9037606340a08149009106ee1bf81ba85bf04c422c804884ff142c3e441b3805209fa02ac68d03be199c37986f70df6142c249827f0302125402a888109b5015633388050df613dc32a850b0926077c37986f704fe060456281b3092a044c1bd805509b608ec0a2940109b1015637d850b09261bdc13f81df0de62324240811306f6199c402818103661254191802709b608ec0a2805484ff142c37d84950926199c9b88aad065e1a0c1fe83b9003e4ebc089827f094e134c2c1427f8926007c9d784830b2a0df2112c801254506ce37b86f303be06cc1bf846f1aa90636a148386830b06cc1124181917611ec464416b973a2e845d289e3114a2e8a032c06505cd055ea259449156e16f204dc09b2b4504be04d9514825b026c3b141138dee1bcc0ab40ed82820d02032c55f03962f54076802900ca53e42df8d6105d6062c1ff82570356056ca7183e1061d01962af811505d605240e5818b02b606ac07681910de61bdc1d09557075200a415d868b0a16012425a81130cee05ac032837c8227142c9d7817a81db283c076410d81e2314a076c02901da0be418740ed825e0b9c2af8185030203b431582eb021a044c4b28c49042650c4096818e8303072c2af812f05ce1004068842f0032056452440ed830a0b7c2af812f05ce00a415d87051d0a0f440c0948b05ba4e7410981b1016e15ac484825909b654bc8ce80ed0fcd0606173812f0abe0614382943105d604b60c0810d02260a6c096849319ce099a0c2c1cb0abe00a415d815d17020ffc13f8185031a4d8c45442eb8396062caab81ab0b7a514216fc55f05ce515c47941858da23632097c55f061a0bfc1ff8401030a04bc74281cb031606ac9ce94310921061618682f905fe0ffc20082eb025e0b9c014855f1d0a072c25d83d1071608ac0b6818b03561a8c9ce821128620b7c5139325088a0612186c02905f20bfc200830e840b081426584cd17750bfe09785e885d70bac17cc74d14fa1932175c49f07fe157c7428a0f09d20b9c12b8029092650c44c7418580e611fc3208cc3121a0efc0f491ac825f127c0c2855f1d0a283c014810d022604bc14d8955061d0b9e35f8029059721143af8acc858327a41828af0850700a44f4426fa12a190484b424980e621da11fc4ab0831026e802854d047e026c2698c44847f00a404d823f08f2136a11fc23f0862124a04dc23f01360dac17f84610619026e137823f006e15942b182e701360be4312886e8137026c12484fb05810926137823f1b8a208c3fc941505cd08fe124823e84e71ffc42e8cc88493142c04d423f9d563ac41398ea504de026c2b28563047e20dc2a381750a1e366a11fc26f0f3608fc6e886630492344a11fc26f0ad220347488e9910c616a41398ea5013616fc03986412796184471186e71d060adc645823f1a25092611082491cd108fe193845b1d26378c6ff804d047e00ac3b580c900dd09ce758826f0ad20a0c74c8e910bde1ffc42e82728507121c193427399923aaa137c09b04de34fc13985171ab509ce1378d3f059611846ba426f9af609bc6ad803b013621bc3f9881f1b8a13dc6b6426f813613fc6b68dc51042202c1378d6508e235ea137c48505d5026e04d826f04e60a0c2458d6e8507026c6bd827304de0a0c6b584851ac90b2e09f8cf484e7026c6ad828304e6026c6bd8d6f1d7e0b2c01d8ec885970a0c2db809b1af635bc350854484e709bc04d8283090e35ec6ad8d6508e220343ff88230fe64edc69f84e109fa35b2137c2eb01370a0c04d82e704de0b0413982f90dc2183427a832684e7026c14182e704de13cc160426f84de0c9c13982cb1d7e122417c42738ad23d94748426f806e3d0204dc28308e616c404d80371e8210cc27187f9106e15141378edb090e3c12137c09b050611cc2d884e30a7209bc24384fd1b41) (q (ReplayFast.packedGroup 6 0xe841f743f180e653fa157c127055d06a649889fa833f067c0d443ab88125644569432386760d4c855429b858245ac1ad92b8843f008c0008339065107d617f84cd0231066615d84bb2a5e11e40cc84350919066623c8b71075637dc21b848c825f07d45ae819914ea2cf431483f1025d07d659e861316da066453a8b3d03ea2cc41eb812e83eb0a4c36883fd17a5078e48b868b180d0666149863d167a53944ec806511f206cc2ad812f022253b489c412f8c9e2d54a7289d90e96560441d8813107e20a4265884907160a4c0d981c509a62d1c0558b4d0e1a18cc21e8b230332476c250846d0e261c4428d84dd0c56281c67c959316ba4dbca63812f043e2cc4a4b827503c60c8c1928923129e0a6c53a854b16a254cc21b81f51d8d18f60148a408c532d6459e830b0c2700a44ec4403880a0194201460986a60d4485e45e7943e132451045d3933a133c05740b3899632ba057c0af0165172e2e5969f2d26253a2e5cbdb17960e445fd40b398ca30e41c88cb4815f02cc05744e1939a2c9c1858b2e89ab18ac4aa8d1c895300a45e644a587a2174a24fc2bd052511de23d84b8821702e4013810b273511d606d840b0015042e048810a874b00a451f436f971621245c3416b805228fc0148a2702d60dbc17d416b80520e2c0b5436f80520a4c51383a100e60c04193838b00ca0fd40df82050aee20fc423887f0fde57045c38ba30bbe18b20b5c32700e619f40b5892f13ce0c2c5d8416b93c6071c0b5432780e62302186c36f107d0c063a2874117450bee0398bae84e71ce48a986ea839f19f40e7418f81fe14ec0ba87c0813b12ec563400b8292143407c84f50a0a142c00586390c9e030c039809d135a063c355835325ee4bac35b92f0831f00cc03992f525de05d4075830d090a4b7204ec50b0a1a1414005864f00e6064407c870509ea027497a92ef20ea03ac019817515be0c34242863c813b1434005864f01861d6c07c400b8a1a002c014850b0a0a13d426d952f01f24b9c83585f725ca49d496f92e10dc216c41a9861280170c9c245800b25e2002c193848b05f612141d284d509a6125c010809d0dbe4bdc83892d92a4a3a44039830f10220afc3bc847701f2375c24f409d808601fc11586088017010c193848b05f612141d2818f092e1294005809d004201cc16183f502ea03e428b8501141a059c569409d864e121424584d305f60e9426a8043092e1294005843520e6063c01080730c820b0c5dd83f5061e14fc9e19525176e175c36b400b80860bec1938485074a01fc11584d509a6122c25d84970dbe2ffca92809d0b5209cc8289069206217bc32085c91992217442f8be70f421ffc3ab84750bce002c1c88300813b010c0c7802128760c3c15f8be708ee02743dc92d526bd09ce19384d500860bec24283a517fe1b7ca928497091612940c784d3004209cc93991c50c820824901847701f205d47914273892e09ca252d2f320de4b5c139c5ef04e63a4217dc327092e008425484a50c522c1421a88bb0916195c17d93d909c21b7c2e580bd0c4a4bcc83792cf25ae47242d485c70bde3a440e994f28b97195c58292f720e24b6496891cb0bde3a440e985cb0ec21e442d8850b25f1189608c85df1371182697b907125b24bc409c917889c30b0c03c43278a160c9c5ff850d16be592c27084790a1a03e427a8505141a010c2e0864f0dbe07f41158ee102324bc497a91c925d20d4c3558608864f193c28584f50a1a03e45af848909fa08ac19380730586188601482048c1f16d43cb460d81f2298c1a78c8c8c1319642e486848bd355c469d42b1856239121d2c0590749164e5b8896a8b0703ac0414581824e588a2b5c0212b4208d22b4c1c90b422aea2b3c34d0696008a2b2c22b0525158e21b80488abf0aa426d45478b4237a22a2c03d1b99150601d80390f5514e610887ad0d721a740f893ac8a3f315c4a48c2b1296188227ec2c3052510be1ad82df085d13eeaea896889d31e7c8e34185830a027a17cd05d20b6418c17c901c86af0d541ab8022882b10542bb44b3806600b479e4123aace12ca07ec777280a05d43b24017802e03f40918885080d104e02082c2881f104c207841118b504460d5811089c71d546ef44e18186592c32785050a3e138495392a51266190456e850b0e091386327850b141a1ab456e84c915b1030e061850b085d030e33a8485091610bc27a80c2893f00cc6df40c38582030c82d92af255625ec94c807312ed030e16080eb01864acc830929f00e6120601981750619030e16080c313ca21e424040c385823fb42d8849f2562417494d86410066302c0618c911b0646f224fc5b10cb21b8424f90572742209469e449f8dc216c4075803302ea1a7c48d8ce7093e241493982b723ed127e3b7885d1b7e1f3c320929c89030b0407589e522d24074467916500660c32217c2c109164ad495d848520c64ae4950803302ea17bc0398dbf0ef2219c66442cb8e0e027a160d009085e0b0416590e8885f438c8779009058243a4230842f1ea511fe01482ba858311fc87184bb05810f8e01482bb0b1616541f1447f88ba43ba217c2cb21c643bc22990e500b210bc2518448885f0b2c87190ef21e200dc32080732b72439a165d0ef21e2121424590e721da17bc664885d0ffe002427a90ea85830b047a980430596) (ReplayFast.packedGroup 6 0x1b7cb258a0d075f097c10183ae8ba741642e08047010a47e41129389056e193c0c896712c5e2a8a0c3d059254e1de4433877510d24a9495485ab0b82011c2e9929709124a8c370818723f233242c286872ce20adc9c445d38ef2219c95285ef199115ae2d4802b00e622c218cd1ab063246222b3d12b219a430c13891288593101c16442a5854a2f944d782a51905154e2ad8541822a0baa172c2e522d90cde1a7833721b907d613a86da833306640fa452f8dce2b02295c6cf1331147ea1d935f111659fa263c5d3297d12060e281c1138111762a090b0888329b417789ba87f33d5c1a18fa0878f23ac7c843ad81d612021c3cc350f2632aa1b1c07311b5044e0898406846b045411a85bd03de0122164c25f0015049608a81cb024a238c03d82c8864b00a46f540058f0e001218cc45323250bc60a284f9023d0b4e1698be11f4d0b4e22a846124a50a46097829116b62d4c59d8b13125e2d2a148c06500520bc40978b53162629cc59d825b87d24b520f2c2d30c9e559c19180291fa6096c12c83ad052207945f3422f845e0b4cab3864f059d0b4e32782d2837706ec3dc42d380e208bc16741e59fa60d3c18c407180e23f4c395848f0aae3102038c0291fa608bc03886df148d01c60398fd3027e0b4c0a483ad05220d3c11782c5064608ac0148af303ca2d143ca93970f8a0814a86899300e2131c409883b181e36ba038cb8900e22eb2117c22f06473f4c0a483ad027e0b4c1928291069e0c8a192cfd3008200a47e98145078e01fc495864f0b3a559c3f1862f0a550c8e014864f17990c6609f82d392de0fe44b7910708ae442a0ddc1bb1e390a969b58beb05e628aa117cfd302920eb416982cd054a08bc8c542d39fa60524130848f054a0af42ab956704f20b4c2958458859b141c24a42a5892a0a94283918a854b3f4c014848f0aae01ec0a281490cea48f415283e30532504c1f782bd057e11ec36f852f15a10a967e9864f029206dc1d6422f80520aec7e9804100ea123c2ab802701ce125432781f10dbe04fc14695670f5a080c241819d0aa654bc4b7835301062454627851f154505ce2cd8325051505c632080730409000609f8145029200048d686df008208bc152817128023cdc67c82b704ea014c97d82c904bd05c60a48001235a1b7c152959326de4aec03082a502e214ec1918149000246b436f959326de010409f822f257604d401491ed00ea52fc2e5899d072e0b1c1798543246208a415b856a82e3052400091ad0dbe0a94ac9936f0c9e12ec0338041027e008c95d814500524d5c8f693550a0a4c6c229933500b208f446580ad0c9a52fc2e5899d072e1cdc0e382cd05e640f406a83d10ace05cc0b842a5800246b436f8041029204fc011822f25760514014935723da0764152859d00ea2f9c1a592fb056e42a491882c706324d54282931b08ba00a4039934909b6125c243808926790c6629d817511e22a3c0dd8a92854b00048d686df2a4a00a426d81ff269108be014807326ae08bc10285df147d08be95d80732b264dbc4cd4105aa1a09dc1c34001887a041427a934f21520004021807f0456143418c802302ea569c16f8149257504160f0831d263642a409f814900464aec0828d8f0f3a1fecafb41058292090495d4001827e008c02b91ed00b24cd48548149257608bc16f8001054a05d421e95a70881000695d82df045e008c0f0831d2636363c0828795269e1e8445c836106c6064c000444189ea4d3a152d355091612249a4843d054a4cf221ec5b50e110ba62e0837520be34bc7a38efd206e011c9c4828d281a08ac285850509ea1434853909f213a404401690a50b621b842f99071056e410416382e91afe423c43384850f864254069844106210dd628584f5214e1414286909d06ea427c80886590b82011c9c4828d214a1adc44c844110e6425440f84851a7a423a1c6c38d14710dd61a9850d20210a1e1438013193508161028bba86533d7c0649010840b2e8c5e08889040a0dd41fa853f06510dd60328bc30a7a0ca65db82cf02d600a41948bb110f6157ca57928d087a2eaa194c4bb295e2bca102c02916fe0814654837507d601945e143239d0a255210fc329043e0d44191403d807a36ca32bc97114dd195608a88e284e317c4664827110b910de03284c5194e195c05e83d1005204540e58c370cc6318c1d08b3905260fec64086550a76062ca9f81ab16722b6c1e78caf291a353421b885a8cc730dc65986630cbe3202331c78b1961197e0ae86c28caf156c32b81150396062ca9f82eb02ba51443c08b392b5a32c42f28c37073a348232bc115186e156c1758b3919620e742f292b900ca0c7a32accb30d9232c418f890f285e1794448887f2b2a327a1ecd6ad07b1171e2e385c923b1194eab6945b0ae5076e0ed924106b200020edc33f03b5191ea0682c28c6755049b743d998720f6461546298052213a1cbc653072e0e341cd8c788c27128c24940d9856a03621f3c74b18d10dd61f483e707e90b9e169841885630ac41ba41e38042078a10ec6d91315035e06b82e68297004c10e4125824a052a129c03704a50fbe48183ee807b159c391402f807a00ba0cfc1ab033d0f8e1d083e28aab0f442aa454b95d62ee228dc0ff1b1513761f5881a891b0a8434f44358042338a204cdc904cd094e150825287df))))) (q (q (q (ReplayFast.packedGroup 6 0x25c24592c4812f3f340028431090e4b6414e84971bb9008609f838b049a04fc2868599005241c409f8fcd019217fc43d859c800b00142f4864f05863b8410240058c9e00a4971802100163f3400292791dc2034c50a8a3907362972010c51d0be601cc3278ee1040a0afc039864f1dc2081428e825903e20104002927925c600a40109071091e1cac04b80cf012633541c68a20800b41c4002813d0107143428e4005800a4be4754851d25c6001497c8ea91f9a032c07c80290c9e3b84288888f03222702002c0f900664bdc0148675010600b400292eb258a002ca068ce70c9e3f347708b01012e0a3460581db25b24f8c2448237111e06444a1400581f24edc3fe879f062a0a3441c9179070e001493c825d1a9649043278ee1050e027c1484097a5c600a404b43878862147218ac4310a3a03e40029279229245e42f48c2c820700140a49278800b03e400592c5276e1ff41a9810325e241c40ba800482070c5407c810320e10c5609f80f925ee01cc00592c5276e1fcc3ff9071006e00a424392d91d2256e424b8560820700a49718353012f3b84067864f142900b60168fcd029249e40168fcd0016160c96240838b624bda016c31501d64b140419279276e1fcc3fe876d0f0e00b403384270cea110c08181db050e472c0e9804d0ea2025c037851d0b3208ac14b9071010e128c96c4097812e41c218ad2f702cb19d4673828d0a0a283497886e102ca121483883ad25b1059601492e30c9e3b8441740c18c9e134c9b6807b00ea03eca7282bb026a0514060826105860af4318839305e1030632782af090e14ec2699593140e12ec07d94e50c721b7cb2285070182083c27c82bf07a2101c0b28851040e390c3268737062a32a41278be906bb0d746098c052d7a27fa1aec27f05e619f41ae8547137d0c562b488d911ae15d45d98c9919460b645fd4207872e2674a5f85cb0e7a0bcc11488d9070e54cc1a981548183564c36f85d92c8a07c4a72813f0c9e12ec07d82bb004e0304315947d05ba1eb413a820704d20adc2d2825f09b20e5c4ce94bf083e13b4228842b062a20ec41e87db10ea0ec41ca85fd190a50bc6144395872a0d4c9134395929e0e5460e40c1a9ca04fc07d80c101e60584203825f007a1eec68142af8c9e134cac98a0701f6539415d84930aae009c15786df03e217641989401057e03041c9c161080d0cc624994e50576216c2779412855f193c26994e504c20af431883c110b5081e16e8275056e097c68140f781ee116207dc0fb00ea539415d807b118a1b0a07dc0fb03960454a7280730baa0abc103832b022a049ca7285d5055e156c3c093e30c66186c28c42af81f60184a638759055d081e906872e81f7156c32780fb29ca175449581150186134c14981cb022a483446994e90926120c2c6859b294e0cc4826821e81f753942ea892b0396045415d82070ab6106c32780c309a603ea103c0730a1619d4a7284f7129e081c4ef8b7d16f2132c6f742078ab61b0c5ea80bd0926081c1c9435986b24ae2092c293191617042c586df2b264dbc5038ccf00e6266c2e18df3024a2bec20584f30a810496a2a812501b6340a2e1c6df2b264dbc0398c8b133617043278a07199e170ca2a812501b61a1468145c3827e539415d8403031245fc2e1468589a64f5a340c0c3014517ce694822e8b57203cae5457d8082285a143c257050d09c61169079201e142c83c90990afa409484a85ab01463d0c340850509ea424c84885f3093a41ac82c8ce71dfa425c15b903304e240fa2bed099212a425c112822d201e25a483c835b0f3621a43cc93c51386422c24490930dc213ec2be85850bbe0dfa340c0ff1bb200b40518f428c3318649d84677822a371a1b9c3730cdb47fc23088ac82c3058422c45e78bce132c2668c708b732864509853d1421048e24882bd02465472217c42f058110f62dc843c8cd734b48904663933e0af413d8d62821b045c0864381856e0e02317d40d0475188e9c590848bc70fec9fd45d3805200f45f3451580523a3226cc40704be03e21e3cfbd1f5e0f1c79d40958e660252263c8271eb912f62f789731dad0c063a4830117490bae2ef85e3025d0b8e320829084df1ddc124422d8a1a0412112c1051b3e3dcc11582cb02090826014888682e705cc6a48330835f045c07841879a520a7c11641058c9e041443d822e820b04148c08029030e125424782bd2bae311c9248be70686336428a9108820b061c1128915261a4c2c0148be7035e4b0415b9079241e041494182091faa032451c839b26bd041612e82571faa04148e941af80522f9c0d7910906b20b3498741af835e050494141af869a0d2c98781af22110896117829f013e0892104c18709ae0adc8e9930d261641e4104920e844b245414841d98052289a0c3d30d2616193c0b841058192188a051c64f0b82011c6738b5f0052155c36f85050a1a18bc69781d9294e047c0a282eb0146061ca2e869d020a0a64094847b09b1061e26394bf015e0c2c13789110cc605d411440a38dbe14142e0850d0c5e34bc16080a3013a0b8c0dd84bd0cd605d4817903b04e24182051c5c10a1a34bc16085050a16339c14682250ba641640c38033014519ae95991bd04e247ea2b3c50d0acd198e8ef9341267e09c4911462f99ce0adc005864f0a16170402380290a1a) (ReplayFast.packedGroup 6 0x41a259c0290b4112be0148d10891f00a44f9448380525a3223bc0292cfd1136014943a888b00a49af444388fe22d221cc47f114110ae23f86ca884f00a450444218052286220fc0291415106e0148a12804f11fc01343c18052274a1dfc02913910ec601489b0872f00a44e74395805227ba1c6c02913bd0e1e01489e286ff00a44f64375805228aa1a5c02914490cde23f85a4866300a44fe432f805226d2191c02913e10c560148a04861f00a44fb42e5805227fa169c02914990aee0148a38856300a44ea42af8052280a147c029136d096601489da849b00a453042078052286a0fec0291375066e01489c0831300a44df4185805229720b3c029144104a60148a5e824b00a4500410b805228ca07ac029146d03ce0148a3a81bb00a452d40d7805228f205cc02914a501860148a3480a72da41a180d2808345841ad928a802f28bc19b82e48017010436f802905760524029800b00c2035c00b84bb09b65494358943b17ce037405c855b28761ac40dd81c908720a9409489f30d4a4d7a06ec13500520aec22c85bd031206ec21c82a4802f014c0058505045e035c0308075026a05140a4813f008200a415d887b089211342e7828f0216141c25780f501e6005c2e940d78ab2002a030c053015a014c0a4812500161414060400b80a60524020800b024a193c05680d709a6018206bc14926da01d409a8145055d01860a4800b00c21b7c029959326de193c25d80d7008200a415d813f00ea12d4340850b09ea12142e594bf133a032c0b382f30aea2354656886b040d0186005814900a64db436f95930bb204940f88a07008200a415d813f00ea12d4a008cf912ca080c1648330801700a436f800b00c20c3a005c6df0052002c030d52509b60612005c02901ae010415d813f00a601d425a81bb26be224cb3f85a1287607c40a486df0016125424984bb09b615dc030847b107e146434e887f0cea06dcab6400b80522f9c02082bb0d02028c242834b036e002c15b80dc81af01cc0a4813f0dbe00a416080d70146142c24280230336136c24b952526be1aac5f3912f06ea446c33e867f1c69066e029807500520aec06b80a3090a010427a81670b82052409f82c1096a1b7c092959309a6032c9b782c9297e062410184590b962dec17983690acd035e0208029057604fc0298075096a052436f849503360494503959326da124c0f885d90aae047c0fe80d702c202b426c41fd866250020cdc49500521b7c4468053092a052409f82c100520aec0a286df0926155c06b811f122606da030c14500520aec24a8493094e155c07a811e80a71b7c04f804103fa163ca0695ad03ee00a403f80530baa24ac2be8149027e1b7c19184bb049a0cbc12c80fb140e3cdc3538571033604bc030825b10b22cfc3a6949a84b32f342ce83bf007909364bf814b0b3906662ca844d08ed0616051849482e3542c13040eb9f9e001432080730b5203ac7e08f3d0106122c2428fcb1f8a17bc9e6885d10ca1ffc3bb80091f92140407c8f35096636fa075cf3d1f9e50543fd81850a12141c27980f91fa23f2432c80eb1f9e05c47b680050b5a10840418d4b1f3e0a1c7c081d30b921e442f78198830b3cf40758fcf086200147e58185028213dc07c81911e6a3f4438288eb0dc23e4c2a4852110b618920c2cfcb1e7a3f3ca0a87f7278a00147e481851fa2091e03986410f9d061679e8fcf0a1e03e479a878281d73cf401b80051f5a091c3558fd10a1e141c0c284f701f23cd43fe8fc901d63c22123c0731e7a00dc00285ad049a091c7e794151baa1f943fa4247800a19047e74199890e3f120c2c0050b5a57dc79e417180e607840c288ec81bf05c40024083810614747e3864f01be14142858a0d1f9606440cc42218c9e0a420edc34301f1061600282451ed90596503818482070e641cd812e81a70b4c926924708b63e82065c5590889031609380fb27d900ee2448fb2805b4aec0b892b8804313ec2c2837e800b41c497b8021056245e401d92f1005a4b1400282c30526121c11592d904421e7c0ed4021804249e40658ea90189032e01d92f125ee41c401692c5000a3f3424392d9010e01cc0ed87790491031609e810325f100ee01d80f90042050493c403ba5ee41c401d82b10586063a01dc03b25f2008493c92f720e200b496294150ffa1de475483ff1f9900ee97b9071005a4b1429d80ff0926223c47592070c02024c0c8867502061b8438285490a422a9ca4487f0805b41c497b80050052002c7e6848b25e200b40c88dd700764be438286e10192271201dd071000a122c978848525b200b407c803b09fe4baa01dc3ad051a339c2f4402d800a121496c848b25e241c40058fcd00564bdc03980c90195008606992c525ee008407c803b20e200b4978886f0ffa1e1c062802d25ee034c962802101f2223c838835325f21e0c27b92ea805b0594010802d01f1076e2d9881110ce14520b2d2f701a64b1401080f922f20ac41a78222805b141c27992f9005a4baa069d2f7000a122c978800500163f3401080f9071641c424292d901a6142c27a92f902ca4baa069d179048e04e204bc08701d631540044021871604fc01092f71f9a41c4015800504ca01cc064809725e2032c96c8485019f378c2cc40cba0e217bc76b84bd0ef24bac4338503112e4be204bd071000a)) (q (ReplayFast.packedGroup 6 0xe940ec82930296188412d847304020844052830d170d0296193807306020e940ec8621014a516c23940a5852601cc0a592d50bbe08444cd80a4805b07640dc82fb074a19f41498073064e037c08a81cb02ae141c10d802d0016061a06fc2fb00e60fd41f981bf01be29a20dcc32705f60704039820507a218841d287470ade20fc43f867d0bbe06e43878dbc838314ec14980730a8615041fa41b9a88e509208dc1b9052601cc167864f0b2a12ec1f881c1022a03ec062943d28a2099408d82010342062c1e8853b284a20fc3ea81872af60dba0e0c2cf00f225540e084a500e60a4c03c82cf12aa0fd40e0840b01da163c10d85070c19033e075807317be190c0678c73257e00ac60541c1859e002c03983f500f20fc432784bb0b2a2554673858f0816036c0758bdf04b607020dcc079052605140e582cf04ce2554673840b01b606e20e0c0c9070d05be2c184c902dd02d605a9264831312cc0e481890ad106ce62b8a8d084106a6142857d0cfa11120c3c729133504060ba8100811f023c22c416f8996066a0b2c2df26ee0d4c858414b84c2002c132412b822e052c07840e5852601b407282750a4a3474203940d10f6002c2cc40e581ca01b4149812b291a500405d81af057a0a1c005877e828f34542c9412b893e5034038c06d29160b5c451807081cb01b414980b704ee522ca4681ed052201b405b829304ee083ca46948b05ae228c17581e50a161434a06840d095101b609583a302ca041c14981a901ca01b404f829f06ee027c2f2816f000a051c069406d825619ec1d1812701ca564c0b28107052601b41c4829f02de034c2cc814782820cfc5b4406d80da19ec2ff82f3025603940d48165020e0a4c0c382590cfa06cc161800b0982355c3c48141028e51e20d9c293020e19ec0c38a43058506a6036812f03660bb407941658526041c323412b820e0a4c161806d02ca0bbc17b82910256002ca3b862e825701b40b282ef05ee0a44083812b030f078c4aa412b80da059417782f70522564c08382590352002ca06812b030e0a220d4c10709f904ae46f8a43025505960d480f303520e5c10481650dba041c072839d0382386c5dc80fb0a41070604f829f281a135c23541658352041c14983970412035c3a6839f058607ac0b241a980da0bb42ff867a80db01b4172806d055e19ec08381a9062a01944aa9445061e0cbcb3b8322835301b415781a90bca0c8c429830e80db06a404f867b0c9e08041e781a9060a041c14981b30e86134c5f8806d0bca508c41f82c30f52078412a839d01c905be209816e835306a412c8aff077e2c0c0979583108e1fbc0fd8af883532bfc58183bf025e01941d884cb04b62be2083c0e5078206a408383c103520bb414981c105de03cc34a80650b5a0fec1a5839d0d8219f41e8827307c314eca74859a8353070403283c1079e0f9c1f083050366071c2d6839d0cfa06a432984c52aed0f860e083c1079e01941878315055e24bc0d441c18cf6032c1e081c105de0c1454783c103820bbc1828bfb07820e740e0830508de16b20e0c3c1088213bc0e082af073a0c5433e830f0e7257043f5887f2ada06a20e0c3c1055e0e7433d830f0e8a57040e087ed10860abc17289550ae614ec1f044ef87820a4c17684ef0a9e0ff406b454f8cf60f0417680f30882101c176834b020e0f3c4aa802507c2153c03044ef87820bb4079844107820e74237c859079d11061e0832f05da11021e0c67b09de04bc1d8806504b20f3c23783c1072d11be27783b100ca0964097867d079e11bc1e0c92f078111be097806504b20a4c1fd83cf038e243c58d80c507160f04262846f0ca50ec65328a6d05e60ec2277c67b07a213bc1e7812f0c2a19d433e82592046255230ac3c1025e1a5430a81031bd11856097874315fe0b6432784d31665096659f8b0905e609621e0c94507810f7e25483d907be0fac27083090695117622e829084a30714128432d86560cb400e8eea8bfb46fc15845458a8a042c18382d28a8b0c141848ca088bb0ec41858a6c84a30b0c148940d056e001432092c70016118407541c581d60944002410182020b02059c0b3057503be08a80f1004e03bc6664189838a0622017c545005e11721b3c3670a2a44d22dcc2a50afa0a14222878b091d0d76b5f9122805300a41ae4481805216e223fc029090105ce23f8172830f00a40c3444180521102152c0290549147e014851e875f00a41d742f188fe0bc22f4c0291445047e23f811e846b11fc11a45e788fe20b2193c029064d0276014809c8bab00a451445d38052179a270c02909c10bee01482fa8ad300a42b445cf80525282088c47f0221157e014855e85ff00a417f4177805205da0c6c02903190f3e01483ce84ff00a413f41bf805206fa0d6c47f0359170e23f8d968b5b00a432844dd805213720ddc029037516960148cb6896b11fc25a45a188fe19ca1b3c02906cd167623f884c87e300a41f8459b805238e2296c47f0a5916560148b668b1f00a4715458d8052381229bc47f0a6d162e0148630835300a40d4458380522b522bec0290d6115c60148b7a8acf00a44de4561805236422a4c47f1aa9151e23f869c8a4300a433c451d88fe1eda28cc47f19dd14560148ada8a2311fc4a344ef805224ea276c47f0dad136e23f861483db00a40f641078052) (q (ReplayFast.packedGroup 6 0x31c3f940ff9bc611aa06ac23b1f76027c13282e2818f1ffc23585a71bc6113c76e8fb2817716fc79d8fb90a061994160817501760f1c24994130bae11aa05dcf3b0a060b040ba80330b52011c039864109e2048c7d98f91090a3b1404180ab905617aa051c0a309163cec05582c10b92074c2d48fb9090a3ecc05d8fbf09fe3edc062cfed075902ee7dc81750066350c45b8589023612340758fb71f3a19c47c840ab8b92074c2458fb90a2e14047df8fb70b1212147d940a381463ed2035c0c5002330dc0658c3d0e7a159c32784d31862031c54d807316ee24f431c893906c630a42c6801107a20afc13a818a8023193c2698c31083e004406480ba8023107c61b80cb187a1cf42b3864f09a630c405580c7153601cc5bb8aa5107a1b3441d8813127a18e449c83631852150c2c680d502fe38940be806900d603fc0a78151033a00445e58c21102217446a7845b2149031e06380670241031e06380c4824302942c840c78c9e134c05d8c30818b30e461b816b0ace163449c893d083e01cc25481d9050a15dc062883f1076210406480c7100621fc3ed8813024210ec16b8eb304d209d46188c29153254940aa8411183e080454d8153066a04b44a785df0d2e119431686af0b6e0d941db87110d8a1b1c85285cd27a50486619841f186e12a40ec8285018a05ac0638c391c5e30c454c950902aa559c60f840f1536157c0908ba91869031614281d9186e05ac2b3858d0aee02ec41d8c31106254240628a9b02ab12a40528552818b30e42c68c37129e11a421d95672786157c2368c350a7e14a205dcc3702d6159c2c685771076204c20f8497017630e40d38eb2817730dc0b585670b1a15dc41f8829019602ec54d80a5018a307c9f08c328177159c61b816b0b1a15dc0b6863900e62ddc41d8831127224f461e8363185206940c781550c56525c0ce94b7017602dc0d781f51869069649e8c370ace18e449c8c3d06c630a40b6807316ee05ac2c680ff031606763158d1d04ea525c0059401057e1dfc1438a070701055661b816b0ace2a6c49e8639127230f41b18c2900e62ddc0c782c50c56347413a949700160afc05d80b707a2055461a8a9503ea06bc7a7418f986e05ac2c6818b97960b64619416b8e86253a0afc43b10f6123c1528477125a1a620aecdcb0835056e28a85fc826b04d41784157822a055a0acc4010ca904de08a8428800300048014099813201b2097c53b0755048e15084e281fb00cc07e411b868e187a084c35b09f5038615a80e081bf04542e140db822a12d2067c5b5279e0daca5a40a580ca00642ad80a501b612ec45184850092033c06f8284819f04540e5818b0742057400c80cf01bf5494a8593c281b700640a4855b014a142c3a781cb022a06440c5815d080a036c19281ff01be503477e83a12a4a174c2be84450f160a9206fc1150396062c0ad815d092253a430e8df506f212b409140db822a072c2ad818b02ba06441e8861d014a142c0a48019071601241d0843f01b637d44a781b32cbe177c99f93450dc24d1a06dc4051dfa0adc16d85b8819f0a94247857d0f161112052c0a50ab6052409b80190396045424a88a30322062c30e849302ba056c251847b080a08d42d18a2d04ae4caa052c55b009212ec24a407988360fac06e40498746012400c838b019e19ec254863d0b4a0d9c04f85e50cfa214c1bb86b5034a220c1ef884315c2383c1f0404980320e2c14883dd074604bc302804906ee0194067867b095217f425781a507be073c2b08e5711050126032802d025e00641ee82910cf612a425785df2a4a083c3d6867d1146067428593468033156ca938079022a0e2c0e583d1014a10040c5861d2aae05640ad80db074216f43278a0709760064a4682bd04ae07bc2f3843b009210c426983db0e6e041c06f88d8820f21245e882f30ba9037e21b857501be0d2c2f4878b040d037eac0883f1076200c43f881308ce031c05084a10ba21c4c47b8bfa8143326462e867d0369012608a81cb0316056ca7484930946028200cc115014a1874aab80db0b7a0e840e5818b02b2100403c82b704c60b5406f904d0a160bf4024801881bf029406d83a100f2045430e95570b7a0adc13182d50c9e12ec0e5818b02b20cac31c83d10716037c204810927f22364424824e81bf05642b1801881b704540e580a50316056430e8149020e18ac1d1948d19fe0adc2b140a5880601e608a81cb134100b6149802d0742033c06f80a50236057c0c8829300f2255403980db01d603e4002845b02d62b8c9678ce7030f4e54131416b87ea063c5928ad30d062f7c673851a82bf0504016411b805a0504039802d0716033c03c89550c9e12ec29d811b01b617e40df815f06fe0a0c5d9838c82bf037c05280cf00f2255406d80eb019214145ef411b839614ec06f802d0526033c32784bb00f225541d0838b00e651e421483d502be17e40ea8b9319522b845d240df819e01e44aa840b0cbe100a067c16b005902960a4802d805a0a4c08d947d19f201e4052811501f64fb413382650efe08549ce81a10a822b2c2018507113a0a040f9833709e61142052c02d00e60a4c08d8735133633e406d840b000a49ec2d4814b014a4db423a8d02814b001432786390526099c0758ce708c2033a016c11b00e60814016806507ea06fc19380730602) (ReplayFast.packedGroup 6 0x3415e802c801b000c30082670c9e098426980570b1601ec28e8458801301cc0f08009266e193c245800d260d00260f080092236000c1a0400980064a741158639069e088c010807d260d000e01981e12ae600c431c822b00660134034894d26a200d400180910af610f428b912f02ea36fc3b787ff001213fc9a54091806218e41158033009a01a44a6935112be07a40ba912f027a028a034c033009a00d40188003045618e4034864f090a4cdc99c889500fb142c99d406983c255ca026c003009a01f4847404d806601347a390a503c208ac31c85ef2ae62182026c03303c226948528003045618e43279573090a423c9e6813d10ce13a48084033800600cc17490288067013401991a904ba3ffa019c031009a01a400186390bde02448d18f752ae604f440c90bb006636fc278876f05461ffc27f8009234102460438031000618e412e825719ce3fe47c5828d0122400437087cf0ada217429193971fee33842808f991ebe0adc45b80048123145c27f8f5f010b03147fb4069800601a4001919500fb121432740698016193c2428fea809b000c2858639000601f4673864f090a0a3412b802b010a01a402691dd23d21f648f540858c72000c03e8ce70c9e12141468257005600c411580ab012e021404891dc8157000c3278485005608ac0669338812f4cdc1be93528123032460485eb24420adc0024081810200ac2d8934d019212f2042c08700560212040c02b115501f601880030c7246a48d1864f09a612148ca80870bde020403e853323561b84305826f10c90206027804d231e113c89e407d8006145c85d8031103246a43278485232a17bc2128639234600ac016828d09e215fc04b84ff234100c65a18003845618e40018031262e41ec9838425010e17bc5c691850016095c7ec8a0723aa00ac0648073005a09240e9804d181630243b787710ef215e403e92110f421d443de88670416083415b80e7062618441628361000a1b7426e960f2d5e120a018c003092600b4018800b051a18e404090a5211e513c7a3408184ae002c1158639006e020499c91e903ba3ffa042c0c912020922040c037051a56e44378d690fee488428393c5056e4cec7b0800480630524018400d845623b40069028806318e400184930456098c9ca8aef060631ec5c681410a0e17bc0488455263d00361158639017600dc27295b92329000e9c9802d001a2b140a4828d000618e43278487140e02040428f47213e0c0c0188de304c60adc0558004810b02041468639006e021415b80050e06030c06485eb018e4d4c07081412251031e0a08a430aa9030e7fc80ab8dce3692042c22b04c64e542728c7a81030a3431c822b1fb241ec98980c90bd6001415b878f230a551c0ba814122150036016828d000618e4327848704560af40058257001a47547ec80ab20f50036005800d213e48ac7fc80c904a50036005800d20823d1c2f880311ba9003601b800b010a3e640648da51afa505475386e10fe60034040922f103e258c27b9228810b00dc6b44003805a01cc852931704560214001825d017723b48d4400380e6193c24393510c72281c1158aef1ffe378c0648263056e0014381817900061dc43de8313090605040c84085a14a08ac31c82bd245a002c12b80851ffe47a412480c9058e1dc43de83108157361c90840a381923ffa048cfd91eea390449a406381d6001493b92f501f212749744027800200ec013928722c20914944864100c6193c148808d82e208ba031d2872512458412280730fa204fc16091c70f3a1e649e289c32502121c82980fd2509009e005803a800300ec005803b0002018c013405984560b2a013cb5f011a009c8b38489045a0b0411292a30dc204242c282ad04e1009e046802722d6122482f92b100b204fc16040598dc20d6c0674027811a009c0c187070c7e115c2738489237608cc04840278c7e155c28580430456115c244809100b204fc27a80db004e0b0407382f91b324db40b7817522d102462739055251e0acc4b3408d8a16010c95c92a908ae122494a9063256a08f409f936d0a820b040ba816e80730d6c16040018076018c95392b70a16000409f80390306115c9494039a2da0b041ad8039045625a43ce940509ea58149574063807604fc061403b9f7a3cec05582c1018e3ebc0488f6b00763ed40468fb301463edc0628062814700ec0638faf01223dac06a8fbf1f76028c7bf8fb5091602ea06ac08d1f6602ac160803301223dac01d8fb5018e3ebc2d888b701d6122c7dc8d4302ea12344688f908157031c2868fae812307845dc8f3b00763ed40638faf011a3ecc09c8062811b00ec7da80c7090a3eba031c48b1f7100ee25d8fbd1f7618fc06a80c71f5e00ec46880aa807700ec7de84bb1f7618fc06a403b818e3ebc7de8f91007612ec2e080e305823ceca06882b0456191460487a309223dfc1628fbb08ae3ec46fe80630a320434048808d0261038e01d8fb91f7a038c43287771e7605d4019831a81c73ef47dd80e31e7503561338bb9044102ae7dd80eb00763ee47de84bb0c7e02ac79d403b818e3ebc01d8f3b01aa0b040198fbd1f7618fc2d484bb105601cc60540d5818e3ebc28b80d5018e144c7d740d58582031c7d78fbd1f7e16c425d8f3b006612247d9882b00e6191460540c79f7a10c406a8f3b282a)))) (q (q (ReplayFast.packedGroup 6 0x195200eca6f0496195a008c50f10e1003e001806c800f254c0eb4003800e33e400e80210022000c12b802d28023cdca928237056e06ac0d1813704be003c2cc4003800e18ac01682390042004406880df04ca007467c82c50c9e000c31c84d3089e2bbc18185a90b5610b413a82b703ad004601680210022099a014c14901f50086014800b004100a6003801d19f20304016401d800e33e400e8029001603ec68e802c805300741af8003003a00a4327848b090a142c286802b0076116c949803320a900ae327801d000e099c28680470a16000c67c8029091612140a58215042617042768735005a067401b80e9080e097ca9d40298c9e4e8c0a5401d829200a40c38029000e193c16b8485029233e4503800304ae17040238ce712ca3cdca928203051a0adc24584f50846142c088801d00ba14dc26c825f0b8a03ac01592f325b641cc06292ec805700ac818806f20d241d41c1906c805703242b582ff25ad00a601085c12b26095c2ec80072802339c13c83370c9e121479b81b103560adc023820312ca0524a3e8cf911e604dc12f80290a2e1404a9c8450805303ac2e0800719f2193c00181df0916116c833803325a500860168011800e33e400c8d1c800f193c26980070c9e12ec01580210716390c4aa80290c720044314824f0b1e21241e884dd00ea0afa008c0070c9e12ec015802108da0e2c7218955005200b41d0801110920f4403c82be802300b401a804d0096041c00881bd031204549064011829a569434b87ed18d6130c5ee4007805a001c15f8e4312aa00ac0088019080d004600382bf0056193c7218955004212ec008806908da0e2c326873707f606242bb883f107621fc40983a109a62f1455a80a110b20ecc5fd40078c9e001c0148e4312aa00ac010804f056e01e6aeb80758c9e01d40b4848710b501d61d08a070c9e0f2c0c99393158a121c29a404f84c60b0c15e95d707f60ef420c84a7009d01a6721895519662fdc01a802108da00ac1c5864f09760e840088c630d2e23dc441880729f64e4c64a402180560e2c7218955005201cc32784bb000618e4249853b074201a40088075004200d4631831f17ee32cc4ba897907ee1a5c47b8273110621f435e86bb09a6201c43a8c950dde176c2ee884b29f501d6034801100560e8401484930a760e2c721864d0e6e2554039864f0976000c31c856f107e20ec43f881300ea134c00c80a1031201e42fa863713022fec4c29535207a1744a7d86bd0d7616a445f93cc80f319f4079852718cd01d63278e4300d200ac1d0895509a615d2034c02900560e2c72189550c9e12ec034884900323e6c179852080d3124c29d838b0c72093c01a804d009619f400c81890fd10136b6880dc80970facb688078805700ac014800704ca099c9ca8e4312aa193c001848706e62bbc07f83030a82012c334850f209a290c2df8b6909b605d407485cb05e608a2025c6ab0dc232e460d824c805700a40038265272a000c249850708d619a46d4842316d100a632784d3009a00b400380ad0a16050400c83a1071601cc503864f097608ac31c848b090a013c13184f50a6200a403a8449088e012c2e2806f005601a47fe406f8c7240d484d90a3214224a4846402b819200ac290806f0ed21dcc124808719ba0adc96b407580e6000c27585c70bda01a422d8033265901a631c8ff51fd23e244948ffa80530bfc1b482f31f36212412780291829013e12b935d057a101c2c583bd0831013605680070862281c327800304ca134c24584850aa6113c28584f50a1a14c402680270fc2116c17f80c920a9013601b85ed06d226e41cd875d0c5100de3558da91372131a01ac27f182500ce06480730ad64c748889321113625441234007805a193c721895500160af403a80070916052409a854109a615c40b082c8800f390c00582bd0586255432780c1003204cc0a184f9080e047c1de800709a6173a018c0190ced008621b8aba801300649f64003a7260084004800300620994227902905d20c0a018c009001640a2010c0030296000c227802101f6002c01682c3057a02b42c58393026900863278201004218e4018853b090e122c03980331fd658ac7ec403380e6000c31c846b004208ac01580c9006e00cc043829d1dae302c3b787710ef216c42d987ff0f7a219c9808d4f06260c44308849909361074665953705a100ce0ca931e8063008431c80311ff219b401580c9090a142c03993370fb24d4a018c003004218e40188fbb08d601cc24284f50a16020494e40318006099c2a08031015a01cc0108639006a00cc0648037085a0adc1fa82830a860e5201bc02b004218e411582532bbe4c043b8804f0ecd00ce7ec8037006500d60028179083a14ba019cfd91ad2369421686e70dc2001480082b709ee04ba018ca070006099c24284f50a1a032c29882ff01920ca40428fea8043002400191a90016193c50382651ffe134c2278aef090a122c27a850b26a21504852853127be032417f400980060784004802d051a099c15e92b703c208ac1a08135225e039c1a78994801318e411580090bde00840398d1e804318e41158003001225342da8021069e0d4403993cd10ce1e7c32590a72022145c83d402180e617bc2da93cd10c2219c3cf864b004d0036161802c80130784004800d267100260f08009001b) (q (ReplayFast.packedGroup 6 0xe841f181270a921c0437f838527fe10d40d781ef0041012e5fb801b80360334609401b8032012c1cd801b0e92036cae087ed10861e34056404b809601940678c14809702ac056401b80b60064034807b00360f449b0401b8036012c03680d300a2157409240d380f6016c00c806907d24d8200dc6dd019e016a00ac015003609ec1e140cd97f601ec18580cc819f03340558bfd0616012a066c2af003201a43a0830f0736033419795c10fda210c3c640cd8156019418a40ab81560abc00c830f0cfa0e6caf98331098a216419740ab815601ec1858bfa818f01cc5b240ab818e1b7404284cb003202ac96a40c7981e20fc43f85df0e7a1b7408c86af0d2a02da05ed0bb218a08c47af40b9858a575a04ec035013a124456282bf07f604bc06580ad01b6150c9a140b38a5a1682055c04b07d6021202fc0ab00be03b2055c14100be02ac09f8bb88157013400c8103022a003c1f480fd009a023c9b98560811f0c1418580fc80bf017c2868509092a022c249800b022e00d423e84a7021e179a02fc50d0a1212540458493022a050400c850f0016045c01a812108d619a4047847d094e0d3407881310b3204ec1dd805e8137025c14d407d85be10ba030cc3f0a9a048a026c04d01a2018403e84cf016501f603081c700320134060839d019e5a9408d406181e603d40398387019e013400c839d0136018403e81fd10b238dc03680d7069619741fe8443122d01f60798019073a01f4052811511a6035c2cd81330a0e4ac204dc4c5009a0e7403e80f509920624b52810a809b013459a405d87a24fec0c0404d81fa0304067804d167e2ce41cb807315d21334707883f10fe071cb52866f071619d402e815914da006407e80c1019e2ce41cb82f715fe38bc5998635017e1334707883f10fe19bc0e396a5107a1b341a6835306da0b8459b950b05510176005813f012e0062026cb3901fa03040678397038e1b7426680e1107e21fc3a0804d03ce1c4c05586ae809b2ce407e80c1072e0bdc57f807315d2071c36e84cd01c220ec3a0863b009a29b42f18b2701361a5459a404d967203f406080cf072e0bdc57f807315d2071c36e84cd01c220f443a86cd1076239c0268b2704ea522c16b803518ea4c8a026c5430c0e0134311805d066902ae33e8018812f0b7c09a408f88d619a419d80d28117184c01a4029805211aa01ec03d0031021e01a822e80d7022c047404f96d211ac19c80d280730d3c07c4009801245b401c92ba808f087c00c40298f9a2da2010c21b0033006403580c7009e021c14781c3005a011c06685bb108e1fbc32480292c91006605c8019010e013c01680cd071603a447995192a1a0844390826901ba09e42a3949b0041021e03280c700d6013c06680bd07a2053465480190716154a02ec6930d224ec2026c7db0e8e3564360958b0dda026c1f2811d0dd21cec32d861880530134014404f8286011a026c04d07ae109a023c0cd00d601cc07780b900320544023805d00ca01cc077804d01562124063404d87fa053a023c07301de013404b804707a2053c07d404d803202e4027804d00e6031c0e888db071602bc04380dd2a19011e00c80b900e603bc0638047195205461c58539015d011e29e84c5008d053e06e82be829b14eca74848082870c2c0354139a8ba4dbc02a9456826f17940384135a1760d4c8d541338bc2167a097c3fd023104b61b8910a8253036c08c84b3020d049605281568247124c090c479006900a6014805c80e30bac07e4003800601c208fc00304a1046e00185448233000c0d441118006057a04ac00301290436001847e8213000c15241078006147a07fc003075d03f6001829081f7000c1ec40ef80060812073c00309c102ce00180b2815f000c05740e380061892070c0030829037e001817681bb000c0c640db800606ea06cc0030231035600181b681a3000c1b340cf80062caa066c0030649032e001857c818f000c0ae40c580061d3a061c00307b90306001863c8177000c24740b980060a1205bc00308ed02b6001844c8157000c66340a38006224a050c0030889025e0018aa28123000c1ba4087800630aa042c00317f1020600182d280fb000c15d407b8006305a03cc003030901d6001816680df000c09440698006049202ec00318ad016e0018c1080a3000c549404f80062522026c0031295012e0018c188093000c05c40478006312a022c1ab0bcd00de6238377065900d600188a2806710ac30183368057118402840298616108200cc0030951003e007800300322af4182819a80330c2418381fc801f000c22e40078a1a0ee46b340038006001c036400985be18248d64007a8fa001c00c80090e2e1c6c3a6840b080e003c13a9497033a016c05b811701dd00662ad802a8013193c00c80290476122c001940d006600ac0044029800600a4019800b00110086210841b051e047421340198006001c00c8033056e5004036401980060a4c00c8003001313540364007801a000c01b8021008a002c001940d008e2da4181859915de002406c8035000e01b2004c1a10011011e32784d300060a5a010c64f09a6000c14b864f008e000c0fb803509765034005806d000e01240104047800600dea3e806c806b0e7c32784d300065034ad580150de22f4a019c003052500c62308004805700a401840218052) (ReplayFast.packedGroup 6 0x1c004850b006d005e00c80070012098c03d8de30926141c01b40098292001e00c82bd04ce0024021814b0916142c0a28541008e028403780070179002616182bd0296002428384931bc600c402d802f188e0ff41fd8017004d00be00c82bd017202dc5568051015d002600c814b032e0af4133923d008e311c02580310012025c0b28da9005d012e03585d7089e12ac07b84170656035402b403780be0b0c13180371bea4fe499281cd01123cbc6f1856b013d00e647584de80630264005846a8043017c010402f88a600ba00fc039008a118402540078a0a142c0038091017e040405a4017851a018400b801f0bf6114c01840518196190419c80508057002c07580050c8200aa06ec11f057d00569fd801480bb017400a403f807e005204ec2c50139036e162812e81b30b14094406d858a01b206bc2c502310026004831881ab0b140b940d3858a0422068c2c5020d033e1e48014819b542400a40cb8012470a063c237002902fe0048818817b0b1406d40bb858a035205bd3ad002902d600489a8815b0aac00a40ab85ae0052053c2c5019502863138014813f002449b409980122782048c009119d02260048814810f405c00a4085858a578a03fc87b002901f6a92801480f7002463d4079858a02ea03bc2c5013101d616280b680e70b14056406f858a0282034c0091565016e0048dc080af546400a4055a9160052029c2dd002901460049158809700248b04045801245aa020c215002900ee00491a8807300247b5403180124632017c0092165009e13a80148047084400a401f8012460a00ec1030099005e06c82f506d1003639f816328d60112004c05f00320074004804103c2003407e804b0c82005a00ec141003e006412182450039007e011800901fa006402f8031005e190400f402380be00640118027001201341e8838b0a0e125425d808f0ac1009e0f08073001a23b43eb402382820064285800d03c2008c992401f801a07840a080a68013017c0288019004e003400481e104c60074685803b0072117c1d3866b003e378c5ba405180be006401381e1001a142c992403b801a49a201cc00d1a4500c619e81da805f0034921835521b9009e11581e10012098c013801900be00e42838019005e0d0c02f8009003e0ae4258402f80e60784004805f005e2b0c3ce87fb0b5e006401d8433006100ee0f080730012017c0178ac30f3a1ddc00c800d03c2118405a83a907fe435201cc00d001207843ef402780be0064115850b004701cc00481e126b62b0c3cc93c5001a009c0e680230c820d14803860f0cfa1842018c00d00120fe200fc00d0012014a00ec00d00123dda006c01d0a160064006801d03c2007c149806d057a311c13b8031025654e200fc019001a00240f0805f07460ddc2a580fd00da007ca928034801b078400681e10012099c131802d006f0ddc21f866305ce0af2018c00903c211c416f807d058212fc1ad84632571007600481e1003a006401c8141006207141aa81f8806300c41498031003200dc00e8009057e4fec073804d07a6047a018c01d006e00c40f080091b262ab49fd802c8063007400c803100be00240f08357038a00148bd864101f900c601b801d001207846c98263042600c4a9c8725035d00c601880188073007402f8038806f01b402f81e10012006401b801d04c6271c5e74031801207841ab83ed006203aa01cc009003200e401d82c106aa00c4937403780120784133806c803b017c00e80370a0e199c402805503c2112c6364037803a199c02a800903c2099c5dc858127da039200ec07300a200dc00c8057003a271c2278377017e10fc20c401d8012078402d846111da02f41ad801c80b700240f08e4111da00741198c2d1e99014601b801900a204b402b8463020a00240f0805904c60ddc227843f047d016609b80c080af00241e2405180123d5c1ad8fdc808300241218241007500de00481e1003211c416f82c106b6010423092b8801300240f0800c8013017c004402786b6161a00fc35d06b62442004c149001200640338431004e142c16f40098292017c004801f00e600dc476401f8032019c19080268013017c004805503c241340168cf1188e0af400f8597155a4eb4145400980e6006401b806703c20c7416f80090582009c1ad91c70f3a1feca0a906280730d2401c404b83c20ccc690403fa9160b5c04340378456027c02b8037009a016403f803f00320e641608355018217cc06884bb25a900de04f804b027a08ac0f08057044e256c2b282c300da091413a8019006e02940899324809708ac0f0849e804301dc235401b80f201d4037878b01210056025801b17f600541e880c7019e1004547801907fa042418780850e8e054c2ac84cf038e01cc03685df08e6154441f883b17b621fc3ed83a10272085c5f98c6f004200941da8bf50a5610e402880352241014624b808908f2446a010c01b010a012c18781c717f611cc41f887f0bbe0064267874717e631bc1a99594802b012c055804b003600540848085019a0064010855117b5008600d8bfd0096031c187806d00ca2a3c0428559288a2c54506868b0d1a133c1d083ef277a4ffc02f87190bee1dfc0cc8034802b006c5fe801b018e01b4010801517b5008600d804b00320334042830f0d2e0e442ef968e802b0afc13e86d1002a))) (q (ReplayFast.packedGroup 5 0x45dc807101350006218800500ce00740004007800a001c5dc801f00e2025a003c0051a520074018400580be001428582cd0976001c00482570716001433a801100ca062401a80d100f900460038019002a0afc0048257000a142c0f781f10016141c6d1868f018a00442498661054e03fc049807701d62f7c015859d018e032400d4015800a001c00484f704ae142c0f781f100160adc1bd8507015a125400a8aef085a2da41818373058e05d401c40158a0e142c0454009800a001c2858019001609940048021059a00362858de30a0e124a004c005000e002c132850b003207c41bd950b009d001600381ef03e2002c00a838b04ae0024006964b141a03fc0028083153e118c06c807e801b001c00a838b0032009c00382b7001600540048257071600640f780170a0a13d4011870b1d0a0624029806f01a601cc05e8153074201e40888075062e1544006802504d602a40244017892a08bc258861701560d1c03b80d701621be437a84d08013001c00c801504ae005c1c5964b141a002403e8034802f001c00a838b0032005c013c0c707fa0fec00440178976001c00a82570716006400b803500fa01bc06980730146008c38580bd1b9e20fc3ea83a100f21f2c03a4023814a101a00bc007056e005412b801900160a3401f806f002e022c334842d16d22bbc33e82c7052a137a00bc48702f64e7a00ac00703de07c40058265002e141427a8027005e0afc01e8a0d004600540d6959100ee02747c6877f096d008e003801703e2009c5af802f057e024c300803d0a0a002c13280b9004601040cf80cf0a2100be01380070016099400c82b7005e00cc06d950b079900be013801709ea141400382b70016099400c802f0067008c055838f079a0d4c48880ae805f01dc037835f01a602f42598073014651443bf873f2a1601d41c784b705b200941cd8c92804f001c00b8505001609940f781f1090a009c15f803d141a051c0178015035a01dc04e8f8d0efe12e2017c007002e14142428027007a051c506819109ea002c12f800501c6018a013c017000e121427a800b04ca07bc0f88027005e0ff406283fb090a00cc06680348067001c00c81f100ee0024136821d07de02ea013c007002e121427a8505001609940f781f1004e00bea8580b30069009e003800b04ca001c005835f000e0adc0f781f10016101c742803500aa021410c80330532514404a4017800e002c13280192a1600a2004c06f017a029c42c8072800f001c2858009003200dc0a48008800f0024003814900d10026004850b04ce002402182bd0296001c0238c47028a028405c8b5e80130234003c0170032) (q (ReplayFast.packedGroup 3 0x1e002804d00160c1c04780c1003200740038045014a037c08688ff0101002e00280c1009a01b400c80fd00160004052815b0186017496a40018032000400295ab00265034a438009003a01b43bf85a708d60034043400b800a03f4026808f00320074003803b008a191405280df10920ac2004c00500320074003800b02920112003c00500b1000602f8005000250340058007003200243f8400780020adc002940d0005000602f80070022000400280a500b2003c28280be8023001403d800980da01fa003c1490003017c00c8001000a5034036800b005202ac15b801d00b203741ac82c08003017c00c8005000e) (ReplayFast.packedGroup 0 0x2d003200140268009000e503400080a50006003c15b83e9023d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37644 : (runProg 6 (evenMask 217) (s37644,get4 s37644 0) p37644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h88 h90 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R Z6882 u116 116),(R u1 Z3 1)⟩,⟨Z917,Z4810,Z7434,Z917⟩,⟨Z1546,Z5485,Z1546,Z1546⟩,⟨(R u113 Z2745 113),Z6256,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3861,(R Z7002 u70 70),Z194⟩,⟨Z1064,Z5083,Z7644,Z1064⟩,⟨(R u102 Z1907 102),(R (R Z5659 u96 96) u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2986 u42 42),Z6494,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z480 u12 12),Z4256,(R Z7125 u116 116),(R Z480 u12 12)⟩,⟨(R u24 Z1197 24),(R Z5216 u107 107),(R Z7738 u116 116),(R u24 Z1197 24)⟩,⟨(R u106 Z2171 106),Z5966,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3226,Z6651,Z3226,Z3226⟩⟩,⟨⟨Z703,(R (R Z4545 u96 96) u124 124),Z7250,Z703⟩,⟨Z1388,(R (R Z5338 u90 90) u124 124),Z1388,Z1388⟩,⟨(R u49 Z2514 49),(R Z6099 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3415,Z6768,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R Z6907 u70 70),(R u65 Z29 65)⟩,⟨Z964,Z4835,(R Z7465 u116 116),Z964⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5517 u90 90) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),Z6310,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3918 u90 90),(R (R Z7032 u70 70) u118 118),(R Z271 u38 38)⟩,⟨Z1086,(R (R Z5111 u90 90) u112 112),Z7666,Z1086⟩,⟨Z2002,(R (R Z5740 u96 96) u107 107),Z2002,Z2002⟩,⟨(R (R Z3068 u107 107) u124 124),Z6546,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4322,(R Z7155 u116 116),(R u15 Z531 15)⟩,⟨Z1260,Z5244,Z7775,Z1260⟩,⟨Z2295,Z6003,Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z6699,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4696 u112 112),(R Z7280 u116 116),(R u79 Z743 79)⟩,⟨(R u76 Z1428 76),(R (R Z5369 u96 96) u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,Z6808,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R (R Z6943 u70 70) u116 116),(R u65 Z64 65)⟩,⟨(R u24 Z981 24),(R Z4879 u112 112),(R Z7585 u116 116),(R u24 Z981 24)⟩,⟨(R u36 Z1772 36),(R (R Z5564 u90 90) u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u24 Z2872 24),Z6412,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z349,(R Z4034 u112 112),Z7057,Z349⟩,⟨(R (R Z1127 u70 70) u118 118),(R Z5147 u96 96),Z7690,(R (R Z1127 u70 70) u118 118)⟩,⟨(R u36 Z2037 36),(R Z5832 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3128 63),Z6580,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4392 u90 90),Z7187,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1295,(R Z5286 u107 107),(R Z7828 u118 118),Z1295⟩,⟨Z2358,(R Z6032 u70 70),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z6722 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4765,(R Z7341 u118 118),(R u15 Z761 15)⟩,⟨Z1483,(R Z5415 u124 124),Z1483,Z1483⟩,⟨(R u113 Z2577 113),Z6172,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3550,Z6829,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R (R Z6980 u70 70) u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4903 u124 124),Z7617,(R (R Z1018 u88 88) u116 116)⟩,⟨(R u36 Z1834 36),(R Z5603 u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2940 113),Z6448,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4194,Z7107,(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1180 u88 88),Z5193,Z7714,(R Z1180 u88 88)⟩,⟨(R Z2104 u42 42),Z5867,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3194,Z6616,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4468,Z7228,(R u79 Z656 79)⟩,⟨Z1341,Z5314,Z1341,Z1341⟩,⟨Z2401,(R Z6068 u70 70),Z2401,Z2401⟩,⟨Z3326,(R Z6746 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z864,Z4786,(R Z7380 u116 116),Z864⟩,⟨Z1508,(R Z5441 u124 124),Z1508,Z1508⟩,⟨Z2665,Z6219,Z2665,Z2665⟩,⟨Z3595,Z6852,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z6889 u70 70),(R u1 Z7 1)⟩,⟨Z939,(R Z4814 u90 90),(R Z7442 u118 118),Z939⟩,⟨(R Z1551 u90 90),(R (R Z5497 u107 107) u124 124),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2768,Z6272,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R Z7008 u70 70),(R u1 Z213 1)⟩,⟨Z1074,Z5087,(R Z7650 u118 118),Z1074⟩,⟨(R u102 Z1955 102),(R Z5695 u107 107),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2991 u42 42),Z6519,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z4266,Z7130,(R Z484 u42 42)⟩,⟨(R u24 Z1201 24),Z5221,(R Z7746 u118 118),(R u24 Z1201 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5980,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3232 63),(R Z6662 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4550 u96 96),Z7256,(R Z718 u70 70)⟩,⟨Z1393,Z5344,Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z6106,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z6775,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z6914 u70 70) u116 116),Z35⟩,⟨Z969,(R Z4845 u112 112),(R Z7476 u116 116),Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5521 u90 90) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2840 127),Z6316,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3988,(R (R Z7036 u70 70) u118 118),(R u15 Z308 15)⟩,⟨(R u24 Z1090 24),(R Z5116 u96 96),Z7672,(R u24 Z1090 24)⟩,⟨Z2009,(R Z5744 u96 96),Z2009,Z2009⟩,⟨Z3082,(R Z6558 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),(R Z4348 u107 107),(R Z7167 u116 116),(R u79 Z550 79)⟩,⟨Z1280,Z5250,(R Z7784 u116 116),Z1280⟩,⟨Z2319,Z6016,Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R Z6706 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4720 u112 112),(R (R Z7290 u116 116) u118 118),(R u79 Z747 79)⟩,⟨Z1454,(R Z5393 u112 112),Z1454,Z1454⟩,⟨(R u49 Z2542 49),Z6148,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,(R Z6816 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3765,(R Z6961 u70 70),(R Z87 u70 70)⟩,⟨Z985,(R Z4889 u107 107),Z7590,Z985⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5577 u90 90) u112 112),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2880,Z6422,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z365 24),(R Z4044 u124 124),Z7070,(R u24 Z365 24)⟩,⟨(R u24 Z1132 24),(R Z5178 u107 107),Z7696,(R u24 Z1132 24)⟩,⟨(R u36 Z2047 36),Z5836,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3140 63),(R Z6591 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4409 u90 90),(R Z7199 u116 116),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1299,(R (R Z5299 u107 107) u112 112),(R Z7832 u118 118),Z1299⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6040 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3273 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4769,Z7349,(R u15 Z768 15)⟩,⟨Z1495,(R Z5419 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z6186,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,Z6833,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3823,(R Z6984 u70 70),(R u36 Z148 36)⟩,⟨Z1023,Z5060,(R (R Z7630 u116 116) u118 118),Z1023⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5607 u96 96),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2952 113),Z6455,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4229 u107 107),Z7111,(R u1 Z414 1)⟩,⟨(R u24 Z1185 24),(R Z5197 u96 96),Z7719,(R u24 Z1185 24)⟩,⟨(R u106 Z2115 106),(R (R Z5871 u112 112) u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3198,(R Z6623 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z4502,Z7234,(R u79 Z660 79)⟩,⟨Z1350,(R Z5321 u107 107),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6076 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,Z6751,Z3353,Z3353⟩⟩,⟨⟨Z887,(R Z4795 u112 112),(R (R Z7395 u116 116) u118 118),Z887⟩,⟨Z1512,(R Z5450 u112 112),Z1512,Z1512⟩,⟨Z2700,(R Z6226 u118 118),Z2700,Z2700⟩,⟨Z3615,Z6859,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R (R Z6898 u70 70) u116 116),(R u1 Z18 1)⟩,⟨Z948,(R Z4821 u90 90),(R Z7450 u116 116),Z948⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5503 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2777 u38 38),(R Z6282 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3876,(R Z7016 u70 70),(R u65 Z238 65)⟩,⟨(R u24 Z1078 24),(R Z5098 u112 112),(R Z7657 u116 116),(R u24 Z1078 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R Z5726 u96 96) u107 107),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u63 Z3019 63),Z6534,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4301,Z7137,(R u106 Z492 106)⟩,⟨(R u24 Z1205 24),(R (R Z5231 u90 90) u112 112),(R Z7757 u118 118),(R u24 Z1205 24)⟩,⟨(R u106 Z2179 106),Z5990,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3238 63),Z6671,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4636 u112 112),(R Z7263 u118 118),(R Z722 u70 70)⟩,⟨Z1398,(R Z5352 u96 96),Z1398,Z1398⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,Z6781,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z6921 u70 70),(R u1 Z39 1)⟩,⟨Z973,(R Z4851 u96 96),(R Z7488 u118 118),Z973⟩,⟨Z1712,(R (R Z5534 u90 90) u96 96),Z1712,Z1712⟩,⟨(R u127 Z2849 127),(R Z6338 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3996 u90 90),Z7043,(R u79 Z331 79)⟩,⟨Z1094,Z5135,(R Z7682 u116 116),Z1094⟩,⟨Z2024,(R (R (R Z5748 u96 96) u112 112) u124 124),Z2024,Z2024⟩,⟨Z3093,(R Z6563 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4364 u124 124),(R Z7171 u116 116),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1286 u90 90),(R Z5256 u124 124),(R (R Z7794 u116 116) u118 118),(R Z1286 u90 90)⟩,⟨Z2342,(R Z6022 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z6711 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4751,(R Z7304 u116 116),(R u79 Z751 79)⟩,⟨Z1469,(R Z5405 u107 107),Z1469,Z1469⟩,⟨(R u49 Z2546 49),(R Z6158 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3524,Z6820,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z6971 u70 70),(R u1 Z104 1)⟩,⟨(R u24 Z989 24),(R Z4894 u112 112),Z7596,(R u24 Z989 24)⟩,⟨(R u36 Z1819 36),(R (R (R Z5582 u90 90) u112 112) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6436,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4136 u90 90),Z7095,(R u24 Z370 24)⟩,⟨Z1155,Z5184,(R Z7702 u116 116),Z1155⟩,⟨(R Z2054 u38 38),(R (R Z5857 u107 107) u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3154 127),(R Z6596 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4414 u90 90) u124 124),Z7217,(R u15 Z620 15)⟩,⟨Z1303,(R Z5305 u124 124),(R (R Z7849 u116 116) u118 118),Z1303⟩,⟨(R u106 Z2381 106),(R Z6052 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3317,Z6735,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4776,Z7353,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1500,(R (R Z5427 u90 90) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2633 113),Z6195,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,Z6838,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3831,(R (R Z6989 u70 70) u116 116),(R u76 Z172 76)⟩,⟨Z1046,(R Z5069 u112 112),Z7634,Z1046⟩,⟨(R Z1892 u38 38),(R Z5647 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),Z6468,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4240 u112 112),(R Z7116 u118 118),(R u65 Z440 65)⟩,⟨(R u24 Z1189 24),(R Z5204 u112 112),(R Z7727 u116 116),(R u24 Z1189 24)⟩,⟨(R Z2135 u107 107),(R Z5942 u116 116),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3209,Z6631,Z3209,Z3209⟩⟩,⟨⟨Z685,(R (R Z4532 u96 96) u107 107),Z7238,Z685⟩,⟨Z1364,Z5326,Z1364,Z1364⟩,⟨(R Z2476 u44 44),(R Z6088 u70 70),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3373,Z6755,Z3373,Z3373⟩⟩,⟨⟨Z903,(R Z4799 u90 90),Z7422,Z903⟩,⟨Z1516,(R Z5456 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2707 49),Z6234,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R Z6867 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z6902 u70 70),(R u65 Z23 65)⟩,⟨Z952,(R Z4825 u90 90),(R Z7458 u116 116),Z952⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5507,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2811 63),Z6290,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3883,(R Z7021 u70 70),Z258⟩,⟨Z1082,(R Z5103 u90 90),Z7661,Z1082⟩,⟨Z1989,(R (R Z5730 u96 96) u124 124),Z1989,Z1989⟩,⟨(R u63 Z3036 63),Z6539,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4306 u124 124),Z7144,(R u106 Z503 106)⟩,⟨Z1238,Z5235,(R Z7767 u116 116),Z1238⟩,⟨(R u106 Z2187 106),Z5996,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3249 127),(R Z6694 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4678 u107 107) u112 112),Z7271,(R u15 Z731 15)⟩,⟨Z1405,Z5362,Z1405,Z1405⟩,⟨(R u113 Z2532 113),Z6130,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R Z6790 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z6930 u70 70) u118 118),(R u1 Z43 1)⟩,⟨(R u24 Z977 24),(R Z4856 u96 96),(R Z7576 u118 118),(R u24 Z977 24)⟩,⟨(R u106 Z1758 106),(R (R Z5539 u90 90) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2859,Z6348,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),(R Z4008 u96 96),Z7049,(R u79 Z341 79)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z5143 u96 96),(R Z7686 u116 116),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2029,(R (R Z5752 u96 96) u124 124),Z2029,Z2029⟩,⟨(R Z3097 u44 44),Z6568,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4377 u90 90) u96 96),Z7180,(R u76 Z602 76)⟩,⟨Z1291,(R (R Z5264 u96 96) u112 112),(R (R Z7815 u116 116) u118 118),Z1291⟩,⟨Z2347,Z6027,Z2347,Z2347⟩,⟨(R u63 Z3265 63),(R Z6715 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4755,Z7333,(R u79 Z755 79)⟩,⟨Z1478,Z5411,Z1478,Z1478⟩,⟨(R u49 Z2550 49),(R Z6164 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,Z6825,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,(R Z6975 u70 70),(R u65 Z118 65)⟩,⟨Z999,(R (R Z4899 u112 112) u124 124),(R Z7610 u118 118),Z999⟩,⟨(R u36 Z1825 36),(R (R Z5586 u90 90) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2920 49),(R Z6444 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z397,Z4172,Z7100,Z397⟩,⟨Z1174,(R Z5189 u112 112),(R Z7709 u116 116),Z1174⟩,⟨(R u102 Z2072 102),(R Z5861 u107 107),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3165 127),Z6603,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4426 u96 96),(R Z7224 u116 116),(R u79 Z645 79)⟩,⟨Z1307,(R Z5310 u124 124),Z1307,Z1307⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6062 u70 70),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3321,Z6739,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4782 u124 124),Z7366,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1504,Z5431,Z1504,Z1504⟩,⟨(R Z2645 u116 116),Z6202,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3579,(R Z6845 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R Z6994 u70 70),Z179⟩,⟨Z1053,Z5073,(R Z7640 u116 116),Z1053⟩,⟨(R u102 Z1899 102),(R Z5652 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2969,(R Z6486 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z450 65),(R Z4246 u124 124),Z7120,(R u65 Z450 65)⟩,⟨(R u24 Z1193 24),(R Z5208 u90 90),(R Z7731 u116 116),(R u24 Z1193 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5958,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3219,(R Z6643 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z691,(R (R Z4539 u96 96) u112 112),(R Z7245 u116 116),Z691⟩,⟨Z1370,(R (R Z5334 u90 90) u107 107),Z1370,Z1370⟩,⟨(R u49 Z2509 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,Z6763,Z3380,Z3380⟩⟩,⟨⟨(R Z912 u90 90),Z4805,Z7427,(R Z912 u90 90)⟩,⟨Z1520,(R Z5461 u96 96),Z1520,Z1520⟩,⟨(R u113 Z2738 113),Z6248,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R Z6878 u116 116),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R Z6883 u118 118),(R u1 Z4 1)⟩,⟨Z922,(R Z4811 u124 124),Z7436,Z922⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5486 u124 124),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2750 u118 118),Z6260,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R Z7005 u70 70),(R u1 Z195 1)⟩,⟨Z1070,(R Z5084 u112 112),Z7645,Z1070⟩,⟨Z1923,(R Z5660 u96 96),Z1923,Z1923⟩,⟨(R Z2988 u42 42),Z6495,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4258 u90 90),(R Z7126 u118 118),(R (R Z481 u12 12) u42 42)⟩,⟨(R u24 Z1198 24),(R Z5218 u112 112),(R Z7739 u118 118),(R u24 Z1198 24)⟩,⟨(R u106 Z2172 106),Z5968,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3227 u118 118),Z6652,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z707,(R (R Z4546 u96 96) u124 124),Z7253,Z707⟩,⟨Z1389,(R Z5339 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2515 49),(R Z6100 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,Z6769,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R Z6908 u70 70),(R u65 Z30 65)⟩,⟨Z965,(R Z4836 u124 124),Z7470,Z965⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3980,(R Z7033 u70 70),(R Z272 u38 38)⟩,⟨(R u24 Z1087 24),(R Z5112 u90 90),Z7669,(R u24 Z1087 24)⟩,⟨Z2004,(R (R (R Z5741 u96 96) u107 107) u124 124),Z2004,Z2004⟩,⟨Z3073,Z6548,Z3073,Z3073⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4324,(R Z7156 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1273,(R Z5245 u124 124),(R Z7779 u116 116),Z1273⟩,⟨Z2300,Z6004,Z2300,Z2300⟩,⟨(R u127 Z3254 127),Z6700,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4710 u112 112),(R Z7287 u116 116),(R u79 Z744 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5370 u96 96),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z6809,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R (R Z6944 u70 70) u118 118),(R u65 Z65 65)⟩,⟨(R u24 Z982 24),Z4880,(R Z7586 u118 118),(R u24 Z982 24)⟩,⟨Z1785,(R (R Z5572 u90 90) u107 107),Z1785,Z1785⟩,⟨(R u24 Z2874 24),Z6414,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z353,(R Z4036 u112 112),Z7064,Z353⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z5166 u107 107),Z7693,(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2038,(R (R Z5833 u112 112) u124 124),Z2038,Z2038⟩,⟨(R u63 Z3136 63),Z6587,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4400 u90 90) u107 107),Z7191,(R u76 Z608 76)⟩,⟨Z1296,(R Z5288 u112 112),Z7829,Z1296⟩,⟨Z2364,(R Z6034 u70 70),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R Z6724 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4766 u124 124),Z7343,(R u15 Z762 15)⟩,⟨Z1490,Z5416,Z1490,Z1490⟩,⟨(R (R Z2593 u116 116) u118 118),Z6174,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3551,Z6830,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R Z6981 u70 70),(R u65 Z130 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5057,Z7622,(R (R Z1019 u88 88) u116 116)⟩,⟨(R u36 Z1837 36),(R (R Z5604 u96 96) u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2943 113),Z6450,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4200 u90 90),Z7108,(R Z404 u88 88)⟩,⟨Z1181,(R Z5194 u90 90),(R Z7715 u116 116),Z1181⟩,⟨(R Z2105 u42 42),(R Z5868 u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3195,(R Z6618 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4470 u96 96),Z7229,(R u79 Z657 79)⟩,⟨Z1343,Z5315,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6070 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,Z6747,Z3327,Z3327⟩⟩,⟨⟨Z875,(R Z4788 u96 96),(R Z7381 u118 118),Z875⟩,⟨Z1509,Z5442,Z1509,Z1509⟩,⟨(R u36 Z2666 36),Z6220,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3596,(R Z6853 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R Z6890 u70 70),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4815 u90 90) u96 96),Z7443,Z940⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5498 u107 107),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2774 u38 38),Z6278,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7009 u70 70),(R u65 Z232 65)⟩,⟨Z1075,(R Z5088 u90 90),Z7651,Z1075⟩,⟨(R u102 Z1961 102),Z5701,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u106 Z2997 106),(R Z6522 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4270 u96 96),(R Z7134 u116 116),(R (R Z485 u12 12) u42 42)⟩,⟨(R u24 Z1202 24),(R Z5222 u90 90),(R Z7751 u116 116),(R u24 Z1202 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5982,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3233 63),(R Z6664 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4552 u96 96),Z7258,(R Z719 u70 70)⟩,⟨Z1394,(R Z5348 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z6776 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R (R Z6915 u70 70) u118 118),(R u1 Z36 1)⟩,⟨Z970,Z4846,(R Z7483 u116 116),Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5529 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2841 127),Z6322,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3990,Z7040,(R u15 Z309 15)⟩,⟨(R u24 Z1091 24),(R Z5125 u124 124),Z7674,(R u24 Z1091 24)⟩,⟨Z2010,(R (R Z5745 u96 96) u124 124),Z2010,Z2010⟩,⟨Z3086,(R Z6559 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4356 u112 112),(R Z7168 u118 118),(R u79 Z555 79)⟩,⟨(R Z1282 u90 90),(R Z5252 u107 107),(R Z7791 u116 116),(R Z1282 u90 90)⟩,⟨Z2330,(R Z6018 u116 116),Z2330,Z2330⟩,⟨(R u127 Z3258 127),(R Z6707 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4724 u124 124),(R Z7291 u116 116),(R u79 Z748 79)⟩,⟨Z1465,Z5394,Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6154,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,Z6817,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R (R Z6968 u70 70) u116 116),Z88⟩,⟨Z986,(R (R Z4890 u107 107) u112 112),Z7593,Z986⟩,⟨(R Z1814 u100 100),(R Z5578 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2906 u116 116) u118 118),Z6428,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z366,Z4048,Z7071,Z366⟩,⟨(R u24 Z1133 24),(R (R Z5179 u107 107) u112 112),Z7697,(R u24 Z1133 24)⟩,⟨(R u36 Z2048 36),(R (R Z5853 u107 107) u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3151 127),(R Z6592 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4411 u90 90),(R Z7200 u118 118),(R u76 Z612 76)⟩,⟨Z1300,(R Z5300 u107 107),(R (R Z7840 u116 116) u118 118),Z1300⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6042 u70 70),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3274 63),Z6731,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4770 u90 90),(R Z7350 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1496,(R (R Z5420 u90 90) u96 96),Z1496,Z1496⟩,⟨(R u49 Z2610 49),Z6188,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,Z6835,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3828,(R Z6985 u70 70),(R u36 Z154 36)⟩,⟨Z1025,Z5061,(R Z7631 u116 116),Z1025⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5628 u112 112),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2953 113),Z6456,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4230 u107 107),Z7112,(R u1 Z415 1)⟩,⟨(R u24 Z1186 24),Z5200,(R Z7720 u116 116),(R u24 Z1186 24)⟩,⟨(R u106 Z2116 106),(R Z5872 u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3200,Z6626,Z3200,Z3200⟩⟩,⟨⟨Z669,(R Z4524 u96 96),(R Z7235 u116 116),Z669⟩,⟨Z1355,(R Z5323 u112 112),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6078 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3355,Z6752,Z3355,Z3355⟩⟩,⟨⟨Z888,Z4796,(R Z7396 u116 116),Z888⟩,⟨Z1513,Z5451,Z1513,Z1513⟩,⟨(R u49 Z2701 49),(R Z6228 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3616,(R Z6860 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R (R Z6899 u70 70) u118 118),(R u65 Z19 65)⟩,⟨Z949,(R (R Z4822 u90 90) u112 112),(R Z7451 u118 118),Z949⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5504 u112 112) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2778 u38 38),(R Z6284 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R Z7018 u70 70),(R u65 Z239 65)⟩,⟨(R u24 Z1079 24),Z5099,(R Z7658 u118 118),(R u24 Z1079 24)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z5727 u96 96),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u63 Z3023 63),Z6535,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4302,Z7138,(R u76 Z496 76)⟩,⟨(R u24 Z1208 24),(R Z5232 u90 90),(R Z7763 u116 116),(R u24 Z1208 24)⟩,⟨(R u106 Z2180 106),Z5991,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3241 63),Z6672,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4638,Z7264,(R Z723 u70 70)⟩,⟨Z1399,(R Z5359 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2529 113),Z6122,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,Z6782,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R Z6925 u70 70),(R u1 Z40 1)⟩,⟨Z974,(R (R Z4853 u96 96) u107 107),Z7567,Z974⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5536 u90 90) u96 96) u107 107),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2850 127),(R Z6340 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3998,Z7044,(R u79 Z334 79)⟩,⟨Z1095,Z5137,(R Z7683 u118 118),Z1095⟩,⟨Z2025,(R (R Z5749 u96 96) u112 112),Z2025,Z2025⟩,⟨(R Z3094 u44 44),(R Z6564 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z599 76),Z4368,(R Z7172 u118 118),(R u76 Z599 76)⟩,⟨Z1287,(R Z5260 u96 96),(R Z7795 u116 116),Z1287⟩,⟨Z2343,(R Z6023 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3262 127),(R Z6712 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4752,Z7321,(R u79 Z752 79)⟩,⟨Z1470,(R (R Z5406 u107 107) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6160 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3525,Z6821,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R Z6972 u70 70),(R u65 Z115 65)⟩,⟨Z990,Z4895,(R Z7602 u116 116),Z990⟩,⟨(R u36 Z1821 36),(R (R Z5583 u90 90) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6438 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u24 Z372 24),Z4142,Z7096,(R u24 Z372 24)⟩,⟨Z1167,(R Z5185 u124 124),(R Z7703 u118 118),Z1167⟩,⟨(R u102 Z2059 102),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3162 127),Z6599,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4415 u90 90) u124 124),Z7218,(R u15 Z621 15)⟩,⟨Z1304,(R Z5307 u112 112),(R Z7850 u116 116),Z1304⟩,⟨(R u102 Z2382 102),(R Z6054 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3318,Z6736,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4778 u107 107),Z7355,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1501,(R Z5428 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2634 113),Z6196,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3574,Z6839,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z173,Z3842,(R (R Z6990 u70 70) u118 118),Z173⟩,⟨Z1048,Z5070,Z7635,Z1048⟩,⟨(R Z1893 u38 38),(R (R Z5648 u112 112) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2961,Z6472,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4241,Z7117,(R u65 Z446 65)⟩,⟨(R u24 Z1190 24),Z5205,(R Z7728 u118 118),(R u24 Z1190 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5954 u70 70),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3210,Z6639,Z3210,Z3210⟩⟩,⟨⟨Z688,(R Z4536 u96 96),Z7239,Z688⟩,⟨Z1366,(R Z5327 u90 90),Z1366,Z1366⟩,⟨(R Z2477 u44 44),(R (R Z6090 u70 70) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3375,Z6757,Z3375,Z3375⟩⟩,⟨⟨Z906,Z4800,Z7424,Z906⟩,⟨Z1517,(R (R Z5458 u96 96) u107 107),Z1517,Z1517⟩,⟨(R u49 Z2712 49),Z6242,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3632,Z6868,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z6904 u70 70),(R u65 Z24 65)⟩,⟨Z953,(R Z4827 u96 96),(R Z7459 u118 118),Z953⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5508 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3884,(R Z7023 u70 70),Z261⟩,⟨Z1083,(R (R Z5104 u90 90) u96 96),Z7663,Z1083⟩,⟨Z1990,(R Z5731 u96 96),Z1990,Z1990⟩,⟨(R u63 Z3037 63),Z6540,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R Z4308 u124 124),(R Z7149 u116 116),Z512⟩,⟨Z1242,(R Z5236 u96 96),(R Z7768 u118 118),Z1242⟩,⟨(R Z2210 u44 44),Z5998,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3250 127),(R Z6695 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4680 u107 107) u112 112),(R Z7275 u116 116),(R u15 Z735 15)⟩,⟨Z1407,(R Z5365 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2534 113),Z6131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R Z6791 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z6934 u70 70),(R u1 Z44 1)⟩,⟨Z978,(R (R Z4857 u96 96) u124 124),Z7577,Z978⟩,⟨Z1765,(R (R (R Z5540 u90 90) u96 96) u124 124),Z1765,Z1765⟩,⟨(R u24 Z2863 24),Z6402,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z343 79),Z4018,(R Z7050 u116 116),(R u79 Z343 79)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5144 u96 96) u112 112),(R Z7687 u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2030,(R (R Z5824 u107 107) u112 112),Z2030,Z2030⟩,⟨(R u63 Z3125 63),Z6570,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4378 u90 90) u96 96),Z7181,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1292,(R Z5265 u96 96),(R Z7816 u116 116),Z1292⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z6719 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4757 u96 96),Z7334,(R u79 Z757 79)⟩,⟨Z1479,(R Z5412 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2551 49),Z6166,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3545,(R Z6826 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R Z6976 u70 70),(R u65 Z126 65)⟩,⟨Z1004,(R Z4900 u112 112),Z7611,Z1004⟩,⟨(R u36 Z1828 36),(R Z5587 u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2921 49),Z6445,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4176 u112 112),(R Z7104 u116 116),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1176 u88 88),(R Z5190 u124 124),(R Z7710 u118 118),(R Z1176 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5863 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3166 127),Z6607,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4428 u96 96),(R Z7225 u118 118),(R u79 Z646 79)⟩,⟨Z1308,Z5311,Z1308,Z1308⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6063 u70 70),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3322,Z6741,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4783,(R Z7367 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1505,(R Z5432 u96 96),Z1505,Z1505⟩,⟨(R u36 Z2655 36),Z6206,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3589,(R Z6846 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3858,(R (R Z6998 u70 70) u116 116),(R u76 Z181 76)⟩,⟨Z1057,(R Z5074 u90 90),(R Z7641 u118 118),Z1057⟩,⟨(R u102 Z1900 102),(R Z5655 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2976,(R Z6488 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),(R Z4248 u124 124),Z7121,(R u65 Z452 65)⟩,⟨(R u24 Z1194 24),Z5209,(R Z7732 u118 118),(R u24 Z1194 24)⟩,⟨(R u106 Z2168 106),Z5960,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3222,(R Z6644 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z694,(R (R Z4540 u96 96) u112 112),(R Z7246 u118 118),Z694⟩,⟨Z1371,(R Z5335 u90 90),Z1371,Z1371⟩,⟨(R u49 Z2510 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,Z6764,Z3395,Z3395⟩⟩,⟨⟨Z913,(R Z4807 u107 107),Z7430,Z913⟩,⟨Z1534,(R (R Z5462 u96 96) u124 124),Z1534,Z1534⟩,⟨(R u113 Z2739 113),Z6250,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R Z6879 u118 118),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z6884 u70 70),(R u1 Z5 1)⟩,⟨Z934,Z4812,Z7437,Z934⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5495 u107 107) u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2762,Z6264,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3864,(R (R Z7006 u70 70) u116 116),(R u1 Z200 1)⟩,⟨Z1071,Z5085,Z7648,Z1071⟩,⟨(R u102 Z1951 102),(R (R Z5661 u96 96) u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2989 u42 42),Z6500,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4260 u90 90),Z7127,(R (R Z482 u12 12) u42 42)⟩,⟨(R u24 Z1199 24),Z5219,Z7740,(R u24 Z1199 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5970,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z3228 u118 118),Z6659,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z709,(R (R Z4547 u96 96) u124 124),(R Z7254 u116 116),Z709⟩,⟨Z1390,Z5340,Z1390,Z1390⟩,⟨(R u49 Z2518 49),Z6102,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,Z6771,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,(R Z6910 u70 70),(R u65 Z32 65)⟩,⟨Z966,(R Z4838 u96 96),(R Z7471 u116 116),Z966⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5519 u90 90) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),Z6312,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3986,(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z273 u38 38)⟩,⟨(R u24 Z1088 24),(R (R Z5113 u90 90) u124 124),(R Z7670 u116 116),(R u24 Z1088 24)⟩,⟨Z2006,(R (R Z5742 u96 96) u107 107),Z2006,Z2006⟩,⟨Z3075,Z6555,Z3075,Z3075⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4326 u96 96),Z7157,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1274,Z5246,(R Z7780 u118 118),Z1274⟩,⟨Z2302,Z6008,Z2302,Z2302⟩,⟨(R u127 Z3255 127),(R (R Z6702 u116 116) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4712 u112 112),(R Z7288 u118 118),(R u79 Z745 79)⟩,⟨Z1447,(R (R Z5371 u96 96) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6143,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3501,Z6811,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z6959 u70 70),(R u65 Z69 65)⟩,⟨(R u24 Z983 24),(R Z4881 u124 124),Z7587,(R u24 Z983 24)⟩,⟨Z1791,(R (R Z5574 u90 90) u107 107),Z1791,Z1791⟩,⟨(R u24 Z2875 24),Z6416,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z357,Z4038,(R Z7065 u116 116),Z357⟩,⟨Z1129,Z5169,(R Z7694 u116 116),Z1129⟩,⟨Z2039,(R Z5834 u112 112),Z2039,Z2039⟩,⟨(R u63 Z3137 63),Z6588,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4404 u90 90),Z7193,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1297,Z5289,(R (R Z7830 u116 116) u118 118),Z1297⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6036 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3271 63),(R Z6727 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4767,Z7345,(R u15 Z766 15)⟩,⟨Z1492,(R Z5417 u124 124),Z1492,Z1492⟩,⟨Z2594,Z6182,Z2594,Z2594⟩,⟨Z3553,Z6831,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3816,(R Z6982 u70 70),Z139⟩,⟨(R (R Z1021 u88 88) u116 116),Z5058,(R Z7627 u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5605 u96 96),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u113 Z2946 113),Z6452,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4210 u96 96),Z7109,(R (R Z405 u70 70) u88 88)⟩,⟨(R u24 Z1183 24),Z5195,(R Z7716 u118 118),(R u24 Z1183 24)⟩,⟨(R Z2107 u42 42),(R (R Z5869 u112 112) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3196,(R Z6620 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R Z4472 u96 96),Z7230,(R u79 Z658 79)⟩,⟨Z1344,(R Z5316 u96 96),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,Z6748,Z3351,Z3351⟩⟩,⟨⟨Z885,Z4791,Z7382,Z885⟩,⟨Z1510,(R Z5443 u96 96),Z1510,Z1510⟩,⟨(R u36 Z2667 36),(R Z6222 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3613,(R Z6854 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R Z6891 u70 70),(R u1 Z12 1)⟩,⟨Z941,(R Z4818 u90 90),Z7444,Z941⟩,⟨Z1553,(R Z5499 u112 112),Z1553,Z1553⟩,⟨Z2775,Z6279,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7012 u70 70),(R u65 Z233 65)⟩,⟨Z1076,Z5089,Z7653,Z1076⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5704 u112 112),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u106 Z3008 106),(R Z6524 u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4298 u112 112),(R Z7135 u118 118),(R u76 Z486 76)⟩,⟨(R u24 Z1203 24),(R Z5223 u90 90),(R Z7752 u118 118),(R u24 Z1203 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5984,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3234 63),(R Z6667 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z720,(R Z4628 u107 107),Z7261,Z720⟩,⟨Z1395,Z5349,Z1395,Z1395⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z6777 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z6916 u70 70),(R u1 Z37 1)⟩,⟨(R u24 Z971 24),(R Z4847 u124 124),(R (R Z7486 u116 116) u118 118),(R u24 Z971 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5530 u90 90) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),Z6335,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,Z7041,(R u15 Z320 15)⟩,⟨(R u24 Z1092 24),Z5126,(R Z7675 u116 116),(R u24 Z1092 24)⟩,⟨Z2015,(R Z5746 u96 96),Z2015,Z2015⟩,⟨Z3089,(R Z6560 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z593 76),Z4358,Z7169,(R u76 Z593 76)⟩,⟨(R Z1283 u90 90),(R Z5254 u112 112),(R Z7792 u118 118),(R Z1283 u90 90)⟩,⟨Z2339,(R Z6019 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R Z6708 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4728,(R Z7292 u118 118),(R u79 Z749 79)⟩,⟨Z1466,(R Z5395 u124 124),Z1466,Z1466⟩,⟨(R u49 Z2544 49),Z6155,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,Z6818,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R (R Z6969 u70 70) u118 118),(R u1 Z91 1)⟩,⟨(R u24 Z987 24),(R Z4891 u107 107),(R Z7594 u116 116),(R u24 Z987 24)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5579 u90 90) u124 124),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6434,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z368,Z4126,Z7078,Z368⟩,⟨(R u24 Z1135 24),(R Z5182 u107 107),Z7698,(R u24 Z1135 24)⟩,⟨(R u36 Z2049 36),(R Z5854 u107 107),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3152 127),(R Z6594 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R Z4412 u90 90),Z7215,Z618⟩,⟨Z1301,(R (R Z5301 u107 107) u124 124),(R Z7841 u116 116),Z1301⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6044 u70 70),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3292 127),Z6732,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4772,(R Z7351 u118 118),(R u79 Z786 79)⟩,⟨Z1497,(R Z5423 u90 90),Z1497,Z1497⟩,⟨Z2619,Z6192,Z2619,Z2619⟩,⟨Z3566,(R Z6836 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3829,(R Z6986 u70 70),(R u36 Z160 36)⟩,⟨Z1026,(R Z5062 u96 96),(R Z7632 u118 118),Z1026⟩,⟨Z1871,(R (R Z5639 u107 107) u112 112),Z1871,Z1871⟩,⟨(R u113 Z2955 113),Z6458,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4231 u107 107),Z7114,(R u1 Z426 1)⟩,⟨(R u24 Z1187 24),(R Z5202 u107 107),(R Z7721 u118 118),(R u24 Z1187 24)⟩,⟨(R u106 Z2119 106),Z5882,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3201,Z6627,Z3201,Z3201⟩⟩,⟨⟨Z671,(R (R Z4529 u96 96) u107 107),(R Z7236 u118 118),Z671⟩,⟨Z1362,Z5324,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩,⟨⟨Z889,(R Z4797 u124 124),(R Z7397 u118 118),Z889⟩,⟨Z1514,(R Z5452 u124 124),Z1514,Z1514⟩,⟨(R u49 Z2705 49),Z6230,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3618,(R Z6861 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z6900 u70 70),(R u65 Z20 65)⟩,⟨Z950,(R Z4823 u90 90),Z7452,Z950⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5505 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2779 u38 38),(R Z6286 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z244 u70 70),Z3881,(R (R Z7019 u70 70) u116 116),(R Z244 u70 70)⟩,⟨(R u24 Z1080 24),(R Z5100 u124 124),Z7659,(R u24 Z1080 24)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R Z5728 u96 96) u112 112),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u63 Z3024 63),Z6536,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4303,Z7141,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1235,(R (R Z5233 u90 90) u124 124),(R Z7764 u118 118),Z1235⟩,⟨(R u106 Z2181 106),Z5992,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3247 63),(R Z6690 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4644 u124 124),(R Z7269 u116 116),(R u15 Z727 15)⟩,⟨Z1401,Z5360,Z1401,Z1401⟩,⟨(R u113 Z2530 113),Z6124,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,Z6783,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3745,(R Z6928 u70 70),(R u1 Z41 1)⟩,⟨(R u24 Z975 24),(R Z4854 u96 96),Z7571,(R u24 Z975 24)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5537 u90 90) u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2852 127),(R Z6342 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4002,Z7045,(R u79 Z335 79)⟩,⟨Z1096,(R Z5140 u96 96),Z7684,Z1096⟩,⟨Z2027,(R (R Z5750 u96 96) u124 124),Z2027,Z2027⟩,⟨(R Z3095 u44 44),Z6566,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4372 u90 90),Z7176,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1289,(R (R Z5262 u96 96) u107 107),(R Z7796 u118 118),Z1289⟩,⟨Z2344,(R Z6024 u118 118),Z2344,Z2344⟩,⟨(R u127 Z3263 127),(R Z6713 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4753,(R Z7329 u116 116),(R u79 Z753 79)⟩,⟨Z1471,(R Z5408 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R Z6162 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,Z6822,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z6973 u70 70),(R u65 Z116 65)⟩,⟨Z994,Z4897,Z7604,Z994⟩,⟨(R u36 Z1822 36),(R (R Z5584 u90 90) u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6440 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z375,(R Z4146 u96 96),Z7097,Z375⟩,⟨Z1168,(R Z5187 u112 112),Z7704,Z1168⟩,⟨(R u102 Z2060 102),(R (R Z5859 u107 107) u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4416 u90 90) u124 124),Z7219,(R u15 Z622 15)⟩,⟨Z1305,(R (R Z5308 u112 112) u124 124),(R Z7851 u118 118),Z1305⟩,⟨(R u102 Z2383 102),(R Z6056 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3319,Z6737,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4780 u112 112),(R Z7359 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1502,(R (R Z5429 u90 90) u124 124),Z1502,Z1502⟩,⟨(R u113 Z2635 113),Z6198,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z6841,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3847,(R Z6991 u70 70),(R u76 Z175 76)⟩,⟨Z1051,(R Z5071 u124 124),Z7636,Z1051⟩,⟨(R Z1894 u38 38),(R Z5649 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,(R Z6482 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4242,Z7118,(R u65 Z447 65)⟩,⟨(R u24 Z1191 24),(R Z5206 u124 124),Z7729,(R u24 Z1191 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5955 u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3213,Z6640,Z3213,Z3213⟩⟩,⟨⟨Z689,(R (R Z4537 u96 96) u112 112),Z7241,Z689⟩,⟨Z1367,(R Z5328 u90 90),Z1367,Z1367⟩,⟨Z2478,(R (R Z6091 u70 70) u116 116),Z2478,Z2478⟩,⟨Z3376,(R Z6761 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z909,Z4801,Z7425,Z909⟩,⟨Z1518,(R Z5459 u96 96),Z1518,Z1518⟩,⟨(R u49 Z2717 49),Z6244,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3633,Z6870,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R Z6905 u70 70),(R u65 Z25 65)⟩,⟨Z960,(R Z4832 u107 107),Z7460,Z960⟩,⟨(R u24 Z1617 24),(R Z5509 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 Z2815 63),Z6302,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z268,Z3885,(R (R Z7024 u70 70) u116 116),Z268⟩,⟨Z1084,(R (R Z5109 u90 90) u107 107),(R Z7664 u116 116),Z1084⟩,⟨Z1999,(R (R Z5738 u96 96) u107 107),Z1999,Z1999⟩,⟨(R u127 Z3057 127),Z6543,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4310,Z7151,(R u15 Z524 15)⟩,⟨Z1248,(R Z5241 u107 107),Z7772,Z1248⟩,⟨(R Z2212 u44 44),Z6000,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6696 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4688 u107 107) u124 124),(R Z7276 u118 118),(R u15 Z741 15)⟩,⟨Z1409,(R (R Z5367 u96 96) u107 107),Z1409,Z1409⟩,⟨(R u113 Z2535 113),Z6132,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,Z6806,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z6935 u70 70),(R u1 Z45 1)⟩,⟨Z979,(R Z4858 u96 96),Z7581,Z979⟩,⟨(R u36 Z1770 36),(R (R Z5541 u90 90) u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u24 Z2866 24),Z6404,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4028 u107 107),(R Z7051 u118 118),(R u79 Z344 79)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z5145 u96 96),Z7688,(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u36 Z2035 36),(R Z5825 u107 107),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3126 63),Z6572,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4379 u90 90) u96 96),(R Z7185 u116 116),(R u76 Z605 76)⟩,⟨Z1293,(R (R Z5266 u96 96) u124 124),(R Z7817 u118 118),Z1293⟩,⟨Z2351,(R Z6030 u70 70),Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z6720 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,Z4763,Z7339,Z758⟩,⟨Z1481,(R (R Z5413 u112 112) u124 124),Z1481,Z1481⟩,⟨(R u113 Z2575 113),Z6168,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3546,(R Z6827 u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R Z6978 u70 70),(R u65 Z127 65)⟩,⟨Z1010,(R Z4901 u124 124),(R Z7615 u116 116),Z1010⟩,⟨(R u36 Z1830 36),(R Z5600 u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2926 49),Z6446,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z401 u70 70),Z4188,(R Z7105 u118 118),(R Z401 u70 70)⟩,⟨(R Z1177 u88 88),Z5191,Z7711,(R Z1177 u88 88)⟩,⟨Z2083,(R (R Z5864 u112 112) u124 124),Z2083,Z2083⟩,⟨Z3177,Z6614,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4456 u112 112),Z7226,(R u79 Z647 79)⟩,⟨Z1310,(R Z5312 u124 124),Z1310,Z1310⟩,⟨(R u106 Z2393 106),(R Z6064 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3324,Z6744,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4784,(R Z7374 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1506,(R Z5439 u112 112),Z1506,Z1506⟩,⟨(R u36 Z2661 36),Z6212,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3591,Z6847,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3859,(R (R Z6999 u70 70) u118 118),(R u76 Z184 76)⟩,⟨Z1058,Z5076,Z7642,Z1058⟩,⟨(R u102 Z1901 102),(R (R Z5657 u96 96) u107 107),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2978,Z6490,Z2978,Z2978⟩⟩,⟨⟨Z455,Z4252,Z7122,Z455⟩,⟨(R u24 Z1195 24),Z5210,Z7734,(R u24 Z1195 24)⟩,⟨(R u106 Z2169 106),Z5962,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3224 u118 118),(R Z6646 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z695,(R Z4542 u96 96),Z7247,Z695⟩,⟨Z1376,(R (R Z5336 u90 90) u112 112),Z1376,Z1376⟩,⟨(R u49 Z2511 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,Z6766,Z3397,Z3397⟩⟩,⟨⟨(R Z914 u90 90),Z4808,(R Z7431 u116 116),(R Z914 u90 90)⟩,⟨Z1535,(R Z5463 u96 96),Z1535,Z1535⟩,⟨(R u113 Z2743 113),Z6254,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z6880,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R Z6888 u70 70),(R u1 Z6 1)⟩,⟨Z935,(R Z4813 u90 90),(R Z7441 u116 116),Z935⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5496 u107 107),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2764,Z6268,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R (R Z7007 u70 70) u118 118),(R u1 Z201 1)⟩,⟨Z1072,(R Z5086 u124 124),(R Z7649 u116 116),Z1072⟩,⟨(R u102 Z1952 102),(R Z5662 u96 96),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2990 u42 42),Z6518,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4262,Z7128,(R (R Z483 u12 12) u42 42)⟩,⟨(R u24 Z1200 24),(R Z5220 u124 124),(R Z7745 u116 116),(R u24 Z1200 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5978,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3229 u118 118),Z6660,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z716,(R (R Z4548 u96 96) u124 124),(R Z7255 u118 118),Z716⟩,⟨Z1392,(R Z5341 u96 96),Z1392,Z1392⟩,⟨(R u49 Z2519 49),Z6104,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3420,Z6772,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z6913 u70 70),(R u65 Z34 65)⟩,⟨Z967,(R Z4843 u107 107),(R Z7472 u118 118),Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),Z6314,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3987,(R (R Z7035 u70 70) u116 116),Z300⟩,⟨(R u24 Z1089 24),(R Z5114 u90 90),(R Z7671 u118 118),(R u24 Z1089 24)⟩,⟨Z2007,(R (R Z5743 u96 96) u112 112),Z2007,Z2007⟩,⟨Z3080,Z6556,Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4328 u96 96),Z7162,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1277,(R Z5247 u96 96),Z7781,Z1277⟩,⟨Z2303,Z6015,Z2303,Z2303⟩,⟨(R u127 Z3256 127),(R (R Z6704 u116 116) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4716 u112 112) u124 124),Z7289,(R u79 Z746 79)⟩,⟨Z1452,(R Z5372 u96 96),Z1452,Z1452⟩,⟨Z2541,Z6144,Z2541,Z2541⟩,⟨Z3505,(R Z6815 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R Z6960 u70 70),(R u65 Z71 65)⟩,⟨Z984,Z4882,Z7588,Z984⟩,⟨(R (R Z1812 u100 100) u107 107),(R (R (R Z5575 u90 90) u107 107) u124 124),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u24 Z2878 24),Z6418,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z359 24),Z4040,Z7067,(R u24 Z359 24)⟩,⟨(R u24 Z1130 24),Z5171,(R Z7695 u118 118),(R u24 Z1130 24)⟩,⟨Z2040,(R Z5835 u124 124),Z2040,Z2040⟩,⟨(R u63 Z3139 63),(R Z6590 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4408 u90 90) u112 112),Z7195,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1298,(R Z5290 u124 124),(R Z7831 u116 116),Z1298⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6038 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3272 63),(R (R Z6728 u70 70) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4768,Z7346,(R u15 Z767 15)⟩,⟨Z1494,(R Z5418 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z6184,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,Z6832,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R Z6983 u70 70),Z141⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5059 u90 90),Z7629,(R (R Z1022 u88 88) u116 116)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5606 u96 96) u124 124),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2947 113),Z6454,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R Z4211 u96 96),Z7110,Z406⟩,⟨(R u24 Z1184 24),Z5196,Z7717,(R u24 Z1184 24)⟩,⟨(R Z2108 u42 42),(R Z5870 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3197,(R Z6622 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R Z4500 u112 112),Z7231,(R u79 Z659 79)⟩,⟨Z1349,Z5319,Z1349,Z1349⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6075 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z6749,Z3352,Z3352⟩⟩,⟨⟨Z886,(R Z4793 u107 107),(R Z7392 u116 116),Z886⟩,⟨Z1511,(R Z5448 u107 107),Z1511,Z1511⟩,⟨Z2669,(R Z6224 u116 116),Z2669,Z2669⟩,⟨Z3614,Z6855,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R Z6894 u70 70),(R u1 Z15 1)⟩,⟨Z943,(R (R Z4820 u90 90) u107 107),Z7446,Z943⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5500,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2776 u38 38),Z6280,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R (R Z7013 u70 70) u116 116),(R u65 Z237 65)⟩,⟨(R u24 Z1077 24),(R Z5091 u96 96),Z7656,(R u24 Z1077 24)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z5705 u124 124),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6532,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4300 u112 112),Z7136,(R u106 (R u76 Z489 76) 106)⟩,⟨(R u24 Z1204 24),(R (R Z5224 u90 90) u96 96),Z7753,(R u24 Z1204 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5986,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3237 63),(R Z6668 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4634 u112 112),(R Z7262 u116 116),(R Z721 u70 70)⟩,⟨Z1396,(R Z5350 u124 124),Z1396,Z1396⟩,⟨(R u113 Z2527 113),Z6118,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6778,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z6920 u70 70),(R u1 Z38 1)⟩,⟨Z972,Z4848,(R Z7487 u116 116),Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5531 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2847 127),Z6336,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3994 u90 90),Z7042,(R u79 Z328 79)⟩,⟨Z1093,(R Z5127 u96 96),(R Z7676 u118 118),Z1093⟩,⟨Z2016,(R (R Z5747 u96 96) u112 112),Z2016,Z2016⟩,⟨(R Z3092 u44 44),(R Z6562 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z594 76),Z4360,(R (R Z7170 u116 116) u118 118),(R u76 Z594 76)⟩,⟨(R Z1285 u90 90),Z5255,Z7793,(R Z1285 u90 90)⟩,⟨Z2341,(R Z6020 u116 116),Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R Z6710 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4732 u124 124),Z7296,(R u79 Z750 79)⟩,⟨Z1468,Z5396,Z1468,Z1468⟩,⟨(R u49 Z2545 49),Z6156,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3521,Z6819,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z6970 u70 70),(R u1 Z92 1)⟩,⟨(R u24 Z988 24),(R (R Z4892 u107 107) u124 124),(R Z7595 u118 118),(R u24 Z988 24)⟩,⟨(R Z1817 u107 107),(R (R Z5581 u90 90) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6435,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u24 Z369 24),Z4132,Z7081,(R u24 Z369 24)⟩,⟨(R u24 Z1136 24),(R Z5183 u112 112),Z7701,(R u24 Z1136 24)⟩,⟨Z2050,(R Z5856 u107 107),Z2050,Z2050⟩,⟨(R u127 Z3153 127),(R Z6595 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4413 u90 90) u124 124),Z7216,(R u15 Z619 15)⟩,⟨Z1302,(R Z5303 u112 112),(R Z7842 u118 118),Z1302⟩,⟨(R u106 Z2380 106),(R Z6050 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z6733,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4773 u96 96),Z7352,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1499,(R (R Z5425 u90 90) u107 107),Z1499,Z1499⟩,⟨(R u113 Z2632 113),Z6194,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3570,(R Z6837 u118 118),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,(R Z6988 u70 70),(R Z162 u12 12)⟩,⟨Z1044,Z5065,Z7633,Z1044⟩,⟨Z1885,(R Z5640 u107 107),Z1885,Z1885⟩,⟨(R u113 Z2956 113),Z6460,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4232 u107 107),(R Z7115 u116 116),(R u65 Z437 65)⟩,⟨(R u24 Z1188 24),Z5203,Z7722,(R u24 Z1188 24)⟩,⟨Z2128,Z5891,Z2128,Z2128⟩,⟨Z3203,Z6628,Z3203,Z3203⟩⟩,⟨⟨Z679,(R (R Z4531 u96 96) u107 107),Z7237,Z679⟩,⟨Z1363,(R Z5325 u124 124),Z1363,Z1363⟩,⟨(R Z2475 u44 44),(R Z6087 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3372,Z6754,Z3372,Z3372⟩⟩,⟨⟨Z902,Z4798,Z7412,Z902⟩,⟨Z1515,Z5453,Z1515,Z1515⟩,⟨(R u49 Z2706 49),Z6232,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R Z6866 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z6901 u70 70),(R u65 Z21 65)⟩,⟨Z951,(R (R Z4824 u90 90) u124 124),Z7454,Z951⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5506 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R Z6288 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z249,Z3882,(R (R Z7020 u70 70) u118 118),Z249⟩,⟨Z1081,Z5101,Z7660,Z1081⟩,⟨Z1977,(R Z5729 u96 96),Z1977,Z1977⟩,⟨(R u63 Z3025 63),Z6538,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4304,(R Z7142 u116 116),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1236,(R Z5234 u90 90),(R (R Z7766 u116 116) u118 118),Z1236⟩,⟨(R u106 Z2182 106),Z5994,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3248 127),(R Z6692 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4648,(R Z7270 u118 118),(R u15 Z728 15)⟩,⟨Z1403,(R Z5361 u124 124),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z6128,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z6784,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R (R Z6929 u70 70) u116 116),(R u1 Z42 1)⟩,⟨(R u24 Z976 24),(R (R Z4855 u96 96) u112 112),(R Z7575 u116 116),(R u24 Z976 24)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5538 u90 90) u96 96) u112 112),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2855,(R Z6344 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),(R Z4006 u96 96),Z7046,(R u79 Z340 79)⟩,⟨Z1107,(R (R Z5142 u96 96) u107 107),(R (R Z7685 u116 116) u118 118),Z1107⟩,⟨Z2028,(R Z5751 u96 96),Z2028,Z2028⟩,⟨(R Z3096 u44 44),Z6567,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4376 u90 90),Z7177,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1290,(R Z5263 u96 96),(R Z7812 u116 116),Z1290⟩,⟨Z2345,Z6026,Z2345,Z2345⟩,⟨Z3264,(R Z6714 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),(R Z4754 u90 90),Z7331,(R u79 Z754 79)⟩,⟨Z1473,Z5409,Z1473,Z1473⟩,⟨(R u49 Z2549 49),(R Z6163 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,Z6823,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R Z6974 u70 70),(R u65 Z117 65)⟩,⟨Z998,(R Z4898 u112 112),(R Z7609 u116 116),Z998⟩,⟨(R u36 Z1824 36),(R Z5585 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2912,(R Z6442 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z386,(R Z4148 u96 96),Z7098,Z386⟩,⟨Z1171,(R (R Z5188 u112 112) u124 124),Z7708,Z1171⟩,⟨Z2066,(R (R Z5860 u107 107) u124 124),Z2066,Z2066⟩,⟨(R u127 Z3164 127),Z6602,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4420 u90 90),Z7220,(R u15 Z634 15)⟩,⟨Z1306,(R Z5309 u112 112),(R (R Z7852 u116 116) u118 118),Z1306⟩,⟨Z2384,(R Z6060 u70 70),Z2384,Z2384⟩,⟨Z3320,Z6738,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4781,(R Z7360 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1503,(R Z5430 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2636 113),Z6200,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z6844,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3848,(R Z6992 u70 70),(R u76 Z178 76)⟩,⟨Z1052,Z5072,Z7639,Z1052⟩,⟨(R Z1896 u38 38),(R Z5650 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2966,(R Z6484 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z4243,Z7119,(R u65 Z449 65)⟩,⟨(R u24 Z1192 24),Z5207,(R (R Z7730 u116 116) u118 118),(R u24 Z1192 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5956 u70 70),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3216,(R Z6642 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z690,(R (R Z4538 u96 96) u112 112),Z7244,Z690⟩,⟨Z1369,(R (R Z5329 u90 90) u96 96),Z1369,Z1369⟩,⟨(R Z2479 u44 44),(R (R Z6092 u70 70) u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3378,(R Z6762 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z911 u90 90),(R Z4802 u96 96),Z7426,(R Z911 u90 90)⟩,⟨Z1519,(R (R Z5460 u96 96) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2719 49),Z6246,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R Z6871 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,(R Z6906 u70 70),(R u65 Z28 65)⟩,⟨Z961,(R Z4834 u112 112),Z7464,Z961⟩,⟨Z1629,(R (R Z5510 u90 90) u96 96),Z1629,Z1629⟩,⟨(R u63 Z2823 63),Z6304,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R (R Z7031 u70 70) u116 116),(R Z270 u38 38)⟩,⟨Z1085,(R Z5110 u90 90),(R Z7665 u118 118),Z1085⟩,⟨Z2001,(R (R (R Z5739 u96 96) u107 107) u112 112),Z2001,Z2001⟩,⟨(R u127 Z3062 127),Z6544,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4316 u90 90),Z7154,(R u15 Z529 15)⟩,⟨Z1259,(R Z5243 u112 112),(R Z7773 u116 116),Z1259⟩,⟨(R Z2214 u44 44),Z6002,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3252 127),Z6698,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4692 u107 107),Z7277,(R u79 Z742 79)⟩,⟨Z1412,(R Z5368 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,Z6807,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z6939 u70 70),(R u65 Z63 65)⟩,⟨Z980,(R Z4877 u107 107),Z7584,Z980⟩,⟨(R u36 Z1771 36),(R Z5563 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2871,Z6410,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z346 79),Z4032,Z7052,(R u79 Z346 79)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5146 u96 96) u124 124),Z7689,(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u36 Z2036 36),(R Z5828 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3127 63),Z6576,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4380 u90 90) u96 96),(R Z7186 u118 118),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1294,(R Z5267 u96 96),(R Z7827 u116 116),Z1294⟩,⟨Z2352,(R Z6031 u70 70),Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R Z6721 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4764 u112 112),(R Z7340 u116 116),(R u15 Z760 15)⟩,⟨Z1482,(R Z5414 u112 112),Z1482,Z1482⟩,⟨(R u113 Z2576 113),Z6170,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3547,Z6828,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R (R Z6979 u70 70) u116 116),(R u65 Z128 65)⟩,⟨(R Z1017 u88 88),Z4902,(R Z7616 u118 118),(R Z1017 u88 88)⟩,⟨(R u36 Z1831 36),(R (R Z5602 u96 96) u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2932 49),Z6447,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4190,Z7106,(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1179 u88 88),(R Z5192 u124 124),Z7712,(R Z1179 u88 88)⟩,⟨Z2096,(R Z5865 u112 112),Z2096,Z2096⟩,⟨Z3191,Z6615,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z648 79),(R Z4464 u124 124),Z7227,(R u79 Z648 79)⟩,⟨Z1313,(R Z5313 u90 90),Z1313,Z1313⟩,⟨(R u102 Z2394 102),(R Z6066 u70 70),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3325,(R Z6745 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4785 u90 90),Z7379,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1507,Z5440,Z1507,Z1507⟩,⟨(R u36 Z2664 36),Z6218,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3593,Z6849,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3860,(R Z7000 u70 70),(R Z190 u100 100)⟩,⟨Z1063,(R Z5077 u96 96),Z7643,Z1063⟩,⟨(R u102 Z1906 102),(R Z5658 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2980,Z6492,Z2980,Z2980⟩⟩,⟨⟨Z459,Z4254,Z7124,Z459⟩,⟨(R u24 Z1196 24),(R Z5211 u96 96),Z7737,(R u24 Z1196 24)⟩,⟨(R u106 Z2170 106),Z5964,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3225 u118 118),(R Z6647 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z697,(R Z4544 u96 96),Z7248,Z697⟩,⟨Z1382,(R Z5337 u90 90),Z1382,Z1382⟩,⟨(R u49 Z2513 49),(R Z6098 u70 70),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3412,Z6767,Z3412,Z3412⟩⟩,⟨⟨(R Z915 u90 90),(R Z4809 u112 112),(R Z7432 u118 118),(R Z915 u90 90)⟩,⟨Z1536,(R Z5484 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2744 113),Z6255,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,(R (R Z6881 u116 116) u118 118),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37644 ok37644)
