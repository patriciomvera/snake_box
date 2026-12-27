import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s32220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 8117540277710028996676) (lf 90117)) (node (lf 7046897673) (lf 9150503890549486485550) (lf 7046897673) (lf 7046897673)) (node (lf 59928551661581) (lf 1004410480183771174) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 990885382684229668) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476787339) (lf 1008905283517022260) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 900819986669961270) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 15571083368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 6567806593440074252326) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 6715317483540607893520) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 131954281152576) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 7231952413996934955016) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 118758665027626) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 95667980976156) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 16643981396) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 9002758782482003574796) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 8117513249515194957880) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3195253) (lf 8560262136579375169606) (lf 1597579)) (node (lf 129204361715851) (lf 819754093865517108) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028197556295) (lf 1044940128856637490) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 972878680487821348) (lf 1974385) (lf 1974385))) (node (node (lf 10537279629) (lf 927843788759089210) (lf 10537279629) (lf 10537279629)) (node (lf 16443187381) (lf 9150666024534118629430) (lf 16443187381) (lf 16443187381)) (node (lf 136903762043081) (lf 630578717038575624) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528306077785) (lf 7231952430489609371686) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 7527082309176361648144) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 1117002666804412488) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 7748515291257270468616) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034801) (lf 1098976173398392882) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 7896071240443822080028) (lf 1826967) (lf 1826967)) (node (lf 57730333745221) (lf 882810539452432392) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 9395732492) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440961) (lf 990899676335603772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3408255) (lf 129756465823826) (lf 1105927)) (node (lf 16040452239) (lf 7896107282434980642868) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 122608700391484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 972885277557686308) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 918844286085726280) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 882780298319003656) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 8560172046994641551398) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14564139145) (lf 7527172381168909221904) (lf 14564139145) (lf 14564139145)) (node (lf 1597507) (lf 981896874993287244) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 120955406614536) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 8707908135768241799218) (lf 3219847) (lf 3219847))) (node (node (lf 1843361) (lf 9150512887853136592924) (lf 1843361) (lf 1843361)) (node (lf 1044953874296258756) (lf 1004410478438940684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8255283307) (lf 115458116829196) (lf 8255283307) (lf 8255283307)) (node (lf 3457353) (lf 15838576700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899086345) (lf 89620667334684) (lf 9003002015344788996178) (lf 4899086345)) (node (lf 63225878437907) (lf 8265105214304626065460) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672078421) (lf 1098986074036666436) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305913909) (lf 15570108452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956873) (lf 13825761358) (lf 9731956873) (lf 9731956873)) (node (lf 16711622839) (lf 9150512907644345892928) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767885) (lf 8117315064743311228936) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255332443) (lf 8560280133385698639910) (lf 8255332443) (lf 8255332443))) (node (node (lf 8043618171440365453450) (lf 1008885487811330064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342661) (lf 13825114190) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 76969840771084) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 8707746009480191049784) (lf 3490077) (lf 3490077))) (node (node (lf 127005338427527) (lf 7379508373079091216430) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 108864469516324) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 801731996492808228) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 111063828348996) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 8560280149878373056580) (lf 77978150488493595035746308)) (node (lf 1333122668064702472) (lf 11677630510) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 112713566560397) (lf 1099000915765919782) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 882803388063301668) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624500363) (lf 13087703092) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 109963377180726) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882133) (lf 972892981051457618) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 93469628776486) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286277) (lf 7895909104260166680592) (lf 1286277) (lf 1286277)) (node (lf 1126004372998078618) (lf 7896125307828606435400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 8560117987306438590472) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 8117513241818613563434) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 98966515908636) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 131956428636256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 97865930522636) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 8117540271112959230008) (lf 3326259) (lf 3326259)))) (node (node (node (lf 872488965) (lf 3252619) (lf 118760812511306) (lf 872488965)) (node (lf 15906201741) (lf 8264979113515059462196) (lf 15906201741) (lf 15906201741)) (node (lf 113813078204559) (lf 1004410481391730744) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 1098979471933243428) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13758472325) (lf 918841539252813888) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407757334) (lf 105565599039546) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 7453115184498247565320) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950943320) (lf 8707691956389057855526) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905047) (lf 7084369458605781860368) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 117661166649416) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 7969885250431186681906) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 7527172387765978988572) (lf 2214830097) (lf 2214830097)) (node (lf 12101532535098123534344) (lf 1004413776705437704) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803301) (lf 1062926485121630220) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 13288128572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 129756868477016) (lf 10134560903)) (node (lf 1433745) (lf 7600977391653600460852) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 120959097602108) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 1098986069003108388) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 1008916280780783688) (lf 13892968591) (lf 13892968591)) (node (lf 4362543159) (lf 8265042170506912530496) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675210) (lf 972852292208590856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 8560181054193896308774) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 9150485859658302554128) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 13690896460) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 8117513223126915891208) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 12348522552) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 1080949679992766492) (lf 352291) (lf 352291)) (node (lf 1044953874296258696) (lf 1062972117002059788) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8255266891) (lf 129751768203276) (lf 8255266891) (lf 8255266891)) (node (lf 3359055) (lf 990910671452045372) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9731907717) (lf 927848737299611694) (lf 8707854113463434182744) (lf 9731907717)) (node (lf 100617462112403) (lf 123157382692916) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106587207) (lf 1044943978019749958) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 990907372917112868) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1204243) (lf 981902379597906006) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 1008911876090396736) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977997) (lf 7231889363602151653384) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846315707) (lf 9003056034351061729318) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 9150548910053085855760) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026930679425286276) (lf 1008923970718318676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 972854491231846412) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 9002902921859335503928) (lf 3227941) (lf 3227941))) (node (node (lf 1035923583015338118) (lf 8264952088618760306734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 1564708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639371844329750628) (lf 909818389160312868) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3539291) (lf 9002920942854914785348) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 9003056050843736145988) (lf 1335429)) (node (lf 10994736881380117200906) (lf 9150593962542034059310) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793800333) (lf 860288695843356722) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 990889780730806308) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000833945388945089052676) (lf 927848737836482614) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538930286629) (lf 8265060179407863906358) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332425) (lf 1099000918718709842) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880247) (lf 8707628905994274553894) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516678788) (lf 9150287701274697891856) (lf 98966516678788) (lf 98966516678788)) (node (lf 35738222026781) (lf 9150503904843137646664) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800609) (lf 9127297032) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056383) (lf 828760191998033970) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 9150404801462079504412) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 1004379691844468744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 7748461250260765179916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 9003002001051137835064) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 134153975529546) (lf 4630618117)) (node (lf 61026049810471) (lf 7600923348458071916596) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 14966784056) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 120952453562404) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973575) (lf 1008911880586788928) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669479) (lf 112162668904506) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 8559919828922833928200) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 11140562982) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376969) (lf 100065222246416) (lf 12416376969) (lf 12416376969)) (node (lf 11806492703664705601592) (lf 123158724870216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 120958225186866) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830161) (lf 9150485866255372320796) (lf 6509830161) (lf 6509830161)) (node (lf 110514274869385) (lf 990896930509520904) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 7969876222341210996748) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260741) (lf 972888576092618812) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 134155183489116) (lf 13355835527)) (node (lf 1974417) (lf 8855355988668131672116) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 1004411581708681284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1098987168514752548) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 13423370312) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023605) (lf 7600977398250670227520) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1098953083654012936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 118758396592166) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537361547) (lf 7896125277042280857616) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 8265123241897275113548) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 9002983960264349253640) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 1044936275599523896) (lf 3326221) (lf 3326221))) (node (node (lf 1466531) (lf 8265123215508996046876) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 105015306240036) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 8117540246923703418892) (lf 15906726091) (lf 15906726091)) (node (lf 3539279) (lf 1098999263142838332) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1138699) (lf 819754099167117364) (lf 8707908158857985982556) (lf 1138699)) (node (lf 133602810945683) (lf 7379562420672666271798) (lf 133602810945683) (lf 133602810945683)) (node (lf 103367511432038939215052822) (lf 1044946177043005514) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205941) (lf 1044953867785797668) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237139) (lf 14631329882) (lf 1237139) (lf 1237139)) (node (lf 67624059232307) (lf 8265105220901695832128) (lf 67624059232307) (lf 67624059232307)) (node (lf 123160135155916) (lf 7231925392399170682888) (lf 123160135155916) (lf 123160135155916)) (node (lf 1130536563082215610) (lf 9002812842170206535722) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85837127663781805736280076) (lf 9150593946049359642640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 1008926169741606996) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008067021611204) (lf 6272640659568023879692) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424553) (lf 8707773031077955321912) (lf 3424553) (lf 3424553))) (node (node (lf 2617548809) (lf 7527136368864564609070) (lf 2617548809) (lf 2617548809)) (node (lf 51132458688581) (lf 118760074313764) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639371844329701452) (lf 990883183660941348) (lf 1639371844329701452) (lf 1639371844329701452)) (node (lf 3440993) (lf 127556503011396) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 120959567364166) (lf 1335431)) (node (lf 12550758539) (lf 6863008549512073887796) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 882810542271004722) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 882806686598234148) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940491) (lf 12215148598) (lf 9731940491) (lf 9731940491)) (node (lf 11363716799950966136882) (lf 1116992771199762486) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12691900403601495457864) (lf 1099000919121363032) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9150697582724241866934) (lf 7231925408891845099558) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 8855220860888101011472) (lf 1237139) (lf 1237139)) (node (lf 1423172670715281460) (lf 963880277192114248) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 12987084341976450695200) (lf 1098953083654209544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 8560118010396182773810) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 860285394489851912) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 8707691942095406694412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309885) (lf 909834881834975292) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 8707908148962381332554) (lf 13221568645)) (node (lf 11745452175) (lf 105565196386356) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 1044940129259290680) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 891820483057057828) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 12885426211) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 9150593969139103825978) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 765686706262540296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 1062940778772791334) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1515657) (lf 7527136352371890192400) (lf 1515657) (lf 1515657)) (node (lf 12953526433) (lf 7896134317226884448332) (lf 12953526433) (lf 12953526433)) (node (lf 1876131) (lf 8560199052099731406856) (lf 1876131) (lf 1876131)) (node (lf 1157561459784024256) (lf 8117540267814424346674) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12953329821) (lf 8265060165114212745244) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 1099000913752653832) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465800) (lf 108861046964236) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211591) (lf 14093533244) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 8117540285406610391122) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 963869282075836468) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 1004418178778546244) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 1098989367538040868) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 13691543628) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416639157) (lf 9150503900445091135552) (lf 12416639157) (lf 12416639157)) (node (lf 53332555816989) (lf 747672308961034248) (lf 53332555816989) (lf 53332555816989)) (node (lf 9187586568371679461560) (lf 134151559610406) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698111123) (lf 927820693713305616) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 123158993305676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8707908112678497615880) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 7748515317645549535288) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 9150666010240467468316) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 12818284580) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 8707854071681992327180) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 7969885260326791331908) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597722763) (lf 927840490224205876) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 8265006136212335362102) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 14967046232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117027414004498612) (lf 1098999263142838308) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 8855446067257749012544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666272924) (lf 8117369107938839773192) (lf 121510666272924) (lf 121510666272924)) (node (lf 1007735) (lf 7969876238833885413418) (lf 1007735) (lf 1007735))) (node (node (lf 14832378013) (lf 136349106503696) (lf 14832378013) (lf 14832378013)) (node (lf 118211393167559) (lf 1117015860944044116) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 7231871351402665394188) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 127555697705016) (lf 3162411) (lf 3162411))) (node (node (lf 7046750217) (lf 900815588623450158) (lf 7046750217) (lf 7046750217)) (node (lf 51132458688525) (lf 134153237332004) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177933) (lf 93462515236900) (lf 16175177933) (lf 16175177933)) (node (lf 3539297) (lf 8117513256112264724548) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 8560262135479863541828) (lf 155653)) (node (lf 1333122668064718884) (lf 112161863598126) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 59929625468941) (lf 1004413778718703654) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 1044928579017981988) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 12080021539) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7896107283534492270646) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 15839518828) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 765703200144965670) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286291) (lf 7084252365015470014480) (lf 1286291) (lf 1286291)) (node (lf 138001260044443) (lf 136352327729216) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 101164197019656) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 120957688315946) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 7084360458003596869660) (lf 221207) (lf 221207)) (node (lf 127007083520135) (lf 9150593984532266614870) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 765688906493804556) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 8560235107285029503032) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3277173) (lf 9002983994349209714758) (lf 1335443)) (node (lf 8633913991695749628042) (lf 100067638165556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339945998) (lf 105015708975160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 990893079265738788) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112710479126669) (lf 12483584058) (lf 112710479126669) (lf 112710479126669)) (node (lf 134152768102578) (lf 136351656640566) (lf 134152768102578) (lf 134152768102578)) (node (lf 14564384969) (lf 6124949611188743929864) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077753) (lf 101166210285606) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 810727103401459728) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 13422461000) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 7969876220142187741192) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 107764085456946) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564815) (lf 8265006121918684200988) (lf 1564815) (lf 1564815)) (node (lf 48933166948361) (lf 1004410478170505224) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803303) (lf 972854491232043020) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473729) (lf 1044942872669356092) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 134154512400466) (lf 4764803079)) (node (lf 96218744414351) (lf 8265042163909842763828) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 122609103093820) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 990899676335603748) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 927851487487967304) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558581) (lf 7527172407557188288576) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733373595) (lf 891787497707962376) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283609) (lf 8707745999584586399782) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 972878685320429704) (lf 900799095949033488) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 565315) (lf 1008918473160163404) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 9003056040948131495986) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 113260167282716) (lf 15100813457) (lf 15100813457)) (node (lf 972888033719779464) (lf 14966423564) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742795) (lf 118756651761676) (lf 7315742795) (lf 7315742795)) (node (lf 3539273) (lf 16375513148) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9740205138888510980100) (lf 10940022812) (lf 9003056058540317540434) (lf 9740205138888510980100)) (node (lf 92487031319406406334308386) (lf 117659824472116) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327403610181) (lf 1099000917779185732) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087124272316500) (lf 15838576676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940489) (lf 13826023502) (lf 9731940489) (lf 9731940489)) (node (lf 12953526453) (lf 113262583201856) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 8560036922513145774088) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255266907) (lf 8707854085975643488294) (lf 8255266907) (lf 8255266907))) (node (node (lf 1286173) (lf 1116971880478834704) (lf 1286173) (lf 1286173)) (node (lf 1026932878649893058) (lf 9150593980134220103758) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 882782497342259212) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 9002893914660080746552) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298439) (lf 7527082325669036064814) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410416439435) (lf 122608834625572) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722712141) (lf 828753594659684388) (lf 62129722712141) (lf 62129722712141)) (node (lf 3391835) (lf 7969903274725300846660) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 8707854102468317904964) (lf 1106053)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 860288695306485802) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449927759) (lf 11945787428) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 864791194952532022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 7600977392753112088630) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348809) (lf 1004421478253002834) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 7748398214159633039398) (lf 16712130775) (lf 16712130775))) (node (node (lf 1482909) (lf 8043483056850111528976) (lf 1482909) (lf 1482909)) (node (lf 1126004372998013082) (lf 8043699260418551283784) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827031) (lf 9002839845076273135624) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 8117540263416377835562) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 136354475212896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 7231952416195958210572) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 8560262128882793775160) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 120959835799626) (lf 2483101701)) (node (lf 1941645) (lf 102266661453876) (lf 1941645) (lf 1941645)) (node (lf 131405532717199) (lf 891817741928415288) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200706664) (lf 111055640952868) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13758603405) (lf 927847087293972544) (lf 13758603405) (lf 13758603405)) (node (lf 101717107957927) (lf 7527172404258653405242) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 76974940848136) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950943288) (lf 9002839861568947552294) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237129) (lf 7379517363785671557136) (lf 1237129) (lf 1237129)) (node (lf 1564847) (lf 119860189937736) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 9002893888271801679880) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 8560181060790966075442) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 900805693018800156) (lf 4362346525) (lf 4362346525)) (node (lf 12101532535098123517960) (lf 12818907144) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789388489) (lf 1098955282677465100) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 972886377069330492) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 134154915053656) (lf 11208302727)) (node (lf 1974447) (lf 918833285667848244) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 127556167467068) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 13288128548) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 13422362659) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 8855337980866691924032) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 990866690986508296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641107641) (lf 111061815083046) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107127827) (lf 109960827043856) (lf 6107127827) (lf 6107127827)) (node (lf 1614019) (lf 8265105227498765598796) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 9002956938666584981512) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 945857082320977976) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 1116978477548601372) (lf 417827) (lf 417827)) (node (lf 1044953874296242312) (lf 122606686879780) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7181262891) (lf 134149814779916) (lf 7181262891) (lf 7181262891)) (node (lf 3408207) (lf 1044953867785797692) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13490004101) (lf 1080971124630487086) (lf 9003002018643323879512) (lf 13490004101)) (node (lf 133602945179827) (lf 131953475846196) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151174) (lf 14966931530) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724904574675183108148) (lf 1044950569250865188) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (node (lf 1116998273120780468) (lf 1116998268757901376) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709890977949) (lf 93467615510536) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 7231925411090868355114) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478020867438799962124) (lf 117657408552976) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1026932878448541828) (lf 1080981565829988436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 1044912086343516172) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 111063023042616) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981061849222) (lf 98967723868206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 1826852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 11140382756) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3318163) (lf 115461874925636) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 9003074065242245660740) (lf 1597573)) (node (lf 12550791339) (lf 123156980039726) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 1004403883919212594) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 1044932977064558628) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797105876965343236) (lf 963877534855512118) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524332597) (lf 8855355989767643299894) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769429) (lf 990910678095855704) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 9002776811174164250662) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 85771570872336) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 112163608428616) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695256) (lf 972852292208787464) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023663) (lf 7305739413381651562546) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 100066027552796) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 105012487553032) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 7969822179145682452492) (lf 7584161895) (lf 7584161895)) (node (lf 3391803) (lf 8707908139066776682552) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 7969939306820854759498) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 864790090139303988) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 945860937456959544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303419347177) (lf 127550328635428) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3154255887) (lf 1008911876090257472) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 113262180548666) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 8707493781512778776584) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955257345633878072) (lf 972868784883204134) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319049) (lf 9150422809263519252496) (lf 1319049) (lf 1319049)) (node (lf 96718788228421268288241696) (lf 131954818023496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 127555295051826) (lf 17248952545) (lf 17248952545))) (node (node (lf 6510092321) (lf 109961632350236) (lf 6510092321) (lf 6510092321)) (node (lf 128107668906183) (lf 1044940126038065160) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621465828) (lf 8117450174931155845132) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 990902974870536252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 129757942218856) (lf 11208417415)) (node (lf 16174817425) (lf 112162266251316) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076883) (lf 1004413780731969604) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 13556596772) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 112161125466188) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120639541) (lf 918839882737614912) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 6272640657369000624136) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 120957419880486) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550643867) (lf 8265060158517142978576) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8560280116893024223240) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 1098979471933276216) (lf 3375377) (lf 3375377))) (node (node (lf 3557072901) (lf 119857237147676) (lf 3557072901) (lf 3557072901)) (node (lf 99740291179273090748661770) (lf 122607492284452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 8560262104693537964044) (lf 15906726059) (lf 15906726059)) (node (lf 3162451) (lf 1062977062656868412) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2885787659) (lf 864790095440904244) (lf 9003056064037875679324) (lf 2885787659)) (node (lf 102816619585683) (lf 7527136373262611120182) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 1099000918181838922) (lf 119311441748167) (lf 119311441748167)) (node (lf 136355885498596) (lf 1098997064119549988) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 67624059232299) (lf 9150548936441364922432) (lf 67624059232299) (lf 67624059232299)) (node (lf 1008927827197264028) (lf 7305712368694143107080) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056891) (lf 101166478721066) (lf 1056891) (lf 1056891))) (node (node (lf 10537361549) (lf 123154966773776) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 1080983764853276756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 6567788564747913576460) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 115461069619256) (lf 3457321) (lf 3457321))) (node (node (lf 7046750245) (lf 7896071250339426730030) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710789) (lf 120959097602084) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177963) (lf 1062940778772611108) (lf 16175177963) (lf 16175177963)) (node (lf 3473761) (lf 129755526299716) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 127556637229126) (lf 1597575)) (node (lf 15772115115) (lf 7084369478396991160372) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472097464460) (lf 1004410480989077554) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 909828284765110308) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 13087719478) (lf 10537246859) (lf 10537246859)) (node (lf 12416622771) (lf 12214501430) (lf 12416622771) (lf 12416622771)) (node (lf 123709622509769) (lf 1098999268176199772) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 97867675353126) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 9150368766067990708240) (lf 1237127) (lf 1237127)) (node (lf 1423171021246464028) (lf 981894675970031688) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 12987084341976450662432) (lf 7305793433487435923464) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958079) (lf 9002839868166017318962) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 7379562406379015110684) (lf 1826971) (lf 1826971)) (node (lf 57730333745223) (lf 860288693024784392) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121098345) (lf 9002839847275296391180) (lf 8121098345) (lf 8121098345)) (node (lf 3350935) (lf 13153894460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3416479) (lf 118761349382226) (lf 1155205)) (node (lf 16040452267) (lf 7527172400960118521908) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 1062954527768805432) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837160) (lf 909834881834975268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 12886237248) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 801715503818375176) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456473) (lf 1098969576328626214) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1777801) (lf 8265006115321614434320) (lf 1777801) (lf 1777801)) (node (lf 17248559289) (lf 8043708269816829296716) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 8707773004689676255240) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 8560262125584258891826) (lf 3162371) (lf 3162371))) (node (node (lf 15100813469) (lf 112160655638556) (lf 15100813469) (lf 15100813469)) (node (lf 119310502109321) (lf 105012755988492) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621449416) (lf 111060070252556) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293511) (lf 14496235580) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 864776894657355804) (lf 8707836095766389784658) (lf 1122313)) (node (lf 63225610018867) (lf 1008905279020630068) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045651) (lf 1004421477313478724) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159701) (lf 14093533220) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1224996691971784712) (lf 13691805772) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136901614297269) (lf 112163071557696) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398294605) (lf 7231871349203642138632) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445854497302006923448) (lf 9002956955159259398182) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550627467) (lf 113259361976336) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 9150666036628746534988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 9003056017858387312648) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 7969876246530466807864) (lf 3490065) (lf 3490065))) (node (node (lf 3691372583) (lf 131951865233436) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455051) (lf 14965768228) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 8707908114877520871436) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10403029131) (lf 107214463991860) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 9150449851752004452406) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191327264458147414166) (lf 14967079004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416615604) (lf 1062977062656868388) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161207443) (lf 16644333688) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 9150593972437638709312) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123160135041180) (lf 8560090965708674318344) (lf 123160135041180) (lf 123160135041180)) (node (lf 1007727) (lf 8560172049193664806954) (lf 1007727) (lf 1007727))) (node (node (lf 14832345229) (lf 783712102706954268) (lf 14832345229) (lf 14832345229)) (node (lf 127007486189767) (lf 15033172052) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040927463) (lf 91268860657676) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 129754720993336) (lf 3244331) (lf 3244331))) (node (node (lf 3825508361) (lf 8265042160611307880494) (lf 3825508361) (lf 3825508361)) (node (lf 59928551710733) (lf 134155384815652) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 909820588183601188) (lf 15906676941) (lf 15906676941)) (node (lf 3162467) (lf 8560235113882099269700) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 8707836088069808390212) (lf 286725)) (node (lf 1333122666856742920) (lf 9150512897748741242926) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 121509793849541) (lf 12819152934) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 828760191729549348) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 12080930868) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286643) (lf 8265042165009354391606) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348821) (lf 16376127604) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 7231889380094826070054) (lf 7986667575) (lf 7986667575))) (node (node (lf 1482899) (lf 7600761199080276983824) (lf 1482899) (lf 1482899)) (node (lf 855786745484361882) (lf 7600977402648716738632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 7969822176946659196936) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 127554758180906) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 810733700471226396) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 8707809059874974351416) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3309941) (lf 9003056051943247773766) (lf 1597587)) (node (lf 1400973) (lf 7084387492795500675124) (lf 1400973) (lf 1400973)) (node (lf 12322920488879339913230) (lf 122607895019576) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 1044936275599491108) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758505101) (lf 13087752250) (lf 13758505101) (lf 13758505101)) (node (lf 1499191) (lf 864793388674187322) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 6789032397843495747592) (lf 16711885015) (lf 16711885015)) (node (lf 66528305946681) (lf 7969822193439333613606) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 8264952072126085890064) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 8265105225299742343240) (lf 1581247) (lf 1581247)) (node (lf 1153045214564909216) (lf 8117450172732132589576) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034753) (lf 7969876243231931924530) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 9150449837458353291292) (lf 1826959) (lf 1826959)) (node (lf 57729259970569) (lf 891817738707189768) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 990868890009960460) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506497) (lf 1062957271447273532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 1597475) (lf 120960775323736) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 8855337974269622157364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 1826876) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 1044942872669356068) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 109964249694280) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 900825484228100160) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855819) (lf 9127100424) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283577) (lf 9002893904764476096550) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 7896107262643771342864) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 1080976068271833164) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 882806686598266936) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 963856087936303132) (lf 15101075617) (lf 15101075617)) (node (lf 1044945627757707400) (lf 1044940126306500620) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 120955675049996) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 972892974139195452) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907719) (lf 13087506460) (lf 9003074072938827055186) (lf 9731907719)) (node (lf 92487031319405306755432466) (lf 119858847760436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 1004413780866187334) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316468) (lf 16375513124) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715085) (lf 1335380) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184565) (lf 963875879145603136) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332555702301) (lf 8707610875103090622472) (lf 53332555702301) (lf 53332555702301)) (node (lf 8255135803) (lf 9003001991155533185062) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521677) (lf 9664364560) (lf 51129505521677) (lf 51129505521677)) (node (lf 918844288368394372) (lf 131955220676686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906709733) (lf 909804095509135372) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 108863999754296) (lf 3178789) (lf 3178789))) (node (node (lf 819750800901554310) (lf 7600869301964008489006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 111063492804644) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722662989) (lf 91263491948580) (lf 62129722662989) (lf 62129722662989)) (node (lf 3440987) (lf 8117477227315245695044) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 9003002007648207601732) (lf 1138821)) (node (lf 10994520702000933650442) (lf 9150566940944269787182) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 1004410480452206634) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 945853783786012708) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 918834385179476022) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769431) (lf 1044950575089516626) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 8117333095634495160358) (lf 16712130743) (lf 16712130743))) (node (node (lf 1482885) (lf 8264843985735028801552) (lf 1482885) (lf 1482885)) (node (lf 9224227823600260169882) (lf 8265060189303468556360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 882780298319200264) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 8707908131370195288106) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 7379517370382741323804) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 136355548954736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 7453313345080875483148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 9002983986652628320312) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 127556905664586) (lf 4630585349)) (node (lf 15839084684) (lf 7379562419573154644020) (lf 15839084684) (lf 15839084684)) (node (lf 131405532684431) (lf 1004413779926663224) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 491556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7526974222789667537028) (lf 105564055699520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669491) (lf 8265042167208377647162) (lf 135802102669491) (lf 135802102669491)) (node (lf 1117015867454570696) (lf 7969624018563054534664) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643749955258445950812216) (lf 882796790993616934) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1515671) (lf 7527091316375616405520) (lf 1515671) (lf 1515671)) (node (lf 1581121) (lf 8855446071655795523656) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 108860778528776) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 115460666966066) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 8043681221830785957916) (lf 6509830173) (lf 6509830173)) (node (lf 119310502125765) (lf 14966390792) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899593) (lf 7453367388276404027404) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 1098987168514752572) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 127558113624156) (lf 13355786375)) (node (lf 1581201) (lf 7896125296833490157620) (lf 1581201) (lf 1581201)) (node (lf 1089988771729391762) (lf 134153237332028) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 972886377069330468) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 13423108168) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 9150485886046581620800) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 1044909887320260616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185305) (lf 8707773021182350671910) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6107389979) (lf 7600977371862391160848) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 8855401037858544992332) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8117540244724680163336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 972878680487854136) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 10469670940) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 105014769303588) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7969939272735994298380) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 1098997064119550012) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13490069641) (lf 11678277678) (lf 9003056061838852423768) (lf 13490069641)) (node (lf 102816485367955) (lf 136351522422836) (lf 102816485367955) (lf 102816485367955)) (node (lf 103366625961301253300994070) (lf 1004418179181199434) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724918087123332661300) (lf 1098993765584617508) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5570256915) (lf 14362894422) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 12885590080) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 8117333079141820743688) (lf 121510733389981) (lf 121510733389981)) (node (lf 16846250171) (lf 97867943788586) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875817996) (lf 119856431841296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 1117010363385823316) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1062926485121433612) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 7969903268128231079992) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 9150404811357684154414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 115461539381284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639371844329750604) (lf 945847186716147748) (lf 1639371844329750604) (lf 1639371844329750604)) (node (lf 3375457) (lf 118760409858116) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 115462009143366) (lf 1138823)) (node (lf 11745452171) (lf 9150666020136072118318) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464516) (lf 105015306321970) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943823) (lf 1098976173398310948) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 1008913531129298998) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864357) (lf 9150503894947532996662) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426865737) (lf 1044953873624399960) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781943) (lf 6789203551122010554406) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 7379481334988652527632) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977629) (lf 927851480038883400) (lf 35738221977629) (lf 35738221977629)) (node (lf 12986944728738600517664) (lf 990866690986704904) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023647) (lf 101167015591986) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 7084387479601361141788) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 122604673597448) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032807) (lf 8117396131735627300876) (lf 8121032807) (lf 8121032807)) (node (lf 3178813) (lf 9003056044246666379320) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9002983996548232970314) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 8043645206227906461748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 972882535221231672) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177961) (lf 129749620326436) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 1080969474624847936) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 1116994970223018042) (lf 135801968418983) (lf 135801968418983)) (node (lf 104575551798932480008470554) (lf 9002641686692668473352) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554793) (lf 990883183661121574) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1515681) (lf 102264245534736) (lf 1515681) (lf 1515681)) (node (lf 11806492703664705601568) (lf 136352864600136) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 111059801817096) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 134152364916786) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319069) (lf 918820091528314908) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 1062954524547579912) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 8560172032700990390284) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 1062960569982206012) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 1116982327450206224) (lf 134155988795496) (lf 13355901063)) (node (lf 131954281660560) (lf 927840484922605620) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369477) (lf 13154902084) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 972888576092618788) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 981896882039767116) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120705081) (lf 8265060184905422045248) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 6567788562548890320904) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 127554489745446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 8855355968876922372112) (lf 14698127515) (lf 14698127515)) (node (lf 46734412161093) (lf 8855446073854818779212) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 8707854069482969071624) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 7453367412465659838520) (lf 3408145) (lf 3408145))) (node (node (lf 6778429477) (lf 9150593952646429409308) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233316286277107722) (lf 105015708942372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 9002983962463372509196) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 1099005860212703292) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033271307) (lf 900827139937992756) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 7600923349557583544374) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415315) (lf 14966997074) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117027414004498612) (lf 1044956066809085988) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1466515) (lf 15033983072) (lf 1466515) (lf 1466515)) (node (lf 67623924949035) (lf 117660629778496) (lf 67623924949035) (lf 67623924949035)) (node (lf 123160135155868) (lf 97865662087176) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056887) (lf 11408998442) (lf 1056887) (lf 1056887))) (node (node (lf 14832345243) (lf 9150666003643397701648) (lf 14832345243) (lf 14832345243)) (node (lf 98531217821732469624815622) (lf 1117012562409111636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 6789149493632830849036) (lf 7047274567) (lf 7047274567)) (node (lf 3506473) (lf 118759604551736) (lf 3506473) (lf 3506473))) (node (node (lf 3825524745) (lf 8265006131814288850990) (lf 3825524745) (lf 3825524745)) (node (lf 42336231399437) (lf 127556167467044) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 1098969576328445988) (lf 15906726093) (lf 15906726093)) (node (lf 3490145) (lf 134153572876356) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 129755660517446) (lf 1204363)) (node (lf 15771984011) (lf 7379517383576880857140) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097415308) (lf 1004413779524010034) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040714415) (lf 12348489764) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758472331) (lf 864793393975787578) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 9150548930943806783542) (lf 134702591025331) (lf 134702591025331)) (node (lf 136904298930391) (lf 1062977068226936936) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 8560090982201348735014) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1499287) (lf 95667175669776) (lf 1499287) (lf 1499287)) (node (lf 532543) (lf 1008916274136907848) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 7453367386077380771848) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445859000902036996286) (lf 11945869362) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 7600923335263932383260) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 1004403881100640264) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 882782497342455820) (lf 7584161865) (lf 7584161865)) (node (lf 3375425) (lf 945863679390810172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 120960372670546) (lf 13221601413)) (node (lf 11745419407) (lf 7600959377255090946100) (lf 11745419407) (lf 11745419407)) (node (lf 63228026200147) (lf 1098983324787834936) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990771) (lf 13153894436) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 9150666026733141884986) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 828737101985251336) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 107763280150566) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1777849) (lf 9150449830861283524624) (lf 1777849) (lf 1777849)) (node (lf 17248559265) (lf 8265069198701746569292) (lf 17248559265) (lf 17248559265)) (node (lf 1990887) (lf 115457848393736) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 9002983983354093436978) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 927827290783072284) (lf 1319057) (lf 1319057)) (node (lf 128106595131529) (lf 122604942032908) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 8117477196528920117260) (lf 1925227) (lf 1925227)) (node (lf 3375433) (lf 14764703804) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1140924423) (lf 864780749122306076) (lf 9002984000946279481426) (lf 1140924423)) (node (lf 63225878454323) (lf 1080962874132299828) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135158341) (lf 1044942878508122180) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159669) (lf 14496235556) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1224996691971768328) (lf 1080977173353726030) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12953526455) (lf 7896134310629814681664) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 91268592222216) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854496202495295672) (lf 8560262118987189125158) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14698111115) (lf 963849490866536464) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943859833552900) (lf 136353133035596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 747674506507878412) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 8117450199120411656248) (lf 3522833) (lf 3522833))) (node (node (lf 100617059360903) (lf 136349911810076) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314784459) (lf 107764957872164) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 9003056020057410568204) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 8707755023276515573828) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476770955) (lf 963877534721294388) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 105565330604086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 15570108479) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136355885383860) (lf 1099005860212703268) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 123158187999296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 9002812823478508863496) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 111062083518506) (lf 974959) (lf 974959))) (node (node (lf 990879889489084556) (lf 8855220867485170778140) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113812943986823) (lf 1117024657037197396) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577798375) (lf 8117315066942334484492) (lf 16577798375) (lf 16577798375)) (node (lf 3260715) (lf 134152767569976) (lf 3260715) (lf 3260715))) (node (node (lf 7046897701) (lf 109962840309806) (lf 7046897701) (lf 7046897701)) (node (lf 59929625468997) (lf 1004403883113906214) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080994218402152652) (lf 11408850980) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3195235) (lf 8707809066472044118084) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155659) (lf 3178861) (lf 9002983993249698086980) (lf 155659)) (node (lf 1333122668064718856) (lf 113261375242286) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130305886871749) (lf 14966636582) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210991) (lf 97860561813540) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 12080144436) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579237) (lf 9150485880549023481910) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603593) (lf 16376389748) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130803) (lf 7453250308979743342630) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990675) (lf 702640712344371216) (lf 12147990675) (lf 12147990675)) (node (lf 1126004372998078634) (lf 918844280784126024) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 8117396129536604045320) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 134151828045866) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 8264952078723155656732) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 9150666047623862812768) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 801717703512834060) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 9002956965054864048184) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 115462277578826) (lf 7158066364012550996100)) (node (lf 1941675) (lf 7379535397975390371892) (lf 1941675) (lf 1941675)) (node (lf 131405532717255) (lf 882810542673657912) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 1062950674377408548) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537246853) (lf 918839888039215168) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 8265006138411358617658) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272265) (lf 7231754255613330292744) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 8117396146029278461990) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 98965710602256) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 9150548940839411433544) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 9002893911361545863218) (lf 8657969249) (lf 8657969249))) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745161) (lf 909832137216704520) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 1044912086343712780) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 1098986069003108412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 127557845188696) (lf 9597689991)) (node (lf 1581231) (lf 109963242962996) (lf 1581231) (lf 1581231)) (node (lf 133605361344659) (lf 118760074313788) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 1062957271447273508) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 981894683016511560) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136309) (lf 7896107289032050409536) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 945830694041714696) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238745) (lf 108862791794726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959660571) (lf 8265042144118633463824) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 1117004865827668044) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 909828284765143096) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 1008892084881096732) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 1044957718492545036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 127552744914956) (lf 7449960523) (lf 7449960523)) (node (lf 3293515) (lf 1098993765584617532) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490004103) (lf 878301994572759086) (lf 8560280160873489334360) (lf 13490004103)) (node (lf 102816619602099) (lf 8855446060660679245876) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 14966898758) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272185396) (lf 972892974139195428) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 720655664502898824) (lf 1597524) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622837) (lf 981890277923520576) (lf 16711622837) (lf 16711622837)) (node (lf 51132995575837) (lf 9002758780282980319240) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315739) (lf 8707908129171172032550) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384602653) (lf 8265105194513416765456) (lf 51131384602653) (lf 51131384602653)) (node (lf 8412634141899923931268) (lf 981902372551442516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 9395535884) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 8560181064089500958776) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981531652258) (lf 810743596075876398) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 122609103093796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429734148749317144652) (lf 882796790993436708) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490139) (lf 8707773037675025088580) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 8707908145663846449220) (lf 1204357)) (node (lf 10994736874783047434250) (lf 8855446057362144362542) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306960629957) (lf 1044940128319766570) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 972875381952888868) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 927841589735833654) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 7896125297933001785398) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882121) (lf 1098993770618060882) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 8560054953404329705510) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147990661) (lf 8855139796094808195088) (lf 12147990661) (lf 12147990661)) (node (lf 35738222026805) (lf 8855355999663247949896) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 909801896486076424) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 9003056036550084984874) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 819740899725983772) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 122609103093823) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 8560280143281303289912) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 129755928952906) (lf 2483134469)) (node (lf 1433647) (lf 7527136372163099492404) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 12819300408) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194349) (lf 118753161871396) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 1008911876090232867) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 8117197971152999383048) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 909818389160493094) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1777815) (lf 9150404794865009737744) (lf 1777815) (lf 1777815)) (node (lf 11806208975238779568160) (lf 9150593976835685220424) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 7969885227341442498568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 118759201898546) (lf 17249018081) (lf 17249018081))) (node (node (lf 4362346513) (lf 8265042150715703230492) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147973) (lf 945860934235734024) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 107761535320076) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 13556596796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 918823943845543952) (lf 129757136912476) (lf 11208351879)) (node (lf 1974465) (lf 8265060178308352278580) (lf 1974465) (lf 1974465)) (node (lf 1089990970752647314) (lf 134155384815676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 1044943972181000228) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 13422362691) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543157) (lf 109964048269376) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029609626) (lf 1062924286098178056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 115459861659686) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 918813494458548240) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 9150548943038434689100) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8560262102494514708488) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 990893079265771576) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 122606955348004) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 9002956940865608237068) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 1044956066809086012) (lf 3490127) (lf 3490127)))) (node (node (node (lf 900799099506311300) (lf 13087653934) (lf 9003074076237361938520) (lf 900799099506311300)) (node (lf 133603213615283) (lf 7527109351664846848054) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215151126) (lf 1004421477716131914) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 990910671452045348) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570453523) (lf 14631067738) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 8043744292016778559552) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890863261) (lf 8560054936911655288840) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846119099) (lf 7748434245155675324458) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164998020239958042) (lf 8855446040869469945872) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 47834058006599) (lf 14362001492) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1098955282677268492) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 8117477220718175928376) (lf 3326245) (lf 3326245))) (node (node (lf 3825524773) (lf 7379562416274619760686) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 122609640030244) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933196) (lf 972868784883023908) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3408225) (lf 120959433146436) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 118760544075846) (lf 1204359)) (node (lf 15772016811) (lf 136351119769646) (lf 15772016811) (lf 15772016811)) (node (lf 990904631520952460) (lf 122607492366386) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 101159096746020) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 1080971125167358006) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299813) (lf 9150512902146787754038) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769417) (lf 1098997069152944216) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577650871) (lf 801731997163995174) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 8264925050528321617936) (lf 5838921751) (lf 5838921751)) (node (lf 11658630518499585720348) (lf 113263120072776) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 106390194929471084095537184) (lf 1044909887320457224) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 7748461271151486107698) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 8264979100320919928860) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 860280996443275272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 8560117989505461846028) (lf 7584161893) (lf 7584161893)) (node (lf 3277117) (lf 891820483057057852) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122437) (lf 3187075) (lf 8707854105766852788298) (lf 1122437)) (node (lf 11745452199) (lf 8265006135112823734324) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 990896933730746424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 134148203708452) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 1116998271643877440) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 12482936890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 747672307484622856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554777) (lf 1044926379994873894) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1777825) (lf 7379562399781945344016) (lf 1777825) (lf 1777825)) (node (lf 11806492703664705568800) (lf 927853679062138956) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876163) (lf 8117477194329896861704) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 9002956961756329164850) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805813393) (lf 8043699236229295472668) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147913) (lf 1098983321566609416) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 8707745985290935238668) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 1098989367538040892) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 134156257230956) (lf 13356032135)) (node (lf 1466419) (lf 113261777895476) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 14966882372) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 1062960569982205988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224988445433233416) (lf 1008918477656555596) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115288719541) (lf 8855355995265201438784) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555817037) (lf 6789149491433807593480) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812229816) (lf 129753513033766) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627475) (lf 9150503874056812068880) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943860034904130) (lf 9150593979034708475980) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 9003001974662858768392) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 107764488110136) (lf 3440913) (lf 3440913))) (node (node (lf 10773348927598900822020) (lf 123155772080156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416455883) (lf 122607894986788) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 8560280119092047478796) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 108864805060676) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033517067) (lf 918841538447507508) (lf 5033517067) (lf 5033517067)) (node (lf 133602945163411) (lf 864791189650931766) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 14497079384) (lf 135804116164807) (lf 135804116164807)) (node (lf 136355885498548) (lf 1062970465587003428) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1728659) (lf 16107462768) (lf 1728659) (lf 1728659)) (node (lf 94905178124558541550665754) (lf 119859653066816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197264028) (lf 7969795155348894924808) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056879) (lf 107763548586026) (lf 1056879) (lf 1056879))) (node (node (lf 10805813389) (lf 131951059927056) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821735768159698950) (lf 14630469716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 747674507984289804) (lf 7047274535) (lf 7047274535)) (node (lf 3522857) (lf 120958627840056) (lf 3522857) (lf 3522857))) (node (node (lf 7046897703) (lf 105564793733166) (lf 7046897703) (lf 7046897703)) (node (lf 59929625469003) (lf 129755190755364) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177957) (lf 828755793682972708) (lf 16175177957) (lf 16175177957)) (node (lf 3514795) (lf 7969939303522319876164) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 134153707094086) (lf 1335435)) (node (lf 102816082649227) (lf 7527091336166825705524) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 14966734898) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 945857082320945188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940485) (lf 900827140340645946) (lf 9731940485) (lf 9731940485)) (node (lf 16443154611) (lf 9150593966940080570422) (lf 16443154611) (lf 16443154611)) (node (lf 15101272279) (lf 1099005865245966440) (lf 15101272279) (lf 15101272279)) (node (lf 70926621122665) (lf 828753594928267302) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1761431) (lf 7379508356586416799760) (lf 1761431) (lf 1761431)) (node (lf 516155) (lf 1080973869248577608) (lf 516155) (lf 516155)) (node (lf 1013431976714764448) (lf 107761266884616) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105473) (lf 990889780730888242) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 864776895999770652) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 105012487749640) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 909804095509331980) (lf 8121032777) (lf 8121032777)) (node (lf 3408193) (lf 972885277557686332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1613957) (lf 3383707) (lf 127557442535506) (lf 1613957)) (node (lf 16040452263) (lf 900818887158333492) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 1099000916973879352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 945863679390810148) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 131953878499386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 74770817515528) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775325369) (lf 8117450189224807006246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458889) (lf 105562780467216) (lf 12416458889) (lf 12416458889)) (node (lf 1153027620231119008) (lf 9150512914241415659596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892547) (lf 118756383326216) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 9003001997752602951730) (lf 3195139) (lf 3195139))) (node (node (lf 1581217) (lf 8265069172313467502620) (lf 1581217) (lf 1581217)) (node (lf 128107668906121) (lf 1004403881369075724) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 8707773006888699510796) (lf 7449976939) (lf 7449976939)) (node (lf 3424585) (lf 15570108476) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1140924421) (lf 900827138327379996) (lf 8560280157574954451026) (lf 1140924421)) (node (lf 63225610002451) (lf 12080283700) (lf 63225610002451) (lf 63225610002451)) (node (lf 51133264076869) (lf 1062972120760156228) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306045013) (lf 14764703780) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731956877) (lf 1117005968225271886) (lf 9731956877) (lf 9731956877)) (node (lf 136902151184567) (lf 8265069192104676802624) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398229021) (lf 7969741112153366380552) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056315) (lf 9002983976757023670310) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 981863889644453904) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 981897974504915022) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 828739301008506892) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 8560172056890246201400) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 7084360467899201519662) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221707) (lf 122608700391460) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224444023324234301610) (lf 765703198936973348) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211609) (lf 9002902928456405270596) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13624254603) (lf 981891933230809140) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 7527172402059630149686) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061472918) (lf 15570821224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1099008059235991588) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 6420169578360718196752) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 9150666030031676768320) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 828737102253850632) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 115460130095146) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 9150368772665060474908) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 16107044948) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 8560036924712169029644) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 7969939296925250109496) (lf 3309867) (lf 3309867))) (node (node (lf 7046733833) (lf 918829987132964910) (lf 7046733833) (lf 7046733833)) (node (lf 51132458639373) (lf 122606687060006) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 972870983906312228) (lf 1957999) (lf 1957999)) (node (lf 3228003) (lf 9002956971651933814852) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p32220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f843f1883f10761fb43ec914502fe11ba8c5c5650b6d45e60d99178a3130534372843b096d146e27f851a86d300e41b451878a16141c25651858b0216da308c6110c1e15328c1c329023a0ada8c0c7f1105b20bc416517f89fe06b42718516a2fb16042d9444d8caa11328bdc50b0d260dfc23f444d820211328bcc4ff0e56145c8768334896b052421d84b4a2ef0d3c2ee854ca2eb08b411b81e703ca14ec00a822286d700f41b54309864e0c228b9c0f7089d45c68b8845908a639028b8ce6708be38fa8b7c15b061545b602581eaa2d714242858448a2d316242c2871c956b272c55a831115d5459e1a880f7089945961a8844ca2c706f40a15161823a0af28afc1cd0b02079a19fc325037e0cfa858c0b30642181c39390f90c521e068588780a04302cc11a430b864e0c2a7ecc15302f937660e48073041936fe30d86170a99126623484989b7b072403982108a4b1ccc2924db79b6e400c1cf8fd89b6f0e941cc90209b5b36b46db8db307e637626dbcdad1b7a0fc46db4dbd87ee36b66df8dbd07fa36b28aed0ad0e95456e38587010db5456608f847ca13f0d1c2e5909f22a5402e1fc83f52015455e0189150a2ab0c9c323864b060d454e0e48077042145462ad835c8f671fac3d9514f831606540a1514d8c7218c438e4d579a92355c22e8d24a2970ff41ff8cb2a29314ec29e86f0a113162c84451478e221c340f08244a28b124c28b5143864a1cdc0e2833ea2831cdc291513f89fe1c9c28c507b8156028404d907b009e009a89ec5590056437289dc5590bdd44e62ae85c5039201cc0eb820f215a1d92899c737226544de35e86cf0e3944d603b820e8f0720dc3c151338a0e07142925131817e039a897d12f03f607d46f3512f9d4207c470c512da25a3fcc2af9056a25b15642ad8ff488a3040422842a786420a9a895c02d06b2018c36ec6dd0f5943a618e90e8a25300b41ac5127869a014406483909ddb07240e58eec83d3073402b823f03d14496155908884ef009c09082770575448e03f83e6a2430c7439390eb21f21e7488fc83f0f0144760c881a301cd05b627f851902da1fbc88dc83b0ebd44660df9117823e050a873c68321cd445639384ff0c0a1094889c62921621f22888c5d50c3d443e0e681e8a21b01fc1f45089839a422287ed10b1fe643f47f0510ba2160fd41f98dc8a21740bc2008dbaa21317641f483e5003e1b9c2a6510783e2398a882cd1f1a8a0fcc69a5103864a0cfa880c5670d9216ca87fc149097143f61fd83f31b5d43ee3038628a1f3181c0ed8234886714340648432a1ef01fc1f550f59a3e35142008caaa1e743cc7f983ff1b9143ce1fe84031b5d43c66e2904f08023fba877c4ff036643a428c90ed8f4a1fd63fb87f4a1d70c8416490e983660cda873c32103b6181c11a81870551439608e81bf05ba050a871c3270dda183c38e50df8a120c9c377871c8ecf1954080827c8af319142a686890cf10dd629790df0bdd01162bc804506e91d263b386dd90721d2236cc6dd0e061b62870c8090ed1437e40388370ff5075e0e3802f03ad43760e390db852e075a86cc5c50bd5435e1ac90d58bde434e3d7880990522022865c2970cd51de686587788e8b1d14411866aa1a31a5c09482baa19f16742f550cd838e075a3e2c7c5219720dc3d550c9802a00340374411826604ac0d3436b88220daa863c697025211f2862c6b50d821c72861c6b10f1a20fc41550bd8a0e14922f8c6bb0d9a1c722f6c34f2179149e2f885270bd9430609a812d034d42fe2e183f70bdd42f62ee808907d142ee1a583b906d142e6376830681e303cc07881a68867187421950b78a1a187421b436586960d9283dc17302ee026c0d380f1039a02b4013817302ee41ea842c1d1053e421285ac50d08651eee3f587baa12f425c3bc50b38dfe18a441e90b1907e204a857c8370f891ede1a5836a8e7b1cf43db50a3800a000c14690a28f8f0d2c3e34dfb8b8a170c6fd50ad906e1de2855c283022142a600e8110a14f047c0d347d58e8a1f52852c57506e52016207836a8e831d0440250a385de190413247878e8a1e1a3dcc7410f7142861a58368a13f0f4c84ec7470efd426e2f790998f8a425e41b88068f8f15bc1b5478581ea04423a3c7470f8d1dee3c288290ef5425607b8110a1270374848c7f30eb320643ac508f8246049c0134121824a0484013508d82360464013508b8166036a844c05703d50cd618e833494f7020411c82228cfb0a6c07a827c8cef19f429a867692c70b3c16982c514f525764b18961091a2572843d08708a6117c7ac50879eb611647bf508581ea192c13e4f6f831a06540be4f559eaa3d741fa8f6e9eab0fe41ff8f54a10706d408e8142a10305440aa83ea9ee31c1c382834d069e10da7b0cf611ee210047aa4f6187f60fd47b04f9988023e6283fc18f032e05f2788cf91052e388a702c46508b23e1a697c397074a0e8469742899c0a0a247884f21a0fe3c8414282911c153c8678e82871c593c6e6c38d61051e36aa144c2891c6e0a1c7904e158e121c0410c830a9c0b3814703c293050a0a4470a428985120a547034f119e22381678d828d052e381278dce2905163c6a788ce171e220a3c7a9507f9e2a38741458f48a0fb013c83dc053034d41de01e9076a0f300ec088507788120daa83ac1b30665) (ReplayFast.packedGroup 6 0x1d0a91cc5db044548de376830aa46b1d9486651358166181c89a5233828e0c440b852318e260912917c7f310221d643f6911f0166181c87d883b03f2036a916c7330a4548ae1aa8fe0a45315bc85050a78a16429a913c7c10fe5480e0849202a44b127c88b5223836645d28e7d1cf0c4d488601e8364a43f1dbc3da521da122146a90dc6e5079e12e290cc2170bbd485e09082bca42b02dc21252138dde1342908c5f70a99483e04f8099004d483608e82baa3af18148eb520981664822905c03b0159482619a91db01b1481e0a686e505f148160a684b8a407040c01352018b0247fe025910ea3fb160488751fb8ada0d8a8fcc733231d47de3028422a3eb018406d51f38b160e3a8f8c19701cd47be0e0851ea3db07fc6a251eb894e147a8f4c55d236e43842f751e78382148a8f2c3d70865478e1b683c2a3c3057c37784ce8c571c4c23f46258c561bdc31251df835647763948334a3b71d6c3d251d98e560cd28bac72b22e9475e05a8422a3ab159c2db51d3902218a28e8c60506de109240ec7a71039473e8e2851aa39b454403751cb887612da8e4c6050c51471e28c91c58fea206a8e1c60d046947062c0916ca37f036c8ded12b0c511f563ea87b0a3570fd471e51a7833a050a8d2d09101b5463e253918d838242f28c4c1bb217945d619a91618f4a1fd428c5157883a10641eb84f4a2a3011c02481a6a28b15fc8a0c5650b65424e84991b8a26b0364313912b8eba2072894c55f234d44262b2917ca1ff0de423f50f3816a036a878c1010caa09fa877c00b002e044283dc03b20f543ae0e6917484ef0ca413b50d78686435a873c68122894376194916082db06b40b650cb868644aa852c2cd21cd427e0e691a4896b140425a508b8ac2432a18ec31d21dd41d687990f0a0430c9c8d5500b8a124632421c501231121061fd900a907f10048ab483d80ee427a41dc323204120e62839140906f0d0c8a8482f868644a2414c5cb2269208e28090fe90330d1485248178ac243723fbc72b21d51fae1a79108866f0c7419b4233864608ca108c1c90421083e0e4820e8fcf06bc845451989fe1462154c321055108d6191823487a70d1c1e9420d83920832132c1cb04c9098e0e582628f530c7483a4333863a0cca198c31d06610cbe18e832e86b30d0c1ac435786860d5a1aec34306b910fe1a4843e86e70d141b94377868a0dda25cc5010971108e282842283131ea40c447a78f521e9a3bbc7a90eed1d763d4875c8ec31fdc3b047cf8fee1f3a3cdc7f70fcd1d6e3fb875a8edf1e6c3b747518f361d423c4c79b0f111d3e3f5874e9023206440b47cd90321f323e0c8190f811dce40c87728f1720bc3c547db905e1f6a3dfc82f0f7d1f8e41d87e28f2720ec3c947ff907e1ffa3f0c83f0fc11f5e41f87d68f9320fc3e44791907e1e423c6c83f0f19200e40888228f2f20443cb474d90521d323efc8390fbd1fee41b87fa8e7720dc39d47d3906e1f4a37fc8410dfd200642186fe8fff20f437f452f8ffe14ba3fec7fd0a5d1fee3fd852e8ec7200c2974743900214ba0c4c763031100263a180088e7f1cfc004473b8e7600223afc7ef10761d7c8c750db838e156486d51bb807e1eda17dc31f05f50bde18f82f685f30c7c17c44b78a0212da235c50308d511be281846e88db140c23644718a0611c2212c50508490f561a383d488830d24220451789fe145a289c4ff0a25145627f8514900b0d2c4025195836646521b4c34b06d114962838524a2db07348b6436b86960daa8acc50b22b145de0e79176a2e70d448b951258b1644928dcc1b1227d43a639590e8a2a7172c8a95147818a451a891c34f2245114632a8450a1ef0d3c87b51b78aba075a886c34f221901161a28044a17715a485d50b9864e42e2122c32b048910de2868436a0ef0d3c83b436786960d9a264c50909910d8e1a5836287db0d3c1f643e7869e0f9a1f2c34f07c919f60e8867c88631434218442f8a1a10ba21ac50d08690ae619482b8857b0ca415e42bf86520afa224c35108910c36193830c860f0c9c1834305864e0c120f5c1cd03d5079e0e681e683db07340f64a7b839e29ea13cc1d104f109f60e8827c88970d4422541e5839a07921c7c34d071d1206285848088ff142c23f447d8a1611f215bc329056d0aee19482ba85030744140427b83a209ea13fc1d104fd088e0e7822287230d341c8438d869a0e321c4c34d07110e2e1a6838a87d30d3c1f443eb869e0faa227c351089d11e6285847888f7142c23d45218a0e1482268c50909a1133628484cc8997142426544cf8a12133a840c34f2101147e283851e8a47141c291519d869a46728cbc2e1232d464e2519192a2d70d448b550c78a16431a3b3c1d10ecd434619490d0a36b00fc3e351b38ace19d20f4c58b03d146c62b385b3235f14f433a4771905e1dc23eec7f70fb91e3e417878ea35b209433451ab84260c128d4c139027a0f2a8d3c66906b620963d98824a34b013c8cd910ea34716242c086d4900b15b440251a18382129c0a1519f8096015c1e3519d80ae162c1c8519b818a0304013435b86860d6a8ccc53f0036443a8cbc3290d1a047415d519589fe1cac28b4e1582b638528bcc31122f111361a8844ca2f3138c8bc5193823e45ea8c8c1ab0622463e0a3816ea31b057405c81a6a28b1c8c28191890876)) (q (ReplayFast.packedGroup 6 0x1b523dcc329064a28643dc92d305d62ecc0fd8c388f731c2438b87b90da92866384871714324b54194832505d5286638487170daa29b496981ff176e1a8c5cd425d80ee097c64f8ba714de097402d8a27073207fc5d0813d187228641138c0e9743067c38b847f078e32545208469249a323250cc05b1432312a513cc9f03fe31a250cc32706520c941778a251432289c16583c7095629b212ecc9f175e2e8412e4bafa5a62eca5d0cba714de327c193832906560e5c0fe8ba103ca079c9698b9b002a14ec09e8223078e2e5c1778a26974f317439dc1ff0e75097e141825f174e2f445d78bd50f720a0c3fec56b0ff92ebe1428bd8974f0a0c537828b17411ff6194832b0ffa19ea5d2d2d3173d2e869698c4b03fe2e7a537c25f184207fc9698b988f730ca419292e28a5f0c9c194832b14de079203bc32706520cac03b8c7f0a5e1ee4537c01705021ff629e81e68f730ca419581e48a5f0ca41958bd103ca012c0ff8b9884bf0c9c194832b04f609e429e801703d9096e193832918c24bdc60c407d872e0e9412e4077993e0c9c194832b0396097c62e8c6917ea32741a192d317660e6403b8bc5080220bc3d587b50ede46dc12d81e503ce005429d857304461fec2e28c0e80ef327c6348399008600cc194832b0a5e31c40f38327065614ec2b98077181e01f4111452f993e1c6c0d183290656079c29d843522190986039809284bf097c130852f0e774b4c5d0452f8a5e4b4c5da452f8a5e29bc99387b90b8a1cea3dcc52f14de1ee432187fc94df4b4c5d347fd8066327c194832b03ca079c9698819002a14ec5d28baf0e7a0fac1cb87ab09760d641fe8bb08f7314bc1a18bbb03961ff43dc8819993e0ca419581e503ce4b4c02080150a762e945d383e9072e107c40c452f80660d0c5dd81cb07e6170c537825b0e8614bc3d98809219e0d625ddcc9f06520cac2b9857503da012c5d24a6f87e600cc64f90cd0eda1ecc1ac839704bb4b4c5d2425b864e0ca412e825b14dd1cee9698b9684c3097c9698b9284bf072c64f832706520cac0ff81e503ce2f745f08bf70082005429d853d0ae60d0c01683a504462f342e2807717ca0fa420f88190e7a1ee43d587fd105e190c5dd8bec80ef17141a181cb064e0ca41f9807706b21eac3fd873b04c2097c5374bbb86520cac1fe840117e62eec25d807f089e0fac00b853b03d94c9e193832b264b17740448222a63f3014194832b263e14c40f3532399363012990c53b07d14c7e98f8c048e7f1ee439f531f86520cac3db800b03c9327e194832b0b16015c0f64c35986a327c64b86a31929327e35386a5193d30d661a8c390d4230f264dc3290656457a649cc9319361a9461b531d87620da298dc01501594b7e1ae92df0f694c662b491baa62f155c0198455074249548665315809a0e3a989c0770b960f52988c07501294c3e1888ab6a61b15bc1b5530b8ed6200c332530988261eda983c6490ce54c1619383292607040432a8280a60317442fe52ff877a4bf601c8366a5f700f43db50bb807e42ea97cc8090bd1000e000800304221dec13252f78c9609ea515c31114554bd60398094a5e70bbc6dec5c51b794bc63a68768a5df05ec83c52ed88e6459a975c47307664ba62bf838ea5cf190c077843ea5cb200c3b552e3a5b20baa96ec3bd25b94b863348827904e4b7e3b790cca5bb15a41b452db8c9245ca96cc7090e2e4b5e36a92d5827a1b4a969c32906564b4602581e4a59f181c31352cd8f1a1e72965c53d071a4b262228480a47f194c91f52c78382047c290870308fd490e05b9242a58b020c03c8418a52b06c405a92950a354b0e0af86ef09994b0639786d6a57f02e405d8026a57b01a40328026a577476c19b4839838a20e295cc695057d4ade0dd8520a56b070c85e52b38362496a958c1b10a351a16342811705514abe3b78762a55b158c1ad52ab8242009c13482baa55313745bd51c98b364722953c129090140de34086ac9fcb36b44208fe5080240da07dc0ff01f6069a952c59d07514a8e27284d713a54a8627284e113994a7e1938153034d4a760a9830aa513187406484348f3f045c944479385064a4414442f985f21e4c3cf51d9836647622ddc64b0cf116e62dc85310b7549260d4872709c6492294dd09101b14a66109830aa52f4a5c0ac82788ceb15ac33a52978ece09ec32984cca52b108c3e6c7cd0fe54a4e0558fd8a52303d413c528f825211fa946c11f08fd4a2e1a8834f09954a2634282a6a50b0f5c942418983121f42943c159034d4a163808705099e065c85a5283823e43fa940c1d9040d1eb63a887b48e831d043d6527f837648b293ec6ed24f7086c1855241864e490293cc03722a2009a93bcd151d6a07c4718527580720d92939c37d086149c675c81f11c6949be84483c8a4cb1cac6a09265063949b60aa84eb02f949ae29985430cf149a63ed87f0a4cf350c66281f319b949960fd8e5ea4c71f8c3f75261837613bc916525f85ba450a92ec33502e21d843d2525b816a036292cc2130459495e39b918ea4ab487c1ad525383ba09cc0135251829e0544013524f82aa05f2926c64922cd1f2e3f187caa497167403091bea49348bc8dc52478d1e1c72922c3cf2487183421152418dd20c2491fc64f0e3908ce3068232a47b06e47ec523b8f4a1fd428d47478e8e) (ReplayFast.packedGroup 6 0x32042aa808d09fa11641ae87ab0f6a1f4c3a88b95171e31cc9ab8ba90cc6110400380eb01da1a74304809101a2033c04940d18312108a048c3ff0062059406880908d3b14242868b3a8cc70ffc018855508b20d743d5873d0a1614343318c2118ca46740fc8c028cc72e3c1ff8459090613f4331808d0a0e105c5a146638c121b8c1ff80310aaa11641ae87b1100614b4331869d0d3e1ffc40087ed25ee060428d535782764d2a97bc7cf08452e76285850d25ed2cee20b8b3a972b4cfc9a58c81172a2fec0ff813b17712e56296933f18f64d2c9a8845907fe00c4640855506ba1ec44018b950276198c351813d03fe2e729aac0b50362487690e80da972b4d2c09d933f18f64d2c9a88459190212c42849355172a0e9458d5355a67e31ec9a5935108b212c4284935509562dd29aacc810d4604f45eb53519902314c63193510d4604f46144c518a1614342bb8575180330048ce8c50a6a3318c96c8c5908b612c450cc7070e2a28649a8534b98f64cfc64087070e2a1b4c9a58c5318c6316c350846126a212c49a9d2d918b14d462848b74a6971c5499f87070da631ec640935126961a8463c53519902326438a87070da64d2c3538c3f17f604e40ff8bb8a69f12c45b8848d16cd4d2e9a58c731932117c96c850919224d362588b74a69711945c0534981ea09fa9a3c28f182d4d1625885090a162d9c640850d18f211a4633919d266e301c9a1c1f917594cfe6358c7b22d64cfc2588c74a67f02340c9819b268605f499f53438a122ddc2838509170b138c5c25341895619da99fc50913a5310e2ab81d6977712c45dd4c2d8c9603d414f827e983b310c1458c03185a307499ec2ab21094c2601e856d26114cee8c086b0a66f142c2869336a6731d143d85337809a0ec41c55335881e4cce2b691baa6630fd41ae532f8a0e1424996c9cd26572ddc26c8b7aa653142428685dd811217741f653238a1214341f383e5001a14cc3db44518a161424228531f8c9619ea119c0b704654c162fc863aa5ef0ed492e52e3835a1d3428c52d38e5218140d791d3977a0cda5e3c72723721d368e2862880131d340044bbf8e520cc25ded1d30f452e465e392d3177e2ef40ff813917214b66285850925a945ae324916aa5ab03dc225445186a21142969c1fd17794b3e284850d254f17441f2525d809a0e2a8f9c6ef02be0c2a8f8c05723e5438639686daa19f062c8f84c9f8b6a16dc3099136993b160460c441380ea0fe42094c978afe0e3264ac2ab04f1323e39686d3191b1c4c31d4c8989622d02638c53d03d531a62e883e898c317741f54c5d846e443a625c4f102aa13ea623c4f109f6309e0aa84d087a701d42e183d2984315d41cf804306e5306615581ea87a70fec1e94c0f855609f2602c11f08f52fe6200835897ef1a5c9534bf387120e4402683ca97e301d42e183fb21360f4a5f6c02f0056329a5f2c21902b60c125e6c0ef051609945e690cc8b770a7c2dd4be18faa0d725eec4bb22e52f462b1803321992f363c18764978b06ac92e4bbb81de190c2204bb78ad619ea5dac3f30b8617ba41ac00704c91eee3d388348f13200c405476384ca1e243b147998f761e625d3c725066d19a629985430ce5096e5f482570cd2158c2b0825b053e31825d2c53d0a6a16da5ccc00f003a02b254cc1ef185d209e238836d086919a603b832706524a4414d866903de309a3bcc2510b6919a6194832725220a0c019882706520c9c948829b15324214982825717322e943348779174e308c352813b188d2e9e31e908a8ef301dc0f787788cd301dc0f78668974b2e9464784550276325a5d2c46308ba04ec6444b9986520c9c948829b174919a6194832725220a6c1418a990c7a095c3bc8b990cd12e9603b81ef03e22e6a5ccc329064e4a4414d930504ae1de422e8c32972f0cac1928254882712c41ea407780ee2e9c5f48c0503fe4b4c2978b9880fb43842f5407780ee01f45cb84130e361c24991863b06560c945d74b97972e01dc60292d3223a0cac19285f904a901f662a8be9174e07fc5da8be9174e155c602807d219a0a2c5d2407d97d22e9c2ab807707de301464f876d0f6601f41ac4bb5980a4b4c5f4802b17552ec61e490a0975f029412a4ba7a64631fa001c2ef00052e5e602932325a61c6c384832b064a447431d825490330cac3dcc325223a09523bcc329187a42146084077980a326c03b47438a86088a36ec6dd06b5097e3dd874284bb1de41ac4077a63e01dc12e85570aaa2f7212ecc5d0ac62fd203bd31f180a01dc12f87b904ba4b4c64f8c6918ba2ecc1cc804300660ca419581e503ce14bc00a853b0ae63084193832b0446303c8668c4b0eca0bbc856873d22a60dcc638841f07d11cee29d85fc84bb301498f87b900ee097c12e873b00660d0c0e3832706520cac0ff81e503ce4b4c2978bbb002a14ec5cc82230c822e5c86687650e7a1fec2e588188e774c7c39d8c0484bb301498f87b904ba07f40ff92d317360a845db4ba18ad619cc2a185fc95330c9c1948a6f81ea0a023fed2cf0f0220ea3dcc25d0ffa2fd43dc8c9f17c22f745fa839725a60a845fc813d17e20f1c23186a11641289e1648a988ffb2fd417387b997aa4b4c1008b9284bb01dc12f825d0ffa2fd45fc92d914da1a843518bf1027a2f5212ec07704be09743dc4a19827a))) (q (q (ReplayFast.packedGroup 6 0x1c8c90452cb9cba4b2671e83a319894b1e5ad848d16994a1602b910e9a5f014c94243339a5e0cca919ccc5246638f2697c7bb0d61348e6a78d2f1a454aa66998d5b072e34aa947d08907854a1e8698836a50b0abc0f5526d872a392a929c141026211fa922c49f251948ce1cc8e4aa44f489c28d52258f8220c290dc0f504f9482624b9195a676146a8c3c6830d6145d61db804d192d3d06206910c9c7720b440a4d9f85de3d026cecd9f07e636726b2cd651c760fec6b14d6588020fcc6b24da987ea36a28b5c04d071941ee0e6907a979b190c5e650f983a2494a13bc54904ed435e2ad90d698e31a3c638444180e611023fec6070ff9439e0d7920898e712348734c1d88c631ca604c57b1839301e6048c0697ff03f45ff4bcf83622f3a5d4c56317512ed62ad8bb4a1d7136495450ab816e4912849c14d2435423e0d89174896b137425a500b864643e2644c56319112fb60198bec99331a3c9644c95893e4b1a645c1bb24d920fe0e0922490530d0c41f41c9839220a23d4c72b0f513226019835898eb22ec451831110c531ce2af83a306b531c62a58549211e009c1c0847e98df03c40884c6d8d2e4a3a632c57b0afa1c7214ec64b053a19e262ec58118b9316e2b492fe98b3084c8f94c5389d649fa628c1bb0a3d310629f85370b6130e602a838a9853005c09192ca984317541f64c1d8b9a15942a64c1b80a2069a60cc1b70176069a60bcc17183230241cf8ff09833301c68f4c17982e301c68d4c1798123f5a606c3971c9530261d283992035301e6a183971a59300e03b81f303de30e2600d16920fa07aa5ffc19b03322ff691f827e97df143405f81a696cf12345b34a11942202cc4b84be7861e0c444c34be38c2a15325efc4e907ae4a14291818b031e133c38690b4979f02cc94d91b8863b1cac18e4bcb816a18142124bb9838a1cdc2904bb1810e130c1f54ba980664b7a5d1c1bd20164af42849286972b06e48814b918c0a2f1a5c7c1ab24652d9e391903689fb13f45c84609a2d631d227ec4fd22d62e3c3d8930d0c1231ec5b38c75096231aa5b3cc750a161424234845316cd2e3e5c78c7889fb163c96c8b8f0f620db41e087b109fa04e45ca4b7588d24b9a27ec7150b1e1c1c36d84fd18f2142c61886a716ea2c9a5cec4ab0cf12e565f581ff17592e462c78006971f04f461881fd17d52dd62348c749677005c6384a198a16143460047c585560baa3d8cc670a1a142c8ce8c068f5b00d4071806e8e970aac13e801718311d0601f8bb0800f001c5c8469f82720af2143c69f050e0a4460b469f984a0a2c609469d88b20fc4644466382760f12304c5090a1a102489145778aea0dd227ec39b072e316a228c1b1212511060b48094800f001c5f544238e820d620c4c66116fd001e00381892652104e046822c8313001c96783ef005e32042ab84230f6a104c0c444238a12001c28685d107da0074038800d259e0fbc0178c810ea21dbc04a8c4302c642aa0c4c007259e101c64081ff03fa2e8c09c8c2882cb0c4c33540cf86ba1eb404a40078312001c0678c8318d60fec03a816508462fac64390db1889062600380cf19060594635807507f6108c0c48bea8847141c284876d0e9e11020c4c423011a106464191b7050632042a8816503e607f40ff81c718d60fec2e18075068e023401f856f175a11440b18095031219ec3a5880f0c7a17ac2c987fa88a31c3c0d0819b0e2a044409c80f517fa0c2415d90ea888302540b184f482cb00bc5f540cf800e4cd464080cf088205942aa8bde888300c45ef4165800e033c0b287b50ea2141c284842309ea0fbc0b1809500ea2f9a0b2c0cf266a108c1f781648847141c28484f082cb32042098bde819f059499a92d91902141c2848557005e033c27884f507de058c0c487b50826314c60d8c4100ea0a2c04a92f11885104e1ac83a5072e0e846338bad173a31e20c4c02f0ea21dbc04a8c4300ea07f40f98c1c819f320406781fd03fe30fc09c8bb8819f00bc640855702ca4cd40c480cf0f6a1dbc6218297268d06266408557038e059499a8c5318b2314460d83470c860a3c62187650ff6172c1138c0c82cb4cd4640870f0336114407a80ed044e0c2c0b281c70aae00bc0c487650eda1ecc0678c5318c631646288c0d068e18fc2e587fa819f104c0678c6d08ba31ca067cc810e0e1c5496b80ce8313310c0c481fd03e60a0c61f8c951811104e9988c6a8313310c0fe81f305060a5c13c8c2505562ffa0b2c50b0a1a2f7c5fd8bef17ce2f3c1a18555006218fc22e93310392172c3d587fb0aee15d45e5919d17c503b6325829f176d033e1fa80ed06b2033c1c9918681db0fd41d0835881d706cc395833721da4652067cc5b18de3264645845d2661001e96c8c75267e31ec003845b190d001e99f8c7b18d612c40038a1925b21c1c38a85090da6033c63a84b108a62dd2067c5091932322c22d934c800f31ec99f800718d64b6406785070a1614240758c991922114c9a740eb99021a84645845b2689033e640813d190e1a8c618400798f64cfc640934b25b24d441a1855500620ffc00380cf18da31cc22c863f06ba1eac07587fb038e2f9a075c50b0a1a15dc2ba8c03233a3192067cc810aaa02441ff803108b2104c3e2835c800f001c048d2d918e9001e2968c7b267e4d2c9a883ff0062) (ReplayFast.packedGroup 6 0x3772a15ce3d1af33af40f98ff09ac735e46b181f31b694fee8398e7903e63b925b5c495091e2daa9dec1c32261471ea1b8a9f85920b5454f4ce199c250ac0ff81f11dc116162c281e69d673acc68981f11c5d441e74f8cff03e2385a6acc727238e189a6a7d3fb27f933966a78cdf03e63322671ced7220e3512667cccf1dce39ec0f88d58999f338c66781f319c9338e0ff8ce2a7774ef49dd51dda7f64772a1ccca5074a362aa1bcafb059a29e21aec46506b950d61d2839920492df62cf859d16f94fee40e93fa9aa70bbc5e64d4b88ca11646a54ce199c2332c0f98d52a86735ac0f88d7ea86307ec0f88eaaa85f07d46fa4ca3994607cc658542d9ad607e46ae542b9cea07e46f8525597a2158c0199254a82b1154736521f8abe39f2671cdf303f239ea66bcbd1243e32223a4c02b00c61d248664cb7a82a335c6668cb703ee32f266bccd703fa07bc6714cd799ae3422a14c55b0aaa39eaa13c585221d509673183f31ca5335e0f98cd6a84739146f381f91981334e67781f319a5508631f866aa83f507c68b8cbf03e63362a0fd41f1c6607e46f2541f83e207fc75b541d8af6506e2b285b4a833124455a4b2589122c92682cd051c4207c475254078622501aa0bcd3f1cba07c476850f7a82643daa0ad415040207d476a54159ef207e47515413a82a504c662541583ea07ec6f550f79d4638740f88d028c2b185487b93c0a4cf4d84933541383de3372a08cf571a060e947bc4e8f8b3e16745ad4e039c0607e40ff8dde9c07380c0f88e8ea6c34d840fc81ff1bd54d8673081f11da941be9b08ceaa0cb34447df83a51f35416e2139110a02742340a1500588aa118c6a54ffda0b6401480984571ff9416e82d845508c6419282dd06f08ba416a9e9c63f0cc9195632a93d2a81f11745d4540d8bae187aa05c7270e992ef63948bbd23bd50262519116968313645a05407828e2f12a02c6e50971500e07d844aa8034d3c2cc874ca7ff1664314537f8e26160c9bf93b0a7fb1ca419b53fb8e52189a8e2d1c50c494fe691d90e8a39f1c9c8e753f783661cac28d90ed23b1188e3948622a7eb0f5c21853f38e52188c9f8c81d23b94fbe0c6819d01cd4fb6340846aa7d70d341a583c2a7d32aec18889d6a7cf029420c53e584264a729f1c9dd06222b029dcc1c10e0a127c85e4fe787ea3daa7b0c5831ec13f960ca819d0116423238cc71b0e32175c11193b90102069a6d6c18305ed21066d68fe51082100c1ff8fe6a7c343c45fb53df8626269a9eec72515f94f6e01a80aca06f1eec81b53d99ef21a847be53d79eea412c3519046a7ab17342fe51618e56458206ac0d50a3146563918681091a4652941c4a325054f4e080844ea7a3342c1cc8f62a79f48cc14a93cd9fea407c1cc8d46a733099c9cc83088d5f198435753cb92260c5449353c98022007c05653c786fa016298dc00b26354ee604293b8a44f489c1d44ab386222aca9e2cf35051639927d8ce2d1e3a0a3c7e14da39b463ec41fa8f9ea787160c1c853c1817e10c29dfc7230e4a2be2199c7250665405e69f9017073e411a9ded3bd07420e9c68653bd9f460e8c68b53bb9f963e7c1d28d12a773175c11153b79a7e3fb41cc9016a76b13642718b1aa76734fc7f683a5208d4ec62c18388a75b14c49d653af934e136457b4999861e0c544cc4af385a22a1a34ed0291fda40ec34e9044958f2b1c579848f09122b129d6c5330c3d4eae18a89dca7530c544ed53a78baa0fa29d2c07b00f2069a9d1c00b001a032a9d0c051071936de340836f1b6e11c29cfc4470999494e8b59252a73b128c9464af3959a121c5754ac795e62b1c24a8ae4a73704140135399832a0aea656c3a519594e5e272816ca72b2fcc1e0539383b61a129c8c7cf0f4948561b792150a354e3e2bd85b4a42b1f3490a538d80320e329bcc2d926f14e2e22186568d5f20b43574db3811e36ca9c4c53d0a86187a9c3c50521261b9437f412585760ae4092910ea70b051c189816ea707099c1845381839a074415c4fb5a3021aba37fc7e30dfd3e962bd85b297c718645f14da99f6a36a47d25245a48a45ac41f537f88fa11e4093838ca6fb07441a886550a994dee1a98418a2c704741709162a6f309ac90653778dca053425b46b39c9e0e6472246af8d661bd43574ae9892a2ba29bac155089d4dce06581a6920706b4481516183660c548b05371966a2c8c9b7c661148d4db65ae866114a542ae8238fed072e405a3e5d0930f9642aa9b5cf791eca0e5c7ab53698b3e0eaa9b3c43b208500260048094a6cb1c8c28d5363893614929b0cf05074a3bda9afc129057d045e08b846e85bf0b7c36a535d9b8e1a8c6e5535b9956371c1d28daea6b333341478cfa9b670d542738db2a6af065415f5351899e13240ac9164a2c313948b087a8a69f1c9c28d4db7830e1092691cdb71a454d361d2839f1c714d2e6628e3d074a39829a3c03306b9407680e8d449ec30de430f4d999ec236646c583f31b194d166ac8d3907f632c299fc15f02ae113a99dc12905793bfe22e8efea5f34be43b4501d9fe60e6480e40d5a1220352861d0c30d094cc63e78424a653096478e52ff9eae340c1cc8f64a5ef0e7480d42a98f1a0aa281cd0391bb60fd480752f18da216e296fc05303d5395e17485b89c8f43c415f4d6d9c8e35b41fa8e56a5af)) (q (ReplayFast.packedGroup 6 0x55368e291b8aa970b5487455498c0e1d36393874d2015551e25e8448aa8b14ec2a1827f02495506aa08dcaa6db4db45a448a99152229c01355438b36081aa96c3ef069654b487e51aba356394aaa0cff50802415aa9fcff10802414aa9ec5d107d554ee6c78fe79fce3d5aa4ec417293a1072a9cc65525b60a8a90fc555243d54de2008e629b9f11542318dceaa6b15942fe95338a7614cc2d955318a7e14dc2d9552f8a8214e42d9552d8a8a14dc2fe552b8a620e3aa44c1cf291154a68639088aa4f31b464c8c9eaa4b1a3415d55238ad215fc1d785b6aa430c9c194829b04f1482601b8c6f02ea1042154c11d06521c7486e82bf05b20c045ff417f892e1c8c2cf82cd03b6461c904882b02fe0aa2a8fc5c50bdd547696e8c80a1db15b498047e3881200f405647d9a01643b49fe46f58dea1bcc21d846f096e1f8c3ec551b836e02840be55198afe0e22a81c4a322b105760ae9502aa2f10bca7f90b4aa2b15ac2fe5513a9ee15341f084ceaa231edc87e550f82be1bbc184550d8afe4c5287fc68b094243fa410c3c110420f22a85c56b0ace18eaa84c7bb0d55541e3249158a95b1c1438194acaa0b0ba412a550382b2009aa80c72d0e3a4984a7b54ff832e10a426854fd836e44c2a7dc1c10a49529ea53854ca9f30dec30c8434890310bc2188713033a1202909c15f242553de37386eb0a9953d630990b4a9e7158422d8297284153c605f8434a9df00fc85054ed8afa1a3c2a654eb846e3262410c0390f6d1f7e3ef8820a9d300bc40b54e78e5a18eaa72c72d0d161b4aa71c4292741538640390be84c71904147826280f701ec20854df802e4592a6ec0f7004d536e25f844f08961a3c94643d58b860f52a6cc60509c64b8aa6bc4a5294949a69a7926908e153562ac85e8a9a70ca4346871ca42317cc9084c61811231829a6c05729a541f62d485a30a99333639986130a46063c21a41eda0fa07b2359cccd269a1acaa69c58b071933366668cc1072e330aa68c69308fd533e29d85330b6d533691f827aa5c3158497054cb91ce23f43308888a9931944326871ca98f1a3c38e86510901531622d8e3ea987117473454c18b0207aaa5fc6470c8a1c7281bc1af0e4a40dc19b51f58b5e18ea087c1af23e9041e083810f2335470e05b91c2a7f306cc9fc54bd8d121a1c2a654bb837e0ba488154b98c0a189a958c1af256138ee71d93fea96f3dfc7c6845d1eb552d6346919705c230b496054b3835e02d43948605237d52c617385b8a95f0b8486e54ad86f243fc0ce8434a57716bc87052b1a576036a805c72725611e062cd8721016643ec3c0900aa9571c8495887f10fe620b440886a929531bf431454a7803e0faaa52c68b08fd111e22384d0a947181c059924aa94300f4a4fc569214152762e883eca937161c38e54998a660fb2a4bc41b082e524e2b690a0a7a34f447b44db7891e36da290c72f09521482831c45908ca418aa46c10902060cac8cd81a702a2480aa44c1cd04894986008801900dd322ea449261292612a424f84a70b7204f409d8c8b251247c465b4c8ba92606ec93084ef015612a424f84a7027a0424081810b0cee4a4ca468c8b214214d4a4ac27f0511322e27781bb083a105c2fa8c8b02fa05441f6548d890652345365231a4620afaa49c4ef18a1524629890a0a91306ec27794890a3d523e028838aa91302ac27781bb291204ec867817ca9134984a448254a91b295c5238a631b6e29aaa45cacf061e2aba11ac607046a1e049ff5489827a450a9ffc72127fd36de30287210b3218a440a881b0fb61f3c6db54878c921122a42c5990d614e362a0938ca9072c545908943163e2b142cd92d2a90301bc023804d086951fe1c78051216951f6026806ea8f7041c08792be9b5b00fc1b243e58bb20f92153c7a10f3a1e3c3c88dad054d500638687010c75391e3909400825304a463690c71932391a91dc725036643a424b923aa3230c4419887a50ec24642a3cc11d057d51de27e8c80a8eb070425494738e5e42f2a38ca5d1466248c9698a54a8df15fc1db85b4a8db159429d85cf226e16ca971c72725c5408e836839f2045519e1a69466a8d74fa457e54298e4e2c02a05c59d0c494f765438b191ee931ce26a8c72a2df08648b753bf8ac650a29bcc72327b94cee39093be98531a3c6144c1d805a3072942c69126f1327e34b933a9933162c9424b2782463262068c50501a11d8e0e58762964b143464f4b1996322c945978485164d2a5654a940b15b12a5616482d51529502e1668a729f17502c9a74a87950e0b3416a8a709d4b3e2c71081f31d492a1e54382c915995076316941ca8d351a40fe81f71bdd51a673881ef1db9519e2c1854c9d473de475181f31c3951967bd8d8f08023d5aa31c5e721a60d5aa30c46324a9517e76a81ef1cc151760fb81fd1be13aae75581f31c51516e1ff8d8e9d4f3a9c7c781f31c452c9658c849316492c6658e8b21091a2c62a2cc1cf0459515e10394558ee21e82a29c1f31b8d512ea258fd707363fc2a28c08505fa03f40b0544f872a3ea2a26ce5d1da207cc823544b872a0e8480d54499b8640a41fa8feca88f15ec30f544586f231b2a21c99f09b22b9aa20c46108be3fd2a1fceb11c5a07cc7df543d8096509aa1dc3f11b752dc626f84e516e150de80881f31d8937766c08d6f03e6) (q (ReplayFast.packedGroup 6 0xc7c30688010f364a2a3e7c50511fa0c7ca0388e706de54c430288010f361f3c42c887d09d223c4945c84323a350cc47647cf8a0a23f4a98831f0c0a20043e78621016a50cc47691d111a2129cae6436f869e0d4426984dd09c623c447a928b0992062c380852286ab50cc476834b069a579c8fc88e311a20d541b78fd6a80f501c46d84e711cd501e46d88fd2bea54b44618725280e023c1288858abeb051c0b1802100260234056824d117e1c941888bc4aad30fd481843338b360cca37fc6ff108537066d795691b814e1e3029386822f10ec08b486b8c0a183443555ef836248baaf4cbbb0a25574e1b79014aad311746e55531869a0d443409530a34b06c48d252158c1a48525b3c735172923a6281850111d121f61a5834f10f91ab63918bbb069a0d443568b672a631a0caf75393858a4e4a8eec60523b9373e6e7846308aa3e1a132c64304c942ce2ff842e9f8f166c8594fb78e5218a27d5c3f51f6d3dfe7e384551f4d2eee7d58bbb0912123c7bf88c4a8930b8c8a14f7f9efe3eac34d848326e70d2c1a691f92a614abe16e867c97772eec4765033a97622fa7d5cf7f28ea23f27bfcbbb11da239c24288f49edb00bcab44be1811e2f3a5ddc4831775237630388dc84a7094c9b94bbb869a0d4460248d583361c723bdc0330ac60fc45f08bba84cb03bc17782650ef6454a43bc15306090e5e7d583971f951de643b834b069a42ac43b839327d6006c29b853f00261de2463c29117a11de63bc806e90f7071c2ae85c3255e433243bc87710f6231c82295c52b86239a463c8c702f621ea463c87706960d3ca2448c3849e22fa43bce5d11860d2c43b8f9f19121ed43b795f506963e7c5e893eb1f9a0a5409c8f4c90ff44cc27a487790ee21ea43ec0a5082d21ee46180250026044243bce5d27d60d2c1a7887b10ee3f8c64487b50ede2f4414881391ed921ee9f5834b06a23fdc64487b50ede2f4414881391efd21de72e88c3118e235443a887709da21ec43f843b2ba621f246ac291052e4fac2a485370cf604e47c648c786960d3cae288c7096257a446a48c7a7d60d2c8008c890f6a1dbc5e8829102723e22461d5fb05060d3c72e925517a21db43d98c8920665634461817b2089230e1a7958d07de4fac0108013015a01b41a79029069e5634050885f069a4f0446183cf049a231c7dd8311117d57ee1a58fecabf3170c1f985eaa7d70d2c1a693b727d53b76afc8edd03e239c2afcc1ff03f237ba9f5d3eb11a157de8cc94aeabeb152429b867aa2530a3c8945033869e0d441f88459206557ce2ad85eb21a620baaf8c70b0e021b5aaf7c89b17ee23b23e5c06f182d135e26b87caabdb0d341a793c081b306c406c529b83624a6c28c55eb89de57a60558416a867047ca1955e7869a0d3cae055e58b3a18a2af1c721237d57863ac87f30a3146fe05a86050b3646faa19c34d06a2127c23d48c7869e0d4444f9213118d50b6a1681ff286554b61a7952cabbf062c88155dd87e640aaaedc247117d473e30291ceabb3099c15155d786960d3c2fc8414abab13acae24e47892e391aae9c34d06a2574608f84a308f511460478450ab9f13b4ae255cd86960d34a98d5310781572e30e834d069e032421b55c99f1e0e9468355c7a0b2400422e906aab8b055494555c389b623c2ae0c613085d42de06490b6aa4b099ca9255bf852e383a15cc68d0572468c09244498ca211226b6c1b5253d35966b28d6c945726544cc8a2aab7b3df473282911f8556ee24b849115d5131638e84c52ae1489691283a8ab73125c52d55b7857a161c34b9314ab6b0b748c1417f8d0605faad9c2dd193d56c624f9132ab5f125c2cf9226ab5b021c1f655ab8b0e1a2c98a55a9838651caad3c5cd0b9e1c72ad2c56b0c9219eaad1c29505223f32ad0c5fb0bea1532acfc4332a512afe58089db957e0c444ed5593ab2642f2aced35f0202431aacdc3f31ed5566639791889cd339a472155978c92113aacac7130e0a1b6aac9c70308f952360da948ca2e30cac0608087034d373e7ac84571ec537366e78dcd08ba3752734ce691cde03dc8b84e6988aa117c07b8e68ab231a2c23e44458e060afa1bfc0bf01720fa2091c34d06fe048c23e84450a99563e71286a11c51563681483f51b8520d617788350421562e2059300ab13047c34584a508f9561e1098244a4c705249315585816a122c8e887cd2015560e0d684d90a3156062c0957caaff38b40fd8d1094370b3450d52a5a69e1fc43df92a4a6cb06c49b2557d823a4b7a9afc69726bd55ee25d8654aaf3086c376830caa5354a48ce557786720952abac5d909820faaab9c5a9297955c6a64844eaadf14f429a85b0aadb13041f2556b83fe33d2ab4c63f25c1559e25d844eaacb43448cb84aca95f1a34a57556389121ac28edd1db01ad52d6a5a8267232d5216340848f290944d60d4808f2269425e18891de8bdf17bc84b9152a9771cc4a5d53e1a7c24342931c1ad09b244fc93184b6aac314cc2a1867a932b26244cc93df1329557e055817caabb01d40b483f901294bce979828b215a1d948db52478a16491aaadd23f050155661448a6caaaf14d42fe5555847a443a06ec03729b9035e06b818101b952a639087a10f4620b440894a90d61554e28c926309710be618891df028e0be2aa8c5310a7a19eaaa7c7311729) (ReplayFast.packedGroup 6 0xd34309872d0346063c0cb850d099e1c7434486bf069e149427d435b835a06ac0d4893a861b07440e786ef06190d2e1a5886286ab008c00882e702210d2e05f85410192031c1a7834a86a306ac0d4884c86974f241748c750a96151c17081e510ae23640478d771ac20d2c0f98da6869f184c39680c7085e0e3c2fc91f4869b004c309872d01920b8417482e7058202fc0d1819d0a1a0f5c1f0842928ea535c1a691370e3a18ec34486870d7217dc11582270a9a47cc63a8863069e0d4206ac1ad09ca023c06a435183a2220446b8853011e3c6a1a7c8bb21d21e843c7886d110a22649c988ea869b004c214947507c20f5c309872d01920b8406381e505d20b9c16080bf0e161b9c1a5863b0b1a17dca7b886311e622ec46c916111090d2e009863520fa4f24a2c4341938e25ec4e2898f130a267c9c992cd0fed0cd627d84ca8643004c0ce80c3018e03740a1431f94be0c544e642538e52474a010c5650bf9004e18f825317761de4010801306690c7e18f88bf29760082012c55f06b5004e5dd8779002604ec1904013802600841a5834d00b6305c368802507323d5a19ac4a911910c865dd93eb002600841a5834d182e1b44681431f80262eec178c72b27f10096009834d1ec9006e25494b48027004c00d80212bee0d0200dc31f066a0cb400982552bda004c1908bbb05e20c7c0d9934f0fe620443948335004a5792009c537066a14fc17883930b6a006c1a58013069a0d3a190c33500420bc41c9801b0a6e0d2c29f8013069a16d419094af23320d3e12487ca86830cd418f82c9112d0cd6af3802106a2562418f82f11776092c8cc94af064206cc39582c91126219c90a889086432eec3bc802109520c7c1648894863f0bc41c988bf0036004c18f824d00dd0c7e29b88c30a7e0bc41c985b506960d3460b42f1804251d40108253119240cc0108bbb118a0b3c1648875111a465c133810b113e45e442f425397760084255877884671a3415e41158cc20b4481b402186a20d3c01088a5242623c4473823311da10ec08a88f505e20d34ae9825284670454a1988f4829b07dc76c4115822a23f45dd88e706a20d3c01088a5242623c426a82330fe220b435685490a6e19cc1a682cd11362fdc9b388ec822b23f4391850f05e21414473802117760d2c1a6834f06a2198432f865b29962294a98921311e2135411987f10fea1f6c0a683d1022a226c190831f08ba12cc7eb842110010c7e1a8834f00422294909903d05e7042c27a411586a20d3c452921311e22eec1a0834d17ee099c476843b202a11bc7968371022a1d8a178c8e70a9214dc339802106a20bc4821834d069e0d4445288e324261204478843b11d90bc617888e7004223f41a6834f06a2197c0a688a511c623d490995cb2bda579c21788f110de216447c85ff09aa2f3c0d88bf11ab10bc6129839317760d2c1a688e32bce310460b813b2155094e46884a726e508ce3918512829b0d2c1a783511fc2117481341179eaa3652012c86b11ba21a2010c02111fa0d341a888e710ca045c5fb88ed004a236c0a688f518e6573c478414d86960d3caf54025869a0d4408b8bf711da140c0108865004a23f4a9888e7063e0d3c0a6823311e231cc42188f50f360d5447c8721066a200485988e28467239c0108865029a0d341a8811717ee23b4281802511fa54c418f8bbb2baa094c47a88e30e460bc20a6c4d32b8a570a08bc02110ca239c0a688f52baa0bcc46d95c3004221940a688f52baa23c447e831f11ce009444d823311c60bcc46d83cf037654c45dd834b069e424c3f287db022e23b419a88f926c648ac4684335863e1c849c342f3804221940a68c8b11e908ce280953117760d341a783512b96579c43788f90dea1c8440087dd022e1204476414d91360084432802511fa54c4473831f069a0d3c27f872305e623c40a684d504661fb43f087ff240a12dc2ff8335085e238a19ac43d0b8e135411987ed0fc21fc4416884506820d2c1a690930c1a1814305842111b621bc47c95db05961ab42fc865f08ba0dd47ee42f391fa1c8c27f802110ca0094a98831f1776571412984d311c60bc628987ed0ff21ffc3d3860d10de552caed4253804221941a78351184e1c341a6842e84671c8caf44025869e0d4436f86e5184e23c2010c5490a6e19cc17688fd177600940108545028e239c1b7825311ea1c8c0d685170fda1fbc3fc911b0f4e0cd437f95db044608cc140816f06960d4417982f11dd63bc422e8eee84671bfcaed886f117e23f412988f5035a2eec39188e706de145c3f687f90f4e0cd436f834f06a21b9447884d1032e062c3f7911b270a222488f82d70ebe0bcc8818f710466238a3afc8fd11ce0dbc12988f5035a2eec391875f0a2d1bfe47e825311ea06b45dd872311ce0dbc28b87f90f4e0c4416a87a8866b06b439184ff2a620c7c3ff86f510de576c18883348deb183430388e32bce23e2129c8fd280e239c1b7814702c60bb401280210a0e1f3c37f87210e4a23e4aed88bf2bce575c0e284e902c223c48e883251776006c01086f50226094a3e7c34f06a21b7c37288f109d2132237fc8fd063e501c473836f2a620d341a783510f9e238cae595e717be21bc47c848111d223c430386ff11d91f3e47e940711ce0dbca9887cf11f2575c27488f110fa092c437487d8a0a))))) (q (q (q (ReplayFast.packedGroup 6 0xcba426d4691d49212e0fa8dee90930b640e881cd2305211e16488708fef047ca6b47638e4e18148de92b281ab21b412580d48cff350472f81f11da518f66bd94531acd151633f82be81ab21b4124884f03a2073431e8f2121ee016c3fb8545088a54bca5d80d5116911163fb81cd108e3a8a06ac44510da1d8ca5d884d1156229c4588873016a1c9c5c880d509c2042c4304847839a517a2a2c63d0fee151447b47f7839a163c75181f703fa37aa2a2c1cd03a243dc8c1805b10da1d8c2a282c9109252cc4474545865a21b43fb876303a2073c7a48f151de6151417792d3114118f631e884705c254ba423c01910da1d8c2a081d1039a18f49af8391109e14e4008926700de0504410463d858223dc43687f7109e11143b181cd048e21649b0884b10ca21a442382e710d6214c428863d10a921ae3948763035e4ac443580af11be52242cd85ff04a521a6222886d0ec6213445588b110e61c9c0d882e7237e22da432c283108e227412c888a909707440e68e9b1c1607cc799484783a21ca4434886b1096211c432884890d702d4958486983a22284447887910cb0c3c9944859858221b43b1858f2a5e15141738859035e4b4c9fe82531142223c43c86fd0df60c3c12c82a690b3111443687631156229c4588b9109c222b22a2c44510da1d8c42988510a8a2132427c86d048e213c43687f718ea2162427c84f088a21b43b181cf015608b42f088f711e6215c0e881b110ca0b04790886782162212432c8bb1a9e1814470485f8c0a353a42cc1cd1c5a3ac40f881ef1a2204e47a4484f849221b2422cea91f2607cc71346238c4620745df444590da092422246eb835e4ff2222c4450dd602ac42246eb8dd6073c0e6886d0e0a0914222884509de41fa422c6eb0e5e1cdc42b886310da092c3b181a911ee238445d88fb10871814400c2d50b36094a3fbc1d1039e0c1418381970e1a5222375c86d231e092c29c85410b6a1baa3fac4e907d91bae0e686eb24cd1fbe31a83b908311bae00c80110dd5111643688d9049614e42a385fd08891ea6a168ca319411bae8c7806e888b091c12487a9088a042c9e44521833a0912222d3c9037607440e688850dd60a240bd813d025a148495b844505d51f3e15f82ea8f531d8c2a3801f07d214e43d447cb835e47723d4c0112a211de60308d428ec7032430e94888ebf47e403746ff815617e4a2c46f59fa238c41478f1e8dd7152c29c867a8dcb3aec71b81f11a310c360af830c8d7f185c12246ad85d20b8c33b4097802606f40849203257e025c073463d8b361512305c70b0e06577c18445c78e46461a2a4c61d274d15160d9853f8c0a094a237c17b070b01fc90543558e261c14369434f8d1216321a0c01306820d3c2a58354869f0d041c2834f08dd14de521831d1459140601c806e88df004c309872d018e030c0c781970a0218ec115817d240604f409c93350a820f2c1c7846e8a03004c30980bf018e068c28686bd0da244dc2d785a30b520e3c21785d9294e41f4a80801106ce11be4668421a76e11bc21083951a590d3e00983850682184c39693050b460d3c1ec907d0c6a02aca2c4385a8ea184c39682e905ce02fc06380c303460674286868b2b12129487f94d70e3a0db42148385002214e48b990a1097a19eca7285010c6a1052280c58f002214e485092610a02144c11584b32209144e31a90fc8a03008c00888a911a6235c42788c10e5606cc2488061244d0e16009834106ab031c06192028683004c309872d018e030c0d1819d0a1a0d04345958929ae53241c283550a0214dc28980a929b914de011844e8a0306741a094d7070a1434309872d03465624a6490ff0d1651d417482c1017e030c057920b0a02144c46b884f114e2304030872b2561144e009872d0a1a068c309871d0a2641f42e785db0459144e00992110c750d56009819d0682535c1c2850d0c261cb40d1958929921a2c38e84a5032e0d5425e86eb2a2641f4a8594e48a03004c06180bf0682482c309819d21fe143439681a32b125324a6b83850a0210a487e83552421140639685130a0218ea289c5a906c5140600992110bee00441b3434d83f237b21a5c0130dd21bb483e43418c261cb41a5930500260d2ca3a834d0c260b8406382e905ce068c34d850d0da244dc36485af0b460d3c1c783d906821ba483e801100460442259c85700c22332237cd1f08430e741d18fd686830f6430986f10c7a152c32886530c6a004c064932507de031c0f280bf018608b4204840d0152009ca408421068212cc280846f1cdd140682885011c02390c9648e770b8a141601690d68a0300ac970828f052e3c7a259ce6908de12040f88ee48903118c22b8ff888df4edc7e4906b052e291a1a0c34106de10f49db89b2887b118422f84531ffd10866a0834106de2654686845f1a250dbe26e8b8486834cac1a0434ba8ea0d3430980c70186068c286834b226e16bc2d1838f085e17641f5434b802651d41a686130e5a030c0cb863b0bee17cc11383eb06de1c2ca5e830b06950dbe30980c30e5a18ec2f983eb085e089c17080c70346065c286871d06de1ba433e830486df1c743789149297e0e3c25586d2869b004c1aa836f0dd61b9c83e86130e5a4c14009834d06aa0dbc38586eb0dce41f4396813d0da613ec0cb924d09950dc69ed822c86df) (ReplayFast.packedGroup 6 0x139c5b8430d861e4f7a17ac0c7278d08c620e84ed07d905c674481f119d505ae2ad85e682270ebc85040d3817e42d2068c1af0ea61d6488f87a310761bdc19b40b7827a32da049c22f04a9007e164831c8023214c04980d102c631d4008801f01aa073445d81ab04a202dc47b85e10c0e4fcc2c7859d283e01b446640d18022007c42988bb10c6094405b82f509fe23dc2f088ef11e623940d980d50c0e13546ac4011803e214c06a822f04aa1bfc431809301aa08bc4298255003e1bfc0e785f9045a023463a862107de00441a888a310ae051c05980d10226034c42883332626426429341138eaa446c0b540d181aa215c05980931146214c45d8351045e095400f81cf0bf208b404680d101a61d5488d8171171d034604980d5045e214c12a801f0dfe31d425991f911e61364068401f90a622ec049830d01aa08bc429825511b2152c2a382310de200441e6832318ea23bc1e788e1088a044c00f44458c2614e40e685410e661d7c8c4842f216a499c87b83b303462c92191c30d01aa08bc429825511b20c8c008430d8022024c128830c8463214c11888ba864707347588e2d03e607c47df8d110c6a316c7e083f31f3508c6008809304620c3642980d5045e09540e785390a8e17f411680a118ea23640e68fc11d6238b41fd81f11b42038c6884231812609440e78113045a4f24629801e822718d40e692670272111200fc1cf04a208b404693c911e60c8c29240118126214c06a822f003e08c4089885d09fe09543af86ff0a8a08ac6298013114e152c29c85470a82529c00841138226004c4298c7509fe0354117854b0a72151c2a082550ebe1bfc2a2830d045623643af80118a72073400887b71d96394c0f891048a8b07340e7822d0c6a499a089c86309fe215c0d7811289ff14e42a381cf014209441168c8b0bf90c3662994a68463024c118830d0647214c63a88a3061e219a186c85311750bd60aa84ed2a3508c642988bb003e024c451886311e6488c8ec879d09a608c4046830d2a36055447784d511c908c639584ff01aa0c8c0e881cd039e14947b78d771b06361c0ed823105ea22642a287fe8a4b1cac06a80a121ce215a199c1cd24e10c360e7822d10a60354117854b03a214e42a381cd04aa17e431a941f036a042c09c817d0cf6460c8408289108e3d1a05bc0d5045e073c5d7822c803f214c049816318ea228c05b88531176007c91188f2803f02dc00f8163061a09440a38853117614e42a381cf11ee1ca48ef8bc50f4a02343cd822d0bfa2f7ca0288ee861b0354429822f04aa0734399875f283e0c348c784b2861b073c6878d150c6a08b420693c88227035442988bb039a073c77a8eb11c5a08c40f881f303de344412988f704a21d7a00fc01f0a8e03444798faf1f7a1fd41f440d190a6488c45d40b7828e214c45d81ab09a60c3444c80d111e6136427288ef11b2044c05b88e082270f5c7d740d190a622ec0d588531176070419940b781aa02dc306832303a2073492180d10fa2044c3d3884f056d0cce0e881cd26be23ac06a822f0a82148c28f87030e5e1ccc241812511f623dc160868106650c3642988bb035603540e681db05923abc197879d223e470c470817111de0f5c46c84e711c905c626e88e48127214c06a81d1039e0c34183830510c21b7c38081450316054c45d889911de218c16481ab03b6024c0b8877d097105c63f287e90f1e1e9c34290e9066e4ff447588f30e4a23dc292849d11f5024e06a88611132076c42988bb059207440e7830502a6218c18688ef03160514183870105da14e40e683cd012608b40468171062a1df4432877f1be221bc8568807176a0dac6f3477f90ca073c18682ed0a9614e40e6877f1d1a21a41b591731d0a3a2c1f9940e8eff157406a822f039a454c2e590ad0eca201c2f490cd0c4200ac12a80e319b91df626984d90a4623ca0b8c1ab039a073c1978e831bca3ae43d291530aba1d8485694e102e1024e1768861113207440e7830502a6218c1e680d503b6214c0e6822b0efa3a0c6f28d7722a64574049477d90c222640e881cf060a054c431822b079a03540ed88531176073418a877d1bbe35c40b480931d1a1d3c436876d17a23a123bec853117607440e7830502a6218c18a888505da218444c822b079a03540ed82c9039a454c3bf874f0efa1e1c0498d7505423602049c5390a8e00bc04985fd11b2094404788568f0f07346f182a11be91df61769153215a1d943be87870efe1d3c42988bb03a2073c182815310c60c54430889904560f3406a81db061a07344388de11aba428c0b4809309f221aa438c1d1039a205c851802f1ae521be0e681cf1bbe454c6f4486d80222012049c0d5045e07340e783ef0bf209540668261012601d4743486b839a37c46be8197031603541178bd118863afc770863525ba039c12a4865861a0bb429c81cd039e37cc7488ee310ca3b348a990ad0eca0dac5e88ec290d30c34176854b03a2008c0e681cf1bbe3a047468e930aba4c347428033179a113c74548658026152c29c85470a821034a5346438c86000c5e64853849a214a430c1d1039a073c18383050e164d5a0c6c18d2205214e127885711ee52ec06a88fb0f02214c44c48598372493a42ac5e10825214e0e881cd2b6921460e681cf1d0607c46fc475f803200443af484f8582)) (q (ReplayFast.packedGroup 6 0x133a181c30304452f16193834b0a0d2f0e0ae83df01152f0617487310dad2eee6bd81ef1b1d2ebe0ab8026975b13341f64a41807604ac09988ef148202b40b9879c9747021c1f54b8f8aca562a5c2d44b21552dc68938c9896db076c16690c281a30b240ed80d096d3211c0734b53865204740d34b41a3e61952592c72303620184ad74a85820a04341a840bd837a02f40d34a61840e5154874418d84ce063252ad1770ba61062520c01111de00ec3ff80ac94570a840a14a2786a20912029c053009e069a50ccc9f089927ee4718173034d2716626828f182922761958329113a01da4dbc085034d0b7e34682de913702d4302924a89431a2c25086da800f001c44d4875800e21d24dac0072999265600391709277001cad344c5800e131247ec0072ae123ee0038d6c8027001c00945f1800e17c247cc0072ab50aa600382a880f7001c03d48f7800e482247ac007280523ce00394c691e3001c5fe48ef800e4e92476c007299123ae00394be83db001c0f648e9800e4732473c00728d9239600394d291c7001c6374411800e1042470c0071801237e0038c1891bb001c63248db800e453246bc007247d22c6003929e81f7001c07d47e3800e1f8a3d8c00724811e7600391508e3b001c8b44715800e1e72383c007226d182600390c48a1b001c871450b800e4302078c00701e1141e003871c834f001c0d341a585aa124c075419b90ce1b5a0c9c00711360e32048d2a31161001e0038c790276064a003c007012232043d881f317d502460c9850d22ea319a003c007072a001c0cd809124aa2faa048c00706a6069422a8608800f001c63c88d70121001e62b800703261c1c283850b0e2a0eec25692dd02821b5246bc00718ae321c0c9933718ce11a422b951d0906001c64387070a161c542c786a10da62db2456c53d0a6a16d244eca8503b627ea179c48b16d9001e62b8193115a31ec96e930d000d064e5d68beb03f6064c09e8c30832731e45d68c31113a064c179819b14da235c0cd85070a162366249848914c1235e0cd85070a16142652d848d14b10bce4568c7b0a0e142417948c5878615fc2d944fd846e08b2143c5350b65064e17388c509fa1b242d785ad17d6064c0d2828703e2478c50c41a5834a318c22a92d919210696231845726a5064e2c78c870326115c0484193833622b463d81a50a0e064c286836b14b6295452e80e71722248a27ec7070e2a3204369934309f922764628c310336141c2858b1905ce2272462c393074e0e7464088c518cd1c3e125915e850f066c92a428585aa4f8a0d0c57f0785066e14381a1050a066a143c1a10ace066c3648287053a307a0d0cc87188a0a5c5f5419b8336068461f8c25052e2f5a0d0c19b050e304c0d087150e1e51dc0ec82bd21091c3e2b3819b050e304c32582830cf50a1e622828b17d50a16640947702724d0a0cdc28711ae51dc160871503420a1415e85812702159c15d864b0a9a1c3c0cd927b1859235e16087150342076415e8285050f0a1c5fd829317b5235601b8110850f0a541488c4e850b0b04842828717a60a145ed48d3a33e07aa468c57f072123362c085b48c870bbc32148c98c6a4502462c50b0a1a5462022c4690089230e16a8a26915b22b499785070a120dbc46184d513ad230e284850706de274a460c55f235a4d1a45fc48f16d122ee2468b80915b22b426981930336557a45bc6810e423f1a456c8ad0a0e142445acb59169213545a948b19162138c5a048b1936e13544da48ad915a31ac1f88c57116222b463583f926122f0a456d2cf115922c64568c8307ee31aa456c5090a1a448c99188ad18be100c5e048ad87fa0ffc5e448ab892645fa454c1fd03f64d1237fc6710dad188e16a859b0c45182e60186fe831b0b5c305939905761c040c646718ce219bc2a648a78abe11941fe9339106d22961c78c1691471c9c31448a189ca2f8244fc5670cf522765208a43090a28fa44dc055183522662d685a70a99225e0af86ef270522560af86ef25861134184489389564aea448c7010e1a0d2c31d488f9e9e3d2c22c8f44911b031c013488b993210cc9a6488984964c92442c18f008e445a12fc25f06e522062a085810afe0164013487d8b520d2c437816090f31c4c38286d4812f040c04b48758b06526a009c013291921ce00995a090e3004cab940dd80260372437c01329ed21b600994ec82bb004c0ae486b80264942434c01328f5219e00994bc820f004c08348658026485a431c013202521860098fe490bb004c9cd485780262f8a429c013174521460098c08909f004c95e484780264afa41dc01325551ffe00992028fd3004c6df47e5802643e23f1c01324f11f66009920e8fa3004c84f4611802618423cec01320f515e600985788243004c090478780264232013c013004d1536009854c8eff07048f5477da95a463a3bdc14502dd1d7e0f990528eab166ca5447538ab6432a395ce0319a632e2118c23108311bfe03b8bf503ee2f5237bcd7503e6365a36fc19911a9120623084808d0b11643bd46158c0e3eda306c32d1455179e39094848a9706cc3ec410f816a043a13bc54b04ed151e16d95248a8b1944aa345258ac6487a27fc07f0fc5111e20390ec82b3056422344b38e5650a2222c0f52a410d46009822f01aa466a199c61529e109de34882768647) (q (ReplayFast.packedGroup 6 0x1f6a137c6e904dd2e263908b888efb00cc956446f881a11ba24dc49b0ef9168632985a08dcf0edca8641598dce0562819c0110a991c760ec871ca04f16242834a738b8a57ca4f8c7212391239e07f94da82531a5c09445cd8b9a239a41dd3811075076e4f881db14e5404e7db8fe5138d3ffe86881df26f930961f78c24964f566c7bd47f58fea106253bc011164d230e4618a77059a2baa7fcc2d921b939de73b84189be337c472e4e11852e0a347084db185b20a8a6c1c0110ffd30ae6d881cd056d2bce8158dc507ea3fba51bcd830b6d28d651a8d6d05a62b6251acd6d145d28c64eb8afd062a29a2512c31f15d9277e8b384d090cb0adc15e81d118c9135e9c08864858f277c5128a35146e135c51842c3858e0b0c5794be791da11f25bcc0fd034d09be137830690e331541ca8c2a8dff168c39688710dfd22fe45f8b789453004442349a5934a0b344c54997932e28a451b8313154d28a65f383151451265e4d18be7132d3f962738b7a955b09b418249af935e2cbc5648aad1f971c948c84d139f9638bc0ff8d129fbb56ec566849315893f5e1868aa89a7723b46014cb386222aba593c611164d29c64f781db14e132a669d8ca907e632ca69dc40107ea34ea7e3c08504453ede9508fb685e7124424b82f29f6f2d2427189ba9f6b13845764fa98fee047c2529175028531ee63d85069f33382c72d8e531bfa099471640bdaafa06f402980bd221d3ac67588e2d03e234421f3c08707cd3e5e029910e8b5716ac2a64f939c5e2ea47cf4cbf82aa32fa7a8c4bd09e1237e0d5833691571c8c3308fb51155025e0de811d16a6237c07080969dbb32641e24d6d859e0b545364ce5993232da66ccedd19c932fe0cc86df02a635b2051c1b70146039a3ddc6810e4a0cc43dd956283eb32fc0fd81f51bc932fe65f81ef19b13b2e7e08da108023e6a68bcecb1ea238cc0fd8d169ea307f41008cbe9d973d4470b81ff19fd3ade75b8e171bca07dc7194eb79d9607f40f78eb69ae71c2c6b940fb81f6113a5ecc077173f2e7c0f88bd89ee3055c4274f539f763ea41ca8f9a973701dc5cd81f503de2e4a7a3c1ef17d13d165a98087109d3cde2ad9462973701dc5cd81f117a93cb68978d009e3f3264adb4f1ba9263a1a778d2f92199337e0fd81ef19bd3bbe0ec81e70e3b01dc38e4eeb90ea343a772c03f292d21ee1a3887a9dc71cb431886bd17893b4e184821f0fc93b361cf8cc48387070c0734ecb9d3e07cc7a84ebf802205f401b886a97f706645fd4d079c6234540ff8fce8b430c0407e82808aab341c7c781ff1c45108e2aa84230b413586867911d226235825a8c267192126e60488b51168613744dc4eb991d619ca746cb091d1a2c42479c8f329a21532750cea11c3207cc7af4de783ee07f46f34eaf83de3ba2754d1ab1acd3a96a2d8f768def1bdc6af4e918ada4bf2746c48d1619286e19381a692c7258c50d4e8b8076238a744cb31276a26ca743c7091d071c6c31d49d389aa274a02ac055023e0e42646c70319193a06298853d0ce539de1f684c3083939a601d88629c73392c72e839d1989380e2ad846528c53806078802694ff2b0c16494af14fd37c69368e3c9bdf19047324de99a8a07ec73145c78f76171a6cecde91b3937b60e7812d01e200fc0d38059010a009a6f4c3fb1f31286e53682d51435378e272831c9bbf194c1514dd394da56e451f4ad396860c745694dbfa16a4d326d8cc650575369e632920c9b2b00fca494d93883a13a42ee41ed837e0c94872914f03d9361e23b8506964f177c2a6412398e2048c59346ed8dda1ba444c4d83a30a4ae26bec7210d612e263918b8883db16040f6485d821a21726bbc7130e0a1b5a640c57f29a1143619385070a1a32026bac717033e11fa6b9c5df10d935c68248d4507463fca6b6c93b0de1128639884a08ceb23ac33a4d61800e0e426acc3db21690b7e39882de9a1f001c1c74cdd803a032a669c05303c932e66328506995b013c0f54ca3800e0e2a648c2d92419321e0df8b529907173c640c6e90a9931ee92386930a9931e663c8e390736391263cc3a1072a393a4b6c96d09aa259263ac32b10ea449a639c86f271531be25d85dc98d703ec8b24c679b261a846cb4c658d2a1a442a644cf90de057426745d98bb2141a631c6b90d8a141a62fc28f1b11315e46b867c98a7194c37842c794e20b1c5664c4f8102032a613cc27189e3f543528fca989f1a8c3538fcc989b513c7d1839b1f2d311643386d4988704bc09b81a698834d746c74c3f9ba632b46d84c31a872365a613cf531ea21a847a64c258bda43f260fc68d0da9306e0ec807711ae0ad449d854c866b0cd42794c1984da009a319c5650d9e18cc8be4c15836a429a609d089078930267d48d1107323e6a3edd38910a11be687086d90ad6219a236c86b034d11ae07a802681cb039406f81a683071fc43f687db0fc211ac23686f9030612da49bc86f17ad24ae4958949059624da601c86f0991300629d822297fb08cc15e857d0b612fee38884ce97eb1c5c38486d697e3021c041841096db1a0c5b64beb9cba412c1478f2e97c7235c13e487d802e006400a85a310f92f8614b828b1e6d2f6e318938e97af17641f645ef8b8a17ba5e9d03b1e5e3c047dd826520512f3ea2b833694c30b240ed8a6081a303440874bc990de) (ReplayFast.packedGroup 6 0x40429a1c86f09a14aae081810902ea0d4462149a5832e068c77542d195862c441688a3a93233f2c543498d934a0b5416489908597263416589b0a46f3edc5ac4b4b96ae123c5a547b18f624aac91b533b8102310a99bc007034e064c0618026a65f001c0d38081004d4cae3c380589f97319486e4aab95862c444d48fcb155504565618b0712822c44584811514754ca65f28305032e220277fcef71dfe3c1a943d2870a4d4bf627180ea945b4bf461142c3858628b24dbc081136d28b65168a6ca6472a141224a2d943a0b2c51652378f6248da987c0f511e1343e1c7930f1a1d30a66148193071a4c3e00a8160987f30fc9878cb10742329a987c3a3074e36d20b5c46502d54c166a3845d1a7939363448e4ca5fb2f541458c108de30bfc37852f9aa1e13c296fc72d00222f1447852d99f363ebc1f98fc09bbf377c53752cf8b8a01f241bc4011a4905ae0b58836a59b05ec90552c9a79624fa95fd1d1148d0fae04183eaa1a7434c1ac52bd89f60fe295dc083034d4ade1a881a6a5634a748f983e482d7434c0b54cbd805a00cc65e46f98c6a17cc37c4c19a2de3064183426da2de0c1c136830b004e3d7e0ca819700b134067af8d0103fe38626e7c24b19312a7646182c905aa121c54e4c8196a6258a5f3c8ef0159259e6e794b692bb32042a6886d17cd01f62ae807d219923664ae88d912ce12244b84fc59f9a3e7c22e8fc4a55b2bcca35849325154aae10d854c94df29bc151466d98da19b2950d47f2a314a7e82289d315e525a64dc91c291b3124c242896888131024116450994da23642844b27964e3d5a945d3e3160548fe00b923e8de3176c378527b8e3a3e5a923d34d248d49e608f8c7b0c561c4ca8394669c5f00fc4714ac19c5e2b0268dc3a71a3549c601f88628e6b06fc39a9102a4db06fc4315261a03211a481e41918322067c0a151a7831e469a928c38100b1365e2bf8d0e959b35b456682d314592a7e54388c30922125454f8afa994b365c6524cdb83de336a110c2210489365e6cb81ff1abd14262848a6c9c4b389466b8f5e9eb715fc2104e219c42335c7ad4d05886a031c8fe484b90963412927c56922f9491e64f83891872161c15e52438c3a490a726c68b071d3326664839f1c99490e06482448d2b327c0ce91270d2a0af291bd2370a9949060ef8c1aa47f00540b08052a45704948af41a183424502031c02d00c5489e64c83c8a43f159c2d952178bae176c304521594324c0a908d1870791483e0cb82449d3f32641e14d9b807e527a336d2df08fd199e0f88e9e8a5319b4294866698cf319c6cd52099ef2340c0ff8e1c99bf0a5c7a4484b99be212a902d4311c51480e02991fca3eb1b048fa4479a18e422423c847b0b124b7a8fac8eb113d3e36a9381e51932079c09394d09e9b15fc2da484b90963322752c0fd061538bead18e2f052639ca560ce211e9a0a5c7c6427f81f209fa263cea51ead10ae2ec83e9098e10ac0d3431386262b0242bc857085d47ae47c82810a6a4f528f1cabf154a166c58151dfa7fa0cdc99d8b8693a70dbc4e94ab1861e2ac28eec6ed060d47468e88ace9fc7117c2308fe2a3b3107420c84c117ad2b2e566859b1595474e5588adb062226ea579caf315d9188e58a8b21163e2b143028622a3a30c544d951ada35a0e3a8e6d1f309e9467ea458a469b27364c20c4aa5957e166c9f1475f8ebe3b5a186c30d0c1a2a92579d30f13990fe6579919f07f147262fc841ca3873fbc66b8e5e938f28e40758a6886470c8c4e34def9bde382a8dfc53b22da1afa8decff5051e3c8a8d7ccd72057396c22e8e649e6340ec780902904ca3cba781d03d1e0640ac1328f30a06f3c0c81b902a9e4b3c945294f2785163c9a71fce3f1c9139067ce8fa69c7f390422b8e3e9fc73b1480881f31c913e7623184571f393c9656d831513753be67928ff71fc6099477c51ada29221d28d5c61d2785467e1ff943aa337543c27a5199886646728c8c433272946260ae84d0a30f567c64c4f558a6246ba5bcc02701f303e45bc4bad85024c0c2a18bac9b1b1c5c38486da9b171cbc33b41179eaa045c6c583f11b1945fe0ef834ea2f7290c1788a2c943703f407c8a1b04f541f6536859f0b362912747ce8f20f945e671e95371acd45de14a8ba8a2e3077c4395169a71223aa2ecc5d50bb11fae9d387eaa2c317ec2b8515d94b603ac5195153a0620fd46e543f99b5e0fe47f0473f80ea1cfa8a8c28d052e382a87ccff121f240b28a6d25d262a186406948f3aac2545239dc5310e7518ae31588f29b173d546c5513789ca26ca89ad0c30041448e2cf859d15fd32e61948cb8a237563c92a8f5f0d423d8a87cc3f51b8d1fae3f58506a1db32641e050e78e4244d2871c2fd0e871d0c14050cb8d1a20ea862c69523fd430e29d85330b69430627189b2a167054c7e350ab8e161c0436945dd8bba4c92851cc612a1e4c922eed50f0bb931be20c8c6f08391fd63fa841c850f14f4143505d88b2417284fccd708ca39ca84ecf9f19ae38ba84cd00119ae39ba638cc7122f621ca849cfed19ae3972846c857086941f6588859b161d1636385870d0b1941ee2a19556a06f072484e93129fcb0a5c66b41eda40207b25e2c72d1789045624481148643063c1904a73880229ca03dc07900f52dc62728fe48fb7162c5b8462d8c5a)))) (q (q (ReplayFast.packedGroup 6 0x3bfc8d78f991e463e6c7f58bed0a4a354a46ec8dd228126e631989b90de92d1e822904b08ca3fb2319c6331e792b96948867d0603194c94e42bf834e0c0413f412182420afa292c5250ac2155c8084abb95da2dfc5b087cb12c92ade71692551f351166579831f1a0d0c3622c830c8f3f0a2c14b8cfd03fe3d0a22cc4590f3d09666ab830d03fe096254dc8ed22cd28860ff8d108f1f352467c8d1519da099469b4481a0c61e3a21ec43d0901048e09181c1027a147a4f3ca210c66478c4f3845f08c24042510cf3d23c6419c83984632011279e836846520051e7ea628e488f1f3fec22d90108b8f32cc567430d9cf2530c7214259a0e6402422e905e83d3352c690845b1a55074e5108254824704e411581d30b8e279c0f481231ede41fc52f81d511f64a4415382e105560a1ca0f4123844e171c0f4858904ae279c091813d03a604e41608a5f061a2dec5e6825915da2dbc87487a10f1e1e7c54d425985c20aac45d8eb283d3279c2e38123027a074c00882270456178416081e920fe21dc081810916f6297c5f582a70a222adc1708258956f0bac39c8ae511750a9e576830f156d07a64f385c7024604f40e981390022089c2f082c114be2fac096831f061a17d45ec8b7b0a2207a41708259060e303c5b786e92156122c44c8b2284b32bb45bf8ab7153643a46a782590dfa1bec15341e9863e17d42fd801105d61ce445d8c65057e431c636858b03d1279e2e38123027a074c1138abb0b1210f621e8b4708ca279a5a3c43d20ba401a55dc633044e08ac4dc8f0f10ee06d40be815512f62a9626a8a6493732d1c22f84611e4e39224c9c24504a925ee5348afd061e2aea2e3c5c702160b9c16c8283024604f40e981390022089c096831f0e7217ec2fa89b9117625ec57983270ca22baa4bdcbd9002225ec23f862b228a507a220c44127f9171e08582e705b2048c09e81d3044e0b043198e0f09c6274c4d389dd132647cc55290e90926171a4dcc31f07de3e4c57991f326590c8e04883231371303e3288305032a56420f4c1e918f52b9619490c70d2e31b49af805703d2009c43584c5011518ce319845f08c23e9a319cfcd08ca3e7a091c1d3027208ac160812315ca28cc37a8dd11a2a38c462481f11a0e03d409a8eb5193a0aac60786331bfe43bc948865327c937465128f6f20fe075447d929105c20aac1438ce083ab06d40ea4bcdab12431c1754a3394660c7452d4ae585362b92575c11f08fa1c0c4bd4ae5827204f409182831e7e08ac08582e703a6089c1608af316f60bb432883070e1645645e6831d15d612345724bcd9a9a37448008e6f20b23ce4014856317993cfe7e48d151c623e841d19254824704f409c80110456120479f80f7036a04240be815102aa21ac8b9844b0a8614d4326928d0246015c4568ce09e7f089c09e84810ca23cf40e9822b1e7e162430686f514713cfe328946b05820a0c16c82e713924ab46e88f0b1cde41ac0758f3929d20bbc3b58797063118ae0ec908900ee11fc381862a8ca347cc32a86508903571c240900d08aa418279ecfc91fa2118c7d04f0f94d2138c4c44651860e0c14328933e9d8b166c3124e938b3643ea4e8c9b909b6139c4e84e55a07a414422e8fee9c1f51ac8f9836f13ad32fe008826f060a1fa49074c7b91da21ca297c52f1bfd0c7e8098b48861b0c34518831f23e6510a0e9c2e303a527fe7248d2b03e23b124bdc70b0e2631ea450c8a11495074ea5d81d3048e0cec19c813912f5263e0be81510ffd25ee16e83252a6a0e1c93345899c1e19520eacfd92691074e123833b049a0ce4192813907de0b74a5d81d314da263c09e838703aa16e414388c90726464c284916713fd07560ea8cd883a752ec16e824706760ce41928139027a074c1c385890b720a1c464919324362fac37a9167087916260ea8e54870f079c66981e50b0a162429e8cbf21dd07567f18ce083a70b74a5d813d03a616e414388c92326486c45d8bea83a708ac1138139064a0ce4126833b048e0b74a5d813d1caa074c64c81e70b120f1c94688be83a70fbc008941f03a6040c0be81551ede41fc08481510ffe01640ea88bf070e527245fc8bf163107560088c711175074e670897b170205a461f81d303a939565f58dff19b127fe4ff95c69c1f47cc8784ba391ae21ca37acba30de937fe0f38cd30b421c726eeccd11cfa07e46fa445988ca11647364a4599a20a3465d481d811e035a220c81d0c490d5e7338dff1caa099470741d59bba1a846b541d3852e4fec0e981d5286e0d5c3da87511bba110474981f31e1d28762e6802093c328745228a43123e278483e90b09c2300c46b34d69a2a24f125d1ce111cf20a2c79f4b47968e0a34adf4b479e7a0a2c73945d18ba22e8a50dca1b04f92d069449089248522fe17988be9443490c84490b693ff427c80389e788b63fda4e5d2551ad20ffc73749c996824c0a450c9e7130a297452d88a112451e064ff894f151a2d1c3c08b44931f279c52e8a210f02248a4bdc9cb1392263c4bd8781120d22ee5b788bb16f54d5e8e0908907814d4e14881fd03f6335c6934ca1994208046b5493392660c4448850d383ba434a9a3c26716a21c2c18350d3823a004a2f5d0d30bd54d16298853b0a7a4d246d3514ba29634a42018ca6a55307ec1008e749fbf4aa4a1a8fdf073e) (ReplayFast.packedGroup 6 0x347a4aecff10746350a3cfc79f12b9171e2e389b293c30c94193860c93970db45e549a5a7562c0a4aec29711f3356c0f88ee88f3f0a5c316c1ff03e6339a0fcc62d0f3e0a345228de103f2384a470ce3324aa3e8a306c8e10c1a3f5a47ac565119923863068a38911b0c140ca932891172e243938b8c8f73030c44646b99d5a07c468646b39a8e07c476c4623a0aa3fd41d28d468a8b4d242774537886a030ca9e4487a2fa3b721c3c9cb200105e607c88f881472b0c18a89a880ab121ca5d822b0272015424385370d961b241e586c5044e0b0405193bb070e10849d982a12b4a2edc8aa88eb26fe109c20b84d328ea25ec24882a71465028e115813900aa121c36586c90d8a089c05186232aa22edc32391550796467c40c854502ea05e417088e1283d188e1738486814708ac09c8055090e14dc11382e7176e1b2c36483cb22aa467caa886c50d922064475862320fe028c12a823f283d188e8cf8545a1de0b840f5941e8a6f1ae43629515103224ea243c35500a90d5e84e835719ae3be21aac2a10ced048ea3c82ea818b336452f941f012f25ec2428a6280e712542438b8280ab089c09c8073012e015409e81230a6e10848448a5906aa4eec9d98aab048e0914a3a80c1018a360c3114537884216e48449266870f315463b83a307422eca091c537297604f429b9133048e0cec1268339064a015404b8073024604e411385b913c24dc41c385450c5b507c3cf8ddc8a6f015404b80730246134c11382c105d651d429b84ef0a8b2b948e69290836f467ca0f41a18a8a269477584bf11e9015604b8073024604e40d0824705d612ac1e19475044e422492184ab065600440db81b50796169c02a86b2836f004427d84f50bf617d48f991e510ce0f2c1e185a7036e22622e6d00508aa118c4ae44ed9cce117473941b7a52243bc63988d0834304e409e81b728ea06820dbc13d012e01cc09c8011044e08ac60783cb078615942d387b90b9a15344458ae50246303c09e813907960f0c11587b90aca169c00885cd0a9a222c35e8a1d09da06dc3868f610c5a10b432b94fd2aee23d20dbc01107961ee42d386cf078606dc55bd4bb04a9257676d81f11cd906de0db93ef12ba3582445c5a70d7a159404b80730246004411384f5171e47cc43781590e0e09e4316842d026a04b432b84bf034d14967d58daa89df35a47d841c39c2637840fc8cba812f01cc0918139044e149409e8097048e070c44582e1065200442dc93bb023a070421093b3156e13bc0ba810902061cec99b4ab7944a1254536928b275619445e68ac691170b844454a598aca3d32445c139027a070c0918525012e1084123832900e600442dc93bb2766047431181b50d6705d400380128c4728942488a3083870b8404b82470a4a0ca40398123023a070c9b892bf1f85070e084810306a2217a04bc2dd027a149403981230272089c115888b156e188c9dd825503864ef4170809721de0e2c6918fdf0d660a5c536848f092a296255bc5b92b520952311c52500e6048c09c82e1012e188a445c13d0a4a04e44458ab70aca2bee7ad85b4956f222c09c8aaa812f05d404b4aab982e250e64c92669117149444582e10b71222e1138073027a070c292813905820b8458c917b17d621a63e2926690bf05e40ba81a68c474dc495f8fd51c6e07fc68c452585c2303a130d35f041f162486341c38252194486340978652004404b825480e70b8c039416599e23a640f88e0881d745cc25e8d871535024e71e8ebd03e2347a039c1230272089c11585e1058203ac09e81c30bf6102c130809300e6163c2da82550afe10cc2108b15158a2c7c969894280e70fbc14182c104aa08bc2198073158a2c7c58a8943035e217a039d3bb187e4d2c8378bed0a4a2ea486680730eca1db43b590ad0e9e200c0e4820f041a4bd47f4852d02c9024e13094b10456048c0e18139002221a4130840b01d60a0c11380928387098489a8123027a09840e180eb0506134c09c822704560b0431182db11162becacc8b7b24ce0c7484484211589222e9dd8ab68c47042c27c91f315e64eec5b741c384c204f4075812302720044113822b1556178439d84fb09f256a40e193bd23e64e8457984210c45098609e813907960f0c2bf82e71191024e1f78b23182e4d2c832906f17da14948668ba915e61d943b682ed215a1d3c130888b1ac6024c6ec4261819a092464c82611ac52bee57d84f896df26ac58f8b071642250c047859b1b8d2bee8f98af281d70b9c075486990d2028a555c1b710d2039a4d7c1f91725239e0f88ce8820f158498590cc81d703ac09e812302720044113822b0536042c0868105025a04d45b4825506562a1451381a70e261c14386861b231a041c27a8873097e195a315cab915f60c444ea40eb827a303c0918139044e08ac88488e70bf617d4205810b07de0b648448c1705060044160829b025a18ac07584e925aa2dba075c4d309ea2c648f980eb135d239e1608123181e04f416c81392212422460b81d900ee134c113822b0e7634bc0f581e7002a013c9448c69021604d427c81a723e6239c5558c7b193a3e6c8f18c48993b3734231956898f756346d191e3200503ae0758ace820f13ec6258179020e069a624cff1207e117482a4c0f827a04e40d0c1a10795041e434810704a91e663cc831a96df)) (q (ReplayFast.packedGroup 6 0x37147b6903c863f33941e34259aa6a41ec39d82a301ea0a0c113808b048e074c1c98011037e13ec88187030bfa50248b2825912be0c7a12cc259124917f6086812b00ce47fc2fe4925924a4aa42aa45fd98320af453744e7a0a20a4c7de44599cca49547fa4451a7ae17f49ec420f89ca1142045d535041e074c27d907b08b24ccc045813b0946459c68b8a31144a3edc12c4481a2fa43da22cc25503a6022c151820f2666139c13582672a6a13ec09d84a322ce11642408d1689cf074c107808b0546139c19580f505064ccc1c9810d150a04bc251813718862f9c2d0873b20f61ce427d91eb0d32141c62c916f0a92024408b91c289cf4ccc045898d152a04ec25188c3089a139c4c1856509f609624c1c13b2666089c4708c13196d23868be8fa526451a9eade8cdf1c39083e999820e8bfb1a943539054841f09542fe81d30116083c11389a509f63164328809112ce28947a7420f91c217f40e9808b044e41eca9a84fb041e459c21e8a25063e3f3c0fe8e30926b084c9a448e184aa17f40e9822b11c1231646283ca91c3258c045907b2a6a486c1448a6d18ce309c30692c914623c9462c92a3011e0c744c145fd83a6022c00882a301ea24d413588e10ada00fc2fe825491c3074c49a88e101160a8c13389a5aa6a13ec4f3831f15e63d3a470c25503a6022c151893504d603d400888e10ada00fc2fec7e906a21cec39c85fd044e306c35f48e1926a074c04582a304ce0a0c1c9953509f6279c18f8af31c6207f4470493584aa4ccc49a828303a6022c83d953509f629bc1098c590ca202447c08f891c463d7498b8f8e926b0954461933303a6022c83d84fb14de10f41098650920706c448149299e223d3a46ecc830615228624988a083d307a46ab48698e764c0426747478e26289a350cf911f121a847c741d3894e44cca9a84a703820d1c46e806b03a621a428f41d3802254d48c7870911ba01ac03384a7038204143a381d291bb4ccc6074869822213e407a950f051218346138a6c8e8f0574208865786a2095230cc2d5059a24a2107c20f21a107e60fc941e8b9724fc49a831112250d1e02a85cb081e101c1a3822b1dc9172e1a391fb00a916464d28a6c868f022c253834689633ef47e18faf1f72116c25887ca868f0154045933523dd074e27c851e818b449c8ce8244811701546ca8347095601546b183610b960d1c113808b01ea04441708ae481170154223856d0456172c6b1840f06c200440e9822710ee0954219907f01163dbc1608139020631c469b84ef018a163ca388c4d012e18647de40c5a42203120e9c0551ac60d8420785cb068e111c11385e102220b8407981d3060a18342c88d4f0dea2aec30cc4611f85172e17383468ae70dec30c842e868f04f402a856d0022358c2fa85730272356439c822b068e1c4c386871b11ba34841e4946710d2195a1a3c0550ada00446b185f506c215cc096813507de356439c8447044e08ac1a3907f020623ec0be808b18e22ffc69b84ef0a122f4a1a3c055088e089c11580110ada044407a80f3060a0d1a2c8cbeb13563f222b9c29b00aa358c6ac8739044e15cc386871b060e237409e83ef088e089c0858d4b25164ab455f946b15e64114823859109aa172a2b9c13d053601546b183610bea0fbc6ac8447044e08ac008856d02160d1c1378307060a2f942a680f3004e451c12a408b82a2022a1a3cbfb0a9a15cc1a384af22e634ec9568fbd1f86118487589cc868f3bb42e592ad1e3a38b47e18ef5068e3eba2e5ceed20523c0472e904b1e5e0d1e1a385cb26261584320874697f71ce429e914117f6352c956929f28d5352e7de8d4b131d34ee8228dc31f7631340b489cc97f714f45fd8d3a9ac74ccc02a4d59a66a01526a9d0b5086218641c74d4f93563ef2280c04b0a01352e7dd8fbf0d423f0a58ac43319322c526a4ce15004d34de96a815515cd34be12181e4930f261c83f80589a4b408c6a84d21807e03dc09c8135027a428408883c902fa261c0aa838125a925b64b689729a331a3c8ac4933926624f2626d0452096116c81d4b5f96be0baa1cbcc4d072e3e7a2c6c58d0a991c6638c84369a1b26ac284909899f31ee421a4cf1a37a38f2676c32704f133a627a841699bb05749a14cbb804e1ee46ac4b1f963e166c5904ca39c5a05a46b34bef97de328a659cfa71f5a0e6468c4c9d85fe4c3a5f0cbe11c1a0a347364c7b85ce41e2436c86d25192f664f08bd884eb0fbc98092bc824309d40904c7380a2032a58dc6ed061127769638b54935b4cac01349ab9e1e297a189c31313b926a67f28d46931f2e044ee84e31715261e008898e924b349492a8cca89bf29b44f4898714ce293c873892489b7136c4d48b0709ba2c2a26dc4db1636137c4d544db89b6139c4d64c3f9f3a3dfa607c4a707952ece87788e319ba0442075c8ed01d512fe25f863297270a6ca8745258a4a3e9a5c4c17d1fb23f1a240d1e3090209625c1c18f28e52dce8cc83c496df360c27d454b94a22484517854b149d274604d80a7004d0c8e04d87fe858f0b1c5174091812227441914b5f98ca048a58ac431085e031ca134ae7a2ce4b5429e8bc8955711cc226495f890207a40ff830c82432f9409047cb96be257c57387cb16e50e1e27d831f070e2d2252cc73b03cd28ce0418c68943b4ecc4ae83a1074e) (q (ReplayFast.packedGroup 6 0x17ec113801104b2111c99a803f09a221845d98143263a10ba12cc0c502b2045c2fc8677037e440c380822b075a450c1928227002209cc2c4828904b109ce33b85fb0bea17e41f7839315d609cc2688d0d087a22ec560427395d60fbc1c9840b10ae23dc1e081970fb60c2c7e58793252214241ab4159a97603160628677018a045c2fc822b075a089c12a85fb0bea00440ac858f11924424143857b2326490c7e5824522ce2dcc4b191a728e24b744b34159818a045c2fc822b075a089c2fd85f5002205643bf84d104e603d4088803706c22312139c2891b4e29b44d589630d41056612a832b07de0e4c008840b081e215c1e0827300d62dbc088823d0d2a03d44b1828911410316008822b0956089c08b85fb0bf209540ac80c509a251d45db864b22aa18347908d4e96df01ac09988e2818b5694ac484ab28ea102c2078273176e554487784f50c8e03148d58cdd006e0f0a0acc293002208ac2558227022e17e42fa85fb04aa51d46bb95f10db2169c44c815909a226ac5b78447077a0ebc01f914f0fee044457380f509012dbe1f78393238513460da81091ede2694033814282b30044205840f018b10cc13984f502b2044401b914f0786134422180c484e70cac08181b5021205d443092b6822f09cc08b801116de18dc31786350df2182c33a4b6f91e6045a45bc433272a0f2cac890c7033a46fa139d341022f045c11586370bee092c2f9824f0c5e18d445b91f900223114410933319320f2c7e5806712c609cc3c98b7305120c9c46b427382664ccc5368c3504e61a8475f89aa84e704cc5b788f701d6020c4b3827286f70dec84648b7822e139e31a824b266604ec19f4273aa76292a08bc1172976139c83d8255022e08ac113839300224ccc25586d91aee57c42d6930104e62dcc1fc9093149651048e142738d1a52bc9068273269200dc8a7830a89cf139c12a42738d1a483447281dd04e64d22273c11709561b645c785ad20f61cec008947509f613c462584e7116d09ce1398d48927708ac113914f021a042c20588612686468427a46b79742545436186b712752a9652f8aa514d131069a4828892bf150c4af4c1b8bda4ac24e9c50f13a52f4e04290e29747186c8bf42db85b6432a063c0c724e52bfe0278d2e9117143c445422181820882235c1d108d5299e25693dc94ab1c9c91749df827237b245bc86f13bd140e28188b684bf0d1412f49fb8e2635ca4f4ced30615279e0de8f4492bf14ec52a48ab83a2306a3fec03b13f5190e14586428adb3ffc64f4555892622aa264c3fd1c0512067818fbc875b04f424083bb0116101c1b08011044e21842fa83b9075a103c2b684a3094e178426482470e721ff44f482a3089a257c2aa89e693d30a4c4d58925924a3dda3fec0110216319c83f805903ba258c90444c9903209540df91030e021c1421787fd17660a8c22684c913cf345c9048925131e31040b4896d939a274c4eb47fd837e440c38f80110216269483f885900b207641499209124a25b452f8aa514ce1ff44f44925a55235022aad1e11bbe1322240c555048e04ec02a808b0bf6120419f4555894e022c00882550e7217d42fd822700aa0cac4f38aff0aaa0a8c09d8a851886257c47085a1196e0cac11f871d1745155602a808b0bf617d425383ef0726249409d8554924b00448be82871f962dcc4b188a08aab004412a87390bea17ec02a8555196e0cac11f88d7124915561448da71356258c2aa492587de004443981df16e6345c4d5892495ff00440da817d0212040c0a8815517a652724f3c055011617ec2fa84a7002231c427a8c5915fe0a8c09d89e711c2499a57fc60d0276022c20584a300222bfc7e589631e9131c619592aa8ff7180430187fa98cf3dbc0094c65a21249ba42bc40f118909c642b843104e21ee2609c44d2a4e27224afc95f0a41303e5608e2097f71a3c8b94bd38c3a2e565728cba96e7486c144452184d6319415e87e90a41279e88483c50b16279c8444affa2122dca572c37d19f1279e1358872924b155449293532552279a132cef31ed63d247b982651e292aee65581ff1b8d279e6658cd108ca33024d2c86b02f9260e13e8ea504f5257e11f9240860303d418049299c0a3d8a450ce1d19ae3d5a180d21b060209e238ac463282917462e892bb2a79022e08b810b0115049629e86910249045e6b1808b022e4ccc00881092286089c11587150256019c00982548e2b46846078f6f171e21822a5c1d900ee1c5208bc08b20f60a4c536873b044e045c5ca82470e061c04a9a929d269204940f38cb70276114208bc22b01160a4c9998109036a0044450892902fa05542e8886b022e019c2a58483229d24a69998103021206d412a832b06a24aaca9a88f7079522861158227011641ec00888a103aa41fc7b7825512c6434c91848a1820604240da817504aa0d4464046a7970e0bc457f44e7836a047ca0480670025137e0358067004d0a4e35395bd05260a54716408ba666022a12cc45114d9074e2738928811754d483d873b00aa0964113808b048e074c2f081bf22061c0c380895f063e47fc86e921b060e0a244c18a6d1142137a4afc13b21de257a4c1d349051229b426f892714d64d942cd91c492bf443c65b4481877e120212ccd6304b10cfe76e8cb684b3022c99982590e020cfa2fece5f20a2) (ReplayFast.packedGroup 6 0x2c445618b071612028c74787ba94675194519953a89cf06f4073913109cd2cbe0528249165e04ec88e4b2f827604f40528b21837a433c5904b2d80222172590c259163f480c87b4a4596420b5456244e7827a02ec05c82510b7209342418011095a217452284e71597258c5669247182d291605d80b904a216e401f846b21a22912558c1fd03f6349a522ccb703ce14c4a7746df9f8e08b2181c0850dbe176c1814a2387160e2400594908147028c51d43d580ea0f52510c55b21aa20a24f0c5410a7216d23a9cb7d163d03ee0de885301f51d263a48e631c7a1d4c662474999ae1d2468f49d3839a015c01349ab8ade53ba46ec01111b926a60de8cd3017a14ec6154995a75a4e3a031ceb10126018c88289a91989263e7df8a211c59261e16e90dd12d31c0c8814695a1721a522f7c3f30bdd2546522828b052e33f249dca1d25d2108236ecd47198a0a3c67a406380c600b436e48e183de3b021f3c4c307cd234e51480e6919315fc6b048b7a3e2091492193b08f9736746d446f98abe4ce2362d0cf223a2fba201c4031b6a376c1fe8dd68807100c80783ff20e1100e20184012011139e2738f788b7716ec75345fd80221f621cfc5fd073d1a9e2ab85530aa239fa2fec6c50f960e7437c439f9a4a0e7c3538e70873f17f41478cf7073e3ca2450ce2d1a223f042ae874890d32d5c4f88b3c90af3c2c7e48f3920d239bc82c85c50c85206638385b88f974d646ad46f99c9e40941478f2a8d8b0e6c1d385fd19e60a3c69946a7851e3cea273c4e705e219ba350c59929511a56137854c8cdf448c56544e78cde139c353466f8b3e166c59645fd99920e9c1cd8cc281f3069c07c8bd28b1b004418495790b1916ee73a81ef1dc1162610c87868a43056c7b844e78b3a2cba270d2011d3d134686f82ad2a1d12c65588ada890334a468e83fb194d111e33e8bea880f33b45f1434d9cd60d3466343ad821613ea1c3d1ff268a4b421bdc953091a25421b0c66f11310d5e1828be5175d0d5609a803b025a042c5f342fb83ce16148a4902684eb051c17d4243865227844b18c22844311441498a6c83db22ac6d341178206152a062ca6914a6138452f408b8486313a00dc8d10785004e009808b06aa006c00985f901160a845db86ad0d921b1412a832b11d608fc062408b8036004c2fc805506c2101c207822b044e0d1c19282470672022c1d682e305ba0044430813918ca031446483af0ae6261c5d940c58272499a045c013003617e4a5d83468037004c00d824f00aa46d400d824f2976022a00dc013018a0d5406280130d92006a062c013068e18d400dd3332351004e00d80130bf617d42fc8011022e03148a1918f28ea1dfc12a87091d024c1c205840f15d623248c840c5822e006c00985fb018a0a0c1158227002208847408673260e16ec4648645250a45640868105021607b412381bf2206079c3828b95272a103c2038c031d6e12047cc896d02d22eea0f6c0c5002617ec08b82210b76042c00d86730c8a4c1c8ac822722aa3a0446485f90506178400882550e720cac75c861d272a103c2038c0303d9088608b801b002617ec2fa85f9018a0a0c11385e1002252ec338866f04aa169c8c9861b22b62a141bd82450b1607841e0840f080e0d8408593511832521c14f81ed890209947cc896d21d607f41b782210f95045e00d80130bf617e4062822700220a8c086810504ea07b48a1918f0efe0954382840f10ae045c9ab8a2683db09d4062810d02160a8c00d80130bf617d42fc82830456089c00881ed081e101c4308357048e06fc609814325ba34ec228898f20a240f422b85fc86af089c06280130bf217ec13a825511c2089c06282a30022004c2fc8255022e272411585f50bf6006c13a81ed081e2a141958105021a042c1ab80670822009c0ad8d4b255a34ea1abcc6524cd07b6082810d02160a8c00888c500ce04cc095802706ae0954609832522062bac3828e15172a0e1c0f682871f9629ba1c3c3c119323f2c537853d27290d5e082810d004e2a144ca8bc319d109d60628105021a042c151801b002617ec2fa85f9044e178400894bb28ea1b646bb95f104aa163c2d38899172a289c08b937d04de53048b68015229e24ec5d684cd096208865798abf28d6172c4e9954c8037004c2fd85f9018a08ac25583ad1d0219cc46492850276006c12381e7196d006e40c84ab1d02232425382550e723ae411f8cb68027111c062822b044e0e4c00893330026006c31b85f7049617cc127862f0c6a47e41e08c991f9608843058eb884430a0c151810b139213ec21e83871186446c2638b5c80374ccc1ab80138022111c37c94bb04aa0cac06282270026006c2b595150e764f5498085cf0c120f041e588d3116e013411080dc80372d041518d77021a04144e48a272a524d5c1e140138022111c37c94bb04aa031411583930d1a52bc648811d00360774009829f09f60a0c00886d9021a1594434827512d1111e27384ab06af2e84045427383ee398212cd20904b2350c0fe8cc484b308040fd8e6082b354ec75481fd21f1045e2fd85f50a4209ac8b840c582b203148a18247022e17ec2fa85f907de08ac1c980110cee0eb412c88c903da0a1c8c98fcb16e629b4284884b25ba303c1668a2284b303140ac81170bf219dc0df91030e0a08ac1d68247064a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6205ec077064e0c949568b9e810b06f404c80230e1242f463b8329064a021403680bd1b1a2a7c61740bd82720216011807703b2499a031c33f09da38fa011c249010a018c6cd808500c64b7404c81bd09ce050c04280630ad24b740de91bb014a00fc2a3808500c615a496e803f04a209343c290ef022203cc8fe8023019a169c05e822711ba183475840bd810a09440318569049a06f401f878521de47f40888023019a38bc06f80bf017203cc58d822d247202f2066d53316bd018e042809904a2018c032806900da480445690c313c216e4a5780cd01a604144278847090e04ac20888530a42021c6a9899514de19c48a4860881a7228403140cd810a018c128806d13c2430c0de813100aa038407186de818f2c744fc8a8114c22b12031c099037a17f404281bd04a2015403194b10cf6021404c82510b72458c8af86c9218622b40de913101ce265440c80b90176476464b837f08421fdca0b809321fa459c2e68b0680c709340de806305ce19ec04c81bd010a0f0c03182e70d9e1af42bf825100aa23245e680f7018e4f9c82d84c4818f06f407380b9015e44c403182e7010a16b436786bd013256a48b183c30afe094402a87eb21fa031c50f8a4f14a2278c8908a2e818f0944042858f01320f0c1b6806305ce06f407380af226256a402a86bd017216b42bf86cf0fd643f406988c9179a458c3b39101045a02f47a889b880c7021404c83c30afe094488084e1072606f4a9782872a6623142a784e7018e04140868b69014a1f6402082f5070244348b3825100aa026406694170126173403140c7813206f404283c309c2031c74580e6818f026427390ef05d60944a9982870afe015416080b9017e037c468861f018e2f34ace86970252095c32a90df0e3e03948f787f52ace43f4792936d14a60a643c587a106622b6a072c2510e71034e59b8b45222a2d0a042c24901ca01b40348065037a034c93a83692926029429c80e10109034e132887501ca01a40328099037a2e1407080fb2b2a1d240698411010e004470040fb81ca099404c80e301c22e1443a824d00da04ac2088f1f0022026407280fb10ea01b40348065037a09447008853010e42d48a693b909ea105c1fc8091152a3a3c7c7426590ea225412680e500da01a40328099037a1c5413295a922b60044700916f0b8e04ac4298e8909ea3ef2132c0e500d201b444a871500ca06f4132927506d2524c0528539010b3804208808504590996072806900da21d444a824d0e2a0a0c03281bd0ea60044700812b08220a7c4298087010a54e44a18a8704c91d4e04c80e500d201b443a889504a2093438a828300ca04ac208810511a6549c942884913ce459c3ec88530a421d4c5228283087a13e42e383ef213a0cfc66b8e408ea754ec4b387531c49250e15b90c52419234e44a80e500da21d404c8069049a1c540958a870022214ca9c89671645228603481bd01c2238a44ac1bd01ca01a447180e101c91b7e0d385210dbd220627c91ee81f701b48b5853100da49748b5938d0a7614f407d8aea90eb04e4072474980da49748b5938d0a7a121a33dc0df1d15039604c81bd01ca17f6273814281cb06f42fe824901ca36b4a7780a50a62433c7cb926681cb02640de84e7049209342fe8251019a015450e80110cf60394052809f01be089407988e318f61f6414182d905360104933908903ce161429d853d29a210d488691670e924ad438083070b8e22823a4cb191e62344a33dc1bd01ce19ec0868715820a28a233dd0cf037a0264124867b22c61b1666992668cf719dc1288055037a44c41168c25049a0bac2fe8099143a004412485710cf6364c20c895f18de177457582ab1632336233dc0a31d1e2c445838a3b0cc23f522fec099079209244a14547820a234a273c119023617f49f74487823e03ecac8442b8cf61b6219fc7151c7d0cce43a838e818f4d7c95c8390817b169ca0687068133139c0368547017a026409e84e707721b1205ec4e701320ee409e801100da06f412480e727de433c05c80bb017a217401f835f0f0a26a465b4099849a004427384a30956129c0368393037a09440668b5d163e029404c809f0f0e0cfc05f8e8b01e20924115828310ba01040638ae506fa0bd43898705078a0ccc243842b112a159c3a441e983d207ec186474995e6228219fc13d163e027c273806d002202643c380a509560e4c12880cd16420a0c42e8105008202ec124822b067e54cc440910d0e912c8658f809f16412d76273813d00222c7c04f806d01321e1c25380a509e612ac1c981bd04a20334590828310ba041402080bb034e092411584c3067e22043a4c5b30a9e1d24593910503f62cbea128e3c964306f406f88e2963f04f4273806d037a09248678b1e915322a46b244819952120205ec4e7077204f403691bb0a6202f465b4b1f963e0cfa584d1811af9139e09e84e70f7701dc7a38c2e8a8f01dc5f481f11755139e124813b0f76026404f80110f0e04f40de80df1d162174020828301e208ac5979221049a139c25484a504a2033436290f7115a1b1c4e9915f18d6151c27d8af318122282579caf328d63edc72a47bb827a2c82273c249027a09442dc84e70d8b038c12c44e7827609442dc8b2f027a06f4073913127de09342738011017202ec6d6849f10ba1b145658c171466) (ReplayFast.packedGroup 6 0x1d9e0fa91068ea711f423d858707191c7606d912b11450b9617282548e2f23847224709a266095237fc4a523e11b5e2fc8e908da7012c03746bd87f640b2327d137166116c62b2873b0b61190e0c8803b0c7705ec3a544819956347c1fa8d3488b747c4921948f116d0fb61d28d3c84b7096c4948f9084b7096c7c0845d1eb9096e702845b1eb1090e39686d6833f03dc9774191832206661958325043d064631d8199032216bc6cd41918c760fb40cc92dd032211142b4801100ee07640cf81a30e2e0c94a91812300b2217404e91ba83331c24115819907da31dc310832706521c5c1928c5504b62fa489686430dae1e4c1518bd112c6090c5368769187605ec64988090901190e01980770c861ed43b790cd03e2271409c89508c8704e46428c1d175518ee384822b1d0513ce09e90f689030ff4293419980ca066403b81d90e36068c38483250a4208ac31d419980ca12043648199173513360ec90f68333120436483ed00761c546ba819889030fb401d84cd0e2a35d42408198899b0644240c329210a01dc0ec8717064a0a8409143ed8e221c24195813b0901087e032825483330c941958255249a004419490850e2200ec10f83ed03320054864809d00fe47e48c48be900ee13cc04881ef186d0fb609d8c7706521c5c1928065020a03dc0079503112647e44b18a2d0a110666032821f24160ca4842813b18ee2e5c388871b0e121c5c1158225002200dc0138067009a4a34926819908de4bbc3a985df0dfe18ea0ccc711033213340088027009a01dc38d870919f218ec96e8c5517d210542b183ed0b7a07bc6058c231822190c619421f827604cc09580370f7605cc08188ef043d1626112923d048e088a1a5ccf92939033e01880ce8647012c235430580220c8a118c0652a09022603585b480f302241188079025a042403280110206054c47d835105d2042c18283090dd242ac5db889104a90c1617082e900ca19f4842864f0da61cb412a408980f204b447d810902060d44174832700ca004435e82550696236a03cc109020608c40a98327036a022410f8305082201e483f4305860a08c4085908306010c160da832702a608c408181090432087e00887e310c50226084810b020608c40a98327036a0044424808906020c141848767210a09f468c86d91aee087c2c487b9172a22c46cb811b0e3a10da10fc1090216040c19381b500220d4410f88f710c516260858301021206d4008884f0b1222c2427c065234e02040654305a2b657c4374889e8603054c180830490930424081823102a60c9c0da8065002252bc8418b5300a60d443dc8c4f2402456c94e40898212042c0818231036a004442787b911621e1c5f2830101122122427cc1b109e2124180484fab324be2424c767210a09f417f864f2582311a118c153064e004425484a50462040c0848c430f72212497c8c1b089a484c2784849820604f409d81b51fb2152c87b42318956054c19381b5002204ec097813d0206042462187b9109e05ec42480e1136e013c10d82270462366c65b48498212054c1938c4302060d44085813d036a4a7443b8701060252bc4248f96909f06d49494849aaa2468a423cde71d41208611d94469033239c74247f58516335a38ec1d1264e02245bc412584d60492066c70b0e061c7406642ad8e060ab420347eb8e46125c030921c8c9b157401782910c9a1da486647d99a6207ec7b3478b806e289a29bc537254d1e264a48945091a251a3a9d4fb00e51d2e0328137025e2f9a3a4d18521ed1c5603283b728f91bc602587ac8dbf004ca0d469785ba0952037c06500dd19ee2fc80548c9b2024a8f461f8c3e356c69583a11aa1187e30f83a3074a41b230fd011074e401a2fec2eb17ee43c49af45bb80a653022a7c7970635151e11b82548a73476c3754529993e32649f04521844a264a276c5b909cf019400944e18156029c3db44c5854246c2243c2a105d51206194813d1dde43da23bcebb1bca0a3c74b44539d4e51742dd44178c0a181c50243cfa2ca10f21bfd207155d0d9e29a85310e950cfe3b392c3252d0cc6410836285e705248e542b18d421baa14cc3cf23ad006e00d83ca84cb476420c91110a0d093616081ef1776100475e42498b8a08420decf5d19ae388a098cff31fc20fdc7f7412987fa577207dd0871eba3e0422a8f8881cf070493840e580ca0d52039c8bf16320bcc03940e18212040c0e7802710d64cea06fca191391003e007801700dd032e02380ca81a70e8c1ca8d30819b0ac40f340c78a521e2485f40c5890207fc6b240bf8b3a2e3205dc6fd25ad0286a9583668133235c378850680db11dc2c3864d0d310196128802300ca042c050809900da04e430588ad113d028603283270652008c0859291064a094404c806d027204ec5fa85b912c630d46088c3d14da0a3c5ea4069949e03149118a2e80cb0264071809900d2019401181bd0256040c05d8ebe8133008c0508098817b125453640bb9452217a05ccaa519c1026601181bd01ce02e405d8d82810b114c2309042804706f4128809900461c2403b8c77217a02142c780bd00b601b496e88ad0b72315405f8bf50ace51bc3fb9167018e21c40f78df0818f01dc194832b064a227453880c7090a115454182c9186502fe09c80bd837a02640118709217a064463b80bd05ce)) (q (ReplayFast.packedGroup 6 0x28a601b94808d0f22b434382428d131a24a0d4a1f806a39a250cca0501b91fae0d887ea91af1b242dc42f79972101a0a3c14705ed1c5e38b8ea0908f35ec2008ed68e2f211c38b484582821bde751827384e607bc0fe8ed484e709cc6f541f78dee235c42284011cf607dc6f948459ad607dc6ae46f7908a100437b48d783de07f46bf84011dcd01de03b88d6855f01dc1574a0580ee2fc23a5c0770e9526de03b89b684cb01dc13245bb80ee16ea199c07706650d5603b835481c301dc07049f980ee38ba4f3c0771d1503e603b80f88ba301dc2e842fb80ee0bea4f0c07717cd068603b81a093bf01dc54d40eb80ee03aa42fc07710bd271603b8bb282f301dc0bc49b580ee4c3a458c077116126be03b8d0e839f01dc0e749a980ee4cda4d2c07724f5265603b91ac932701dc93c498780ee47d213fc07704fd25b603b8d96926b01dc91f48fd80ee485a47bc07718d5176603b85d891e301dc8b4489580ee2252477c0771c0123b603b8c4291d701dc63148e980ee334a471c0771829014e03b8052832701dc0c9400780ee001a46dc077136917c603b85f0914b01dc47b482180ee23c23f1c07711dd1e7603b88ec8f2701dc475478580ee23a23a1c07711c51c6e03b90a6882301dc208471980ee236a383c0770fc51b3e03b879c8d8b01dc383460980ee1822285c0770a1503c603b80f08a0f01dc28341a780ee069a35bc23f28790e9e1d392f68d2f01343d64675853e1e12317d47509e9182e27a840d23110dbe4b690eb06de2dda2dac077136e088a2bdc00d215113c601b8784864f3fe454a41bb95f628720a7c637029e06ec85e813b029e18dc0dd90bd0c6a04f412c414f8496089c12880130bee17e40da814f06c601dc0da86370c5e18d412883ad02ea040c08484f111d247cc47883270cea13bc523852384b2134609e8a1c864f01dc0da8635232e1b120a7c22b02fa01dc12880130bee17e41b185f3049e053c0aa8153210205cc317863707f2042c2588bff11fa0c9c7de42ad80ee04cc3f14099826a148c2bd86cf00ee0a6c07a82ad088a4c3c26880988af7148c14d86cf0af604e411280f5055a16644109131156d148e14d80f5055a148c03285b50af6182c34b46859ade32d40f88d808c1701dc3188c9d11b516d614d80650c720cec143893504a9148e14d852306760baa2ccc0770c624b7a2bdc077042608ec98745238cfa111431882868177391c2cc80ba890f06a40d58065127111b603b81b508d91056992871887e30f5c21b432b88521062194c3931149075e14581d6825304a481783f1209d0c9e78e8fb91f3638b43428fae83ab07543c243258c264a24682431d8ad241da12ec05718b907262ad83f304ba0722052c5690afe0ebc2da409f8ad2027c05287b6861715a43db41db847e47f20d1cd8b0a45056e01f803b0839055e0ab860d034615ec11680650dbd055e115860d0e1a068c185815b02ae065c0ca801103b602a4052802704aa08fc192831d077a0ebc02c431d8c1a068c12a823f259247cc386830b02b630840c5841509a60c7438283bf217a13d218ec70d0c1a068c1858197032a062c2c787050bfe0164a0983b3217a28c45e3831d16010c960528255047e183438681a30616065c0c58307115a16e4a578a1a83b718340d1870d0616056c01141a38426086ca23419980220894054835681a31adc03bc1db0332068c0688f1b00ed076e01f8076834703446cd80768323019429040d181a201dc5d58065077a06640098e8681a3261c5f4407781a231fc0c8807703e626ba0c8c1390c1603465f48329064a03442438a9900ed03460c88c5500ee0c9c38d81a306520cac19289930f26265403281990c6a08b499290fd083242d466b81db072643240078743054629244908a1f01a2278a4cac9871755264e4c381391755261e0f88076890f1b2424349638c924bb24afcc9b2405251e2c0922a91bf1ca446f44318f7210c22f7c55b0bdd251625d8c6092530fbc29340c78ab2031a446c88b0a3120a60d58ba6904b51f45c2439780ca0e4ca3e8396827f050409f90bc8df322fc44640258df20092335c5590cd6209441449038ab21714a8f8807106b42b43c18641106923ee20290a2855f0abc66948a9915236623c6d11f0f1a4292470c0390da51af63868f41273e308231dc80321150fde04187b907d1039635e902d07e63fc41fb83ef007a31fc072863b208d03961fb930d1cc20fbc241905501ca40fc22b88e11a86239e03288c891c3415481f863f18fe00ac032817b17324bbc141835508a24b82072cc7f033e019446480e504b10fde81683f72099237622b942091af047c477802291a74b94a7946bd8d7a371a3fec1910ff911162228c569043175c41047118ab657e2179c4dd05e5194e0df89868033006432942bf8e220afa464c191148101ee0c8807a855b1c4c15648c5809e555245fc1571559022e027808a81fb03f45e948b78366019448148b18a7a30a2136c01104d9228e0d88a5491430cb454e489da1d2477a44ac13513bd09c60e88270824300440904545850615122f5c55b0bd5073e0e7932e8f6300443d840238046482a329c00b15c90afe32982be8a8315049a2416b87fa05aa448c57f254121d600891dc896312c45294871802206d44d24853807e4252424c72116691eee7308ecd1c95) (ReplayFast.packedGroup 6 0x1f543be451ba1ca1b4c86e434780ca146c15082e3068e139c28d8d9502160b8c09e91ef026a04b409c80650c6a148450e88c91a0e171c5c985f907f22c4a28dc13d0272139c28d86350ae617e42fb824f06c6287495f898e8ae7053c28d4521807617e44f0451b89ce365402a44e1916e0d6c4d144cf8e061c2c389929d1041132eabe91a0897b52ec290444ba1de12f21d0c3a1102505de0bb822c87731c945c6431d8cc2271a07fc0ff26e90bee6a38e6503fe4152172c13d052509c6445851a83170a0ca4a409f8c322aba01ec09f002252841d7856920ee4c2401e939d044a27ea01ec03d29420ee41de80110ad24bec04e82e509c20dac3bf907704e20ebc046858f031616bc2d382e704aa0a8c8a795f1089a2f2494c836f15ca172c55f946b0ec64994822926115b90b96171926c8317004401e856925f602743c3822509c252841b5877f261241dc1de83b9075e062c734810510ba0a6c16c82e505f6112c0cb831d0e1e0162225cae709950bee1b7844b099e24d42b942e58df21a520c5c56909c252841b5877f20ee00441de83b9075e00f40c5818f063a1694318863904961ec45e4836f05ca0bec16c8aeb1f1239bc0fd8d4c95d74ab4572cd1510af38c40fd8f4e85cb0b942b9d2ad24ed133e834906b0ab2215a18ec569249e3e942904085810a40f422b905085cb41141b78bc91ebe133a138c56929420ebc1388ae529420ebc9448569063a15ccae082e50b6509c601e82a320ee09c2572d4a1075e15a483b93c08e3b06c438e4acb842e0952562c4a522c92abe49e82c9125d2ab620c90fd137501161ce8044953f4df46154a9d8c8200cc8944a9b8d6a17642a648ab8b0215944554a999da22a0e0f78e5c894306fc08f82e921fe3ea42504a819d563e5253fce9503e63c62538c1b1239d29863808308934b2c5426084c3134929564db8a538fc62916009822c8ffb0194008911722b2013486480dc82ef05dc3fe42db83ba0b6a365c6cb01a5122e7468b4b0916125c5a740bd817a374a056c03b015929061fe8e5e8e8b1dac29687448263479c2564129825204c2323c1c116a5157e32386450e310d762af835c8227002c2b481128f6f106c3db4a338e0e43da518d0912015184600886108fd308bc06a87e888db042423649df80a607aa4cacd951b5a4284a4c841a91932cc4442d0c1164521de09681350ff9217e8cf8877257d15362b387930a9921460088850908b1bc4422479d80a243ba0eac29f0c96075225ec03700dd02b6056812d026a1f8a23ac79d13be45cc23a84bd0a0d1096018855b17f10afe38582bf05750e863e487e1084a1bec25b421b8026086c11641b990be06e4473917903de07de4238ebc837306e40328011058206d402881f707422d9c88185b9050e1c0c38083b7077e01ac0338709251a23244388a0522ce311a1d0c10b146907de09d80790582553c0dc885f00ca042c12a84b1006e16bc38a8f5314fd06e642f8065058206e40da8b6703ee04ec464810b045a28d409589b7074107de160885f00ca23240fb43a185821c5c008946921c21c2453f95ab18f20e541d081ef1d911c2603387fe8373019412a81b90582440c38190dd0e11217e62d82728ea73f4c6cf8f0c8e37159c36385b28e130b0413992d104b116c63e2823f0d89149670c84011c4d0f961c784290e350a9e072905281c30a9c52f405180a2129c2548c8b036a042c097813d1b5a19dc070817502e6054c0aa914307f21d4a070cc8b00a2129c6d68109020604f409d810b093e12a40da8065002223b43dc870902f6450c4d483e509d61ffc0708083253a217c87e85250b62305a292c67726e2467c292485f8cee4db408a84b1196513ae02990f687cb014409e870902f6040c0848065002223b43dc8c8b094e36b4254849f021604ec8a184eb07ca217c4428a330b622b2a442c67726da045431185b18c6a16c242fc67700ca43f49b68115146a4f421fcd0750ba20fe2384c06500a2040c08488ed06a220e493f8254814f1bac9c88bca80a3042c02891f9036a004438480a701361e1c081817b0ffa0d445dc821e8ea712c49b68fc28e1306d4032805123f2004c1168103021247bc0ba8709058700441a882150585105611b8b8887eb42dc20a405180a20fd4023810900dd0fd602891ef07ea046c42f43f580220424095846c860b06d41828173000d034e0698d2280a3014462842c38f0e069a028c4eb132a0142069c2c30742034a161c2c3073a0e6c69342c39a363f6a028c75328ea2c8c0288b3509122ca2028c75300a20cb464580650022042c081810902f636b4161812d10be1ee4a3a93710cee04548038dd51f9a0fd48cf8c1b20690b0e028832d210651d41614753991606d40ba8dad0ea625b450e4753991636b4210405180a244cc645810b1b5a1d4c4429083145a566421082c385863dd2516d1f121ed1d4e2758a310ea628b2518cc8b1b5a44cc2108ace80a344cc0284a2d836a00440968103021205d442f87b91353001c1c549958ea628c2028c4eb00a228c4516405189d626a4563872f00f2265408d805110bd26a62758753823e00440da885f020604240ba80510f7226a43a9853d22e528c608f847b17f611fa516d475158d07de0fb8716910b13ac00881b5023e445c08581030212229444287b90ea645cc29e868f2489))) (q (q (ReplayFast.packedGroup 6 0xb0409e87b7083a210421e88b515a502f608581b5008a2e2404595610082150c9a4817d01fe0554299810910e24c940288289154a43dc09d806721421074420843d03722b4a045c2290ba62e22022c045044e022c03281b5021205d402280130f0a2014081814f04aa01541a88245283a32da045c065036a04240ba804500261e14402814f04aa01540e685bb04b1014e16189b7023a23a2022c1750216040c9778109036a004411682c3008a014c47487ff023a26da022c0650216040c97781b502ea042411682c304aa01040288011008a183c10e85db0ffe1c1c003808b017a23ac93540bd8a864d24116806504aa134c05e84ef027a04842eb8c8e824317f428440bd827a0b045f5915d19b2175c536831d0611022e008810302ea06d408592ef045a011410e8a32808b042c08192ef036a05d4116804114f6229428590f6808301040328011020604240a984cf0a161ee42758255029e011408b808b0459011603c810b00ca01042758255099e0bac00881030212054c28587b9025a04e409e927d00a206d4090804522ce02f41c989a900e633641c98d9b084102f633b8011017a16ac66c8509283e1e7c6ee88bb08ae0d3205ec67726e201cc184404598da073c13040418022040c0848153099e142c3dc812d027204f4275927d00f2042c02881b505ba093c47483010432073c17b86e905fe1bbc5eb8677044e08942c492f90082163420c835f017a154a020c10b099e0b7418081b50212040c0a9927d09d6093c17b82ff00a208642c484d3044a01e433b812d039e04f4385847f0dde4b5403280110a161ee45eb86e9189e0104474832d02720bb40b1858f008a0d2475984470b460c5c536865b0cbe1e54534892714d6220c44387fb178d0d2633b80ef89de1422022c0651e6a072c184850911b21a14372828b12a22f846fa8e511cb2011402f834901de1cfa184ce731aa207c476f42f785ba004428587b9061219f429a938906760bda267c4eb02a601e40818109021606d400884cf049e440c3818e1514c21ffc383805309ae09f41438cb689d7054c0818109021606d41a893e520422d4c3748a1a899f019412a814f0206042c27584cf045913ae0a98103036a004410c87ff0e0e13aa267c3010a96133a1cfc46108ae40f205ec3c9202e0e7c05e45538cee20821a2c3450aa615da481cacf27ee2cc20d9c1b3036224f2267c1030216460c26790dc851b0a344814961a3e2047c08181090022015c9a687b908d90f6e1ed8418869700441a549358a6a24d2290c4550a41255e3908e92824f049c92842af832a0aba0c5c5af03150ee639483b88daf139c36b4019802e0062110c6d904410e1e09c8386888f111c560489d865a22724a1c11d12851a56008869492770e4c49d435780220d5a348c28316e504863488120839b0734869474b80761d2a1aac06506a90ade13382b68197032c0d348fd87ae2c520a6ca81029a23f21a7c34f094a0e2a49ac5430c96369a491d315145923f67578e7c864f0c9c51a437b86f6255a03dc0e300f64f6a449c22d148a462a2e8c5d118c208b2440cb7113ad213e47e822c8f271e4c5db45d78bae176c36248258e5e307a410d37105f5204e9d189c48b5716942d547fda4b218322d1ca091246296caa48a5c86830d04a7a418b806e04e409d813300de18d436785a30d0e062c085806f009652bc53782a302be5144116418b827204ec2d1868700ca4b7401b806f008e51f409594a502661b3c00790ef114a054c1e7818b14bd168e01b806f02661b3c31a85a90b461cb435a87fd0a8623f42ec8a7710fa042cab047fd8b461cb400887e78c6215323e3c7c7006600bc6d747c79c2238f23b1c63f08ae11a421f46e780ca2582043c7b9004e021c85a4679802204e46bb90b5086a281402695ab0dce03748ac442b8a6214f42154579940a217228dc06529010cbe0d7832f0f4a1d6c87987e713c90eee9628087810e069a13bd2990426483a04dc4a700a2220201cc09b027200e204dc4e70a3500e63b1851b00ce0eec96e803904ee323444986770022309c099812b01f2009c088809b0adf26dc11642778a360eec96e8039002209dc75b856f06be08849358f550cf215e48b6957d0c960aea2b7c7c7044109de28d80670776019496e80390db252ec2b787c704aa3adc36c8065046e29142159551013a09dc8b647d586de3ef23b1c70f0a351cd67df8e2d03fa3d22387c06700ca004442e81330256295237cd595069d146e96e80650272140475b40f9820a03d4aac40a1837e1cd4a5d8011014203e43ea851b0f5a028228dc7632286446438740f9801a287a050c6f90ffa450ca5d80f9223201cc0df80f90286046c37c91191276469c07891030e0a0044a4f80a081f31be439a94bb00ca16e441281bf22061c0c28d870500ca04ac4d590a11b2a14cc123822d0b6a003ca408785109e03e40a982a302211ff60058037007e446449d47d5802a218c2dc804b0ded1d8e0df87352976091c2dc8763229e43943d8c8e9196d028649d9017014232ec61c4763837e440c38194bb0e6a16e41238f75006e146c96894688e1f52ec03946f9837e440c381861929761cd48a18073048e1be459a859b16651be60328b311666252caa489fc8ccf0b348ca4619823e1ff423f457386ce45f20fac1f50cce33fa290c39516ea) (ReplayFast.packedGroup 6 0xd2c1a48393115a16e4037869b0fee37c4025916703de3b3c76c8ebd0c7e115c4604349809200dc09d871518b601942c7834928820d3402380670b7219e45828b0f161a2e444a0434d808226ec0248105006e1c5403280110b1e15e4218834d129a254ca6c8954869b004402480370e2a04142bc843118b6510402089bb00b6163c0d4834d16aa2cf4af194b316ae52ec56a434d890a124c1a68b91169a1fdc5ad434d96721fdc59f4349820a004402d834886970414008805b1eae3d947be8463072a0d265a18b45129e2c1c18b8067166e15e4218432595262a4418b8a8a809304e40244317816a181438e4049806e1c54032858f00920c5c00e831d8082235218bc06f00221c244dd8309061711ac1444309949e29444908a4b29b24924524928913c50126033804b0092005c01b813b0e2a019445685b90fee35dc119948104fa0a245278a51124228ec526958514910c06182803706010c1696e8fed0726397464487b50ede231c7dd430180de012c54c4131993e4374381868d02610bfe109934685ef04f489942c789ce019c099812b10ba1f8c2b742c389262c8a130c00b002a077426b4229982e04ec5c2421d8de21bda10cc47329be4baa0fcc29b0211075664c8324839f30fc7e240dd802203720e6c041089506e64a192d0836f0eec20c41b584b205f646690f682ef29bc13d4175850631020b9c6c71d021c6a0aac389071614f4a6f41538b02095411b889282a3128c2264121994207f40fd8cb0821303d402081108207578440e40ff9f6e220491b40e191f23772069c2d50b36200419b86fd2a11033e8a791a70c8d02fe10a8a52817b1f244e540b985b220ea045c0bf166901a68a58068810b02146264081878600f41e44069995e20dc6aa4059a99e46144c8405585561112029c3930a0242245c24045a366157c8d8404180a206d4032810b0212040c02080452976093c0298013292616e402a82472206028433b822b0e0a04ec25685292522016442c817d10e201a40a880570696296202cc5b902ea23a4933405381020044081810900b2065c02981b5008a093ca5d89d101561b3c00390f724ce04f405e85b8810300440818059032e014c0da8045049e52ec020822d14f60204a99870724cd01660228247021601640ca817700b205540ba80410216011402986532522093ca5d80511f8e54cc9358069027202e2034c289154a114a02cc041021601140298653252252ec02884110a16238c4768677051214244254053808a01040818109021606d408b822d048e016485980530445016629d81e705ba25a4aa240458082040c084810b00a206d40328011008a016408b806901a6022c06794eb046e4c9412a838717123dbc0be83f50a66150c0a1815526922e742558289154a29b457280e112f624940d287ef058d033e032808b002606d408581090206010402c806901a605dc0ca812b025e047484485bb0791022e045814f019d034e0cb83510fa2150447440cf811601a402c8117008a01040858051036a00441258387019e2e247b7853b0a86050c0f393492ac9033e08b822c8117016403481030212042c02881b500ca195c0458255046e05dc0ca812b025e0474abe811f0b7614c421594ef0376299a045c21f021201640348117008a0194438804b03c21b7c12c406982120194034808b0026524c02a408b80d204b402c81030212042c03286570a8e05da034c139027a01640818109036a01a4045819706a2257c913408b80ca004c0968139027a010408581b50022069c236817702a2015c11b80cd24721c641e44069825a016408b80450206042408581b500d2365485085310a661f4420a817680d3016408b8045239201644b0812d027204f408b804500a206d403481a702aa10841fc8b0d15862c1c58584d524c901a602c8117008a41fa02cc06900b2011408480650116033ca498055045641fc12a8245283a1bda067c1030212042c0328011045a09544e88351023605da045c06900b201040818109021606d400880cf01fe053c116817313a202ac00383650116034c0db40ff8212042c0da806502561e140cb814f02ed033e03480590212042c0da8065019e04ac3c28635032e05da067c0691b360164020810b21ee04f431a822d0c7218c41828421136a217c758406980b2040c08481b500ca0044522817313a202ac4738007011601a405ec30b0785022e47384f280d301640328a450156239c0b981b50022040c4e88007079101660818109036a0044045835105860654435824b017a01a403380590706025e87b910124cd01a604580650212092c05e806928fa43dc46b926680d3022c0da810302120b0c0ca815502e6033c2e88051008a089c05e89ab1082565c0ea801110d60d44020810b00b204ec09c847b0d3a3c8452f809700d1033e05e89ab020606d4084808b058601140b98227083902f604580510212040c0228215036a0b0c0b981550496089c008886b042e010408580bd019e56b44ca841b00ce0c2c93340cf80ca4a241be947d014a428429a9349017307e405c40bd836a040c084808b05860114028817302aa089c0ca80410216058c20e912d0ba2210425888b51c62369475a8fb31f4201d406781ef0c6604f47a4408b844a06d4022808b00824c94084810b00a22e240be85330a86055407f9561017a)) (q (ReplayFast.packedGroup 6 0x3e6c1ef80e307ea3d5c14882111fea022418dc1fd1fe108462e2855d07f242b4108800100e243343b587690f2e202418d913b02c60fbc90543f98f2a201c18d913b02c60fbc03d40038c82000c41a923487eb0f5c09c8d1e87bf3e6c0e88e3d1b5e1f1c6de92f3215a3c8c3b291b721b60a447fa8f5701124cf4a1543d79c7a0f5c7fa808903fe3fc21ebc3d71b5e3e6c0208e3d005607442e288170eca1da48568809042244ec03883ef00450f5e71e802b03a236f4856876503fe3fc40448ff5102e3e6a159c14121da1bc20e8c3f51eae074471e81fb03de07f468f8ebd23823fc20e8c3df01ea0f5c6d7803b07ea3d5c0e88e3d03f607bc68f8ebd009604cc15987e3004d0fd61ef83d71b5e07e601d81f887bf3c8c1778f9a87af082c42a4243a3ae1f348dc411387de46ea052c3af014a044c72682428243048465242cb9256023c165899a877b003c3c290c902c10d86926844d05450c26a17920485d7048c04c822c855314946af4265a60e19cc322847c82af08545134111964e01fca324097952e0b2457040898112025c03285670076055c466811104ca01bc5ed80470979055e04480970c62044402080110d6a18245e28c2d02ae1eb40958133008e21f40d34157853a43dc12589468113025c008829d02e6159c0ab857f0b6e1b0404491a7055218c487b8a9b1b7d0aa62b380971e9a055a044c57f0e2a062c0444157812e26ac0ab806502e6159c132803702662f6c088806f0f0a182436086b50fee012c15485a1249a3af47688ec71d3637ac2908ece84cb025c008829d0ace2f6c3a486c10d6a09942c088cd0a1a092c616894684cb0a7487b4157853a13340ec809700ca159c96e8bdb001e432413281570316182402491d9044e52ec3c5825482af05cc04b856717b6099403290c925ba0044a6785b910da53ec0ab426580ca28a20abc5670b6e15f438c81730c6a533c14e91d907d2144c2458a831ee9025e04b811180220f7a04bc6b50d8216bc2d3804100220a740b98567022201248da83c3012e176454d86710e1a109c87789930035025e8da83c328ea010427d914f00222f2496d9187012d04462d785a700ca0a740b98265229e0bac112809d2976095418485670022010401d947521de261c0889561113e1c3430e80f70d7a055c3058cdd0fa90c262b380110b4e1ad401d809d0f0e05cc14e91a709ce51d4360804105060d8414f85d90c2e1afc15d85df211219b443784490c5e0dbc3c78f0310ad0bae273801105d6213c1b042eb80ca1b042738173053a09948d394750b5e01044c382eb037e091c4fc889f22ae23c2175c25504762912132c4e728ea1ad436085af0b4e01040088067077a00dc09982eb083210742bc8a9b09ea2814452824107ae0992175c06500220274a5d88ef10ba09541208986853b1b2426282a10d92159c14e8567049e1b24175811d146e1694008926b06110f962ae8ef087bf159c7408669061216ca1e7c1af0356243a1c3c605222647da0b9c6c70cd23a04008830902e50e0e886812886f70f3c07b843c809f0054027816111d90d9609d90f680ef070403b435fa946091c504434d8de61bec314434b8246139c0da41cb8082214a0e3c1c70396382a1a4cdcb18be359a091c3490246358a1a4c4e71b2a19ea1a3ce5303fe40b2192c68b25050c5e8dc87f30eb206c4879820117210c2631c87e6860b084c92142bf857e239213bc04101fd07ce2a686c123a904968c2915f0e5a049430888e4833708f45a989de82a7001c1f2412380820d1c09e94fb0bf213ea080c1f319a9032e20e841922ae21fc26183df019503ee64c908923e215b486340c18e62066a035d2cb105d01264738305077e0124899806504aa01ac10a80c128ea463c3828153048901ae18283bf009244cc0328255002203ec025823d00d6070447740fb81f6012462d812321fa040402889ba82470c141db83bf009244cc0328255251215241f485ed048a2e0ca99410182c6040418283bf009244cc032825501f6316c87e81231e9244cca3a83270e06463a091d25923a5040618283b7077e0124899806504aa4a241c980fb0022316c02d858f058204fca3a805100d6019c8f7871f0e021c14a99802707d243f4556848706122f3c0ec810104ee474c18b4101860a0efc0249133027e1c0438194750022048c080918909f10c5e14190fd090e0b0418483370f421dc41048cd71f350c2656c8ad115ae578c49c430580920c06a3a85b88093239c02480fb80ca004c89a40498092316c83a804109f5012602480370e2a019407d830106120c1494487808613487c2be856722fa047434f43058092159c0328011006e04ec38a83012a6621b42dc865900b6163c184831702720c1218bc9dd06f60c5c16687210d061aac418881113e221a40d88324862f2d5c18b8b3e860b0c147ba43259672199c59f4309864a24b2180c0fb006e1c54032805b0b1e2d0c5a2894f062e2cdc9449201141252bc8588a8c81f703ec1418301006e1c5462d804109f648dc80c8fef1cbe0e5466b40fb8602012401b813b0e2a01940088c5b0b1e46c436487f7113e24d43248041137613ec91b830924c203ec1628a8e8603012409d834923621b241804349827601241508300809304ec09c804906030c047ba4049809204e4141803702761c5462d80650b1e) (q (ReplayFast.packedGroup 6 0x449455d921f1b960d24a3043b587360ed414e82e1211218f21dacdc31b960ed41dfc13919550ed601e84630d36359c1d181f1153a35ec8928d88875f32ac6b381fb1b1d0e6e1d78d6707361b446c781fb027632aa1cdc39b1acd0ebe09d83bf076a16e401e835326b6102412383ae876b359c1d983b515750efe6b383f507f20efc65581fb081304f46c743f9807a0d4c33143f59ace16e46e383f503fe32aa1fac03d06a616e411482470282363c1d7c32f15990e9e01e802d0246372486d8da0873f05cc1cdcdc7157607f40a08d8e8607023c92d42af855e0c0c0d34377a97616e215bc2b7135d0dc60258b2c865f0cbc16080590b720962197c065150e432419781dd16590cbe02c85b904e505662e38eb680b32a1c566814f04a20b041258059191a0cbc86e8b5104b2432460091fe80b3092c543811d159a00440a7825105820164a67856902160ddc15b90f721920564111837086ef2a1c1608acd0496004402c83770ace0ad41514377821643745a892010b8e0a921b9c14f04590cbe543814f0582323486e82590de208b20accacd01260a0c1f78cd70216171c716414f8c6a0ddc19781590c2610d40c792892b82139c2fc824f06e614dc31b8227029e26948f98ccd0b8e2c4c3278fbc86ef048c37b4373865e0e4c8fd822886d70e9c696839b1a850d86603803c82b3048c0ac863504b10d1e0088fca82b31b5c2fc84e7065e09440918635045608a48648c6902b22c4a197c32f0276373c1a2c12321ed0cbea7d8635029e139c2f985f7024603ec2fc80ff09f6114a18dc9ab05450bae032878482af248451d806112420cbc517401d803a00340ab41ed86a600f20efc1df03d90b1e03984ad1ee909760b98e64849b07bc673421b8126398c5978dfb21ad07a680a845d203d074664c86f6839f3a3c7bc41c7a7e21892062c5d10189044e0e787cb1691031606280e52071041e0f4825a81df02246e540c78aa2398a021c03f021100f60498003010a00f402181350082160401f88c50e85010e16c82e722be092c927403d8126000c042829d25ba074400192dd010a00ac0e590bb282e0a742b4803d067652ec127913305ba395ca918fa5088a5744077403d8056021400192dd2176505c7588d9b0082072c2b4803d06d60e7c512403d80821834032801102460bac3fe821b04aa3b8c5af402b800642ec96e8085282e3ac414e829b007a01040828d9b05ce0b8c1d7802b018e53ec02140c780ca048c01f8255045a0d4444a4043a3364ab2015d4171d6247bc956950f06de19fa001c00302720212001c98f010a499c001829b224a0d9c09e8740800702149338123000626ac15091b5027a072c1e4921129d61022001c2fb09de048c0158cc51a86351467a85570086000c675404385f633d432081231a8a350c66284ef24ce08dc1128cab29d200bc3b4810710120c6c2cd8929214500ae17d84ef24ce048c0638e6118fa414c799802b227a19043b28769020e1cf44048113069608dca75901b044a010c55d81c723d2149c29585bf0b82170c281902d06ee107c2ee41c787de428c15341138b8a20d2063c2fb09de499c09181ff0d4e398c7058def018e044c6fe85c5106a201c40f94d50b361992089c3ef0246398c11b90a3068e0fec1128d66818f048c7318e0b038e0a346fe823729d61eec72580430aea0d142e182251ca64c9447d85dd05da397c20f8ca30f320dca042c085002200fc12c86f7009601940958133008201bc052867501c608f405f88ee814b012c037813b058e0882042d2dd054a4b7487b83d7217602241498085014a33146818ceb1a7e089411b86a519563e3401780c7020e18fc69e40a5810a022414992dd07ae43dc12682630ab242ec05281fb1cba37f4352823704ba3e347258e39018e396c9e984570fbe1262063c3610395029604482930ab216042b48e1d1de63dd4ac0913d044a08dc089876b1b1e457c40191e911ba16f454f8f72810b022414992dd07ae43dc1268263217615a4105822d007a045c1b581cb010a11e453180c7014a38747bb8f7311a644f2052c1fb1cba396c352846914da029472540c79a0634fc6a086a5018e019427f8d3487bf47b482943d784b20224108434b9e0a07fc675431b9a8635146628d350b2a21ea152d57f1e91098e6f48f7a849b15a431a834a842339946a381fb1ef9000e2e2800283a31acc73241b985560ce419d852e81c706e437b40939c7a024c7f881ff03fa347c09c8f56812702247fa8e3d03a23d5c14a80930d36038c77b8227044a08447f941d182463fcc0e880930d3602247fa80e31dee38f411282119b5e1f1c083852d0c7e47a47f583ef21fa251483a41d18112038c77b809919e1024e04981d11fe638f40448ff50ac2038c77b82251f3636bc14b94e90ed61da4401880904221884125852724020fbc2899075049a25147ab8feb028223747f6421181c63bdc7cd8e3d01123fd41128daf29d21dac40181d1052e024c2b082870b7201241df841d08323fb446e8bdd1fd5024e68f81d11fe602247fa80e31dee38f47cd913d0eca1e0c0fd80931eae08dc62e915f019a005415282ab1e46098c176822324721c64a9941d181c6089c77b40e383a2038c7f984e702463d5c71e81ef03fa3af447a8ff083a338f40718ff302463d5c31a831a81c738f40e883d71a3e) (ReplayFast.packedGroup 6 0x4125808920ae119414b925511ce01f2014c0cb01aa032c09280290002022404a80c71cc900a601780291989025605480950ea21ed41ae803c8153031c65140958152053c116824b01964c4404a807101de0bb40638e2d0a9e038a077c14f0c4222241118e53205e16f41f240e38196053c310876b101653a42938e628153053c116800101120ae41494003829e398c2ad835300021884662802d105e05ac12e92ca800300047308fbf00060a4414b828b1ef241547998139267a499a001c003029e08b400090531e0a39841288621007a00cc96783ef01ca0ff403f92cd2099000e0008e61044a031a000c24b0002031c05481d507de163c0ab800101de188401e834b24ce000c01985c5193208a42f540a983aa02a404e858f02721bdc19180e283ab239c0ab800101de163c0a782510c42075401e81ff06960d4c01985c5008217ac1c2910483ab163c1b08dcf24cd062e01a839328fa08a20abc2250002031e00b803c814b0dac80b4001829e000406580a52a6e00f2052c03d029e00040928cc501de031c31083a502ae20ba000c001007a0e4c2c78353181a1a5c9a5400181de163c1128dfd0b8a38b40a780c7002218840ea8cc5006a04e401e818b0bd643640008807215a092417682ef1c1630b405286f683170d4c077814f04a2062a0eac58f000603bc1128dfd0b8a053c1288621012600b42f5818b965e11bc52040ef829e398c01e81fd029e3dec2c7814f0ebe005c1a9858f01de092c15940ef829e47b203ed01d1932338a00bc353024a092c0a780cb002e01f40448d472a8203bc9e683a3193213cc82540ef81de335c15c821080fb049412c801706a6049406584d10ac6053c17d926707be4cf421287b50ede263c0eb956b1e65005e092801704b20d4c00b8125019613440a783df08023f944c7401786a601f42d7801680fb0d4c092814f019601f40c581d5080204f46b841d583160e4c5d2856306a6032c0178125029e18840ea8ba9219a11743b488090a4e40746b88219208107561a9807d0316075414b81251d610756092824b193204f4210418b80fa19642b180cb005e0494125814f0c42062c1ac8cd71fca1ebc147880903aa457c1558f1c83ab338c86c82b902e1062e03e8353024a053c87a910b031607c4423418b829e41d41f7824b03aa0334ab6871880fb04940a780cb00fa062c200826283173f94152407d84960d4c09290f7193219641c992ff174a4f3c0fd807c824b092c092808925ba480404981f3031604ec09c80370e2a37c41b9829306822ea21b9d04b072a407a1a0c4631eea07bc768418b84a204940f983930316533c86492dd0126053c1f7910b07d2184c51441f3827207ca15cc09909dd07ce0f9812525ba024c044814f05723df4a328fe51e910ae60f9812525ba024c1259201029e0ae414a8cd703de211a15cc1f3024a092c900808903de3b620f9c12525ba024c0a786210196398c8bc81d1884a055e3d788090a4d01661278058824b04e409240c78aae031a092c03d049604941a981d1045104960a780cb024a00f41a995372a7e07f4a3241258496032c092814f191a5004310803d00624efc1ac87b50f5e1dbc404815703e6398c70e85eb0e2214ac729842311121bdc34d86a325a247fc73293991ea907ce0a78cd70dee0a0c14986b723fe539c7aa41579cc23de44638734824b053c31080cb024a00c401e4125807a4efc1ac87af1012049486c90531cc607f47bd41259bfa3c140fe8ef281df053c31090571a8e29cc78340d587fe00f203ec7c70126053c31090f51a8a33146a3807d1752170c22e84651a6a34f45ee8d40802f092c396818b01120944008814f002e457c87b82c10c6252ec77180d521fa106417388db09620d04277815681ab062c00b915f21ee0044771932506e5005e170868d0b52062c04490f701aa47f400b8599031643dc8fe8015011216a406a812504ce48e41b940d5a1ee1d248af872d0571032e0658dcb1ace0e9c06a8cab1b8e07f41df40d581de032e6b381f30cb2032c0a78dc90c4200f41a987c71ace368486d83e501aa1da42e185c508ca37044048dbb1b0a371429383ef1289035686d83e50ed614b431d40cb9ace0e6c65581fb073e032c6e580d5007a359c1a987c71b1e048c6e48da121b61dac3b4879710122ed46dd806502460954196831905da4c94116439f9ace032c0f98dca8737032c6e58d6707360a541df439b806e0e6c037804b1ace04e45dd439b8196372c6b3803d0726495423183b48197035401e8353073601941cf8dc504aa04ec89981bf00821ab409584fb0142139c065439f9b42359c01e83af073e370c22f8ba907360a441dfc1391b1d0ebe1cd83ef0092371c6b383af02720e6a1dac13b1b850ebe0fe8d8e87370e9c655434980ca003a0f9c2971b4103561cd80d503e600f41a98349074e32ac01b804b00de02241e043a79ace016c0fd8abb053a363a1a4c39b1b8600f406a8db9072a359c6e584630efa1ed43b7834919560e9c1d74349807a359c1cd8dc301aa36e41ca8dcb08c604e46c7829524a907ce6b38d7b03e20efc5dd40d586920ebc1a48d8f1ace03540fe8dc681ab0d246c7839b1b8608bc06a8d67007a15fc8ba8049076e10cc30e83ef07b207cc6e5846322ed0d2609c83b50736370c01e8cab0746359c0f88d7b0b16))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec01085fb0bea089c09d814f0246028410f83e5001e2cb41518a8506d204ac025804d01be09141a3847b087a35dc46182c6801f00841b892dd001d0dc609d82218246088213dc021081e003a07fd1a52015008607f81230456089c0108259027603fa010c14f20f61cec010844910a2173c2f840ff829e048c07f84e704f644d436c427b829e08ac27382270e7603fc09184490442096437b83e506e103fe0a788f30216022409184fb01fe397c7bb81fd209905b60b68185253507a60f48399260903be39880ee84f309e459d827a877710641dd8e7687ef2ec41fb88ec87d712ec5ee854317620fac47642118c0a4ffa066c1af042102b602080ac80cb019406640118022137a0efc01103bd062e032818a879f01941e742cb80ca0b2a22bc06518e5030600880c088a7004493641b380ca06ca05fc065017d1146008893480a70194029444b802226b2224c065112511160328812886b00442bc40878022021a218c06509c1109e0328aca884b004450c40ad80ca02b2211c06514890ab600882ac87ef00441fb441b80ca1e22073c01101cd10560088b94881b00448c4440980ca24ca1ffc06513c10fe60088cf8870b01941c2409f80ca027a08ac06502290fd603292c887e701942e543e580ca43221efc011126d0f6600886ec877f004433843bd802222621dac06508dd0d6e032835a8643004419043af802221ca0aec01102b90e9e0329482873f0044433439b80ca51f21cac01110c50dce008886086d701949e5435d80ca4c6a1a5c06514210d060088706864700443c3430980ca249a17ec065123d009e008802685f7019447f42ef80ca2472172c065122d0b5e032895a857301944b842b380ca252a157c06512290a96032895885030194483427f80ca2592131c06512dd0976032890a84ab01944a4425180ca246a126c06512610926032897884670194487422380ca240210cc06512210846032890c83e7019449741d780ca25d20eac06512ed07460328918833f0194484417180ca24120b5c06512e50566032896a82af019449f41258b7208a2077c0890db5038e65b808901c6342c1268cd081c750c4184409781ee0c72009c0650026025a066c237019a095416b833906762bfc2c282ae81a3053c06840d5815e061c41340c7837e129434586188153192c9574097829e048c12a80958276028203ec065122501ae11c821304fd01562008b48805f0a0c43b4029812e0b3416a8a74801f000c032800f000204ec09c803700de012c01480a104aa084c513870d060d00a601b806f0096019400081390276003c014802f0b721bda017c065000235dc5138ab68053019401b947d00de011c0208133077a4fd43c290c90002005c01490c3044500a610b8227044a39da00bc03700de012c09c86f68007019400790c90002010409d8139006e04ac235813328fa1e140258003002e028412a802f042e015414088ad0051015611983470b724582017c041144e091c6bb85b9005308a40ac401780ca000405082fd04aa289c6bb85b90452114459a400380024214616865321ba0bf43a382548003000400b8125006a053c38a8095008200f409d81390526000c03d8bd107de1da466b8ba910120dcc231802f2091000e1288017024a08940a78001027600d438a8095007a0d4c00186211cbe39947318dfd1cba37c423785c508c62cbc79b4017807a0d4c0a78095225a000c00086210c6218e403587c7002e015472f8e630a4e203494387b3205611d4014406b80d6000431c8631007a000c0a78251044a01f472f8e631c5a37f4063846f136a394c17685ee80fb089404a803d0c4200cc03e80d51e0e084435980a9027a17146e783f306e617aa06ac07d007a00cc112806b049e0104128862101c6035414b92c907ca01842e28cea81ab00f41a980d51d61038e01e803306a6000c0a782510c42038c7de8ef508de171496c85ea81c700f4019804104a2188414b8fe507ca0fbc1f985c5070a3bf203ec06b0496025401e83530006053c7e0904f20ae098c03e813d033e0a5c7fe925481ab373c60440a984960254001800120a2084481886b3019a01fc20695750e3101ae01e8353029e02548968621050601ac67190f71d6202a411280d51cca37f42e285e9100e20d414d8e0a81ab02a4112806b029e338c141803d0c4200cc0b885c507c9031e04a803d06a6000c0a782511cbe39946fe8e0b08de2cbc14640a980d643dc0a78ce30506000431c8631012a00f400180cb045a005c04c8e5f1cca37bc054866a80d700f41a9814f0c42373c06380cb00d6005c731923303a1031e04a80010496053c8fe8dcf050600f41a9912d00820944310931b07de031c14d82630a4e203440787b30ede2f446629233105d031e000824b012a16046d881e6815340ac23184751cb901ae00083ef263201560a78093002e45e2017c6210a4d00a6049806b1989000e01e80a9029e02540148003006600bc310822500aa119422f90571e0e412c17292ce80ab000431c8631029e04e404a80330c422ea494384ef00aa338a054c09500060d4c01784d305262ea4232845f168e04ec108409581120002001c029044a00a401d802f0c42053c7318527101a1ecc1a980011bfa02242e28e650006132438a813b1be100be0a7803d07fa398c0a7803d07fa3f041a983ef0052) (ReplayFast.packedGroup 6 0x4dc4aa0801d1ef9004e183803d083e001c3ce8dad28ea002c41f81c11aa6065c06580310cee0304896910b26da415c81883d3215e1eac1ac93cd12da188a006c0070f3a0c1c6d69475001620fc006838b007a004c885867726da3df49e6801d948e0b4c5884013860e001c006879d1b5a51d4005883f00a20f9c4768083031e0fa429d94cf24d60ca49b89541048e0452003c00b107e0704028810d020a001c254812f003a147400983f70a76150c2ec8699013e0f9c4768a8522860cfa04fc53b0baa0fe41f091f1056d004e000809f000e0c1c2548dad0016014400990fd2a7643e4068803d019612048a983a50d4626c404782548027027c00384a91b5a450c09881cf043e2a54009832e813f001c2548059800216e200ec0070952070400e922d0b71007604f800709520074a248059065e087a04fc0c30a7614c400e8007060e04bc2548dad001620fc0289449045247c42c38865118626341938db3013d030e6d6800b182e002c41f8922803b001c18384a91b5a002c41f84c7003a459c29e85350b6e5044589401d800e0c1c6d684c7169201444dd82830016096c0b99449111e474c961801d1eba57240de401d82d230c426d4007a3de002c1a280cf000e43dc12581e4800f002c0e0810d072a51d40288345019e36b441f9133231a24ec38284f9150e001c088814f03d60704005810d072a450c00e821e8017070401b82eb0276002c8c64087860a087a005c0f3027204ac01b81c10e0a002c1fc804d010d002e39787370e06239c01b800100920704028851f019636b41f384f902ba002c026804b1fce08a486e82ca801700dc0ae804d0015001e00394fb0186130c00593191b5a0cc41e48533140a10440be83e881874634380800700164c646d68331007e0f2429a806722ce1032005d4fb00160f0402483c2801751d4a7d81251625001e8c687030e021c1439781bb000e0df48f7800b2a2e42d4226819d0642030c58a8b2d0f9d002e5a484c308520f8c25d850b08222cb40738677146a259a003c007071e14f429881bb231a1cbc38081c106c62d24740916706f653fc0788d5309860f8c156850b165a24ec1688966800f463438f80511376121c0e08adb001600540268007072a05140af82c123a60cdc3d2876102de134c8f741bba31a1ccc1d8838924ba14c41b181bb16250ec68f7918d0e5e1ccc38287030e3e01444dd848715b6134c1d882c1066e1e943b083ed07ae04e400d43d780a226ec24381c107ad0fb656d80511376121c8c6871f03821c0c38287330e5e0ec416083370f4a1d8426983ed07220f5e3ce83d71726474a1f6c53123750f5e3bd80068763467486e83ed07ae0ec410f801d01cd0fb602488d1023646821ebcb4917e614f47408a9522ce259a1e5c05109f10e7e32e8374872f08bc19f437186a20cfa1b4c74d269e1bf4584434f891a1a04934818701b10d16005801503820e5206ac0d501b5063e0c78444860706a418140c785d2031a19fc001043d01de0288076860f01043a5424f849e395a0a7c14f0e750886110800e85fb44cc00742c789560d3a13ec00f22ad06ee1c981ba807300e41cb41938d0e2e920a9c153032509ee2ae91b70e8a47a2132c1ed079506d600092f082fb032410f41318866087a07dd475001d03b60498623189211741f640d994620362066c35b01990086a5d84ac801f139c00780210bf6053c09181b4819b22dc06684308183139c014814f018216e402940c18182048c0be80ed004200342fa85fb073e1b54398813101f64a2437f802881f7030409180ed004217d42fd839f02fa1b5439880fa8263053c098417d81da00840a794bb001a17ec46681318262087a076c0ed001a04c411080fa8263089c92140ed805212748f88221001a053c944821e81830034060861d029e52ec10f40c180521b0c3c94053824609ea006c22b09ce00a40a78123001a04ec098817d0246030427380290212002c13e80ed052604ec132836100a509f6923838d0a7a486a132c0290182048c27380ed027603d428e827d080e21e4132427d82462094132413182460b1a006c0c10052010c273814f02460424006827d004217eca4e931f067e0a4c923813100a62334114427d8052048c09d84e704fa0b1e2b2825884fb030401480f5029e048c254812f04f62334ab78bfd04f909ee09d8258818300a427380c1027609960a785b902460962060c0c1095200a2110c123228503062738123001e03040efc65907ad030606084e7001e0d12060c14f09ce048c9a682891b2a014c47a822880a700a4241814f0bc22ccc17e8a4314e228f2014c4e700a6053c2dc81df00a615940a788cd001e00a40918d77044e430c060821f234e09120efc0530052053c09184e703be1a2496041df80a6053c27640fb829e087a029c221005319dc04480290ad6053c09184e7001e06d2014c1232b2a1cbc3c94013a48e08a2007c13b029e048c050821f0026003c0448123027600a4aca915b00820284010822706921e2c470805300060c1c2e38734802700a40078089004217ec2fa813b024652bc228801301f62e8c1d740298276048c05080210bf617d40a7873900520d1c35b81df002500a609d81230142089c02d82651eea053c10f91c7013e2d04445935500510996039813b0042003c2fd811f04c9037e37c83be801f)) (q (ReplayFast.packedGroup 6 0x1044c440b194d2138c1548a6d016252ec53481ad039e44fc0b18a392446228c1fa40b194d206b40e784e3227e1fe43d380b1056643a451c42b3848e27aa058c2a914da52ec0588a3914d2073c27181630e4e0c2484782b31e4902c61f789eb048e0c2451c82a914da29a40d681cf09c644fc3f687e102c6423c0a18311042631643288a6509ea562453184b508760c5c41e8f0880bb017405842b3811e05b2154ca6909260acc16182a914710b0e97e8a6885670aa434d8d6d14710aa653484e3035a073c89f87f31022091c4ab89ea84571a0c166822a851f170437083748457166c6be4227894651120c1c43b030506de2008cd682ab38ec2f3404d807a0d4c04b804d00b24daa0a6c0971a050516a3a8a6c81ef02741ed40e9895244ca06ec35302aa0aa204bce1d072600f404b813301ee010401b81090e86037433b8089012e04ec8cb94bb085628946568eb681bb0e4c273803d012e019c07b831d01d200dc08480dd0726025c01e877d0f561f4c09d8f7524aa05147c38f350a424b9c7b48467076e1f6c0a641458726025c01e877d0f561f4c09d8f75051e3c5c31f8763087e3c4c23383b70fb629fa07bc28324a90376099812b007a0d4c07b842501ba0c743f182831b322ea204bc70f027600dc01e8f7508aa139c1c98109012e3e1470f8f17036e364447383ef028906de78b8401028b1fd47a541438d361834a5d814480a702740db402989ce0acc113822b00a600a4091800f001a51d40e0810d08160dcc0a180590da61bda159c05323de003a029c0530602003a0aac353165e0ed4520408b8402167c04540ed84020144a3a82c30382016409c80ed093e047c00682b32b2503b602c83891446055474080ec858709fc1998b8116c227343908605016a06a492542b383da04e408f849f269a048ca3a81c100a20804159838d27421e741718a2b0ae20cfc10b9033088622c4109826e842f085c35f42b3893e14f474091730c3e13a4670846119b1082e08683948403007c598947501de2b3c10082d5166908060778acf05660d5437587a310221e943cd801f166201444d9820125a618541a68b1713fa082c5ef843316560f34591814909ba12e2105c01f001a2cc2100c201166a166c1aa4201803e51d459840ef86aa03bc10082c105ba0ba45448b3510921a0c2cd93710d56091c415878d13f9080600f8b3101de291c591820128ea2cd2100c3550d360b4c2cd936f00b219dc7ca40ef803e5124598401f8a1e03bc2418041136623241008b2b0416240c95f85c7003e225c544420ba976082a077c0ef00822212077c0ef1512082ca5d801e81df082c287868d008203bc56788c924464afc5a885c681df0b8434680ef1781082e59a82c305660d5459a93650ff21e9c39381b1245e552c1ac89fc84030acc1aa820b040227f2105c7272bde560a100c14909b20d5439382b303620804105955284030acc1aa87272b061fcc4088759119e232c37d86e30dc20d3431385510b26091c1ba8acf1bc6080440e420b86aa498c21c820b06aa1c9cac187f90f4e562459a954b06b3091c567420b879a0acc1aa87272b061fcc40887590fda1f843e4879102c62ca4179820b216e2c5c01e8299256652e41e88a208417116c123820b0426171c1bf401f803e2b3a063d289067d000600080c6810f00040434065800201921aac00116650d1600083ce86030004180433380022dfa024c0010091022e000808a866300041dc4271800209c2194c001084d0c9e000888c832300040c843218002511a189c0010cdd0bf600088cc85d7000444e42d1800241f2165c00111590ade00090c2855b00049d4428780020a1a155c00113b509e6000953284c70004a58425d80020e9a12dc001096509560008b6a8497000455f418980020622122c0010e7108ce0008abc84630004131421f800208ca0f5c00115f107a60008a1483af00040eb41d5800207520e8c00103a1073e0008a6a8377000450741a5800225f20d1c001170d06760008aa0831f00044ec417d80022c020b7c00116c90576000857282a70004118414f855609e20a2c31314d904c61458f34824b0b9c36c411b8d963f7a070cddd0c5a038208ac25d0876067a088c041257d00c60188402820726fc4ce89c1034a26f2079c4e5020502c605880da81cf34440ff8fbe81a301044d140c798b2087a062d34d27420912041c08308ad030e09d82fc800f001c007409f87f60f52034c00106ed01561a98228806301a410084c6803b128406340138ab20e7a006c01d00260034003813d0246002c8c687051b5a108450e90fd00ee224200ec013000e04f400581c128ea47bc6d68421143a15fca678bb102a5004e6d68007027a44cc003800d002602b402892bf0039004e0068007025a04f400581c100a20b8c6d68355003a004ca7d94b0803b048c76540138b8e048c5c980c4801b001c09e800b001a004ca588dad143a2c4a009d47526da2c4ca3a800d000e04f40058dad0cee16e430f400d800e04f4a7d4007800e002c41f81c100a251d40068143019e44cc08d8dad12762a1c95f8f48801b51d4003800b107e07046d683070f3a003441c81a3018241d49b68115279a4ba4311400d801a1474003879d060e36b4a3a800b107e00f4065801307d60f2c260867701820ccc00e81e900aa407200ec0c10cee) (q (ReplayFast.packedGroup 6 0x1641a582b900c206a406d87570f7e0eac1d4835306da08a202acfbf002600640b38b8b09c63e2c00fc6071411006610c897f2a922752009c1a303d2075c05980610362036c3ac87f304e1001600281a3048e00241788d6d05924fdc020819d031e0bfc1888232800b0e4c00f822f00b2004c00282c1048e1bdc00482c91ada0b3c020859d001e076400c91c7057227549a38061157218ac84b81c7177a1e843d286fb0ee21d6c17c82052272017a00cc1d9001216741c98059269e4fdc3f887f30ee21d644088019281601540f9934708110156030805f040a44e467740138726007c02c823704e6004a00fc247001206cc0d782b8802701641238237047608e42ce800901921ca419b82f104a6110455c8fbf0f421e9415c8601061e1efc3b8875b00c20eac104805f080247a2002c59d0026091c00240138e520cdc178853f0f420ae45b1877100c24a04921400b95623402004caed0026055c0028009001605f4248820109aa46e43f687c9090a2bd43fb832506da2f2c571400b82fa010400981570362096c0048005134e2bb424884e3090a492400f851915ea002c3f687f7017a2b8a005c00b15b6031c57791e513e5002e0098157036200240028fb5227e1fcc3ac8041134e2bb41818491090a2b8c00f832515e900260ab801304b6002c02080cd00aa4ebc28b87ed0fc21f24002817d117a22e44d3807515ee2bb40048af52b121fdc21c865506da4ddc8cb8bcb155242241828ae280131fcc3ac805d10221fb43f082f3096a060c1a686e10b92165c2c9859d0012097a04fc0612549021e9bd803c80bf018406b405580aa017c009825b02fa055c03a80d9030a02d457191e5272e2b6a02fc05f067d01d612d817d02ae27dcaf7900a80bf01040ab805f011e269a02fc17d0082055c56d91e500160334257801304b62b8c3029295239e1d342e1809f0b2e426a02ac041134d004e0058afc800b002c0028afc801310ec26a91b90fe61d6402e88110fda1f843e4872721e64acc12182992972017c03a828f05e612dc0a58008800b2c0c0ab817d00260154576859b0726124c805874d29561fcc30086030cbe196c4088ec5010e0dd400290d70079021e1a1803c80ab3ed40d8817d0b3644fcaa687f30bca178c3ac805d05a205f42cd81b100aa0da42498aec80ab05f4393801300160b4c058810b00aa124c0b6899e80ab166ca5582cd0e4e05b42cd8bc70c062e440d883930206216c4cf898b0cb6089c12f834f1341012e0d880f280270c4c02c800b02ae01540588b0326f20b4c02581eb115e22cc0688ac900820d6c030889b15be021c0ec95430eea1dcc3b8875b1062205440e80130c49021e0058087132e3efa025cb0302ae06c402a80b105a60c4c02581b105a6125c05d93650fe21abc199404b80960d52009c2d30c521bf4300860300261aaa02acb03001601040668157062601545648fdd06aa0da4aa4832f13dd01560059379008203340ab831300c201540f589a3294627d40a2836d02920b6417f8aa715d207ac03083a90f7a1f0c3e087bf0f221f5c3bb875d1062205440e80db01ae4ffc312834d030e1bf46be847115e2434464f825703b2051c13a864d040905261b6800b03d60c4c53c8ae9244a08aa0a2c00b00aa0104066815726f207ac44d8adf29464a244fa405582ae018402c8b25092e0db49b287f10f7e01549b4406f81661faa025cfdd06d1006637882a28017002c00c806102ad006600c8200801751d400c814500b200dc09c800b027601bc1cd804b05862b1c426414580320c4c02c8d428193561c19f407780ee1a5c161409ba2723bea00cc17d01362b6c0ab80510efe463c2539475134e134c274870316062bdc0a4801915ea126c8ac939d15c610e41b680b5074227c200cc09b15b651d4581859b0efe13a457b815700a2269c0d48aed094e139c8c7871f0726122400c8ae3016a578c1c3803d2092017c1e890d68033026c56d8aed28ea2c0c24486810b361dfc2748af7231e1c14381871f00a2269c2538019019220ac354822b0d62198453e82c10162437406784351629032621d84890fae1f849f684b506da0f34217409b81920fbc04d41198b5a0ef43f4921881930324a3a8b02819305f40e084a700a2139c0a2918f23de1c1419f803d019210cc1a994f907c6130c0cd81a7032207dc08c9179019600440f88401056505164d38157028a2b8a168c40100790b0e24f811f08fe3254602868f09d245ca159c0291a890aa617380b0818f0de406342a389fa0cfa078c0c90c3a03c420a40c5a4860312103c2a3051202c20bcccad02f1073e2ef8571206506860258037140a06820e2c04b006e0686008806e810710a40414145860644ac4f840b18162014410381cf0162051451c80e914da166c01e83530162051451c913301d220e433b81c50e6e129cad8820100b231240d08228840f02c40a28a39226603a453683090666261439084a7035228fc1af8332828b02c40a281cf0552081c18481af0162298c24d884314ad0aa60e7830905521bac52f84890ea90aa634d8d6c840f081c1548d6c840f02c4a3a8309035e0cb40588a6d00b20b445d380510f421e943b8875b05660184087820703b20cfc52b83050c1a3efa159c33114da0c240d7835526e2034a154d475016302c452f4163a2b60224af840b18162) (ReplayFast.packedGroup 6 0xb8c0584043941200e61998b7b2a9209fa00cc13b000e0064010803903da00ec321809d078a04144e99266807300e400c84a7075a001a01cc01908460064253804109ea008409e813b00de0cfc65b8007007206340af86ef1dde0cf44744039804204f409d806f264a0064253800f010d008609e801d8032139c85d83930276001c14184a706ca1604462801d297609e4020812f026e23b427d84f509860fbc47e83bb044a024c66b8cc5005a086a00ec019095600642538365067e08fc2c084e70112081c27e824501ea00ec0bd8643013a13d40138137000207740bc4019803204f41008005003a0cfc01080890d760b2c02084fb09ea0004007800714de09847fc84fd0076027405c40218082007419f8019040204f409d84fb09ea47941b0934d196d007600c8201000a00740104019895200360028200800f00e400384a9001a14748c7849f00b247c400c4007816204f4003803b02123c82003c05500a2010c02090ef027a003c0f68039000e14c429d85830b1615fc1a3805d06560b1a02ec53d01623d54348405580a2010c020857b001e07b401c84a30956015420c842901064764123824518e9015609e934100990146021804121de15ec01c80550946014421493210721015602180410af600e402884292642538a028c0430072065c09e8041001a02c419a896315560a22021c041001a13ec00681370082279c476800f03da106426184f4801b01048778041001a003c0f68039027604f402883b30086107483a89bb0196263c0b48924808701042bd813d001a003c058804300450146020857b027a003400781ed0162010c183907500a1010e0ad804280a3010400689bb1692014458684e31f7a03bc051405183da00e409d8005094a52ec79292e920c9010e2358f20801b129c06081ed008610740064043895219dc09e804c807300e409d81ed078a022409e8293016100e609e80b1007200fc91480430511013601d8109040d00e61008039045204dc097813d0082160400288c50d9a43bca6081db057d00e601c801900b20b2ca57921a807304f40588019003f02241444019827602da003c32b27410016002801f2b620e4c00f8005000e0034161883f0032014402c833f00720b644c7908925160c140764039803e0014003883f093e0e4c02c804d179a072c9dd4007800e00e4026c01f0032001402895b10b21001e0028393003e01dc24f801903820144a24833f001200e49f1821304de08b40918007075e18642c382c2807300141c9801f093e016401b8038803f006400280510726016400f833f0012017c02e83e5069204ec01b81c5004e21340268d6d11420bfc945805480bb017c1c9801f067e016402e806f846e32da02fc01f067e006400280510726016409c805f04264a2c4c7405f827204f41c9805908b6029202ec45b06c101561c980591f7e0e4c045401f800a0bdc8a18004803300141c980590b3e006400f94492b6202c4169818904aa19dc836813d1f29007e0028019003e091cad88051289202c41698981139e181c0aa401f8e420064002801f00c206a4af194a32892091c05882d3140e56c4505848f0d02179c0aa88330bfe1f743ad80d4803f00642cf8005048e0bbc00f95b102b1007e390848f16da497c126401980320e4c02c8005003e0cfc02a800905aa014403e82b1092a273200cc39300b2001419f801f00aa0024392859f00a206ac00c831505aa2f3c46f81d90f421e943d187710eb62044104821100be207402e405f87e60c1416b405d85aa1c941588ec501a6017c24a827a80ab0024392859f00a20d1416a8337179e1e940ec875b03aa043c0b78009060a0aac7df401f803e01840ea401f80b6002419f859f000a0e4c02c801f0582018402e806f092a0e7402a82a50422181429f881b03024cc2037c06f093e167c823406f80120b0402883930d422efc41483f3033e084c6db845b251205c202ec39300190156241843323de10144ae401f80b600141c9805900c220fc004833f0b3e014416a801f177e20a41fa83f30426316445f826f089e0a0408a8f82803f20fc3d0882d0bce0562002c0050026002416a923b000a004c02080cd067e002416a8ba70726016400f805504621d5424a86e680ab084c00480cd05aa2e9c3d2875b001e104c02f401f8012167c9f48fbe8033167c02a4013802600142cf839300b2006409c8f78803300640588013008200142cf801f00ba15540d680bb06650176123805d034a01bc10f405d817606040d882fb0c0e05fc11a815504460764ad9819e803f0e4c002859f00b21de40b5401980260104002859f072601641718d0900c201f40b581ad01760752009c01305820e4c02c825880270b041c98094800b010400280130b3a0062009c01f00260014241839300e6047c02a805d0426194423e8c0508f21c4c34980c480bb50643154055872601647df401f848e004e00280410026007c0d181e903ae063c03081a90166036c3ac87f3064d007e009859d17161c9c248801f043225fc0d894a2803f007c9714013802600660d184910665004e5c584910a221c9c12494a3141100161c98059000a004c2ce804100320154009859d00ba4b8c0d685150df617fc30384170fda1fcc12887e10eb2018404f881d01fe0db450080af086e0fc41e6882314190176009859d0726)))) (q (q (ReplayFast.packedGroup 6 0x402480132976014c00780490026000406084fd046e02c40448003002a01340b1803b0326260c0ba914f13d1014e0008049018202c4029809903f208b2029c00303ea0a5c071400f86ce053c2d883d905f9000614d804901120a0c009800300b6091c5428041229e003c0298393009a0a1c0bb800104264a64a9c84230e1a03242c094c109960d741b784f507de041c46181bc80a702240298058801f0124009800300b6091c0048267019e01840268279001e0104117824500ce08fc11b81dd056a13f45968507013a01fc62983ad04ee10cc2578383206d019e00181f5255a212a030c00f021a000c02c94af05b613f404e807f075a09dc094926516b1016e02480890026000c542810d026e04bc476805b00b20b2c02384a502ee1684109845b0be208fc136405b80920224010828300060e4c0a8810724aa024a023c0590d9a52bc11f823705b622ac023405382c6064c94c81768093014c05880490026000c123800900b644940a787c500f2017414b8315000e0f1c08d89b280bb000c073405b8092014c00980b10246000ca0f879f0c9603d4020813500d641e41164053853601260018258802701240098003067e001c0298153050e439490d40538092004c19f81b90162014c05480030f3d014e001941e809752ec002404980260b8c19f4043800634a40f88ec2806b000c35c40138082004a00ac48302e60052009c013067e00d4a5d828700ea486a01ac00700060c7c0504013867e450c0018283053e010c0258225002601a48af94bb07260a1c53789c9239a00d408392548027012c01d833f0506450c02494bb002606fc0ca83ff07de013e66b800a8097010c19f8221053e44b4141832d00062fb411690cd01fa1dac3cb804922be52ec1438a6f05da000c18c81f48093010c19f8003037e1ec2021c29f05060cfc8a1822100060634024804b0b1e01a4872815109060064083804280970894135818d053e03d40018571023a43940df830722061f8c38187010e0a2cb47fc81e3009e40cc1ee81ce80930cfc110822d264a0124a5d827914f63f1c6434049867e0884896800317da43343b687b305be0014001800b11523222023c7e3045900de143804d059500d60018f2d225e336a005c0030015007609c8036802f04e401a833e8007000c0f68139003a005c01bc05901f60d241f28037027604cc0238340802f007400b403586920f9401b813b150a07141cd8125042e037a00ec01d067e04e400481ed0006016c1c98067029a139c0fe82cf0162012401a8cd7086a0a9a01ac22f006a1c5a024c00900a6012200ec139003a0252023c3e50092022402c82b71cee35dc28d401d800607b400e82830272016c0a681fd03de0a4414a82d3018652ec7df8045009203e475d81a1083100d611b900f013636d200ec0b105c6020a001c01d00b6000c09c814c800704e400180690095000e3d680470de2007419f81910e261c1430d861d00060164002821d0de20234929814106aa0164004805b027e14e420d944c800700d409c8002806b00f41a986f1043a50fc0c582e70221007616081fd003a00d43d686f1008e3efc14880b100ba0cfc0c882170c3601841df887880c30cfc002832e80bb007401a82c1009721140504035809600d4004870f1ad900d6025801d03fa0b0401a80831f7e02c408486771c0d012e020807b2976019c00482cf013a015200ec2c100ba000e02481ed0112000c103401b848e0046008833f2976285a008c0110096006c177872100822604047801c80371a6c00d8061000a0aba030c01b05ca495c19f401b8036018419f8a130e6e463c4fe404b80360cfc0e8806106aa012c92b81ba809700440e88041034a023c391801d89ca05b200dc01b002200740e881bb0e46012c02081a4803b006c50982ef00220104107898080370cfc39b8073231e080200ac0b1000e2b02008c33f0082004417182dd002a04e409e90ef0036079466c401b867e00440a980050402495c5048a130926285a00ac011027a004409c801102a60a1c19f82dd05c619f4127915f011207b4058833b088e005438683c3141233c44dc80eb0b9900560088153050e0cfc16e82e30cfa02c404481ed19e2111c501824f24ae457c13c833b0082005428383c300da1734504401583da0c841e1842d10ee09f2008c33f037e0884501801103da01dca5d8059003a01f41059119002a03dc00d401d867e0044a5d828700b2022409d84a3141207b400e9167020d01de19f8075002252ec04480b1050e1a42008c33f037e004403b8007010e4b448a788e8810f02c4003808701160cfc0508097196d022e16982c513d9021ea5d833e80ef0cfc03b8083827601f638780a080ef32dc19f81bf2976001400892d103ce23a429e914f0032282474082012812459c0f6810680230cfc0df82211406047403a818d22061c0c15d82bd04d209648ff853b0b6a08b404e80110de101d600390e5128601042784073867e03a4002404d80ba07b402684ab0785015e55989c2809b01041d9816329760cfc02e808909ce017c02690f700ae13f4844803b04d611ac03f8118809b0cfc273804d09fa1ff43b3405f8112081a02ec08903da012438780b109ce00dc03381330256017420c87e30615017601b8a050615014e273813300ce025c09582cf00a6015659680b080a3) (ReplayFast.packedGroup 6 0x15422580311185000e0088397002a01340048089040e002c02081ed0006014c019921500c61d9c16a8ab48007004410380150016010402681ed0026020400a8011009a009c001401391862724031400b802a00440f684e70726053402d8cbd0112010c01a82070016000486b80570a5a170c012802b08ba55ec0244011802252ec0088013002a0a7414382dd008219f400c8225007601e41ab8544803300540f684e70032004c0088339001e0a1c16e867d003604b40208279045a0214a87887f08390066009801504f20054273829d015a004400d822d0132003c19c8041025a0214a87913309ee024437a401380a2004609c8041002a139c0088019004600a411280ad013a0e5c03e803b053a16b42d381ed072604d403f80690dba33c443a8065005a023c36283df002500a600c839709ce021c00140238032005400885a709ce0a8c462802e80330aa4008c4e7002a006409a839700460b04008800280470a8c2c088c5007601a200cc015050e0e5c00c805f002a0a740f68393025a04d4030804f027a01bc045844b00aa0e0447b806308b200f40388029005a009200cc1ed03b20064253805d251d006600a80090582163c06682eb28aa00e200ac0152976008c00c8015012e025400d807505a60b145514095811a008e12c801989ce006200ac4e70045004600a8010808f004402380b08107020c05840938506073200bc017016101d6141822f00e9000600080dc811f0a0c0a1408d8e1e02c2045c0bf0021021e00882830ff9021611785b48103576405840638002018a03fc283021101f6921801080f700041864079850643ba03bc283243501ce53780b0808b0a0c0224071800237ba037c0b1150a0042036c263016101ae00092ca80d30a0c3a1406785064d22032c2410021018608280b080bf0a6c058405d85b202c202dc0011c31015e0008e2280a708dc008404f821a02c2025c0011c2d01260008e1e80870004713403f800237da01cc001040500d60008e288067084c008403183ba0042015c0011c3500a60008cc4804f0a1400440238046001c058870f000a0962011c001000a3872003c2cf0011001609c80050506001c01181ed1439008e10080198272006200fc3330072166c5c0401984ca003c002401580120a0c18a93ab055a0dac4cc859b060a4b4c4e14013800238d46fc81c91c55002e01683fd114e14b42824005827a04e400080b105360a84005822500ca336466787a903860384320801528460b8c173833f047201940028012802b118c3354013842a084c085803f0646507c00482c1112a2cb41b683f30b8e092c05382f500ad002e00080b105420a6c116800b199e507c39581c301c20a341f780ac801702c417180b105ce02c40f68001054215c4002833f047a08b4020829b05820b6405681050a16422404e800b02c24a241e3825d0b8e12fc031400b83321a540f08cbe800738b4000c0290006004c000801f0015003e14180068017000c009800100d2014c0248fbe8007004c000805f004e004c00a91b500162f443b290ad0006345c65b80690046003c00c83070006004c4928069196e32643ec8027002a46d40058bd10eda1d3c0198d170002048411680312aba428c66b83991a71008e00a8001045e13f411b82470076045c1c2802306ba0d5c03891d301ca1d4c1068f0c801f000c0078cb6804f004c0008206802704f400980150159004e0f6801301620b9c058810b016208b4032800500560a1c02c829d045a019400a800305c604d4096810d020a0cfc4db802706a2084c09382f522ca17b461291d3022500ae0018ccf0f5206dc6bc4013802a00040018283000e02b4116802b053a004c36e81f108ee08dc15190e522bd00ae00a805d00260a2c14180ad0002000c020802b048e52ec16e80668057017414187fd067d00561f78001002a0e4c0158207011201b41418cd703da002a015c05b07de00ac11281ed002a0e4c025828319ae0a7401a800305b204f48448080806b000400188190086059401a828d13fd012e01580ab0002000c058805b053a004c36e81f1026a11dc2c088c513cd00ae00a839307de00040158207011201840258283009d01860158084801f003c19f402b80560184116801505c6043419f832904720854191813501e20eec285402b80c208b4032802a80c302c4000800300b60a7400986dd03e2001c23b858109fa079c87282a280b707b48d480158002000c00a81df040d012e0008003016201ac0294015802a0b9c00a83ef0506001466b803c802b012c02d82e9016208940008003067e005442f805d1a220a740f88477047a21da02dc04b044a0014000805900ba217c05886ad00c1012e1f780010006016c0398283040e08b418d808900de002c19f804b19ad01ce02d806d8002000c058820700a60224035cd1700d201260fd8048801f000c8a781bf001d01a600181fd03fe340a02dc05b0401019e0338069020233ea034c00103e207fc74e40679eaa079a030c01300b9016e00282e7002b000400180b103da001c00a829d19e21b741d18bea802b001c00a4053800634441488d0280930a2c78c401580062872009c001052e04c2007d0e511d100060f680010162012404480130006003c02c828700a608dc0ae8581008205d434891f3084600ec3f284cb013a13dc04881d2801f)) (q (ReplayFast.packedGroup 3 0x2a006d4750009002e0008200800f07b4291400580020032001c13902460014000805905c201b404482cb036a07b422380770dba33c41d1820080030054008804d0002000c0418045006e001a001c0150112000c0088015006e0004003c01b00ea1a42001c011002a00dc0308001037e50248b2801b228601340f680030906008403d801e8007000400881bf2206013c22990e51c2a01ca000c0110002025c003808c8003000c00880150112081c0f684e70726001c01b83970086016c0338cbd000200cc86b85c5007d000e00880150112081c0278061001601340f6839700de000c1d98021026e04bc0a8808b00f6) (q (ReplayFast.packedGroup 2 0x2e003800f0022001c0008092800f000c0008061009e00140f694bb000e04ec3698017011200746bb83710321001e00380890b1e010400294bb001a03340f6804f00c2000c000839705960dc4103800b090604dc0978ac511da008402385a100f617c45bd83330bfe3e2a005c00b002307b40354007800e) (ReplayFast.packedGroup 0 0x294bb0016001c0018001001201048e882cf0095)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32220 : (runProg 6 (evenMask 217) (s32220,get4 s32220 0) p32220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h40 h62 h74 h76 h82 h84 h86 h88 h94 h104 h106 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7759,(R u1 Z4 1)⟩,⟨(R u20 Z990 20),Z5479,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1943,Z6256,Z1943,Z1943⟩,⟨(R u63 Z2808 63),(R Z7198 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4406,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,(R Z5610 u106 106),Z1287,Z1287⟩,⟨Z2241,(R (R Z6644 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z7294,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4755,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,(R (R Z5751 u62 62) u126 126),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6819,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7469 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5101 u62 62) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,(R (R (R Z5852 u62 62) u106 106) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2624 113),Z6931,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,Z7674,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,Z7788,(R u65 Z30 65)⟩,⟨Z1065,(R Z5514 u106 106),Z1065,Z1065⟩,⟨Z1989,Z6438,Z1989,Z1989⟩,⟨Z2859,(R Z7233 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z287 86),Z4482,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u74 Z1330 74),Z5650,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2276,(R Z6714 u82 82),Z2276,Z2276⟩,⟨Z3085,Z7333,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),Z4817,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5772 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,Z6842,Z2503,Z2503⟩,⟨(R u63 Z3269 63),(R Z7587 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),Z5142,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1832,Z5990,Z1832,Z1832⟩,⟨Z2668,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2668,Z2668⟩,⟨Z3616,(R Z7693 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R (R Z7821 u40 40) u104 104),Z88⟩,⟨(R u88 Z1165 88),Z5545,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,(R Z6496 u94 94),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z7252 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4554,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5707 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2329,(R Z6754 u82 82),Z2329,Z2329⟩,⟨Z3108,Z7359,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z611 76),Z4859,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1659,(R Z5797 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z7630,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5170,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1865 u104 104),Z6064,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2705 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3656,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4162 u106 106),Z7839,(R u20 Z160 20)⟩,⟨Z1254,Z5573,Z1254,Z1254⟩,⟨Z2148,Z6566,Z2148,Z2148⟩,⟨Z2981,(R (R (R Z7275 u40 40) u82 82) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4646 u62 62) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u76 Z1430 76),Z5730,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2359,Z6775,Z2359,Z2359⟩,⟨(R u63 Z3136 63),Z7392,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z669,(R Z4885 u106 106),Z669,Z669⟩,⟨Z1751,(R (R (R Z5822 u62 62) u106 106) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2550 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,Z7650,Z3456,Z3456⟩⟩,⟨⟨Z962,Z5421,Z962,Z962⟩,⟨Z1911,(R Z6198 u82 82),Z1911,Z1911⟩,⟨Z2753,(R Z7175 u82 82),Z2753,Z2753⟩,⟨Z3733,(R (R Z7741 u40 40) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,Z7763,(R u1 Z18 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R (R Z5493 u62 62) u106 106) u126 126),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R u63 Z2820 63),(R Z7217 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4420 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,(R (R Z5616 u62 62) u126 126),Z1292,Z1292⟩,⟨Z2245,Z6654,Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R (R Z7300 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4762,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R Z1496 u94 94),Z5755,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6826,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7475,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5114 u62 62) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,(R (R Z5870 u62 62) u126 126),Z1812,Z1812⟩,⟨(R u113 Z2635 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,Z7678,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7798 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1112 86),Z5528,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2016,Z6456,Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7237 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z292 86),Z4520,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1366,(R (R Z5662 u62 62) u126 126),Z1366,Z1366⟩,⟨(R u76 Z2287 76),Z6723,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3092,Z7341,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z557 79),Z4827,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5778 u62 62) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6846,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7600,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z5148,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1843 u40 40),Z6000,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2684,(R Z6990 u94 94),Z2684,Z2684⟩,⟨Z3620,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R (R Z7825 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5551,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6518 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R Z7256 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4576,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1399 20),Z5713,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2342,(R Z6759 u82 82),Z2342,Z2342⟩,⟨Z3112,Z7367,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),Z4866,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5801 u62 62) u106 106) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6870,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1869 u104 104),Z6096,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2717 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3680,(R Z7723 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4340,Z7844,(R u76 Z178 76)⟩,⟨Z1264,(R (R Z5583 u62 62) u126 126),Z1264,Z1264⟩,⟨Z2191,Z6590,Z2191,Z2191⟩,⟨Z2989,(R Z7279 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨(R u76 Z1439 76),(R Z5734 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2376,Z6783,Z2376,Z2376⟩,⟨(R u127 Z3163 127),Z7396,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,Z4892,Z691,Z691⟩,⟨(R Z1762 u106 106),(R Z5839 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2570 113),(R Z6912 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z7659,Z3491,Z3491⟩⟩,⟨⟨(R Z966 u84 84),Z5427,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1920,Z1920⟩,⟨(R (R Z2775 u22 22) u62 62),(R Z7180 u82 82),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,⟨Z3741,Z7747,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7767,(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),Z5504,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1968,Z6402,Z1968,Z1968⟩,⟨(R u127 Z2837 127),(R Z7223 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z269,Z4440,Z269,Z269⟩,⟨Z1299,Z5621,Z1299,Z1299⟩,⟨Z2253,Z6672,Z2253,Z2253⟩,⟨(R u127 Z3057 127),Z7305,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4766,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1503,Z5759,Z1503,Z1503⟩,⟨Z2467,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2467,Z2467⟩,⟨(R u127 Z3256 127),(R Z7567 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5125,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5956,Z1817,Z1817⟩,⟨Z2652,Z6976,Z2652,Z2652⟩,⟨Z3589,Z7684,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R (R Z7802 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1142,Z5534,Z1142,Z1142⟩,⟨(R Z2025 u104 104),(R (R Z6468 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z7244 u82 82) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z305 15),Z4538,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1376,(R (R Z5679 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2300,Z6728,Z2300,Z2300⟩,⟨Z3096,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4837 u62 62) u126 126),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1628 u24 24),(R (R Z5785 u62 62) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2525 113),Z6853,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5155,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1848,Z6014,Z1848,Z1848⟩,⟨Z2694,Z6996,Z2694,Z2694⟩,⟨Z3637,(R Z7707 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R (R Z7829 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5556,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2135,Z6536,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z7264 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,(R (R Z4588 u62 62) u126 126),Z364,Z364⟩,⟨Z1407,Z5717,Z1407,Z1407⟩,⟨Z2347,(R Z6763 u82 82),Z2347,Z2347⟩,⟨Z3117,(R (R Z7378 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z646 79),Z4870,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5807,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6877,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7640 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5183,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z6182 u82 82),Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z7027,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3688,(R Z7729 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z194,Z4370,Z7849,Z194⟩,⟨Z1271,Z5598,Z1271,Z1271⟩,⟨Z2214,Z6618,Z2214,Z2214⟩,⟨Z3006,(R Z7284 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4708 u62 62) u126 126),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1454,Z5739,Z1454,Z1454⟩,⟨(R (R Z2395 u106 106) u126 126),Z6808,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R Z3175 u126 126),Z7422,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z695,Z4899,Z695,Z695⟩,⟨Z1782,(R Z5843 u106 106),Z1782,Z1782⟩,⟨(R Z2593 u82 82),Z6917,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3510,Z7665,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z973 20),Z5455,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1929,(R Z6214 u82 82),Z1929,Z1929⟩,⟨(R (R Z2779 u22 22) u62 62),(R Z7184 u82 82),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩,⟨Z3760,(R (R Z7751 u40 40) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R (R Z7778 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u86 Z1057 86),Z5509,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1973 u104 104),Z6410,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7228 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4466 u62 62) u126 126),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1311 u10 10),(R Z5636 u106 106),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2266 u12 12),Z6688,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3068,Z7322,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4810,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1522 u22 22) u62 62),(R Z5768 u106 106),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R Z2478 u40 40),(R Z6838 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),Z7575,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5137 u62 62) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨Z2664,Z6980,Z2664,Z2664⟩,⟨Z3603,(R Z7689 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z7815,(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R (R Z5541 u62 62) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,Z6482,Z2083,Z2083⟩,⟨(R u88 Z2903 88),(R Z7248 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4549 u62 62) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,Z5703,Z1389,Z1389⟩,⟨Z2319,(R Z6749 u82 82),Z2319,Z2319⟩,⟨Z3101,(R Z7351 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4850,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u88 Z1649 88),Z5790,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2529 113),Z6860,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u126 126),Z7623,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z787 79),Z5161,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1858,Z6028,Z1858,Z1858⟩,⟨(R Z2698 u84 84),(R (R Z7002 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3644,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4048 u62 62) u126 126),Z7833,Z139⟩,⟨Z1236,(R Z5566 u106 106),Z1236,Z1236⟩,⟨Z2141,Z6548,Z2141,Z2141⟩,⟨Z2965,(R Z7271 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4618 u62 62) u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1423 76),Z5723,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2352,(R Z6768 u94 94),Z2352,Z2352⟩,⟨Z3121,(R (R Z7382 u40 40) u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z657 79),(R Z4876 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1735,(R (R Z5813 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2546 49),Z6881,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7646,Z3395,Z3395⟩⟩,⟨⟨Z917,Z5190,Z917,Z917⟩,⟨Z1900,(R (R Z6190 u82 82) u94 94),Z1900,Z1900⟩,⟨(R u113 Z2743 113),Z7032,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,Z7736,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4390,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1282,Z5604,Z1282,Z1282⟩,⟨Z2236,(R (R Z6636 u40 40) u104 104),Z2236,Z2236⟩,⟨(R Z3015 u106 106),(R Z7289 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4728 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z5747,Z1471,Z1471⟩,⟨(R (R Z2399 u106 106) u126 126),Z6814,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 Z3237 63),Z7448,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4903 u62 62) u126 126),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1796,(R Z5848 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2610 49),Z6922,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R (R Z7670 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u20 Z980 20),(R Z5466 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1933,(R Z6230 u82 82),Z1933,Z1933⟩,⟨(R u86 Z2795 86),(R (R Z7191 u82 82) u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3764,Z7755,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z7760,(R u1 Z5 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z5480 u62 62) u126 126),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1944,Z6264,Z1944,Z1944⟩,⟨(R u63 Z2811 63),(R Z7199 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4417 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1288,Z5611,Z1288,Z1288⟩,⟨Z2242,(R (R Z6648 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u63 Z3025 63),(R Z7296 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4757,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1493,(R (R Z5752 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6822 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5104,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1801,Z5858,Z1801,Z1801⟩,⟨(R u113 Z2632 113),(R Z6935 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7675,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,Z7790,(R u65 Z31 65)⟩,⟨Z1075,(R (R Z5520 u62 62) u126 126),Z1075,Z1075⟩,⟨(R Z2001 u40 40),(R Z6450 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2881 u24 24),(R Z7234 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z288,(R (R Z4510 u62 62) u126 126),Z288,Z288⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5652 u62 62) u126 126),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u76 Z2277 76),Z6715,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3086,(R (R Z7336 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R Z4819 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5773 u62 62) u106 106) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),Z6843,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5144,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1833,Z5992,Z1833,Z1833⟩,⟨Z2678,(R Z6987 u94 94),Z2678,Z2678⟩,⟨Z3617,(R Z7694 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R (R Z7822 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1167,Z5547,Z1167,Z1167⟩,⟨Z2121,(R Z6504 u94 94),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7253 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4560,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1395,Z5708,Z1395,Z1395⟩,⟨Z2330,(R Z6755 u82 82),Z2330,Z2330⟩,⟨Z3109,Z7360,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z616 76),(R Z4861 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5798 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7631,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5171 u62 62) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1866 u104 104),(R (R Z6076 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2706 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3660,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4186 u62 62) u126 126),Z7841,(R Z163 u12 12)⟩,⟨Z1257,(R (R Z5576 u62 62) u126 126),Z1257,Z1257⟩,⟨Z2150,Z6568,Z2150,Z2150⟩,⟨(R Z2986 u62 62),(R (R (R Z7276 u40 40) u82 82) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4648 u62 62) u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u76 Z1432 76),(R (R Z5731 u62 62) u126 126),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2361,Z6776,Z2361,Z2361⟩,⟨(R u63 Z3138 63),Z7393,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z671,(R Z4887 u106 106),Z671,Z671⟩,⟨(R Z1759 u106 106),Z5833,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2551 49),(R Z6907 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,Z7651,Z3467,Z3467⟩⟩,⟨⟨Z963,Z5422,Z963,Z963⟩,⟨Z1912,(R Z6200 u82 82),Z1912,Z1912⟩,⟨Z2756,(R Z7176 u82 82),Z2756,Z2756⟩,⟨Z3735,Z7743,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,Z7764,(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5498 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1958,Z6302,Z1958,Z1958⟩,⟨(R u63 Z2823 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z244,Z4426,Z244,Z244⟩,⟨Z1293,Z5617,Z1293,Z1293⟩,⟨Z2247,Z6656,Z2247,Z2247⟩,⟨(R u127 Z3050 127),Z7301,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4763,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R Z1497 u94 94),Z5756,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7479,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,(R (R Z5871 u62 62) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2636 113),Z6972,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,Z7679,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R Z7799 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5531 u62 62) u126 126),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2019,Z6458,Z2019,Z2019⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7240 u82 82) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z293 86),Z4522,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1369,Z5663,Z1369,Z1369⟩,⟨(R u76 Z2288 76),(R (R Z6724 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3093,Z7342,Z3093,Z3093⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4828,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5782 u62 62) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6847,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7602,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5150 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1844 u40 40),(R (R Z6002 u40 40) u104 104),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2685,(R Z6991 u94 94),Z2685,Z2685⟩,⟨Z3632,(R Z7700 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R (R Z7826 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5552 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2131 u106 106),(R Z6522 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R (R Z4585 u62 62) u126 126),Z349,Z349⟩,⟨Z1401,Z5714,Z1401,Z1401⟩,⟨Z2343,(R Z6760 u82 82),Z2343,Z2343⟩,⟨Z3113,(R (R Z7370 u40 40) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4867 u62 62) u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5803,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6873,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z7637 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1870 u104 104),(R Z6172 u82 82),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2719 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3682,(R Z7724 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4360,Z7845,(R u76 Z182 76)⟩,⟨Z1265,(R (R Z5585 u62 62) u126 126),Z1265,Z1265⟩,⟨Z2210,(R (R Z6604 u40 40) u104 104),Z2210,Z2210⟩,⟨(R Z2990 u62 62),(R Z7280 u82 82),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4690 u62 62) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1442 u84 84),(R Z5736 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2378,(R (R Z6786 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3164 127),Z7413,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4893 u62 62) u126 126),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1763 u106 106),(R Z5840 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2572 113),(R Z6914 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R (R Z7660 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5430 u62 62) u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1922,Z1922⟩,⟨(R Z2776 u22 22),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3756,(R (R Z7748 u40 40) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,Z7768,(R u65 Z23 65)⟩,⟨(R u86 Z1051 86),(R (R Z5505 u62 62) u126 126),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1969,Z6404,Z1969,Z1969⟩,⟨(R u127 Z2840 127),(R Z7224 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4448,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1301,Z5622,Z1301,Z1301⟩,⟨Z2254,Z6674,Z2254,Z2254⟩,⟨(R u127 Z3061 127),Z7306,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R (R Z4767 u62 62) u126 126),Z512,Z512⟩,⟨Z1506,(R (R Z5760 u62 62) u126 126),Z1506,Z1506⟩,⟨(R Z2475 u40 40),(R Z6834 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3257 127),Z7569,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5126 u62 62) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,(R Z5962 u82 82),Z1818,Z1818⟩,⟨(R u20 Z2654 20),Z6977,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3591,Z7685,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7803,(R u1 Z45 1)⟩,⟨(R Z1153 u24 24),(R Z5535 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z6470,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2896,(R (R Z7245 u82 82) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z308 15),Z4539,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R (R Z5686 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2312,Z6729,Z2312,Z2312⟩,⟨Z3097,(R Z7348 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4847,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1629,(R (R Z5787 u62 62) u126 126),Z1629,Z1629⟩,⟨(R u113 Z2526 113),Z6855,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5156 u62 62) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1852,Z6018,Z1852,Z1852⟩,⟨(R Z2695 u84 84),Z6997,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3639,(R Z7708 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R (R Z7830 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u88 Z1228 88),(R (R Z5558 u62 62) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2137,Z6540,Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4594 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u20 Z1409 20),(R Z5718 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2348,Z6764,Z2348,Z2348⟩,⟨Z3118,(R (R Z7379 u40 40) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z647 79),Z4872,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R (R Z5810 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6878,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R Z7642 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5186 u62 62) u126 126),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1894,(R Z6184 u82 82),Z1894,Z1894⟩,⟨(R u113 Z2733 113),Z7028,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3697,(R Z7730 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4378,Z7850,(R u1 Z200 1)⟩,⟨Z1273,Z5599,Z1273,Z1273⟩,⟨Z2217,Z6628,Z2217,Z2217⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7286 u82 82),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4718 u62 62) u126 126),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1456,Z5741,Z1456,Z1456⟩,⟨(R Z2396 u106 106),Z6809,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3232 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4900 u62 62) u126 126),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1788,(R Z5844 u106 106),Z1788,Z1788⟩,⟨Z2594,Z6919,Z2594,Z2594⟩,⟨Z3512,(R (R Z7667 u40 40) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u20 Z974 20),Z5458,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1930,(R Z6218 u82 82),Z1930,Z1930⟩,⟨(R u86 Z2783 86),(R Z7186 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3761,(R (R Z7752 u40 40) u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R (R Z7779 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),Z5510,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1974 u104 104),Z6412,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7230 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4468 u62 62) u126 126),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u74 Z1317 74),(R (R (R Z5637 u62 62) u106 106) u126 126),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2273,Z6698,Z2273,Z2273⟩,⟨Z3071,(R (R Z7325 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4811,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1525 u22 22) u62 62),(R Z5769 u106 106),(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨(R Z2479 u40 40),Z6839,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3261 127),Z7577,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1826,Z5982,Z1826,Z1826⟩,⟨(R u20 Z2665 20),Z6981,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3613,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3875,(R (R Z7818 u40 40) u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 Z1159 88),Z5542,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,Z6486,Z2084,Z2084⟩,⟨(R Z2906 u104 104),(R Z7249 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4550 u62 62) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R (R Z5704 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2326,(R Z6751 u82 82),Z2326,Z2326⟩,⟨Z3105,(R Z7352 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4855,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u88 Z1650 88),Z5791,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2530 113),Z6861,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7624,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5164 u62 62) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1859,(R Z6034 u82 82),Z1859,Z1859⟩,⟨(R Z2699 u84 84),(R (R Z7009 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3649,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4145,Z7835,Z141⟩,⟨Z1239,(R Z5568 u106 106),Z1239,Z1239⟩,⟨Z2142,Z6552,Z2142,Z2142⟩,⟨Z2968,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4620 u62 62) u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1424,(R (R Z5724 u62 62) u126 126),Z1424,Z1424⟩,⟨Z2353,Z6769,Z2353,Z2353⟩,⟨Z3122,Z7387,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4882 u62 62) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1736,Z5814,Z1736,Z1736⟩,⟨(R u49 Z2547 49),Z6882,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z7647,Z3397,Z3397⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5191 u62 62) u126 126),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1901,(R (R Z6192 u82 82) u94 94),Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z7034,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,Z7738,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4396 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,Z5606,Z1283,Z1283⟩,⟨Z2237,(R (R Z6640 u40 40) u104 104),Z2237,Z2237⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7290 u82 82),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4730 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1473,Z5748,Z1473,Z1473⟩,⟨(R (R Z2400 u106 106) u126 126),Z6815,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 Z3238 63),Z7450,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u74 Z715 74),(R Z5095 u106 106),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1797,(R (R (R Z5849 u62 62) u106 106) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2621 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,(R (R Z7671 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u20 Z984 20),Z5469,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1934,(R Z6232 u82 82),Z1934,Z1934⟩,⟨(R u86 Z2798 86),(R Z7194 u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3765,Z7756,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,Z7761,(R u1 Z6 1)⟩,⟨(R (R u20 Z993 20) u24 24),Z5486,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1955,(R (R Z6266 u40 40) u104 104),Z1955,Z1955⟩,⟨(R u63 Z2814 63),(R Z7215 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4418 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1289,Z5613,Z1289,Z1289⟩,⟨Z2243,(R (R Z6650 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u63 Z3037 63),Z7297,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4760,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z1494 u94 94),Z5753,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6824,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5108 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R (R Z5865 u62 62) u126 126),Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7676,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,Z7795,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5521,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2002 u40 40),(R Z6452 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7235 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4512 u62 62) u126 126),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1341,(R Z5656 u106 106),Z1341,Z1341⟩,⟨(R u76 Z2278 76),Z6719,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3087,Z7338,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),Z4822,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5775,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2505 u104 104),Z6844,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3271 63),Z7592,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5146,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨Z2679,(R Z6988 u94 94),Z2679,Z2679⟩,⟨Z3618,(R Z7695 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3970 u62 62) u126 126),(R (R Z7823 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1181,Z5548,Z1181,Z1181⟩,⟨Z2125,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R Z7254 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4564 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1396 20),(R Z5710 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2338,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2338,Z2338⟩,⟨Z3110,Z7361,Z3110,Z3110⟩⟩,⟨⟨Z618,Z4862,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5799 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7633 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z794 79),(R Z5172 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1867 u104 104),Z6090,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2707 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7718 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4188 u62 62) u126 126),Z7842,(R u76 Z172 76)⟩,⟨Z1260,(R (R Z5580 u62 62) u126 126),Z1260,Z1260⟩,⟨Z2153,Z6572,Z2153,Z2153⟩,⟨(R Z2987 u62 62),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4670 u62 62) u106 106) u126 126),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1433,(R Z5732 u106 106),Z1433,Z1433⟩,⟨Z2363,Z6777,Z2363,Z2363⟩,⟨(R u63 Z3140 63),Z7394,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z686,(R (R (R Z4888 u62 62) u106 106) u126 126),Z686,Z686⟩,⟨(R Z1760 u106 106),(R (R Z5836 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2568 113),(R Z6909 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,(R (R Z7653 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z964 u84 84),Z5423,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,(R Z6202 u82 82),Z1918,Z1918⟩,⟨Z2765,(R (R Z7177 u82 82) u94 94),Z2765,Z2765⟩,⟨Z3737,Z7744,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,Z7765,(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),Z5501,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1959,Z6312,Z1959,Z1959⟩,⟨(R u63 Z2826 63),(R Z7221 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z4432,Z247,Z247⟩,⟨Z1295,(R Z5618 u106 106),Z1295,Z1295⟩,⟨Z2248,Z6662,Z2248,Z2248⟩,⟨(R u127 Z3051 127),Z7303,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4764,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1499,Z5757,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6829 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7486,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5117,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,(R (R Z5872 u62 62) u126 126),Z1814,Z1814⟩,⟨Z2645,Z6974,Z2645,Z2645⟩,⟨Z3572,Z7681,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R (R Z7800 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5532,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2022,Z6464,Z2022,Z2022⟩,⟨Z2886,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z295,(R Z4526 u106 106),Z295,Z295⟩,⟨Z1371,Z5668,Z1371,Z1371⟩,⟨(R Z2289 u106 106),Z6726,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,(R Z7343 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4829,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1606,Z5783,Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5152,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1846,(R (R Z6004 u40 40) u104 104),Z1846,Z1846⟩,⟨Z2687,Z6993,Z2687,Z2687⟩,⟨Z3633,(R Z7704 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R (R Z7827 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5553,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2133 u106 106),(R Z6530 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R Z7260 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R (R Z4586 u62 62) u126 126),Z353,Z353⟩,⟨(R u20 Z1403 20),Z5715,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2344,(R Z6761 u82 82),Z2344,Z2344⟩,⟨Z3114,Z7375,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z634 15),Z4868,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5804,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6874,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,(R Z7638 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5177 u62 62) u106 106) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z6174 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z7022,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,(R Z7726 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4366 u62 62) u126 126),Z7847,(R u76 Z185 76)⟩,⟨Z1267,(R (R Z5586 u62 62) u126 126),Z1267,Z1267⟩,⟨Z2211,Z6608,Z2211,Z2211⟩,⟨(R Z2991 u62 62),(R Z7282 u82 82),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4692 u62 62) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R (R (R Z5737 u62 62) u106 106) u126 126),Z1447,Z1447⟩,⟨Z2383,Z6789,Z2383,Z2383⟩,⟨(R u127 Z3165 127),(R (R Z7416 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4897 u62 62) u126 126),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1765,(R Z5841 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R Z6915 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,Z7662,Z3495,Z3495⟩⟩,⟨⟨Z969,Z5441,Z969,Z969⟩,⟨Z1923,(R Z6210 u82 82),Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u62 62),(R Z7182 u82 82),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩,⟨Z3758,(R (R Z7749 u40 40) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R (R Z7776 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u86 Z1052 86),Z5506,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z1971 u104 104),(R Z6406 u94 94),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2846 127),(R Z7226 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4456,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1303,Z5623,Z1303,Z1303⟩,⟨Z2256,Z6678,Z2256,Z2256⟩,⟨(R u127 Z3062 127),Z7320,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4803,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1512,(R Z5761 u106 106),Z1512,Z1512⟩,⟨(R Z2476 u40 40),(R Z6835 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3258 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5127,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,(R Z5964 u82 82),Z1820,Z1820⟩,⟨(R u20 Z2656 20),Z6978,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3598,Z7686,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,Z7811,(R u65 Z62 65)⟩,⟨(R Z1154 u24 24),Z5537,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z6474,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2898 88),(R (R Z7246 u82 82) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4542,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R Z5691 u106 106),Z1382,Z1382⟩,⟨Z2317,Z6730,Z2317,Z2317⟩,⟨Z3099,(R Z7349 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z4848 u62 62) u126 126),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1630 u24 24),(R (R Z5788 u62 62) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5158 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1853,Z6022,Z1853,Z1853⟩,⟨(R Z2696 u84 84),Z6998,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3641,(R Z7710 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R (R Z7831 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5559 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2138,(R (R Z6542 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R Z7267 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4604,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u20 Z1412 20),Z5721,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2349,Z6766,Z2349,Z2349⟩,⟨Z3119,(R (R Z7380 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),Z4873,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1723,Z5811,Z1723,Z1723⟩,⟨(R u49 Z2544 49),Z6879,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,Z7644,Z3393,Z3393⟩⟩,⟨⟨(R u20 Z879 20),Z5188,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1896,(R Z6186 u82 82),Z1896,Z1896⟩,⟨(R u113 Z2738 113),Z7030,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R Z7731 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4384,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1274,Z5600,Z1274,Z1274⟩,⟨Z2218,(R (R Z6632 u40 40) u104 104),Z2218,Z2218⟩,⟨(R Z3013 u126 126),(R Z7287 u82 82),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4720 u62 62) u126 126),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1465,(R (R Z5742 u62 62) u126 126),Z1465,Z1465⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z6811 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u63 Z3233 63),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u74 Z704 74),Z4901,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1789,(R Z5845 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2597 49),Z6920,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3514,(R (R Z7668 u40 40) u104 104),Z3514,Z3514⟩⟩,⟨⟨(R u20 Z978 20),Z5460,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1931,(R Z6222 u82 82),Z1931,Z1931⟩,⟨(R u86 Z2789 86),(R Z7187 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3762,(R (R Z7753 u40 40) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R (R Z7780 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u86 Z1059 86),Z5511,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z1976 u104 104),Z6420,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2852 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4470,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1318,Z5641,Z1318,Z1318⟩,⟨Z2274,Z6702,Z2274,Z2274⟩,⟨Z3073,Z7329,Z3073,Z3073⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4812 u62 62) u126 126),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5770 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2492,Z6840,Z2492,Z2492⟩,⟨(R u127 Z3263 127),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1827,Z5984,Z1827,Z1827⟩,⟨(R u20 Z2666 20),(R Z6982 u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3614,(R Z7691 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R (R Z7819 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u88 Z1161 88),Z5543,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2089,Z6490,Z2089,Z2089⟩,⟨Z2912,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4551 u62 62) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,Z5705,Z1392,Z1392⟩,⟨Z2327,(R Z6752 u82 82),Z2327,Z2327⟩,⟨Z3106,(R (R Z7355 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4857,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R u88 Z1652 88),Z5792,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2531 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7626,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5165 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1860,(R Z6036 u82 82),Z1860,Z1860⟩,⟨Z2700,Z7012,Z2700,Z2700⟩,⟨Z3652,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4146,Z7836,(R u20 Z147 20)⟩,⟨Z1242,(R Z5569 u106 106),Z1242,Z1242⟩,⟨Z2144,Z6558,Z2144,Z2144⟩,⟨Z2969,(R (R (R Z7273 u40 40) u82 82) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4640,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u76 Z1426 76),Z5726,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2355,(R (R Z6772 u40 40) u104 104),Z2355,Z2355⟩,⟨Z3123,Z7389,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z659 79),(R Z4883 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1737,(R (R Z5816 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2548 49),(R Z6901 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,Z7648,Z3399,Z3399⟩⟩,⟨⟨Z960,(R (R Z5192 u62 62) u126 126),Z960,Z960⟩,⟨Z1905,(R Z6194 u82 82),Z1905,Z1905⟩,⟨(R u113 Z2745 113),Z7035,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,Z7739,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4400,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1285,(R (R Z5607 u62 62) u126 126),Z1285,Z1285⟩,⟨Z2238,(R (R Z6641 u40 40) u104 104),Z2238,Z2238⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z7291 u82 82),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4732 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R (R Z5749 u62 62) u126 126),Z1490,Z1490⟩,⟨Z2401,Z6817,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R (R Z7461 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z721 u94 94),Z5099,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1798,(R Z5850 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2622 113),Z6928,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3522,(R (R Z7672 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u20 Z985 20),(R (R Z5472 u62 62) u126 126),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1941,Z6248,Z1941,Z1941⟩,⟨(R Z2800 u126 126),(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3767,Z7757,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3810,Z7762,(R u1 Z12 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5487 u62 62) u126 126),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1956,(R (R Z6268 u40 40) u104 104),Z1956,Z1956⟩,⟨(R u63 Z2815 63),(R (R Z7216 u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4419 u62 62) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1290,Z5615,Z1290,Z1290⟩,⟨Z2244,(R (R Z6652 u40 40) u104 104),Z2244,Z2244⟩,⟨(R u127 Z3045 127),Z7299,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4761 u106 106),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1495 u94 94),(R Z5754 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6825,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5111,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z5869,Z1809,Z1809⟩,⟨(R u113 Z2634 113),(R Z6960 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,Z7677,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R (R Z7797 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5522,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2015,Z6454,Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7236 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z290 86),Z4518,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1364,Z5659,Z1364,Z1364⟩,⟨(R u76 Z2286 76),Z6721,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3091,Z7339,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4825 u62 62) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5777,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6845,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7596,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5147 u62 62) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1838,Z5998,Z1838,Z1838⟩,⟨Z2681,(R Z6989 u94 94),Z2681,Z2681⟩,⟨Z3619,(R Z7696 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R (R Z7824 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5550 u62 62) u126 126),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2128,(R Z6514 u94 94),Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R Z7255 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4572,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1398,Z5711,Z1398,Z1398⟩,⟨Z2339,(R Z6758 u82 82),Z2339,Z2339⟩,⟨Z3111,(R (R Z7363 u40 40) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z621 15),Z4864,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5800 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7635 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1868,Z6092,Z1868,Z1868⟩,⟨(R u49 Z2712 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3668,(R Z7722 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4320,Z7843,(R u76 Z176 76)⟩,⟨Z1262,Z5581,Z1262,Z1262⟩,⟨Z2189,(R (R Z6576 u40 40) u104 104),Z2189,Z2189⟩,⟨(R Z2988 u62 62),(R Z7278 u82 82),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4672 u62 62) u106 106) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u76 Z1436 76),(R Z5733 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2366,Z6778,Z2366,Z2366⟩,⟨(R u127 Z3162 127),Z7395,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z687,Z4890,Z687,Z687⟩,⟨Z1761,(R Z5838 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2569 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z7657,Z3489,Z3489⟩⟩,⟨⟨(R Z965 u84 84),(R Z5424 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1919,(R Z6204 u82 82),Z1919,Z1919⟩,⟨(R Z2774 u62 62),(R Z7178 u82 82),(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3739,Z7746,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,Z7766,(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),Z5503,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1967,Z6338,Z1967,Z1967⟩,⟨(R u127 Z2834 127),(R Z7222 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z4438,Z262,Z262⟩,⟨Z1297,Z5619,Z1297,Z1297⟩,⟨Z2250,Z6670,Z2250,Z2250⟩,⟨(R u127 Z3056 127),Z7304,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u74 Z502 74),Z4765,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1501,Z5758,Z1501,Z1501⟩,⟨Z2454,(R Z6831 u94 94),Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7487,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5120 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,Z5922,Z1815,Z1815⟩,⟨Z2647,(R (R Z6975 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3575,Z7682,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R (R Z7801 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z1129,Z5533,Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R (R Z6466 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z7243 u82 82) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z300,Z4537,Z300,Z300⟩,⟨Z1375,(R (R Z5671 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2295,Z6727,Z2295,Z2295⟩,⟨Z3095,(R Z7345 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4836,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1627 u24 24),Z5784,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5153,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1847,Z6006,Z1847,Z1847⟩,⟨Z2690,(R (R Z6994 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3635,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R (R Z7828 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5555,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2134 u106 106),(R Z6532 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R Z7262 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,(R (R Z4587 u62 62) u126 126),Z354,Z354⟩,⟨(R u20 Z1405 20),(R (R Z5716 u62 62) u126 126),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2345,(R Z6762 u82 82),Z2345,Z2345⟩,⟨Z3115,(R (R Z7377 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),(R Z4869 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5805,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6875,Z2541,Z2541⟩,⟨Z3378,(R Z7639 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5182 u62 62) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R Z6176 u82 82),Z1873,Z1873⟩,⟨(R u113 Z2731 113),Z7026,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,(R Z7727 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4368 u62 62) u126 126),Z7848,(R Z190 u84 84)⟩,⟨Z1268,Z5589,Z1268,Z1268⟩,⟨Z2212,Z6612,Z2212,Z2212⟩,⟨Z2995,(R Z7283 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4706 u62 62) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z5738,Z1452,Z1452⟩,⟨Z2389,Z6790,Z2389,Z2389⟩,⟨(R u127 Z3166 127),Z7417,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4898,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1770,(R (R (R Z5842 u62 62) u106 106) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R Z6916 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,Z7663,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z972 20),Z5454,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1924,(R Z6212 u82 82),Z1924,Z1924⟩,⟨(R (R Z2778 u22 22) u62 62),(R Z7183 u82 82),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩,⟨Z3759,(R (R Z7750 u40 40) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R (R Z7777 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u86 Z1053 86),(R (R Z5508 u62 62) u126 126),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1972 u104 104),(R Z6408 u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z7227 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z4460,Z275,Z275⟩,⟨Z1306,Z5630,Z1306,Z1306⟩,⟨Z2259,Z6686,Z2259,Z2259⟩,⟨(R u127 Z3063 127),(R Z7321 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4809,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1521 u22 22),(R (R Z5767 u62 62) u126 126),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2477,(R Z6836 u94 94),Z2477,Z2477⟩,⟨(R u127 Z3259 127),Z7572,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5134,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z5970,Z1821,Z1821⟩,⟨(R u20 Z2660 20),Z6979,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3602,(R Z7688 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3866,Z7813,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 Z1156 88),Z5538,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z6478,Z2029,Z2029⟩,⟨(R u88 Z2900 88),(R (R Z7247 u82 82) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4546,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,(R (R (R Z5692 u62 62) u106 106) u126 126),Z1388,Z1388⟩,⟨Z2318,(R Z6748 u82 82),Z2318,Z2318⟩,⟨Z3100,(R Z7350 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4849,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R Z1631 u24 24),(R Z5789 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2528 113),Z6859,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),Z7622,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5160,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1854,Z6026,Z1854,Z1854⟩,⟨(R Z2697 u84 84),Z6999,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3642,(R Z7711 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4046 u62 62) u126 126),(R (R Z7832 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1235,(R (R Z5565 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2139,(R (R Z6544 u40 40) u104 104),Z2139,Z2139⟩,⟨Z2961,(R Z7270 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4606,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1421,Z5722,Z1421,Z1421⟩,⟨Z2350,Z6767,Z2350,Z2350⟩,⟨Z3120,(R (R Z7381 u40 40) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z656 79),Z4874,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1733,Z5812,Z1733,Z1733⟩,⟨(R u49 Z2545 49),Z6880,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,(R (R Z7645 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5189 u62 62) u126 126),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1899,(R Z6188 u82 82),Z1899,Z1899⟩,⟨(R u113 Z2739 113),Z7031,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,(R (R Z7734 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4388,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1277,(R Z5601 u106 106),Z1277,Z1277⟩,⟨Z2229,(R (R Z6634 u40 40) u104 104),Z2229,Z2229⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z7288 u82 82),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4726 u62 62) u126 126),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1470,(R (R Z5746 u62 62) u126 126),Z1470,Z1470⟩,⟨(R Z2398 u126 126),Z6813,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u63 Z3234 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4902 u62 62) u126 126),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1791,(R (R (R Z5846 u62 62) u106 106) u126 126),Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6921 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3515,(R (R Z7669 u40 40) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z5463 u62 62) u126 126),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1932,(R Z6226 u82 82),Z1932,Z1932⟩,⟨(R u86 Z2792 86),(R Z7190 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3763,Z7754,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,(R (R Z7781 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1063,Z5512,Z1063,Z1063⟩,⟨Z1977,(R (R Z6424 u40 40) u104 104),Z1977,Z1977⟩,⟨Z2855,(R Z7232 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z285 86),Z4476,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u74 Z1324 74),Z5648,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R u76 Z2275 76),Z6706,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3082,(R Z7332 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4816,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5771 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u104 104),(R (R Z6841 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3264,(R Z7584 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),(R Z5141 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z5986 u94 94),Z1828,Z1828⟩,⟨(R u20 Z2667 20),(R Z6984 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3615,(R Z7692 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3881,(R (R Z7820 u40 40) u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 Z1162 88),(R Z5544 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,Z6492,Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z7251 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4552 u62 62) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,(R (R Z5706 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2328,(R (R Z6753 u82 82) u94 94),Z2328,Z2328⟩,⟨Z3107,Z7358,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4858 u62 62) u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1655 u94 94),Z5794,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7629,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5168,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1864,Z6056,Z1864,Z1864⟩,⟨(R u49 Z2701 49),Z7014,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3654,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4152,Z7837,(R u20 Z153 20)⟩,⟨Z1251,(R (R (R Z5571 u62 62) u106 106) u126 126),Z1251,Z1251⟩,⟨Z2147,Z6564,Z2147,Z2147⟩,⟨Z2979,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u88 Z382 88),Z4642,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1427,Z5728,Z1427,Z1427⟩,⟨Z2357,Z6774,Z2357,Z2357⟩,⟨Z3124,Z7391,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R Z4884 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1750,(R Z5818 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2549 49),(R Z6905 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7649,Z3452,Z3452⟩⟩,⟨⟨Z961,Z5420,Z961,Z961⟩,⟨Z1906,(R Z6196 u82 82),Z1906,Z1906⟩,⟨Z2750,(R Z7173 u82 82),Z2750,Z2750⟩,⟨Z3726,Z7740,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4404,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,Z5608,Z1286,Z1286⟩,⟨Z2240,(R (R Z6642 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3018,(R Z7292 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4753,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z5750,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6818 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7468 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z5100,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R (R (R Z5851 u62 62) u106 106) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2623 113),Z6929,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3524,Z7673,Z3524,Z3524⟩⟩,⟨⟨(R u20 Z986 20),(R Z5474 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1942,(R Z6252 u94 94),Z1942,Z1942⟩,⟨Z2806,(R Z7197 u82 82),Z2806,Z2806⟩,⟨Z3769,Z7758,Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32220 ok32220)
