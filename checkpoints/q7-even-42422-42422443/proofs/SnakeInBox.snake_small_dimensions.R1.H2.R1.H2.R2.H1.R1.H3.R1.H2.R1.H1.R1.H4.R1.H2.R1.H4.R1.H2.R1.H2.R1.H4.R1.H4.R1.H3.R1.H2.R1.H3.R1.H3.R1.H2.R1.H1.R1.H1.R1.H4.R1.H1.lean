import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 118759872987174) (lf 57349)) (node (lf 1319057) (lf 6641530507245635469328) (lf 1319057) (lf 1319057)) (node (lf 112713566560397) (lf 8855247898978539700270) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 1004423674591936554) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740152582155) (lf 3211625) (lf 118759872987192) (lf 24740152582155)) (node (lf 133602945179827) (lf 7527172381168909221904) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 7896125296833490157620) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852433461) (lf 1098959680723648520) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013756563) (lf 864776894858919964) (lf 120958896373852) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 8264961085922410414108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 9150593969139103825978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102023849557459036) (lf 9395552268) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 51129237020685) (lf 927848737836482614) (lf 16375513192) (lf 51129237020685)) (node (lf 127008023060679) (lf 918833285130780716) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1080976068271833164) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 1098959680723795988) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1062968266563715110) (lf 1597587)) (node (lf 10847144907794593103878) (lf 900799095143497744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197556239) (lf 9150449847353957941294) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960527) (lf 13154902084) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479126669) (lf 3178869) (lf 990902974870536248) (lf 112710479126669)) (node (lf 1387172460663054386) (lf 1080943082922999824) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 119311441649815) (lf 8855401024664405458996) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 120952453529608) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 102259078152236) (lf 129755526299716) (lf 12147925139)) (node (lf 516151) (lf 8855301932278463594524) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 8265069192104676802624) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 972854491232010252) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 927848738507571264) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333745221) (lf 900822184887795756) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 9150666037728258162766) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 81370840236052) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 11409358890) (lf 1543577607)) (node (lf 1053944579064422538) (lf 6715425569931664982032) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438020456222141603906) (lf 9150593962542034059310) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186217) (lf 852063) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3441021) (lf 134148204068920) (lf 9731956871)) (node (lf 30239992635415) (lf 900805692213264412) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 900819986669961270) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 1098986069003108360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159251) (lf 131948911886371) (lf 115462009143366) (lf 12282159251)) (node (lf 581699) (lf 927827290783072284) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 7600977402648716738632) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 107761535320076) (lf 1056881) (lf 1056881))) (node (node (lf 221207) (lf 927853686511222860) (lf 221207) (lf 221207)) (node (lf 99740291233317385855918146) (lf 918844280247222316) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66527500738633) (lf 9150666047623862812768) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326251) (lf 9002893894868871446548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885787659) (lf 3244381) (lf 882803390479368242) (lf 2885787659)) (node (lf 1974447) (lf 8855256889685120040976) (lf 1974447) (lf 1974447)) (node (lf 64327403610195) (lf 864790090139303988) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 103363488350216) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784712) (lf 878307490117713936) (lf 945866985039347786) (lf 1224996691971784712)) (node (lf 1405189058732695604) (lf 9150368772665060474908) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1117015867454570696) (lf 8265006138411358617658) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007731) (lf 1099008059235991560) (lf 1007731) (lf 1007731))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 9002983996548232970314) (lf 6107144219)) (node (lf 125907840344261) (lf 9150666010240467468316) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 8043744296414825070664) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 129751768203276) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 123151745450051) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 117653516222508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 14966489108) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 9003001981259928535060) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 13153894438) (lf 548869)) (node (lf 15101075617) (lf 7379400270195359711248) (lf 15101075617) (lf 15101075617)) (node (lf 130306960629957) (lf 7379535394676855488558) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1099000916571226162) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740957921293) (lf 3195245) (lf 134153036005432) (lf 24740957921293)) (node (lf 133603213631667) (lf 8265042144118633463824) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726246480931749908) (lf 927840484922605620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136355885498596) (lf 103365501861896) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220629) (lf 107212853379100) (lf 134153036005480) (lf 1220629)) (node (lf 106115557187765) (lf 837755298235498524) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321755) (lf 7896107289032050409536) (lf 6510321755) (lf 6510321755)) (node (lf 1711434936395595868) (lf 1062926485121449996) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10478164982626875817996) (lf 1008913531129298998) (lf 8707854110164899299410) (lf 10478164982626875817996)) (node (lf 8486466157489772093634) (lf 1008905279020367916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 8265123241897275113548) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7231925398996240449556) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 103365501976618) (lf 1409359877)) (node (lf 25841543503883) (lf 1008885487811002384) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532717255) (lf 8855337970971087274030) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 1099000917779185732) (lf 16175194347) (lf 16175194347))) (node (node (lf 918813498284261508) (lf 3375481) (lf 852024) (lf 918813498284261508)) (node (lf 134702859460787) (lf 9150548910053085855760) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061571270) (lf 9150566944242804670516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 1540104) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 109955995164716) (lf 945863680867319876) (lf 12147925125)) (node (lf 1564855) (lf 900805693018800156) (lf 1564855) (lf 1564855)) (node (lf 6241820701) (lf 1008911876090396736) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 1098955282677432332) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 1008913531800387648) (lf 121508719730829) (lf 121508719730829)) (node (lf 12101532535098123534344) (lf 1008908577555300396) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986815079) (lf 1008926169741606996) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 12617678868) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 882803388063350834) (lf 13355835527)) (node (lf 1351139264859291660) (lf 7527082309176361648144) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102158438020456222074355730) (lf 819754093865517108) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723052) (lf 15839518828) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 3359103) (lf 13154877508) (lf 13892706443)) (node (lf 135801968418967) (lf 963856087935975452) (lf 135801968418967) (lf 135801968418967)) (node (lf 103972048137830297584173128) (lf 918834385179476022) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643491687329514818043960) (lf 14093533192) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563860629) (lf 878301994572759086) (lf 129755660517446) (lf 14563860629)) (node (lf 1630403) (lf 963856087936303132) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 8265060189303468556360) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 882782499758440460) (lf 8658034785) (lf 8658034785))) (node (node (lf 516111) (lf 1008918479804039244) (lf 516111) (lf 516111)) (node (lf 99740291233317385788735498) (lf 981894675969933356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004680) (lf 778248) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506477) (lf 115458653700116) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3408225) (lf 891810589734125618) (lf 9597722763)) (node (lf 1581201) (lf 8264979093723850162192) (lf 1581201) (lf 1581201)) (node (lf 51132995624981) (lf 8855301945472603127860) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 945832893064773640) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 14497054808) (lf 1543675923)) (node (lf 11584834533905444192282) (lf 7527082315773431414812) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 104575551798932480008470554) (lf 8855337977568157040698) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255332411) (lf 7231790286609372577804) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361555) (lf 900818886352863267) (lf 120960372670546) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 900815587817930796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564941984) (lf 8265123239698251857992) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 8707836057283482812428) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 42336231399437) (lf 1008923970718318636) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 12616982566) (lf 16846250187) (lf 16846250187)) (node (lf 3178809) (lf 103365501861926) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1098986069003108390) (lf 1106053)) (node (lf 1482885) (lf 8264843985735028801552) (lf 1482885) (lf 1482885)) (node (lf 1062970472097464516) (lf 8043618181331607306286) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957302051020) (lf 1540191) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 42334217805837) (lf 3285391) (lf 972885277557686328) (lf 42334217805837)) (node (lf 1089971177462849682) (lf 8265060158517142978576) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 103367511432038939215151174) (lf 9150512901047276126260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706416615604) (lf 103366038798344) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801187861) (lf 1008913529384468508) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 864795044787683484) (lf 9150422815860589019164) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 51133398294557) (lf 9150485886046581620800) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 97865930522636) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186389) (lf 927848738104918074) (lf 9003002018643323879512) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 900819985864507436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 981897974504915022) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 801722104512135188) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 12617859114) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 6862972500923845558288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998050958) (lf 927837186387722286) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 14094426194) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3473785) (lf 990907372917112888) (lf 1171471)) (node (lf 12685058197) (lf 8855446040869469945872) (lf 12685058197) (lf 12685058197)) (node (lf 9076798001593970114710) (lf 7379535399074901999670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 12617318408) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 5637505059) (lf 8707836088069808390212) (lf 3691175955)) (node (lf 1441222253865320504) (lf 9150485866255372320796) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 123709890977949) (lf 8855401031261475225664) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 945859285236727820) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 109964249694280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118760746303684) (lf 918839882200645676) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986798631) (lf 1117015860944044116) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 1098981673104474132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133315338245) (lf 3490135) (lf 882808893003563058) (lf 40133315338245)) (node (lf 11142328850567594852366) (lf 8264952072126085890064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 7527109350565335220276) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952557) (lf 16376389748) (lf 17248952557) (lf 17248952557))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 107764756840516) (lf 7600842263877932630150)) (node (lf 135252682399894) (lf 1116978477548273692) (lf 135252682399894) (lf 135252682399894)) (node (lf 15101272279) (lf 1080963973643927606) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283609) (lf 15838576648) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 118757994446996) (lf 918841538044854318) (lf 972886378143219782) (lf 118757994446996)) (node (lf 46734412161093) (lf 1116978477548601372) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 8043708267617806041160) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 891789699013197836) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 963883583041880142) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 112155823800364) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255283307) (lf 1004384090159480844) (lf 8255283307) (lf 8255283307)) (node (lf 3457327) (lf 134150351650836) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11476787339) (lf 3514795) (lf 134152364916786) (lf 11476787339)) (node (lf 131954281660560) (lf 7527136352371890192400) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076869) (lf 900818887158333492) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 801722100888010760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 1008913528579162128) (lf 16376103028) (lf 5570256915)) (node (lf 103916399648939) (lf 8043591149838238384156) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 927843783457488954) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 666609717644263436) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 107214463991860) (lf 120960775323736) (lf 12550627475)) (node (lf 47834058006599) (lf 963865983540641836) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 9150593976835685220424) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 9003001976861882023948) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468997) (lf 1080983764853276716) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 122610311200806) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 12616925222) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 852006) (lf 1138823)) (node (lf 30239724199943) (lf 810727101253910544) (lf 30239724199943) (lf 30239724199943)) (node (lf 8707854107422429315212) (lf 7379562416274619760686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211051) (lf 129755191410796) (lf 7584211051) (lf 7584211051))) (node (node (lf 112709673787531) (lf 3457393) (lf 1098986069003108408) (lf 112709673787531)) (node (lf 31339638579221) (lf 9150512881256066826256) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 1080962874132299828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 97863514603528) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 95662008287276) (lf 115461874925636) (lf 10182981059645083369476)) (node (lf 103916332548252) (lf 864776895999770652) (lf 103916332548252) (lf 103916332548252)) (node (lf 53332555767885) (lf 8265060184905422045248) (lf 53332555767885) (lf 53332555767885)) (node (lf 974959) (lf 103363488710668) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 9003074078436385194076) (lf 88521223348365)) (node (lf 40136939708425) (lf 1008906378532012076) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8855401038958056620110) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 882786895388934164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1220741) (lf 3539279) (lf 107763548586026) (lf 1220741)) (node (lf 102266259726474) (lf 7895990169053459496976) (lf 102266259726474) (lf 102266259726474)) (node (lf 50033618231379) (lf 1008901980485746734) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 14765514844) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3219847) (lf 120953259130936) (lf 5301739535)) (node (lf 1098981675319574676) (lf 810733698323677212) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426882133) (lf 8265006136212335362102) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440295481) (lf 13153894408) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237139) (lf 119852807774252) (lf 1062957271447568452) (lf 1237139)) (node (lf 17248559293) (lf 8043699236229295472668) (lf 17248559293) (lf 17248559293)) (node (lf 1008927827197264028) (lf 9150566950839874437184) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958079) (lf 1062952875548573708) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 1080973869248479267) (lf 270359) (lf 270359)) (node (lf 14497161412) (lf 981890277923356716) (lf 14497161412) (lf 14497161412)) (node (lf 135255904018630) (lf 9150593984532266614870) (lf 135255904018630) (lf 135255904018630)) (node (lf 3162411) (lf 7969876226739257507860) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188989884648439812) (lf 3359067) (lf 1062952878098710578) (lf 1188989884648439812)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970752647314) (lf 9150422829054728552500) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679219) (lf 666609712007053320) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 13086916643) (lf 972886383780364358) (lf 10035172900632860393480)) (node (lf 66524816023605) (lf 7527055294175667142684) (lf 66524816023605) (lf 66524816023605)) (node (lf 136904298930377) (lf 9150666024534118629430) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708437720) (lf 1062968266563715080) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269787) (lf 963877534318641198) (lf 13556842570) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 9150548916650155622428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106390194929471084095537184) (lf 981894675970031688) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 115458116829196) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 1117005970372755534) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 1080976068271767596) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266891) (lf 1062972117002059788) (lf 8255266891) (lf 8255266891)) (node (lf 3195187) (lf 9002956945263654748180) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13624500363) (lf 3228003) (lf 107764756545592) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 8043645186436697161744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 8855337974269622157364) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 9932275720) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013707411) (lf 107212853051420) (lf 990910677894529112) (lf 12013707411)) (node (lf 138001394393259) (lf 7084369465202851627036) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 1116994970223018042) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255348845) (lf 76969572352012) (lf 8255348845) (lf 8255348845))) (node (node (lf 14698373275) (lf 1008913530995081268) (lf 14764802140) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 1116988373152940076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 9150512914241415659596) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 801722100888158228) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 1117015865977405536) (lf 1319069) (lf 1319069)) (node (lf 12249124504285601153036) (lf 7084360467899201519662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194637) (lf 1004410480452206634) (lf 7584194637) (lf 7584194637)) (node (lf 3350935) (lf 134148203675686) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 120958896275494) (lf 90117)) (node (lf 1581217) (lf 6715317483540607893520) (lf 1581217) (lf 1581217)) (node (lf 130306960629963) (lf 9150395804158429397038) (lf 130306960629963) (lf 130306960629963)) (node (lf 7315497005) (lf 1099000916034355242) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957888523) (lf 3309929) (lf 120958896275512) (lf 24740957888523)) (node (lf 102816485367955) (lf 7600959357463881646096) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 8265060178308352278580) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 12616777736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161240211) (lf 878307490923020316) (lf 1062970470955843676) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 8855256896282189807644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 7527172407557188288576) (lf 1810525) (lf 1810525)) (node (lf 1711438235333197932) (lf 972854491231862796) (lf 1711438235333197932) (lf 1711438235333197932))) (node (node (lf 10477894764999764770828) (lf 107214598209590) (lf 134156257230956) (lf 10477894764999764770828)) (node (lf 118210990497927) (lf 927840484519739436) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1117004865827668044) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 6567806583544469602324) (lf 3326221) (lf 3326221)))) (node (node (node (lf 873778601320824964) (lf 3195211) (lf 1098999263142838310) (lf 873778601320824964)) (node (lf 10847144912192639614982) (lf 79170474704912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322848423038629232654) (lf 7527172397661583638574) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927759) (lf 13154115652) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479093893) (lf 3195253) (lf 1062960569982206008) (lf 112710479093893)) (node (lf 1387172460461703188) (lf 1116971880478834704) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135804116164807) (lf 9150548929844295155764) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 134148203675656) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626131) (lf 107214866432044) (lf 134153572876356) (lf 99516339626131)) (node (lf 516143) (lf 9150449837458353291292) (lf 516143) (lf 516143)) (node (lf 6510321693) (lf 9150512907644345892928) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 990868890009927692) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 107215269298240) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166948361) (lf 918836583665713196) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 981902372551442516) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 1062930883168108564) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 134151828045866) (lf 2617319431)) (node (lf 59926403964941) (lf 6862999522521609830416) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 9150666020136072118318) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 1826920) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3473789) (lf 1099008059235991608) (lf 11745239183)) (node (lf 65424633258023) (lf 918820090991181852) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769429) (lf 8265042165009354391606) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943320) (lf 13288128520) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642899) (lf 131948912074796) (lf 118760544075846) (lf 14429642899)) (node (lf 614467) (lf 7896134290838605381660) (lf 614467) (lf 614467)) (node (lf 794719) (lf 918844280784126024) (lf 794719) (lf 794719)) (node (lf 1056865) (lf 7748515293456293724172) (lf 1056865) (lf 1056865))) (node (node (lf 221199) (lf 112163272949836) (lf 221199) (lf 221199)) (node (lf 99739700883462732043010058) (lf 927851479636181036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 12819333128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 108861583835156) (lf 3375405) (lf 3375405)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 8707746006181656166450) (lf 5033271307)) (node (lf 12953444497) (lf 9150404794865009737744) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369429) (lf 7896071253637961613364) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 882782497342062600) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971768328) (lf 900827137522073616) (lf 990902981313134666) (lf 1224996691971768328)) (node (lf 1531963) (lf 6715425576528734748700) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9150449853951027707962) (lf 1794139) (lf 1794139)) (node (lf 1007723) (lf 666609713215078412) (lf 1007723) (lf 1007723))) (node (node (lf 3959644179) (lf 878301994975412276) (lf 8707854105766852788298) (lf 3959644179)) (node (lf 112713432342661) (lf 810743593928343596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 8265105225299742343240) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 123158389325908) (lf 1564823) (lf 1564823)) (node (lf 1679437) (lf 123151745450028) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1004423673115541524) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 1062930883168501780) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 945863679390810150) (lf 90119)) (node (lf 319523) (lf 7526974222785304559632) (lf 319523) (lf 319523)) (node (lf 121509793800333) (lf 7527109347266800336942) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 12819333176) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42333143965709) (lf 3244397) (lf 909834881834975288) (lf 42333143965709)) (node (lf 133603213598867) (lf 8855337954478412857360) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400518164) (lf 8043708256622689763380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117027414004498612) (lf 11408850952) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29139004465171) (lf 963877533110681628) (lf 1099008064067895404) (lf 29139004465171)) (node (lf 106115557187741) (lf 7896044218846057807900) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555816989) (lf 8043681241621995257920) (lf 53332555816989) (lf 53332555816989)) (node (lf 1711438234930479196) (lf 1098955282677284876) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 10478164980977407000588) (lf 878307492936286266) (lf 9003002015344788996178) (lf 10478164980977407000588)) (node (lf 7896134315035445444742) (lf 1080962874132037676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1089999768121016514) (lf 8855446073854818779212) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490065) (lf 97866467393556) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 882798990016839722) (lf 4630585349)) (node (lf 32438747488267) (lf 1080943082922672144) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813078204559) (lf 9150485876150976970798) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 13288333382) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095555379338) (lf 3408249) (lf 15838576696) (lf 918820095555379338)) (node (lf 12148170901) (lf 8265123208911926280208) (lf 12148170901) (lf 12148170901)) (node (lf 8191327264458147414166) (lf 8855446060660679245876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 115461338054664) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 109964249595948) (lf 9002956971651933814852) (lf 99516339626117)) (node (lf 1564847) (lf 8043681221830785957916) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 1080969471202066496) (lf 6241755165) (lf 6241755165)) (node (lf 2056431) (lf 882808890453426188) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 1080971125838446656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12101532535098123517960) (lf 1080966172666970156) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274567) (lf 1080983764853276756) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 945859285773598740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 11945836594) (lf 13355901063)) (node (lf 164933992292364) (lf 7600869285471334072336) (lf 164933992292364) (lf 164933992292364)) (node (lf 133605361377491) (lf 8264961099116549947444) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200723048) (lf 16375513151) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3383707) (lf 945863686504464452) (lf 11745222791)) (node (lf 104465887019158) (lf 981870486713892892) (lf 104465887019158) (lf 104465887019158)) (node (lf 12691792317210438565960) (lf 8265060179407863906358) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113643749955258445145505848) (lf 14496235528) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563942549) (lf 878304193596047406) (lf 134153707094086) (lf 14563942549)) (node (lf 1663171) (lf 981870486714220572) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 8855355999663247949896) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 8707745985290935238668) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 1080976073842098252) (lf 778255) (lf 778255)) (node (lf 120410416455883) (lf 1008916274136809516) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044872) (lf 1826824) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359023) (lf 120956211920916) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403029131) (lf 3440993) (lf 120958225186866) (lf 10403029131)) (node (lf 1974465) (lf 8855274904083629555728) (lf 1974465) (lf 1974465)) (node (lf 64327135158341) (lf 9150449850652492824628) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 972854491231649800) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812111379) (lf 981891930814890000) (lf 14765490268) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 7600869292068403839004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 9150485882748046737466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 7305577262904345001996) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 918833285130780707) (lf 14093713490) (lf 10537361547)) (node (lf 1026930679425286276) (lf 918829986595848236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564909216) (lf 8855419050058031251528) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293443) (lf 9002983962463372509196) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 1008923977362178134) (lf 1318945) (lf 1318945)) (node (lf 59929625469003) (lf 1080981565829988396) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 1564710) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 97860293378086) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 13288128550) (lf 1138821)) (node (lf 1876149) (lf 8855139796094808195088) (lf 1876149) (lf 1876149)) (node (lf 990904631520952460) (lf 8264979110216524578862) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307833233612) (lf 1827004) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 81000834017446539126980612) (lf 3375473) (lf 990899676335603768) (lf 81000834017446539126980612)) (node (lf 1089973376486105234) (lf 8043708236831480463376) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 103367511432038939215151126) (lf 963869282075836468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136355885383860) (lf 882803388063301640) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10182836931262867980292) (lf 1080971123422527516) (lf 111063828348996) (lf 10182836931262867980292)) (node (lf 105565801365684) (lf 7379562406379015110684) (lf 105565801365684) (lf 105565801365684)) (node (lf 6241869901) (lf 7600977398250670227520) (lf 6241869901) (lf 6241869901)) (node (lf 1056863) (lf 8117369110137863028748) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 107214866645050) (lf 1062968266563846232) (lf 121506572230805)) (node (lf 1646665) (lf 918834384642424876) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1008919572671791182) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 8707664924895688933396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 990895283523780650) (lf 10000375941)) (node (lf 102816082649227) (lf 7084333429808762830864) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 9150512897748741242926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 14093639762) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973579) (lf 3506553) (lf 1062964968028782648) (lf 1140973579)) (node (lf 16443220149) (lf 9150593946049359642640) (lf 16443220149) (lf 16443220149)) (node (lf 1777753) (lf 7379562420672666271798) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 129754989428744) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 5637693484) (lf 9002983993249698086980) (lf 5838659603)) (node (lf 11806492703664705568800) (lf 7600977378459460927516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 121510733389981) (lf 9150548936441364922432) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 972880883000999948) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 963880284506996808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490503876) (lf 927847081589604396) (lf 13490503876) (lf 13490503876)) (node (lf 6912794663) (lf 1117024657037197396) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188959098322862084) (lf 3178841) (lf 12617924658) (lf 1188959098322862084)) (node (lf 11142328850567594819598) (lf 8855247882485865283600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 837768492375031860) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663541484) (lf 1004423677276291154) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187857) (lf 3506559) (lf 1062957276816310340) (lf 1187857)) (node (lf 35737953558581) (lf 6862972507520915324956) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 1116992771199762486) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315284696) (lf 16375513096) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14496743572) (lf 927848737299611694) (lf 9003002008747719229510) (lf 14496743572)) (node (lf 55531042086981) (lf 8043744272225569259548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 8855365006862502707272) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 111060070252556) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 981897981551394894) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 963882476215304236) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 9396019212) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 7969939277134040809492) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624270987) (lf 3539297) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 1466419) (lf 7600923328666862616592) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 7896107282434980642868) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 81367618715656) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 990907379359645778) (lf 5570453523)) (node (lf 103916399648923) (lf 8264952078723155656732) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 981886979388637242) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 8707529812508821061644) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 963877534721294388) (lf 14496366680) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 981880382318559276) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942115) (lf 9150666034429723279432) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 1062926485121990668) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 51132458639373) (lf 1080987063388209196) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194667) (lf 134155384815654) (lf 7584194667) (lf 7584194667)) (node (lf 3391803) (lf 458790) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 15838576678) (lf 1204359)) (node (lf 56628540203047) (lf 819734300642869264) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097415308) (lf 7527136368864564609070) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211047) (lf 129757338894444) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479093899) (lf 3482023) (lf 13288128568) (lf 112710479093899)) (node (lf 64325255864371) (lf 963849490866536464) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 1116991671688134708) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 1062947375842476040) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 98959536521251) (lf 118760409858116) (lf 83418980840616371454885892)) (node (lf 105565801316508) (lf 7896071240443822080028) (lf 105565801316508) (lf 105565801316508)) (node (lf 6510321749) (lf 8855355995265201438784) (lf 6510321749) (lf 6510321749)) (node (lf 909407) (lf 882782497342423052) (lf 909407) (lf 909407))) (node (node (lf 103914654638229) (lf 1116999922454822970) (lf 1099008059235991656) (lf 103914654638229)) (node (lf 57730333745223) (lf 1080963973643681836) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 8265123242996786741326) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 9932570644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 9002893906963499352106) (lf 13221666949)) (node (lf 128655344124075) (lf 8264925050528321617936) (lf 128655344124075) (lf 128655344124075)) (node (lf 63227757764691) (lf 1080959575597416494) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 14764728412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3375485) (lf 1062970465587003448) (lf 3154239495)) (node (lf 1499191) (lf 819740897712635932) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8855301946572114755638) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 945863679390810120) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237127) (lf 119859854393388) (lf 1098986069003403332) (lf 1237127)) (node (lf 1153027620231151776) (lf 8265060165114212745244) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123160135155868) (lf 8855446067257749012544) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445859000902036996286) (lf 1098981672567603212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 1080973869248479299) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 1008911876090232876) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 9150666042126304673878) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 8117450179329202356244) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188989885118226438) (lf 3391835) (lf 1098981675117740082) (lf 1188989885118226438)) (node (lf 1071961176664260750) (lf 819734302656217104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 7379562419573154644020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 76968364179464) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035172900632860393480) (lf 79169333854224) (lf 108864268468294) (lf 10035172900632860393480)) (node (lf 1405158271937331252) (lf 783712102706954268) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272265) (lf 7379562422871689527354) (lf 15101272265) (lf 15101272265)) (node (lf 140754200477912) (lf 1098997064119549960) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1946378259) (lf 981891932828155950) (lf 129755928952906) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 8265123215508996046876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695200) (lf 1008916274136907848) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952513) (lf 118756651761676) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 117660831105108) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 1117004865827602476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 1099000914021089292) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 8117540251321749930004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7453250302387237781643) (lf 3309923) (lf 111063291478072) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 8265006115321614434320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 9150485879449511854132) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131093) (lf 945837291111350280) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 118759873118296) (lf 14161191059)) (node (lf 102816351084699) (lf 7379517370382741323804) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 8265123232001670463546) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255283293) (lf 103363488563212) (lf 8255283293) (lf 8255283293))) (node (node (lf 8043618171440365453450) (lf 878304194132918326) (lf 129757136912476) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 819754091852234796) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 963882476215369804) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 882786895388786708) (lf 3326217) (lf 3326217))) (node (node (lf 10805813393) (lf 1117024662070427760) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601103884) (lf 7379508373079091216430) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584194605) (lf 1004411579963850794) (lf 7584194605) (lf 7584194605)) (node (lf 3375425) (lf 107764756545574) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 129754989428774) (lf 155653)) (node (lf 1843361) (lf 6862891436130552741904) (lf 1843361) (lf 1843361)) (node (lf 121509793849485) (lf 819750795330633774) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016382146554406048989228) (lf 105015978377266) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944059559941) (lf 3342697) (lf 12617318456) (lf 15944059559941)) (node (lf 133603213615283) (lf 900799095949033488) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 8855355988668131672116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 311304) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 1098999267974873180) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 7379535384781250838556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817045) (lf 7600959383852160712768) (lf 53332555817045) (lf 53332555817045)) (node (lf 1711438235333197916) (lf 990868890009780236) (lf 1711438235333197916) (lf 1711438235333197916))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 8117540285406610391122) (lf 85837127537679366701088780)) (node (lf 127007083520135) (lf 98961684070444) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990891) (lf 8265105227498765598796) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 93468420816916) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3244363) (lf 134148204068902) (lf 1089541)) (node (lf 1400875) (lf 963849490866208784) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 900815588623450158) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 14966882372) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3309941) (lf 14496235576) (lf 702640716170477700)) (node (lf 12685058227) (lf 8265105194513416765456) (lf 12685058227) (lf 12685058227)) (node (lf 135804116164759) (lf 8265123228703135580212) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130791) (lf 107764756545544) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 105557613084716) (lf 7969939303522319876164) (lf 10537312389)) (node (lf 1581247) (lf 7527172387765978988572) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 963875879145603136) (lf 6241820749) (lf 6241820749)) (node (lf 2105567) (lf 76972793724940) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 963877535526600768) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259970569) (lf 102260219002924) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876165) (lf 1008923970718318676) (lf 1876165) (lf 1876165)) (node (lf 3408159) (lf 1098959680723943444) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 9003001993354556440618) (lf 4764803079)) (node (lf 164929764409356) (lf 7084360451406527102992) (lf 164929764409356) (lf 164929764409356)) (node (lf 102158438002440724053245970) (lf 7084369478396991160372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242088) (lf 15838576703) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3506557) (lf 891820490975920196) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 927827290380140572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 8855337975369133785142) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950943288) (lf 972886377069330440) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 136347495456812) (lf 120959567364166) (lf 12282159239)) (node (lf 680003) (lf 8043708243428550230044) (lf 680003) (lf 680003)) (node (lf 778331) (lf 7896125307828606435400) (lf 778331) (lf 778331)) (node (lf 1056833) (lf 7969876222341210996748) (lf 1056833) (lf 1056833))) (node (node (lf 188431) (lf 963882483530252364) (lf 188431) (lf 188431)) (node (lf 99740291179273090748661770) (lf 109956800512044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044900) (lf 122608834625544) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391789) (lf 891794097059708948) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2885902347) (lf 3318163) (lf 9002893911361545863218) (lf 2885902347)) (node (lf 16174817455) (lf 7379535378184181071888) (lf 16174817455) (lf 16174817455)) (node (lf 51132995625029) (lf 8043645206227906461748) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 891789696731021320) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 927848735286345744) (lf 1062960575351193674) (lf 9731956877)) (node (lf 32439015923739) (lf 7084360458003596869660) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 7527172404258653405242) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007707) (lf 6567707499954620760076) (lf 1007707) (lf 1007707))) (node (node (lf 6107127827) (lf 864790088797028387) (lf 9003002010946742485066) (lf 6107127827)) (node (lf 1026932878649893058) (lf 819750793317302316) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1013431976714764448) (lf 8855401035659521736776) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195139) (lf 9002956940865608237068) (lf 3195139) (lf 3195139))) (node (node (lf 1826967) (lf 131954482479188) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 131948912214060) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1062972117538930708) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 1098959680724336660) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 107759119400998) (lf 155655)) (node (lf 352291) (lf 702640712344371216) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 7600896323561772761134) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957302051044) (lf 778296) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42334217707533) (lf 3309933) (lf 13153894456) (lf 42334217707533)) (node (lf 837769598330101906) (lf 9150485859658302554128) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1761367) (lf 8265069185507607035956) (lf 1761367) (lf 1761367)) (node (lf 136355885498548) (lf 1098971775351734280) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 46731190509587) (lf 1008892084880695324) (lf 7453376426261984362564) (lf 46731190509587)) (node (lf 103916399665309) (lf 8264979100320919928860) (lf 103916399665309) (lf 103916399665309)) (node (lf 51133398294605) (lf 8265042170506912530496) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056891) (lf 846774595876175884) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875768844) (lf 900827140340645946) (lf 1098993765584797778) (lf 10478164982626875768844)) (node (lf 8486430125394151096454) (lf 1116991671687872556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 9150593979034708475980) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 7748434233061047418900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 11408965674) (lf 1409392645)) (node (lf 58827831894059) (lf 1116971880478507024) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 918829987132964910) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 13556768842) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095354028164) (lf 3424633) (lf 16375513144) (lf 918820095354028164)) (node (lf 16443154611) (lf 8855419019271705673744) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061571222) (lf 9150593965840568942644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 118759872987144) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 112155286855724) (lf 8117540277710028996676) (lf 810733704834072708)) (node (lf 1581121) (lf 8265042150715703230492) (lf 1581121) (lf 1581121)) (node (lf 105180088500219139439820828) (lf 1116998268757901376) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056415) (lf 909830488217698316) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 1116999922857476160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502125765) (lf 1116994970222805036) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1117012562409111636) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 972880883537870868) (lf 3162407) (lf 3162407)))) (node (node (node (lf 108861718642823) (lf 3424599) (lf 990889780730855474) (lf 108861718642823)) (node (lf 1433647) (lf 810727103401459728) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 8855256909476329340980) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200706664) (lf 16376127604) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706439) (lf 3408255) (lf 972885284268736580) (lf 13892706439)) (node (lf 135252682399922) (lf 1008892084880769052) (lf 135252682399922) (lf 135252682399922)) (node (lf 12691900407449987481672) (lf 8855364996966898057270) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 113643749955257345633878072) (lf 14764703752) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10738647188) (lf 878307492130979886) (lf 8117513257211776352326) (lf 10738647188)) (node (lf 1728707) (lf 1008892084881096732) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 9150503904843137646664) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 9002893890470824935436) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 1117004870861127756) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 1080973869248479276) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860028488) (lf 122610311200776) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408175) (lf 9932963860) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11476770955) (lf 3473761) (lf 11946229810) (lf 11476770955)) (node (lf 1974417) (lf 9150422809263519252496) (lf 1974417) (lf 1974417)) (node (lf 46734814781461) (lf 7527172400960118521908) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 76972793364488) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 1008885487810928656) (lf 1540200) (lf 3422724115)) (node (lf 11585104751532957843482) (lf 810733700471226396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 918836584202731578) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 81373255860236) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 918833285130903604) (lf 129756465823826) (lf 12550643867)) (node (lf 1026932878448541828) (lf 927837185984806956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 9150566955237920948296) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 990868890815528972) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 1080981571400237142) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 1117010363385823276) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 778278) (lf 15772246187) (lf 15772246187)) (node (lf 3309881) (lf 103366038798374) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 14496235558) (lf 1204357)) (node (lf 1876101) (lf 9150287701274697891856) (lf 1876101) (lf 1876101)) (node (lf 1062962225558880396) (lf 8855274920576303972398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957302001868) (lf 122610311987292) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 81000834017453136196747268) (lf 3408241) (lf 107759119401016) (lf 81000834017453136196747268)) (node (lf 1089973376620322962) (lf 8265069165716397735952) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215052822) (lf 981883680853753908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 891810587452260360) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 8117477227315245695044) (lf 10182981046450943836164)) (node (lf 864795044787683484) (lf 7527136358968959959068) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 51133398229021) (lf 918839882737614912) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007735) (lf 801717706465624076) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 963877535123947578) (lf 1098997064119681112) (lf 103914386186381)) (node (lf 48933166964805) (lf 927841584031383596) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1080977167783460942) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 9002812830075578630164) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3457359) (lf 103365502369834) (lf 1155205)) (node (lf 129205167055019) (lf 7379481334988652527632) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 963865983540953134) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 14966997074) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973575) (lf 3539321) (lf 1098993765584617528) (lf 1140973575)) (node (lf 134702859460757) (lf 9150666003643397701648) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348821) (lf 7527136373262611120182) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 134153036005384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 13086916652) (lf 8707854102468317904964) (lf 5838659591)) (node (lf 1441222253865320480) (lf 918820091528314908) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 123709890863261) (lf 8265123235300205346880) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023615) (lf 990895281510514700) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 981894683016511560) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118760746303684) (lf 105558753935404) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911047) (lf 8265123247394833252438) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3211609) (lf 972880885551136818) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 9150395787665754980368) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 8264979113515059462196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 3539327) (lf 1098986073835339844) (lf 9346855575561)) (node (lf 66524279136309) (lf 7084333436405832597532) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 8265105215404137693238) (lf 14564384969) (lf 14564384969)) (node (lf 140754200477940) (lf 1098993765584617480) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14496825494) (lf 95663149137955) (lf 115462277578826) (lf 14496825494)) (node (lf 46734412128261) (lf 8265105201110486532124) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450695256) (lf 9150512912042392404040) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018081) (lf 8117477196528920117260) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 1008919579315667022) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 981896874993221676) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 14966423564) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 8117513229723985657876) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11476885643) (lf 3162467) (lf 8707854092572713254962) (lf 11476885643)) (node (lf 32439284441139) (lf 864770298930003984) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 8043681235024925491252) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131123) (lf 882786895388639240) (lf 8121131123) (lf 8121131123))) (node (node (lf 10134659219) (lf 85764860043292) (lf 115461338234962) (lf 10134659219)) (node (lf 138001394393267) (lf 8855247889082935050268) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 1008908577555513402) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 9002677717688710758412) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 1008905279020367907) (lf 129756868477016) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 1008901980485435436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106994141370981130044981282) (lf 927853679062138956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 1098955282677825548) (lf 3227913) (lf 3227913))) (node (node (lf 6509830161) (lf 1117012567442522202) (lf 6509830161) (lf 6509830161)) (node (lf 59928551661581) (lf 1117015860944044076) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 122606955462698) (lf 7315742797) (lf 7315742797)) (node (lf 3506491) (lf 120952453529638) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 16375513126) (lf 1204363)) (node (lf 56628540137479) (lf 837748699420786704) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 864786791604420654) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 134153237921908) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3506545) (lf 1098987168514752568) (lf 86321394720901)) (node (lf 64324987412501) (lf 981863889644453904) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 8043744285419708792884) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 12616925192) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645553156100) (lf 98960543219756) (lf 120959433146436) (lf 10182981059645553156100)) (node (lf 532543) (lf 8043645193033766928412) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 9150503900445091135552) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 909804095509299212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 900827140743299136) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166964745) (lf 1116992771199516716) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 8855419053356566134862) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 945837291111645204) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1613957) (lf 3195219) (lf 108863060230186) (lf 1613957)) (node (lf 128654538793098) (lf 8855220860888101011472) (lf 128654538793098) (lf 128654538793098)) (node (lf 47834460741651) (lf 1116988373153251374) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974385) (lf 14967079004) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3391869) (lf 1098999263142838328) (lf 5301985295)) (node (lf 31339772796967) (lf 837755296490553372) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 9150449851752004452406) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 972885277557686280) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 123151745122339) (lf 9003074065242245660740) (lf 1499287)) (node (lf 1597507) (lf 8855355975473992138780) (lf 1597507) (lf 1597507)) (node (lf 121510666272924) (lf 9150593972437638709312) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105473) (lf 7305793435686459179020) (lf 2105473) (lf 2105473))) (node (node (lf 516129) (lf 1080973874818842696) (lf 516129) (lf 516129)) (node (lf 50033081294923) (lf 1080969471201902636) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755017) (lf 8855446081551400173658) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244331) (lf 882786897804951572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188989885118226436) (lf 3490139) (lf 7305793456577180106802) (lf 1188989885118226436)) (node (lf 1581231) (lf 7896026197850478526480) (lf 1581231) (lf 1581231)) (node (lf 51133264076883) (lf 7527136372163099492404) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 801717702841434120) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224988445433233416) (lf 864770297587589136) (lf 1098987173346967622) (lf 1224988445433233416)) (node (lf 1405189058262908980) (lf 8264925057125391384604) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16711950553) (lf 7527136375461634375738) (lf 16711950553) (lf 16711950553)) (node (lf 140754200461528) (lf 129749620686856) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1946378251) (lf 1008913530592428078) (lf 134153975529546) (lf 1946378251)) (node (lf 97926681115941660810297348) (lf 8855446047466539712540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450662432) (lf 1080973869248577608) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248821441) (lf 120955675049996) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 119859854393428) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 1080977167783411756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 122608164175892) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 9002983966861419020308) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155085) (lf 3342691) (lf 1540152) (lf 1155085)) (node (lf 102816619602099) (lf 8855301925681393827856) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 7600977391653600460852) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131061) (lf 81370839941128) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 1062968271932588120) (lf 12013723795)) (node (lf 138001260109995) (lf 7527091322972686172188) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 9150566947541339553850) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657936477) (lf 882782497342275596) (lf 8657936477) (lf 8657936477))) (node (node (lf 1286173) (lf 878307492667850806) (lf 134155183489116) (lf 1286173)) (node (lf 127007486189767) (lf 864790088797028396) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876163) (lf 981896874993287244) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 9932423188) (lf 3178765) (lf 3178765))) (node (node (lf 12953329821) (lf 702640709660016656) (lf 12953329821) (lf 12953329821)) (node (lf 121509793849541) (lf 810743596075876398) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722466349) (lf 11409285162) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408193) (lf 1540134) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 134153036005414) (lf 286725)) (node (lf 15100813457) (lf 7084252365015470014480) (lf 15100813457) (lf 15100813457)) (node (lf 130305886871693) (lf 7084387489496965791790) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 11946156082) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740152582149) (lf 3178861) (lf 129754989428792) (lf 24740152582149)) (node (lf 102816619585683) (lf 7896107262643771342864) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 9150503893848021368884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 134148203528200) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 129754989428840) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 7527109337371195686940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 900825484228100160) (lf 53332555817037) (lf 53332555817037)) (node (lf 1711438235333132380) (lf 76972793577484) (lf 1711438235333132380) (lf 1711438235333132380))) (node (node (lf 10478164982626875818004) (lf 981891933365026870) (lf 9002984000946279481426) (lf 10478164982626875818004)) (node (lf 118211393151111) (lf 963869282075574316) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 9150548943038434689100) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 846774596413046804) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3260747) (lf 1099008059235991590) (lf 872488965)) (node (lf 32438747504683) (lf 981863889644126224) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 8265042160611307880494) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 1004423676336767044) (lf 7449731119) (lf 7449731119))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 14764703800) (lf 7526974222789667537028)) (node (lf 103915996995733) (lf 8855401004873196158992) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 8855419039062914973748) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 108864268189704) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 107215269134380) (lf 8117513256112264724548) (lf 12147990677)) (node (lf 1564859) (lf 7600959364060951412764) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 981890277923520576) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 1062926485121597452) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 981891934036115520) (lf 121508719730837) (lf 121508719730837)) (node (lf 57730333745161) (lf 963872580610506796) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1117010363385823316) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 909830488754569236) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 103366038847538) (lf 4765048839)) (node (lf 164933992292394) (lf 7379508356586416799760) (lf 164933992292394) (lf 164933992292394)) (node (lf 102158438020455122562727954) (lf 7379517383576880857140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657386792662171752) (lf 15838576735) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222795) (lf 3539325) (lf 909834889485434948) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 85767544471580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769417) (lf 9150485880549023481910) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 13556596744) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 136352529055788) (lf 13288407110) (lf 14429905047)) (node (lf 1614019) (lf 8265069172313467502620) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 8043699260418551283784) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 8117450174931155845132) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 981896882039767116) (lf 778263) (lf 778263)) (node (lf 99740291233316286277107722) (lf 963880277192015916) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282160193960349040712) (lf 1564680) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457325) (lf 111060607123476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033517067) (lf 3375457) (lf 108863597101106) (lf 5033517067)) (node (lf 16174669969) (lf 837748701165731856) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045651) (lf 8265006135112823734324) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 9395339272) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170764) (lf 107212048072720) (lf 1098989372370223178) (lf 87970662170764)) (node (lf 67623924949035) (lf 7379508363183486566428) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961290) (lf 900822185693216826) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 846758103201513484) (lf 1007675) (lf 1007675))) (node (node (lf 6107389979) (lf 864790088998453300) (lf 9003074068540780544074) (lf 6107389979)) (node (lf 918844288368394372) (lf 837765192095219756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397716005191840) (lf 9150548940839411433544) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 972854492306014220) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 136352529055828) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 136347495596076) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 1099000914557960212) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 93462246801446) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1062957271447273510) (lf 77978150488493595035746308)) (node (lf 417827) (lf 8043483056850111528976) (lf 417827) (lf 417827)) (node (lf 130306960629901) (lf 837765193840148526) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152652) (lf 1826872) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 24740957888517) (lf 3342701) (lf 945863679390810168) (lf 24740957888517)) (node (lf 1089973376620331187) (lf 918813494458548240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 65426781003799) (lf 8855364995867386429492) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117027414004498612) (lf 97860293378056) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46731190509573) (lf 1008892084880957468) (lf 108864805060676) (lf 46731190509573)) (node (lf 106115557138589) (lf 8855274910680699322396) (lf 106115557138589) (lf 106115557138589)) (node (lf 6241869909) (lf 8855337980866691924032) (lf 6241869909) (lf 6241869909)) (node (lf 1056887) (lf 7231925394598193938444) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 918841538850160698) (lf 9003074072938827055186) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 864791188308672556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 9150666036628746534988) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 8117369114535909539860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 882808892466692138) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 6641611572038928285712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999912930287337614) (lf 8265060175009817395246) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 14966931530) (lf 16175194287) (lf 16175194287))) (node (node (lf 918820095555379332) (lf 3449251) (lf 972892974139195448) (lf 918820095555379332)) (node (lf 134702322573461) (lf 9150566924451595370512) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 9150666023434607001652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 120958896275464) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 112163272884268) (lf 972885278631592004) (lf 1237015)) (node (lf 1441187619047669792) (lf 8855337961075482624028) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 123709890977997) (lf 8265105220901695832128) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 12617613324) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 927851487487967304) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118760746303684) (lf 900825483422728236) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449927751) (lf 1080987063388209236) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 1062952876085444628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133315338247) (lf 3473751) (lf 97863514652722) (lf 40133315338247)) (node (lf 61026049810471) (lf 8043591143241168617488) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 7084387492795500675124) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194349) (lf 16375513183) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 3441023) (lf 990899682778251332) (lf 13892968591)) (node (lf 1107989974220161174) (lf 1080949679992438812) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509769) (lf 1008906378532257846) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775554777) (lf 851976) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118757994446996) (lf 900827139535339566) (lf 9002956972751445442630) (lf 118757994446996)) (node (lf 1613893) (lf 1080949679992766492) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 927851480038883400) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 108861046964236) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 113262784577614) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 1117002666804314156) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 134153237331976) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 129752305074196) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13624254603) (lf 3490145) (lf 129754318340146) (lf 13624254603)) (node (lf 16174817425) (lf 7379562399781945344016) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158293) (lf 7600959377255090946100) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 1098955282677071880) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 1008885487811190800) (lf 15839232108) (lf 5570207763)) (node (lf 94905178124557991190806554) (lf 7896017197248293535772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439179) (lf 8265060181606887161914) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 7748299120674179547148) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 918841538447507508) (lf 134154512400466) (lf 14698127515)) (node (lf 1630279) (lf 95663149137964) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 8855446071655795523656) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 8707854071681992327180) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 1117010368419266646) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 1008926169741606956) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 1826854) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326265) (lf 11945787430) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 14764703782) (lf 1597573)) (node (lf 15302295684) (lf 783705503087034384) (lf 15302295684) (lf 15302295684)) (node (lf 1062970472097464460) (lf 9150422825756193669166) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 12819333224) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3441009) (lf 1062957271447273528) (lf 86321394720907)) (node (lf 1482805) (lf 8855364976076177129488) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1008905279020630068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147507) (lf 11945787400) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981059645553156114) (lf 95660598984739) (lf 8707773037675025088580) (lf 10182981059645553156114)) (node (lf 105565801365660) (lf 7600923335263932383260) (lf 105565801365660) (lf 105565801365660)) (node (lf 6241869853) (lf 7896125303430559924288) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 8707664920497642422284) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 9003074076237361938520) (lf 121506572230797)) (node (lf 57729259987013) (lf 100061195714604) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 8043744299713359953998) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 103364025581588) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 1098981674580869162) (lf 13221601413)) (node (lf 129204361715851) (lf 783705505637187600) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 981880382318870574) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 14496292952) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3187075) (lf 1098997064119550008) (lf 3154255887)) (node (lf 16443154581) (lf 783712100156801052) (lf 16443154581) (lf 16443154581)) (node (lf 48934106603593) (lf 864791189650931766) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 891820483057057800) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 117660831105068) (lf 9003002007648207601732) (lf 5838921751)) (node (lf 12953559201) (lf 7896125283639350624284) (lf 12953559201) (lf 12953559201)) (node (lf 123160135155916) (lf 8855419045659984740416) (lf 123160135155916) (lf 123160135155916)) (node (lf 1958111) (lf 103363489103884) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 1008916280780783688) (lf 270363) (lf 270363)) (node (lf 14497161414) (lf 963875879145439276) (lf 14497161414) (lf 14497161414)) (node (lf 16577781959) (lf 8855446079352376918102) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 7748515297854340235284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 990895284060651570) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 7084369458605781860368) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 8855274923874838855732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 107215269134371) (lf 13289095238) (lf 18143082815497)) (node (lf 66524816023607) (lf 7379481341585722294300) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 9150593966940080570422) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284696) (lf 118754235842568) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14496825492) (lf 107214061338670) (lf 120959835799626) (lf 14496825492)) (node (lf 97926681115943860034904130) (lf 8855401011470265925660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517664) (lf 963880277192114248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018049) (lf 8707773006888699510796) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 1080977173353726030) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 1008918473160097836) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960523) (lf 1004423672578670604) (lf 7449960523) (lf 7449960523)) (node (lf 3162419) (lf 945837292588253204) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13624369291) (lf 3195235) (lf 9003001997752602951730) (lf 13624369291)) (node (lf 63225878437907) (lf 7896071233846752313360) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610181) (lf 8265042163909842763828) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679253) (lf 891794094777597960) (lf 7852679253) (lf 7852679253))) (node (node (lf 10403094675) (lf 85766403620892) (lf 1098993770416734290) (lf 10403094675)) (node (lf 103916399583387) (lf 9150395794262824747036) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 1080966172667183162) (lf 138003407855771) (lf 138003407855771)) (node (lf 1130536563082215610) (lf 801717702841647116) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14698111115) (lf 1008905279020490804) (lf 134154915053656) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 1080959575597105196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 7896134317226884448332) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 9003074034455920082956) (lf 3260681) (lf 3260681))) (node (node (lf 6510092321) (lf 1080987068958376032) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468941) (lf 1117024657037197356) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194661) (lf 122608164356138) (lf 7584194661) (lf 7584194661)) (node (lf 3522875) (lf 129749620293670) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 1098993765584617510) (lf 1597579)) (node (lf 10846928735012479320070) (lf 864770297587662864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 61028197556295) (lf 8265006131814288850990) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 134155385405556) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787525) (lf 3539313) (lf 13556596792) (lf 112709673787525)) (node (lf 64325255864341) (lf 1008885487811330064) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 8265105214304626065460) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 458760) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 102258474057763) (lf 13154189380) (lf 10537312403)) (node (lf 516155) (lf 8265006121918684200988) (lf 516155) (lf 516155)) (node (lf 6510321741) (lf 927847081992372288) (lf 6510321741) (lf 6510321741)) (node (lf 2105595) (lf 9395699724) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 918841539252813888) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259986953) (lf 864793387331960876) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 8855446074954330406990) (lf 1941733) (lf 1941733)) (node (lf 3490077) (lf 990873288056438804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3227987) (lf 115460130095146) (lf 1105927)) (node (lf 128655344099466) (lf 9150368766067990708240) (lf 128655344099466) (lf 128655344099466)) (node (lf 63227757748243) (lf 8855446057362144362542) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129856946281) (lf 1564776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3416479) (lf 129749620686904) (lf 9731956875)) (node (lf 31339772698647) (lf 864776894657429532) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 7527172402059630149686) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 1062957271447273480) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1761431) (lf 123151745310764) (lf 111063962566726) (lf 1761431)) (node (lf 565315) (lf 9150503880653881835548) (lf 565315) (lf 565315)) (node (lf 123160135041180) (lf 9150666030031676768320) (lf 123160135041180) (lf 123160135041180)) (node (lf 1056889) (lf 7453367388276404027404) (lf 1056889) (lf 1056889))) (node (node (lf 778273) (lf 1117002671837872200) (lf 778273) (lf 778273)) (node (lf 58829979639883) (lf 1116998268757737516) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 9150666044325327929434) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 8707745989688981749780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3178845) (lf 107764085456946) (lf 1138699)) (node (lf 1433745) (lf 8264961079325340647440) (lf 1433745) (lf 1433745)) (node (lf 48933972369477) (lf 7600923348458071916596) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 76969572139016) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784716) (lf 864770297789153296) (lf 13557530698) (lf 1224996691971784716)) (node (lf 1405189058732695606) (lf 8855220867485170778140) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16711885001) (lf 864793388674187322) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 134148204068872) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 1080971124630487086) (lf 9002956974950468698186) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 9150593952646429409308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474265) (lf 1117002666804412488) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157561459784024256) (lf 9396092940) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1826971) (lf 123151745450019) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 1117005965339246636) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 9932890132) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 8707854076080038838292) (lf 3375413) (lf 3375413)))) (node (node (node (lf 15944059559947) (lf 3178857) (lf 115461338054712) (lf 15944059559947)) (node (lf 100617462112403) (lf 9150449830861283524624) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 918833285667848244) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 1062930883167813640) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 864776894657355804) (lf 1098997068951617624) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 819740899725983772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 8855446063959214129210) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7852630109) (lf 891789696731234316) (lf 7852630109) (lf 7852630109))) (node (node (lf 15944730714125) (lf 918841538581725238) (lf 15838576744) (lf 15944730714125)) (node (lf 113812943986823) (lf 900818886352863276) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 1008918473160163404) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 945837291111497748) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 6420169578360718196752) (lf 15100813469) (lf 15100813469)) (node (lf 130305886871749) (lf 8264952088618760306734) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 1004418177033715754) (lf 7315693645) (lf 7315693645)) (node (lf 3440961) (lf 115461338054694) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p36449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21943ca5251806a085a927c59b0d15493640987978ff21e5a925c57f0b021bda924c111030d491e26185588863152c06284308f7b0c943ae820906751e262a3882f106a232c44d8785109e037c0dc84948d3b1d742b4413183ea1d342a1861f064602dc171886710da232c44d87a30f9623243c48899248a094c06f80e10c92192c11285ad0086018401385d50b1e08c43df87bd10ca229c3b588790f62003c2ba822302621a740e6871d02b21b7c18252458c3e0c8c05b8250a4871d0437285f90a261c1c3249241917a22fc44a43358e860c740fb8334a47f187c2fd8648a47b150c3a6855aa4771f5c3c752358eba48d291cc47b02311f5e45b87d6a46f17ec2fc8bd6a46b152c104856aa4670804918c0c501cd055e0ab91210b32460a0abc5950b2e448a0a9c15303a2055a162c321058948be015835b00ab0154916c7731015467618e919ca45700ac1ad4f5ba2360fd47ad444d889a3642914c8cb0f95489e0ea81e701cd48964349223917e1e62910c203243f04fc0aa40afa40a20ba055c0ab002602ba90bd21d2242485c889521da43a0fa41f38f60a43b456c1fa8f52a437070c06f521982c213b290bc3ef07ce3d021b3c551019e0d9a90ac06f07bd484e75c8ed107ea399a908d21122420fcc7b0521187e20fdc7a0520f9eba45ec1fa911ca41b150c0fb919d0ab6482e401886f90e221ba904c03301ea008a901c13d04060552900c3270de618a439d51ff8a9a0c9c37a873a836b19bc0828290836706cc0e781b482370a7424180ed023547ee2d9804706f11dce45c8772a3f300cc0d1812c8dbb011402c46d98dba1c8436c51f5902a20228f9c5d30c09478e2ea82430c09477e0fc8150a3ab02940c7819903d1472617b81e89f8f2034445c8a711151ee67e387b8a01b1acc0a382ce904320847e3c8b710113e5e2cc803109060d7a7c2c5890af63c56205836c9e0f19b437a8292908307c40e685590f46232c433479391221e4a3ddc06d01491db62a5856a8ecf0d2c2f6807907b91d8e2c887730ef21d9c3b688a311061a0c2b885c8843f3e5c1598fa481ef1bcc18040f581ee03d40f4400380a202dc001821f0ec51ebe25386b4843f00a4012821f0b4a48042068fcf042e45fc855829705560adc83791830f5e406a10fc02b0052009410f8fb52242167c8468217052e0adc155912320be40243d7c6bd23a91eb68e487ac843f00ac8ef802b005200947de900d043d1d8e78a8f070b4a009c0148025042e3bb415b8f631e0216448fd4003816e014405c80d3000647e21b3c639086100262a886390869001e1a38366800700a4003884100121d8c1f184011f8e000c9018f7c8ec70094054806d00de3df47e385d30f763e12004c5a5004a47cc10b83e308020ac415b8ffd0b1e16b48fa87ad0f5e1d8c3b3887f10461724001915d0d7a427a001c0090006478a420c02b005221047da51ed827a05323ddc58f0012000c2d691f50f5a1ebc3b1876710fe1eec41185c723da17f41e24841805600944208217056e448c8ff90089083168c0159123005621048ffc58f0b5a47d43d6876310fe172435e908c8f6f1544218421f843e085c15b913a843f168c89d400780523f348ff85a524020f8c2008025042e0aac00480070006000480c91592152087c836476f8ede1eda900c02523e547963da881b90ca206a806c2170556403484a421f857a174c1e29201043d40360128217052e001c002800120c2479480651ff8056447a8fcc0b700a247fc8fc52078e3a192c46492059196224a8ffc5a5004e00a40128f07042e47fc7b182b71dd9480e8fa92018f5e22e441151ff804e163c8fd8f00a3fb22dc41051fb8b5a47d43d6876310fe172435e8f1ea3f3014478ac02b004e3c5478351f7868e0db240ac763102947d600380010b5a08828f9c3470b4a0db28e4c8b710fd3c568e48efc9e0f3c5478351dd868e47728f8c8b70f7147be00e812ca3db001c00185d5045d47ae09f81e8908300ac80447ef8ede1fba3f4c7e905b91da63b48840a3d310241b651e78b9222063b388809e0f009c78348178ece205a8f1c5d30789472600080070b5a08843d6876310fe00ac0138029004a3ba478d91e7042e0a5c8f182b7239247528f3c58d0b4617248e4c6bd1e990dae1a3836a9e2b009c0158029004a001c00280011e2a472414b8ef1056e3c947ba91e5857a196410f82790f5e22e43ec51e39dd20aac78751e191721eba8efc5a50b3e44e28eec5a106d93c568e48f1505563bc28edc0f9025920a63b68828a3b31ebc45c87baa3af1d1c36351d5800e000415e82dd23a2087a8e9c8b70f5947463d688b70fd1473e45387bca39b16b42e451cb81f604b28e4c2170b4a3d228e3c0e3238b21b430ac89b0f11184630a85790c21470e0a281410045470609d8139004546fe05b80e0a37b180c04683f8a37715341e58430839307240e186e705da1c1c8dcc7f1119622ea8dbc31d06691a4e04480d88d1b1a4c2bd868c95372a8c54f84bd153546d63328290a36707e48d8c13d02a946be8d790a307ea422a8d7c3ef07d2425a8d6c3f5218d46ae829907d053643c28d4c47d08ca42d28d3d1a71e720fcc88151a787ea0fc479a4ec5872e0e941d08ec4a34b1c9c38f816d0605467e01b919ea34700cc09651a188be11c47ea519f88020db28cec1f70665) (ReplayFast.packedGroup 6 0x8c61068230845f083411743c986860f22403c1f3237d156e2a1855a86e70d041b9437986820de2163c321058d088e10582228443082c11042538646094a1e2c343078909ee107827a86670c741994331863a0cc2197c31d065d0d6e19f835a86af0cfc1ab435f867e0d7a222c34508890dd61a0837486ef0d041bb4441868a1102224c3450891110e1a2844289db151427644258a921092273c54509cd1e9e40387a6900b201c40247f7900e1fda3eac8070fa91e36403878c839b21c40e6484990e221223cfc8710f3d20b6438882c906f21c441b47f990e221723c5c8710f151e0e3fc87828ef71fe43bd47dd8ff21f72007c865001d1e0643287809087219442148999136226241ac89b10691f4644d87d08f8f226c3e34847915e211a3f0c8af0fc12136457884c903f22bc40f4891917e22f242dc8bf10b5211645f8844905722fc41547f3917e1fca3e2c8bf0f8921e646588788ed7232c3b5485991962162417c8cb105d1fc646587f08fc7232c3f148639122218a42bc89110ad1fae44887ea90c3229c4304825914e20923bfc8a70efd215645c885490eb22dc43a4761916e1d8241dc8b710751c76468871c919b235438e48c9919a1c7243ec8d30e3921ee467871c90f3232438e457590f215d243bc8770ae921d643a85748f5721f42ba47a990f615d20e6c7a903991e9e3d581cc8f471e9c0e6476b8f460732007c76b001d1d963b2800e8ec31d84007479983e2150c2ad8869117e1e640af8187117a1b9c382886711961fc414e82eaa59300ec8fb42ef863e0bba174c31f05d10bae18f82ea85db0c7c17644eb8a8a13aa248c5470921124e2a38492892f151c24b44958a8e1252211c5490845109e2a4842687870d0c1e143c786860f1a1e0c3430781111e1a284468ab3150c2ac45558a8615522abc5430aad468623c91a0a3d30d1c8f44fb983ee3ee22b5c54b0ad54a162a592849e2b0d1c78a5281868e4a02931c54f24c549f61a6927ca58f07d491e519d8ea2467290ac34b24293e5e19f8f96a3f70d048fd4f85806e3e1207bc32701ed096e195825a886b154421a519f8696467a1b4c34706d113e62a684f886cb0d1c1b243e186960f821edc34b07b50f661a583d8885f1544217442d8aa210b2219c55108650b3619482cc85a30ca41684453869a114a183c327060d0c06193830085ff0c9c17f445b869a116a22ac34d08a90e3e1a4838e8963153c25844af8a9e12ba256c54f09590b2e19482ca859f0ca4167439186920e421c6c34907190e261a4838887170d241c543dd86960f721efc34b07bd11661a684588953153c25444ab8a9e12aa19dc3250675159e2a58566a37718b48dd45018a9a140227ec54d09f913ee2a684fa89ff153427f45658a9615922b1c54b0ac515a62a58568a0231354808527b869a49ea806c32920194b1601d91dca587070c0c14fe79df23fdc1218fe68f4b1e940e652c18966136c64d8cad0a364a3295fc19103d11a2e2c0868aa57b143c64d485190e221423f2c8af0fc94aee0b681aa914b1a0c1ae88111149407e076901e9f033dec7c052b9a00a3fa41218efaa56f095495ac07104794ace3ca88a4a3d316748f452b1840a136c0aa500b8196031c011435d867e0d727e9c3290d5204f41674fb98a861d442ac4f7f9efe118423d84771f6d3dfe7bf846f08d63ee27bfcfd30906449222bc34d08ad3dee7bd8f7f0906402a7bdc46f08d63dea957c51d2519404609f9010a55b07bc955c15f030d4aa62379126a253120c2379128a54f1d242a392a30872216442d88cb117e219c42592470372124a952c1f110e6061c3d0c8070f414a360fb928ca547059c375843909d54a86100814c830b022490d8184a53f130c25c8d2e8abb150c2ae529d8c5618a42c5529b865204f4165529983e2147494bc5430e92491c361929590d622b645788aca527150c0f8851d0ab134c66958d31087234da948cfe1226e11b48c5501f867e00c408c924d06b9115e3378456a023153c3578381095d3e067c0901f08da4042947cfb121ee11b486a4457820a115a773cf311dce11b4795528d8a861d442ac920b236d13a60b0843909d14a2e1a585ed0b153c5601b8f1486070c9c1815289839e4a1e0ec814ca50b136c10285668f8317540308575045e21f43fc87c086db0ff41b6528383ae07940a65281807a0db293fd27903f207640d7527d81f6116293dc54d0a9e114a13cc20f04f149e60fc814ca4ef0d3407d8456a4eb0d3422b52738b5601142e4927180b249be441877990ca1de2902c20102a91f2e90287ca8cb702dc12945b18b62196c161857504461dbc43e4305864e0c12936c16d036149ae2f68079047d49a639f867d0e09490e2d182ad042d45462c985c8a25f18dc319858a86b30cfc1ac5111841a0184118456b8eb215aa7b7ca81164a02245e04f559eaa44bc1cf91108f73090c3dc4f55874a0e648a84f4b956602245af4f47995e490c6544f3f9e7e3d2c7a383e71edd3d2e79f8f5507ca3d2a7abc3a50b260d727aac3eb1e7f3d5c7aa83f11e7d499e394871f0db549963a08704a4c704fc2565261864e19843328306a4bf0fb41f49134a4bb00bc92b525b839e49660ec814ea4af165c1af47b987ea165c2ea833f041a018401782310f720d7a408c865102149560e781d902a9494e2d1868a8f2b)) (q (ReplayFast.packedGroup 6 0x321c9958ca8a5d34ba487553c7827e12c29e2c6690d694f0e0b4816b00454f0627584610e0120c642d8830a77f224c32452578e9a07d49d69257258d4eb630f80b710ce21b49148615113249149d680de911f1e0c44753bd8e8a4bca9ddc74526cd4ee6355873aa76f0ef49dac62708494ece334873aa763189c12853af83fa49b29d6c2430c914eae01c8216a753200c437855ca74f20a43d453a5805e02529d1c0b70c3e4a5a9d0c0b701bd4e7e291939b8e86156a9ccc15f0dce0bb29cbc7590ad14e562f1823aa6fb0d448894ca38b420daa1fcc3f904da328a8f5c54f23d53d1e3a29390994729541fc937d1e8e1d640ff8ca318d607cc2b485030a6a14c46438ca90e8a1b945c68603272346dc9aac707260f22443fe52f383e602349b34f4794aa3d1c65652c1824a4d52919c22705d93d1e6518c6b03ea4cba651c26b07f131ee41b887c8c9b213424a43f9995e48cc635874f258229546518c8726fa19340ff85f9260e4bcc7a3864902de227441685690e3e13fc63d8c9b077601f429283f8a667134490f52f3995e4b049798a54a60f4b0452a8ca3190e4df43268caf0a623d1c979c61f04be300a960cca3190e32bc3a085f9246631ac0f992f2a4674e646574ca3a6fa193429a81ff260e2954050869d18d631ee9be864d03fe097c6018565195e2e3445f889d113e20dc402931d03764b0491984d118f6324497f8ca2a60f32bc9be930703e64e5c6355307995e1d049be864d0a6a2e342fd933318d60c4c98e816d0ffa200444888990c924c1c38b8ca9257a1c1a999ccaf26fa0c2c9ca4c5982de4cca326ccad195e4e6c643851f273e17e428f874d26fa0c2c5c68c590dce4d349c88707036e295445d87f10c9a0bb29cdccad195e4df49cd826918d607dc9cf85030a1232a40b7931d25f64c1a9cfcc6b273b07dc98652f5a5ea19229cdccaf195a29540fa9399265e31aa9ccd37d272f0c2c5c6939598b24bc49c9c25d18054e463a692d7258d4e3e102856891132204444538d806e001a9c5c1c326cd4e268e2855ca70f02dc11380df248a4e169148784a70707840a644ed8dd60ef42765381a3860b429bfc0bd084d4df657b8b8d063609a412e826b14aa300c657937b83da022405b861f0e824de62fd9296a6ef148c988537583de148c98653738dea14029b8c15b030d4c460f88089258e4c4443681c30c2a037a9b7c3710d3f1a8409b84948c4b1b9c0af831f0a461d0c0f8854310ce21a43f8922311220bb4175818703121c1c382920f00c2175432c80ed0116181444391f10fae21d411782790d3e189443c530b8c3a4c2a9b6c0b9084e0e7c325536b8af60a429b4c0b726cf46dc98c80de85171bbc0b8828b060d4d960da8306a6c705e427f53618e0e4d7e3d088c6a6bb059c37582eca6b706249acd2e301bd4d5e0b384eca6ab047c0114287850e0b2a9a9c3cb19514d460e981e1029d4d3e09e82d0a69b1d0c28f860326974b5c2ad521ba43606229a4c62f0ca54d1e2ce8364a68b4c648db53438e8a46da06cc78b0f3e03629a0c1ff0a6a15a292ec5030a5e32a464d81610dca13ac0c3846f0e09036692e80d8a67f05bc27f533d8c3a109299dc46f22314ce60ed80e6a66f058428b93358dca13b2979d1b70ffa200444888990c921c5c9798706a6670f2c27f5331840e15a2988c1f126214cbe92b930ca60f1d045c683130bf61bd432484ff0c3a4c1a996c3cd00f54cae1e58366a65307d405c861d0c92227443788370aba109c259836f07614c7e3a0931f258d4bc637388bf0c3e089c44992290fe24bc412841c98dce1c1c0e488bb24520942993c3cb264b05e437a84fea6430dec217464d844e4c82323c64d0e22191a991c1ef26394c861318c02a63f21a4436889111324c6a98ec74f236d4c6e38387170c914c663c58802a62f07dc3a891b70ffa1f14122824707ee4c3298ac7c710014c4e3a891b6a6234b1c987d22503111f4e43787d2a61b1d448db920b0ab54c2e05c8424a6132264325530787963242982c06f01594c0e0c492250ab54c061378caea5ff187497ec371084d4bee402889ea5f3081426d876ca5ef02442fe824aa5eb4bac2ae52f38a4a326a978c1c305d94bbe0b086e5087213aa976c55b25d721bc44e52e98a52326a973c0e125cb1e3432552e38c2a1e72970c769101d4b7e37284eaa5bb490438352db83c2055296cc55925af1c1c96ac89110d14b4e96392d1a38a0382967c8110f514b3620d8415079614ea965c87910cd4a9e03880790f6d471e0fa808d238e156a951c00f0f514a663e3824a839b073443e529781be19243c6c78d113d49ce43487c50495497e3168432a4bb070c0c448a58b32229292bc51b1935491e3168652a47f0dec257485d8dca217291cc0b901c148be3a185230ab148ae3fb8872a4331f1412352118022006c096520f8e0a16543834131864e04c20c2c1ed0309475601991d48f8308343e048418a862102906c699254d3d5e26192968b63082c2d848d5873e49ca469c33f245d2346261929889d3151427448cf805248e2465c749248d22fe3a0923e917b0c7490648b9a422483a349c1ed0d2522de2a292a2915f0fbc92f48a787ea497244dc02b1ead0db61a5836c8cb70c8c32d469d8a961a72438c33f24ad219619f922a90bb151490c411b8062046a128c32304a1) (q (ReplayFast.packedGroup 6 0xe9402c54d98e8e4e8aa6bc39f0db9535693785c6a9a71b042e454d180c60f12a46c7390e4e5232a67c5ab0b8d1e063df878129315336331927480ab00ac02a835ca997206c3d454b1805652c2a64c5a3056e085aa63c57f0c2553163bc86dca98715dc2bf860aa983161430954bf8b361a22a5ec4ef08a552ee39387350da9407e241901ea9731af413154b78d6e1a32a5ac061012552ce1ad94b190261dec02c54af90ee1722959c5db0789233e076829d295e4acc46754af8b220a7432c94aea79b4f340c343738b560dcaa57c6bb08f61a0a78ac5a11e2952b620691f6a957198c34454a9820a19bc14a54a78bc2182aa52c1e303aa0532a51c3270656524aa50c32706564e52a4fc65901da527c3edc279290e1f6aa4fc2d7293b04649598682a937167c928549980c20252a4bc1a5234552563318690a92701b411c54918b3a10241b24379873e16ac0228378a91f0e5c2d59150a91b194ca45c32b064a09c2a44c49924ed521e3ca8118a90b19643415483a38a5152a40c61f0c9151fe18f86e710f151f609b86a104ea0b4c162832f0fc61feaa3dc74f26cf07cc9b3444f889e12c29d9c66d276551e63738706a6631d6499854778d3212fc36154758c3e192aa39c2070ad551c63c78118a8df02f49da546d827e053aa35c5090dca1d0c0f893f7273d51a603980690829500e0fa80b928061572a33c3a122a10d66021802b00b248b41ac546582f21bd427e53f98e864fe2a31c0bf0182008a98cd319066551860af86e705d51a76104869ca8bf1d0c284855aa8bb141c1de9156a8b7081c3b654598ea25152a2bc1f5279551560fa855ca8a71a8409b82c6a8a3089c9cc544f8a564d8291bd2d50e15482603692089b17362c91b8bf2a89b07c40b0850b261f4c3c2ac4d8ba46e180c6c5544ba89642fc35f919aa8971aec36090c2a89314242918acaa88f17ec3855445828e12c2a21c6e52695510634c86c6a2c705a40d551159e7e22bc88a83f522c550fe08180ff03d150f60b6830d035550ee372850f24c950e63a286e50a264e42a1bc32702da07a2a1ac5310ad150ce0b68304a86307ec05080c101cd0f3e0b783cf09fd321e11e8631190d50be31c80cf086550b60b5932d81924cb29f6c13727d950ae113935ca8530aac9d5531383ee089c375816726260bb4a13c7f30ff9509603694238bc608f2a10c7f105d9507e3759356a83b0b4c531541b83e649143a792290ff60ccaa0cc1db256e0c12a0bc6eb27e54efe43c93bea43707b43c5879f2435504e0459412a82b02e4a09c1ed28234e7ca07d1c501bd5016a028173051950360218222a80b06d4a02828ea81715ec92854098bd608faa03c6e50e0d4f7e9ef8186a80b19b427e4f078e523c1c1675403884a500641a886ca7ff051c25753fd827e12ba9fdc51b263d4fe62ac93f7a5aa1c12619c0b9016e30ca0e4c22703914d2e3a1934aa7eb0d341a584faa7e7089c92293c905d94fc61139244a7df05b40d753ed8d420b129f5c3d102ee13fa9f1c3cb27c54fa63a081ed0bf64f9e04492968c9b193441953e5826e1a840e653e38e3e1c8c27f81db0f6d33f637386e519f94f869af8188a7bf1e7c3fa53c98fe61f329b0c15f0dce4d840c4531f8bf64c7a9d3c0430b5a4a8a9cbc03301491e662918798a72704fc91f537182c213aa9b1c1db09fd21de4408876a6a7109c21285ab274e0f1a997c16305d54c061188043001f003c3df410b82164dc295ec7170e0d4976440880a995f07fc9cb4cad89b61592654d2d50ab1321e2f687b698d716dc1c74b8d8eb24be252ac37f085d0fe626d923484c7295413183f9014232a464343f994aa0fe41368cae87f331ac6568b8d04c60fe431e85fb21de4af43084c6ba4ba31ac0fb932ea5d308f411c85ed26c549761348a5484c7098c6438a5519530fe45c6860321de2bde136861084c7098c57b83f925d1300e2cf821684c72bdc13183f903e207bc65687bd18d5098e2818af714aa4c049cf8cad0a5e32a43728b8d24ba31ac131826f18064d4c657525da6861d1440187fd0ff21e7c448925ca6a717ec3a092dd117d4c0652a886d10e62264402934318d6098c6018b8d117e4c0292bc1f9035d326e426886a992308941824a55a7922e3452a83f9193631ac0f9874524ae01f49b49367180602e4648836726a632b40ff93930ad21d6465785fb21de4f6e2038610a727326c6358a5503e62e343a2925700fa4d9c05c8c9126d2300c1b39353195a0eec8db8803105a4f242818535237a321a9a9d30d0a3e14249a98c86a4af2e3464d8c6b14aa07cc9e483f9265e3cbc656808d257a321a64dd3c9171a07f49ed9257195a1d7491a85690a6a06942988c8719361a3430193931f0b3f3c8c1848308de44848b680371f0a001c2678452a7b74f240fe8b8d14aa495c656875d0ad214d4643808d0c063d849c9c26b0c21495e9ed8a55171a495c9c953dd8e56194a9ecc1cf06754f265c68a5515ee02241fc93c918d63cbc05593d927b709ac65753d987f22e3452a80891e5e4f2463593770bf632b4877875d0412103c2b453d7a38a4e829eac85b10d14f4e0ff8535272d4f4621c84e6a57b07fc1fc8535036205bc65492bd21d54f3e8db8189279b1e7c40153cb8172037a9e4ca5503da4d0c401879f0f164e8406f921b180602e429585171922) (ReplayFast.packedGroup 6 0x3ade0ff856488971bb42254e5780960e2a72ac1d903a206b2225c16f089614cc27e4e538bca0f82724c5b5071938d602481e883f707ec06081e89c5339247148e35073e447a714ce291d7139267248e291d6d392671a910e9c87452c1cb91809c7b16b41104e35874a0e648a34e299d9e0e5c76145518aa203140f44e279c4e0fc41f390e29c4f433c1f590c69c4b310405b8ab29c3f187405c880310021e2c41b889926da038270dc6310b15385629783cb27c615a40e781d309fe384e39587b69c1f02dca0792c69c1307c43a893ce917b1d4445e4e038bf61d043244e01817218742134dff84121d742b34dfb80ee13d41ef4df980da08fa6fbc1fd067537d630e954a9bcf05846f34df383e2061a6f8c1f528bd379e0f881889bcb16949404de38cb209e26f0d5371699376e2cd95849bb3166c92785850c1907962d2803d03c9375e1c984e09bab0e4c1b54dc580360a423c8c7730f211ee68e987708e67010c2e487ad04411cb6036823c8e4b11941f295248a8300dc1b541d78a82075c0d295928a8315046ea41e5875a0daa0ebcdc50f7215040eb8dd71bb21bfcaaa8dda83af079439982d100721c940eb94c91bc615ec6f0803905621cb26f1c0390e4a075ca6493ab0562378619d8e1f1bc61bfc6ec8de11c35378e6eb8e151bc30ac40d1831a9bbb03e4155936b285137460218dcda9622192396c72d03be068c18d831904d24e5c3dd801d1b970a441834dc59bc61ee46f28dc50dfe379a6e2c5411ba2558c1598ddc98f703cc32e94f68a8315043dccde12a7e384a2a0c5411bc115362918da88a83390c7248e0f2b1e1504712956d0a9a0fd4017858f1b96090c03083f5005e38d234bd25d22a115362a5854d0a76069c6fb4541ab1e55b42a086971c0237e419f95451bfe1194453880b11021bfcab68e431b8a4544a4783932abe37ea37ec3a128ce49741ad4697ab1e390caa286971c7a390cac795450d2e37142c786fd18f61954aaa8e5508ca19743dc8e0905c603e415582929b8b390c2d695551be531ee1fa802f067e1754121820d0aea21d43bf8809293214a445346fdaaaa395a34bc5d5041a163c34b833f0dfe37c4729846b0cae4b3c45346978dfe389a2a0d58f1c8655542a08e270dfe38a22a0d56d07761a5c2a08e030d7a37d22a0c3f5005e090cace85411b991a5e1c98397074a557c6e245418baa090c03083f5005e163c2a585410a9a1544acc835b0dfa1bec34b8809102620348f88783111654441179499296a181418f85170a4602dc31f8d9b18f64ed26e6ce571b9a0adcacd559d84860fd401795450dfe394c6e686572b31566e35b95990caa494aaccc5d5041a163c19f835b1012203443a888b0b761812ac7d58f0562384aacbc02711a938d62a5854d1c6956561d288649c1f383caca8de09c6b204c3c18e35012956562a5854d0a76069c70955938a96153429d558d80865632ac8c2b12b1f16949d5558b857a543aac3c3a506b139462d685c69c7b55547144e3582fa14ea6e5c35b074a372a717c1f70ea20ccc9058fb89c1f3784aa28e352b0e38f470784671ca1383eac38e3d1c5e1394ac595871c86394435e8e0eab1b0e94a585389817207d49c480e0a3cf0dbc1d948a3a3ce228aac5c7250e661b542a68dacab1303e41494dcd874a37326f8c5ad1be1561eaaa8de0ab0b178c3065583a5d61922ac0cd7d0a1235faabfc4df0d1955f62d182b3042d55ee33280f9055e0a4a43dc6c3115a21eaa56c0370b3a52b2abcd2950d9555de2e983eb09ca0f02a63c577298d55d620495738b3a4b22ab8c3e906bd55be2c08290aadb15342a8956b80f217b41f055698cca0a4aab3c02d01de0d142368115114d559600c80a4aac7168c928556185e20c4aaafc54f0a9a15441c4838b0afe00641f0555d87e60d7aaadc6650d21556605e93b0aaaf0fb40c08b36aaab00e4a645553824e4eaaaa8c1f12a92156aaa7c4cb10ab2154405554d8e9e18740f993090665552e3a692c72a934bac3255309a6122002aa3d3070e0955162a7854d2a8549ee331927aaa8703ec22a55418b3e4eaaa9fc59f2a7b0ac49d5553b8bc20f62a9cc7430e154e2e295808b03da1d049c593ceaa6f14245a555358dea05e418253918e8a1b949c848cb8a86146c33d88cb2a674a5436355318ea61b6a91dc0ed0cb20a7408c923b04f554be92e85c6aa5b50fc93a5339839e4ce2a95c047044154a62c2823eaa4f1cc4329552589ca35f2a91c5e30c2554862f683de8127018c1f78092aa3f14dc0b7853eaa3b14dc29f951b82de1402a8cc5ad00860882a8bc2f10525542603185d32a1154562d5839f008a0ddaa89c5d3078954462ea82432221543e2d6940caa1b16ac1cf85c8aa1747843b2550987de0f12a83c13f095554161fa835aa88b1acca2254e180665384096550389de49f2a80d3430ed61feaa7fc1ef279d53f62cd8690a9f703b408954f98bc2184a45ac805116953de13d87dd0f5553d63a594f38d8e22d440283328f2f1d2c199411590261e5c08a54f187e221c2a77c57929db161434447db81da00c43ed53bb83e64eea3b7c76f102553ae2b88278a9d3204c3cb8118a9cf0a3414780150af6085aa72c015003a02a2a71c0190151538600e80aca98312541b784329c9b15eca604e319c6211ac72654df80860162a6ec04329b7)))) (q (q (ReplayFast.packedGroup 6 0x7cc16c9441865e22d4a20568389a20542b40d0a90d7642b2b3fd0a522ee1af48b955bd83ee1572971c8910e01036e97180daa72713549c9541d820a1162520ca412b7a29fa520d41d05b20b5c520541da83a098ab3ec12724f159ee29d8410ac7f09f4b1f83029daf1a6c16b8ed6acf31d0c871567783ea55e2b3ac1ff0ed9297634c8a5cace70dfc0264ca98a4632a2b38c5b5072159be2fc934a989f318c6278c65116e3182b36c0c5085d59ae3a4874b1a753b5e3a58ed6a28703040264ecb9d96450c1cf9172acd317e468e566798ee142463a5665acca0e841d38ea4accb43441d18eb0acc743ec86683a51d5959862888d34acbf3b2c88d83a522e5597600e8292acb716d41c4463b8aee18ea8e1c0190022470c02653eda7da09d46704cc785b2331ab25c74b0e9e35cab24d6492c9612fc25c8d06acb3131c25e8d088c7715e431d4cd58d363352469c59711a555c6ab88978997b34446998d230c9a32f2b2bc5e507b9494e3329252a39301ac03481e88e6f1ce439b9639256a4722b2ac04907193d5634c83711eaa1252b29c5e7047959461d983b909aa0e42b27c07503d1593626a93fcac97344425b8d2cac9334cc68484c51a4958ae8e0962b004557060f895c0ac8f0a9418356458d325882b21c12724fd59060c780acac7f07641674e6b874a39aab1ec67d0cf62bb29b2c2a506354ba6a3292e926c958ee291930e8d93565436456398bce08ea8adc3bd22b557be04895eea32f1a348cb563783e2057caeb922b05d158d601a87baac671374a395631906e200ab17c3710aba50049bf562d81f2525ab15c121029958a60f7832f116a55b2b13c73f0cf65882ae1c5810b0a18ea3d1d5c30f4557e629495f8abff1cfc0f895fe98f7083c63d56258bba1832b11c5e70e5957fe291867d2bfe1562b10d47f2c3f1b9cb0ec8bb0e09586e2a392ef0dca216c4644e1b8c6a386a142c285060555b639f867b0d8d4396872956d21a5586600b801f0159585e391873109be1b6ab0ac7230e621a1436a44a9869a0d242545613928e162ab08c2d72b31583e14082ccac1b1bac0b384ea8e1f1c3c5fa84bb17d91c3e26384bf17d11b3605c864c8d931b3438786c8ac031d0cb00560b82de06b2b04c6e72c0f19ec382560583e2281ab01c6810222121ab00c51f0aa957fe4358869115a2244363871524d157f693a8500906320c49db464d826e1932afdc6e502c257e6382935f030d57de610867b183957c6af88c3d2beb1a0413155f3915a5102af8c67d0cf62ff23d2c7f30f4932a665494788c9b0dc4350864caba31cfc33d95d0a99f14941a883fa90ef21dca6755ef8e7e19f4301852b03164d7c38555ed8e921572af5c08b158157a613e900cabcf41041d29038aa7332a4a9c55e58e9219f491b55e3826e124a91bc523246e4e7aaf0c7230e621b52952d2a50ab5577e7af86bd1ec557767338f5f2bb70e947a0481b903654aa721c7430a361562326c64d084d1dce721912280af015c3b2c7730ec9576627f84f902e649d2455c8911155575e3a6855cabab1d342aa42c78fca0b1a7aac1c5084d3af67aa8ebcab9b573476855d3998a343c16b8d72aba3149438555cf8a3e2f428d7c0c500d601bc2a895b3085d3c768d78f271e360f9c78e46f98df221e20a3c14705a140fe235903eab9b44841cc9148ab9707d4263855d238a036aa95c5b32a5557268468e9f0732426a81ed039207a0e64745439d873a451a179c10105e5571e0f7832eab8b216c3fe418d82c24f84a03418b831606dc0c655c38fca0b12ae0c523273e48940c647998e861e62adfc5010a7556f652b82d5148933466d98d2b05ae3342a8bc2a92a2d47ee03591faab7706a420855b98bf63602abcc7492af156de0bc8306a45b48b402e55338b5a54643d6c7ad0b8d3b5e19988b50d953b1633e95330ab9232e34d88ca9d7b3b5c7628ebcab6b05e40b78318ab67012c250838e85e70bcc1494d379a56143c69b55a98e7e19f43635565802255925ced5a9173a0b4c5df55b18ef21efa8fdc1950149206e3da881b23f510961f78424ab5f13449fe55ad8e461cc434386d4ab570bdc11f55a985aa0b645c755a78bf22e02ad2c3710929568e07c8290ab4306a4055559f8d7a465aacecb850cfa2f9aacdc01d014955e626395790ab91dfe3bf87b0ab331a6c36552cfa59e3e5a94ad2950ab956564568896ab272264321558f90224f3aab8c67d05b24222796cf2d07ce3caaab6c3e91e71557e03680a8aabb03f41485545860a50cc0ba80acaa5f00ac1d280432a321ee402b552daa5e0d6a63dc34518f51bf62c986fca4f749eca96549f853e527a3e0c2430f81232e39f88caa8871424a2154478e82511a9b4c1f326d1483625e920c9c1f07d47074de78a16379aa9bc02f2ae15496017955ca993080c0a653b7817a4eda276c16709d952c60f993a0a91f07d498652ef8a224bba274c51109d14ed612193b4889f1aac227543583fe50d21e7c533079d519e0f79342a73f07c49cf5333840a4cca62cc53318b1229e19f88a691370cfc44d41d78212075a92fc0c524bd4ffe2d585ad20254f8e189831b02da0c1a9e7c5932b294ed603085d5045d4db627783dea6d700e40d39281856204b292ec0f50259493e35993fe9197130c46542c58d360b12871c55b2802109a863c16f09f9) (ReplayFast.packedGroup 6 0x298c47488e5135e07cc2e18ed723da2602474c8e911c602e4b7648e98c3a1d1c2e1864b112e2274426878b106e3d5447481f32795298e4ce89a511c2268434c96f282d35bd426e84db02d226fc326c347069238a20b4c09b0146470432687110a964f4c051809b01425bd426e84db04e24754268807d151a34440f9931d10061fe40b480b128f505a66b38d5f065607fc2a581e9286e06540b7816919d635b422a96fd116e10e4865847f1f55193638881ff27a65bd426e84db0a960284138832b09a212cc03e864d14fe34b46998a6303d250dc0ca816f02d2333469c4a639a6602c40678d230c3a5bcc65e869505a1193638881ff27a65bd426e84db0a960284138832b09a212cc3a78a9715522abc0ca81e90162033c54c861d06e24bfc32688331072298c426880505a246dc34a81b909292abeb7a84d109ba02845548aa303fe028c04d84db0a96475429a81af03b605b40b78169199a2aba698d0cb21ea0e947554a97865601f40ff854b28f602c40f49437032a5bf4b61471183fe4f4c051809b2dea137426d854b014209c4268807d2dfe2a5c6b98dbb1a7e2ad44fd91c10e22076c0ca816d02de05a46df8ccd88aa10e487a8eab074a5bf48654711865607a406787111b412a5eb7f8fd52dfe4f4c05082712dea136c26884dd0966026c051807d0a6a07fc2a5836b080215ec2d0856906ce1cf4390871f2dca4d3cb4484531a622a5c6b295d31ad619ec21c90b4952f333454b4d319a6234dc33d918a952f2a9c54b8aad06e210e4287914c999b07cc38891b71b3233343ff867b05ae57cab7fd3d3014209c4b7a84db09a2137404d80a300fa07fc2a589e51aba2a8469591c10e223654067863906ce50dcb74d26b04b53f562a593d30146026c05096f509ba136c13884d1096607fc7ea96e92dfe5b9434697010cf61dcab80cd0f1aca2a2cb428c78adff0cac2a58e15019e5abab74d6e92cf93f562a593d30146026c05096f504e2475494496ff0a964f4c051809b01425bd413891d50a6a07fc0d797032e0a3f5423597009fab3f542419700ae0b11fc2328fc8ae075c0cb828fb709020acc895570588ce11a41598fc0ae073eec893846f2e030acc94856ff8a964f4c051809b01425bd426e827123aa14d4b7f97012dfe5c0c7db84810d1a44aab81c46708d21a347e057019f76449c2379700adff14d4b7f970308d65c02b81d6ff0a6a3f5424197018d1a4a42b7fc47d08fe11943468fd8a9e707cc3a586990cfe0b64a7956fd8136028c29a81ff06d615e42b4823f0e46096a8eac32b023e05248ea900b0afa554ab79c0b92de55bee41b8f54a9db166ca76860cadc30d2c1a385870afa183420852fdadc210b2388c0b903e64d9c06f87110e961e146dd882f25f95be63318452adef170c36556f386e25bca7f2cfe522755bd629a8eb6ade71e2497f56f18c3a5b1ab77c699097e56929a2d34501c55bb6471899d28f626f2b75c5770afe1832b66d6cd0c955ba61a691c0adcf565432556e5acb60e2472b838b0afe0124a1b823f04b55b8e1c496e1871e01243db56df83da02240c656dd8076001a1ecc5e907b15b6e2ef860cadb30c3c6fb56ad8e8e5ab2b6bc20509ba04763aa876c822f04740028116aa9b32646308a4d2a9a3222aa8c74d2aa15b5628e850516395b36aca86c2acd742341d090a8a41b1414906560f855a494a9bfc7472cd51ace313937e889f1ab4b0741478d66051a0a1c143089d0f3e37883cea9ef083ca7b4d63ad9a358c6b884b51acd5b4e8558f1f07ea4232b68c7490ab15b3e1f98f1e9ac75b342618d62ad9b356c6af84bd1aad4c16202930493db27b44f9843913c9451e2f283d8872b0e54887839b223d0e561ca83a1228d5b2e6948b190a16349a8c6d26b08252036430880c9ea70f947a945158a2a14846d44f319e6211ac79d4f4388de3d0a7f2d18d08da3f92b64c06f080e02b2ac1c74d2b065752976c74d25da192297dd2fb2d4959965e5939d175d598eb329662ad8f4bec98e56a39cca0e5c73652fba5f65a8a959c0672565011e02392a29f3b47049504ed59f323e942358f9c9d773aec241846d21693aee84c846f211d3a06023820b00ce4a8a73dcebb1cea39ec2358e809d773aec241846d1da93aee760846f1d75358e25c8d62ad8b4f1c27055e7a11a3a7c1d290a89d17579c74556c39d5243b41d290c8ad8347040aa522d90ca00ac916541d871e012c0aa48a58062120c452466f8cde5072b5fc0450086404a984c74f26124c8ab5ec4d5243d5aee2858d7cad73130c59a56b782be53fab5ac4e124a95ace1088022ad6305340a9813f09c15abea1f8454ad5b575c2e19548ad57170c32556a99faa11ac7dd56a782c2142c6f956a58e9e0cca66ac69919a95a8e3a78648a5d757549758646a7534ea48ce4f5187323d4297ac74d25e95a860fb87510aba5a7e9058334ad3b07440f080e6ad3733bc1138c2ead331a64248569786920d1c1d856958dca058428b84eaa4574e7c9159398ad27081439184d10ed95a461f4909ead1f1a049fc4ec58e923b12b46d51b0a6d4c0e0ec81e100f6470288bc2c503820baa88ac1f526053cfe33d84c30a364fe2457cf3f222a22bc1fb83f3222d56a696a9268a607022c2909302916b22d4ad4568b808e088ab44c531267d5a1e83c908707ce41eab42c67d0e7e)) (q (ReplayFast.packedGroup 6 0x1162bd4c2e3062d4a8e03092a2af4f168434857a58cc65e8e2778458af43137c0a951b1840a46c29a2c1f301124d12b7bc699097e5bdabcfc67d0e155e760af8188831b145c0c6579b8eae5d4abccc5790b0a1a42a4ec40b25914ee623e9524843b1f5c105865901da21d43b0821d1bc5411e13a90468a9f153c9dc545b8a3e4d2a95fd3b305290ba60af82e88d97195c077949c8863129c1c8420781ea04b40a492be81c7081c03784310e461ce431a91af28b5037606e81bb01c511463a387ff100222b444c84510d955e5e33c85f70e015e562ac848b108a21a2bc9c74502c2145ca7f5791817251ea142c6ef05095e3e3139678af1b15dc2c08690a06f442c1219036af171d242ad564f847201c4b2757898d521b6abc3c61f2a931d34aa4914caf0b1d349d6914caf0713c42294fa39f4611b484b4ed59d763b52bbfd77f1ec55b9eafa96e69c4f389c877578187c60d1ca9c9216ae1f03ccb8747dd8fba2212bbfd12307ea460abbed11f07ea45fa7b9cf730d7a3ddabbdc5e107bd5a4678f969121193b5e2098ed708355de633d90bcaeef17e43018bf6aa73161c2be860aaa1715dc1c7427f84fe0b2aa53c4db02a5001e01e80068443542c110528383c607540aa4b9397262ec416b8bdaa22f2cd42918d7e84f316b415e85c910fe474c3eb8223001a09e20ebc1d7250541ce10680610ec134e601e8d38808f082c0234f958e8654e27c6d0731f2a11ac7c65073890611b483947df8b3a529a150c2d504ea1b9c33e91170fbe0a8288bc7e30fe2445abbac52303e24fe2322c7030e2e1912bb9d14d24165a92bb8c50f116d4dc6288937090b7216c425576f865618dc39d576d856a0542987c1f1261d5d3618787bc8ac716842b28563039e1d54a5584fd0e3e158a0bbc1772e995dae09f91deaed35d44381576783f206b2406c80d0a595d961568302a7c34f8438257638b421a22bb0c705260e1e5abafc3ad2e9d5d76456956caeb70b5cb1457598cc2198c863575582f24dcc22b9754aeaf05e4baac6f506055d4e101833aaea3231c8dbc805236d48fe35384d3247d22ae45586c2ae9f16841b253198e461c8498c574d82e6008a709c1d903c2384c280574b83b610ac2805749840a15aa9aad35506655d1e1be863508651db6102876c896310b4217873103c212c2ba2c1db0a015d0e394871f0da94d8e216842f0e564d8aba0c0a108254dce0bc9372ae7f1bb4378858aae7b18b43db40c5818a10cab9dc03b06d55ce62688da8ae6f0a9410b5735806a0292b99c8630a595cc62ef85e109f15cbe40b8372ae5b00bc1e1882106b50f26327873a80cf15242a280670bb60f22b95c5490a8a151c2a18db506f6366ab94c7530ca55c9e3a986a70da55c962a285430a6614d46b45723880e5c8603780a8878715242a283c2ae3f15142a3865708814b8600d927490e315142a3846b0cae21c49708440ae3b151c2a1846309965c5441d8852ae3701a403787b6878315242a285d307810dce2a4854706e55c6642b84ca8787018c1e15717830214b2b8ac5450a8e03bc2215713881a02aab88c759248d0dd6022837482c700ec2ce83ff23ed01968f880650462058c3b0570f8cba09e2b86c6c1074e17321e3c5d3078d5c2e01e85a5042d5c2630e851d2aa15c1e26b805c9937575c64d8494a54f18b495394228f4703ac07480ed0f455c1619486a90e75548603c9520ae0708142b257018d4e1b52b7fc7590c5a15a40e98432abd70234af556fd96fe19f45e7540985f25022b7dd3b3051d5bceafa8c710cfa357a9efc15f27be4e62b76d5f513ce19f44b855f58cf657d2b74c66b0cce1ceab73cc7f0cfa360a8dcd1b905d95b9639f86e7273246e438256cd8cc2197c39d544183e61d2ca2056ab83da02240c455f38b461a429f3c6e50a1e1c02095c1ed27cd048e091812b20154fde3a1851b0d021b9c9fb8554a75307dc9d448078d4a1a8c2c5478d8e9e201c3c69474aba70dbca174df98bc637e2acac7572db142de30e8648a15f565454b5091a15e42dc2359090a5cf07cc05c874f0c3a4b9a98cc37b247e0784219525b8d524d3a8eac2711acf033c31c8d66a29b1d34a2a50f586f650ba228c7190c95017635384ae80b71144280400180ba000402d50cb8566558a7eac30d286513663aa84d90ac53eae2bf858508b2006c1c64ed78bc20f82755c3892cb636fe2db873a9b43496c0d64d99882e104c2ce836a9a7316941b549af897e23a22b3c75509ba159a2a5c125023e0cac80581e902d64b020b4c9af04ba14d40ff85690e465bd44d7816927a65b842a58d389acf5ba41b3454b89b6134419581ff0a96047c0a48125201650dc0f4816b0046013412d96e524d60d9a69cc1b3035a39540b6967d062534de0f996c68d93170c3648a969a6701241c54ccd8c3e2a5a4d7c1690a6a4f4c0ff8ccd135e50c499c80e7035a02fc9604ccd8a6a4f4c34e8270997b07cc8db4aaf8b86187cb739476953307cc3a78e1f236d1f2e30f82530f962a5e3a396aa94c7143c21c918a935f0d2c1a385870afa183420c41698a6a1a740b448e98c3a1d1c2e1864b112e227442696fa91cb4c6406f47118b865b320b4c1690a964f4c051809b01425bd413891d503fe47040a6416982d21c440ff93d30146026cb7a84db0a96028413891d509a212cc03e834b06ce) (q (ReplayFast.packedGroup 6 0x6dc3fc889127814ca631e883113521fcc4818265134e14248c88347069645ecba09538a323183c4a6861f11c226760fa92ec92fb14d4bfe48318fe6240cc0089a702d2267c4d18831304626841de8b8d26f920c63f9890302d2268c4cf9801134e0d241a5834d135654e42fc915b134212c44d2843922d91fce7bd860f129a0c8c418897d135a604439f8df3133a26a48c8932911921fcca288926a6b3140c38353298a8a15244d38e15134146464ce89a9232226944dac13f136946464be89ad0e7e37cc307894d064660441a6834b13164dcc4d3961b13453dee1a5834d0dce5f9a4cecdf312fa26b439f98110c1e2534191834b069a150c0f88523133a1564433886f10fa51fcbf34df38c1e25341a4834b0c2e189c21689a0933b4ca425e899d300626924bed6d71352148c0f88743068e0d2c1a689a326b24dcc4c5815f0dce46444d284b50ab24fe443388690fe2488ca308df304e6042423784831fa6423c4be82bd1ef54d664d196d713520d344d3885d2f76269242ec52303e21d0c25a92ef27aa1562418d8252a7221749ac88e1106258cc4d64831b04a54e4c1189a11062268c1a6834b26e6262c307894d0c4e15244cf852b3022589a9acc34d06966094a9c9823134220c49b9898b0c1e253405e899f0a5607b4045935890bb6094a9c8349069660144d481f10e86267c295860f129a0d2c1a689a10ab6219c434882f244622449db946f134e4dcc4c5979d07de51e2418c9a7133e14ac307894d077a20c442e5825933e05f41a3834b2c33586490b582386920d2cc02537d933e0d1c1a5937d1339183e12f860eb0430d241a685430a8e15244ea89d109a2541a4dac349069a1344255498d86960d344c693731369607e4c4944513d56076a22897eb03717eca3c5819b03227e43a689fab0331d1c3a489f68c1f097430748fd91fa511448558178c3a4bd2c0ad8150a52148c4f158159212146c4885359a6b2022cbce58138afa161c3098652b0230d241a6869b0d3225f4a2289a4b01f09944d3580d8a66269c4d1867b27cd4ca626089a28c1f098430748d7a7a6007c1a3801706960294209460f91ae267c994899d0c1e0d444d15329a652602e1a3834909b60ed2c00c53104c9183e4cf89ab0afa161c1a389270c1e17f4890532991ae267c4709185134226ac1a389a90e9a600499485fd124d600647081f50c3a2674c0089ad2d5b131cb56580191c22674bdc89a523230d34bdd48d7935646144d088e1068e0d248c8980111ae38a44ce48d791ae137cb4b48d7872626a43a681f50c3a235c19e89ad3006269434c84bd0aba500c435886710da213441786151c02515c0228063004e01643b889a330131d84c03c133087a124ac01c349069a04fc26a84aab00346144d089ab0c3a02e40b4890327d2249a2b3c2050acd46468c289a11356187447080b9232226a4c0080e10f1622747018926b00307b40b48902afff14cc13257f78bf219228c2c63923095f9e4c586e526e6269a8c8c0b903ea038430a886d258e37c49cf8503134e0994481518586920d2c0678434a25b4614896846b232151661a684c1098a12dc4fc97bb13d5482e3a89459241632f2132c16f27e906c648481b113c632bc13297f7068e0d2c2099538836309940d8816f13ba5f9c47383470696104c49a89c30a0e02347ae57f7868e0d2c20c88af13855f9e49a8265036205bc4ee816d13265f9c13489a2afcf0d1c1a5931312ae099c209857d0b0e0d1c1a597e7138509960d8816f13ba076cbff89e304ca268cbfb88e70142270c28390eaafef1d4403e97f726cd0996bff89e300fa06c40b6899306920d2cc0088e73006099449a8957044e4e144e798058c5a10b29c2d457270a5562c01c1b103b6600447397f72ffe278c0fa807d02de27741a38349069627943a6842f139e517430e89c3082217c494b5801affe278c0d8816f13ba15f42c3826f014227944e189350c1e17f4283917aafff15f42c397ff266202844e1860f068e0d2c71357ff836201f40ed88e70d3a268cbfb8caf28f62792bfbc349069602dc05c97f6affb4f4cb7041b183625ff44b84009819e0022bfec1f9024e06babfdc5f108215fe64c1944513b55fde4e7800912ad06c6bfb81f903615fde14b857d24a15fd637292ef0e7e19ecb0ec8592c395c9e2699726afe74e34b6e81aca0eb07f418781ae9fbf3f7c83a829d23315fc62fc92ecafdf07e4a1b560b83f2582abf6c52916755fae09f84d702a15fa634386d8afcf183c45757e589a248d2bf1c1f10a164a92bf0cfd108da45babefc52303e24d2abeec07707c15f6e3a180bd0c4e438abecc5dd0bbe1ceabebc4ef0a75427e1f3909eaceb1d54b3a57d58e621c8c36d43d781920f5aacfd59f23255f4e3ab9788afa3423c2309098af9f0accaf957cd8b460adc34857cb85661a32be4d5550db15df6bbe8f5eaf8f00c41ad57c580d21edabe1c5990b264302be0c65904f55efe017952d8b2616b4a9643d787ae1edabdec62d2ce15eee09f86a709ae12b2bdcc0b909764bfca00914caf6f07c4285855a989f216462755ed83ea57b2bdac43724c55ece32c829b04f11a5e1d28697279d1e063c09510af63080c8f657af8de60c1a21fc5ad29a50de60228345102a1d8421f8378abd757ac51051e5aa2a4794a8c57ad80f217b411e57abadd2) (ReplayFast.packedGroup 6 0x13ac4e689e70a320ebc0fa855710da185404693a112c24614a2b89d8922b0d2c1a685012a3e13e2275c8d7122a13acc0c89fb133e21b444c864909d627ec2fd89bf8b1215f42c385832c25245646b89f913ce24544fa850509d660641d78554922b26fcbff8914937f235c4fc834d06964dcc4cd84eb30320ebc1a389ee89d7235c4fc83af068e0d2c1a684eb26e6266c3a189bf0a6624544f7c1f102be32a4b1d88a58be222924dfc8d713f213ac3a1834d06964dcc4cd83af068e099448a81f12ff632a2275d82311ae27e44f383af003e0d1c1a589f50a0a13ac3a186e51dae10442f889bf118a21bc9499455122a028447949bf91ae27e43a18706914b01f420a44eb91ae279c4fa85890afa0d34344853b137e13ac4f7843922de2294afa8127304d26fe46b89f913ce14141d783470696028420a85f12ffa25363a18fb925aa501a452c347069a4464241916e89d70d3437288d713f2279c28283af11e637c44358867108e21644df84eb02b2059c4cd949f129a45bc19388d713ce161c1a4834d2bea19dc340830d114a5b140fc91eb0e525062452c347069a0e4c7e488a52231527e4f383af0212527c24349bf91ae27e46f8886911221b943a189e70a0a0d1c1a589bf034a10542f8949f0e0126fe4f38347137e11bc2369122937f279c1a389479fa211ac7da48d7928e5b844e688d70a5e27d44da89bf13dd235e99888d6937f279c21c89beb04f0d347e449bf928e608c4ec875906920d3497c89bf06e24502b70c94713ce5b84c1389f530022602c13c947304627641a3834b077a444abc0c08b1e815b861a88b8d137d53fe2358f62928f251c4e689fb13ce44d62c4857d068e0d342fc86892a72460c890846b22d9251eb70860f12c20c8c89a852f13ea1b942a2978107c653fc28189fb133e279c1a489470bf6501c46288bb0ff221e497786952b5e27bab70d1350a5e27d437283e329fe140c4fd81ef128e46262fd8f46a26b5b842c4857d0d1227344fd89e7068e0d34a9c85250bf2462489a846b2331609613389608847219c417886b109a5bbc1b881c508452abe3a38aaeaf0b07d4bc2581f85b24672b87c34b069a21e4a3f86e52e1d258e1a4834d0d321a6c4b15811a866603e38f8df6a5a307d4968580d8c3e5ab2b17c6272c5d601634d8984affb09bc25457e7afa2509c1d7968b0b8621eabe8c349069a1a6434d981eaf031d0439f89faa7df0c349f756198a8e15144f4498187c615f42c383470696184cb0c495986920d344c0944513a105960b292de92930d241a68949288a256247ec349069a1a6434d88fcae830bfc18081cf0e3e0ceaa2ec9e9288a261a971d2e310d151662319126a4b311747db50b5afa211dc22f90b4a2b707e492c81aa875f517425983470692456c1d79459136d509e18e83230c1e25728add15b097612d4a13570f93e24dcc4cb56978e9e192aa2cd45913c55a2e30e861f13aa46144ae545d89665a5c8ad968b096e12fca2e568b936212e4b6b89beacdb0d2cbc0515b8966456cb3689eb13b612ccb4b89b3098a5b5c4f7566d93b612cc26096971365439e1f490e6ac671d5497c54ff922a14d44e6549f824e57d2a13d42713615176b6b89e6a84f12ccb4b53cda79a32f2a07c08b1c1d4f5630f89d6a79f26549b989e8a78307bc0b08186a3c31b943a28704a2c302dc9f4515b86920d34a834fdda84e51827bfc08929fd077e0ef873a92c7258ca2289729ef70ad418d47d9857a1f64b874df38c1e255a3ecc7d923c2262a4e0c02d293d26b60b682fe9357151c2a2844881b7062c0f680da8c17608c30549a3868e0d2c4d1913293531d0cb1d49a5868e0d2475e89a52d2e26a415b815293531b64b3f89be934f56349e749a58afa005c10b49a39ed60fa48b049a18c3e18744a891851381267e30f861d13b246144b0498b8b665a2a4a6c347069a3dfc8998fdd08da461a493c349068e0eca481c26b095123861a4834b2cd920c605b87f383ea037a254c4a9106226a43f989030a061424c0744a9906226a43a1860f129a249c47080b703ea156c4368615095201f406f4927931612a625485f1068e0d2c20a8926931712a43f989030142249e4cf8603124d12a64d1883113521fcc481898b04ca269c2848df30e86150c7bd860f129a0c8c254887d10f221bc3fc88bb0ab6155438081b708c213aa254c83113521fcc481898b04ca269c284915b13561d0c7bd8695302212a44d6855510d2224438086732781262e4c58df322b626ac41889a90e86150c3f989031ef6183c4a683230a062684c068701135a19cc4d2886710f24f0634a87530da926962818f7b106226a43a189a10e02268c1a3834d0aaa11dc23091189343268c2818df3106226a43a185431ef6183c4a68323118a22ec43788790aaa1a54254c4b3096a12a44d2498b906226a44cf915b13561fcc481898b04ca269c1a5982328ba26824c5c8311316138c29b537d83ea4ca6a07855a9317262c4d351918c26485a4c5c60f129a1fcc481834b069a546c3958349085a268431393731316183c41889a9133e147c3a1894d0392249a8adc8311352183c4a6834906960d3431e93290a064644b3689a126fa267ca9c915b134e249c9b992f113154df641889a92652140c307894d0c3e1d0c3f989031ef614cc4d389a30c924bb4ac1889d112a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c07485890afa1a2418f83af003e005c47498011216151c452887911e202b44d148f18c2e0f8c2af89073026244a474c60b038e0f8c010853f122a04f4b3e8f069083182c1a684eb01d200841a588fd3002546cbe888e109521c7c474460b8576071c275867b0b1215f4344834710821a642c1c58322460d2c8ae83e30afa161c1de83e712b2182c8c14841838e1494275867b07c616242be86890b0e0d1c1a5884111d7459489b83e70c264662420c349069a5114275867b038e0f8c2c4857d0d120d1c29e88412cda23260d481a5251d2106b0c85250e7e1b9c18f98231082274c45288790c4e256c307826711d602e4979893a914b19ec39f961e9083149433d873f0aea27442768859119115d629286e7068e0d2c1a684392ee244ac8af885907ce22ec38041c789d61cfc37385890afa1a2418f83af06920d340e38575300221044e189c70cf6151428788a5288a271434c8a6308725dc48c388590ff2157c45d89a110fa1c044e58617118f17c432948a59082270c0e385753002271c27583af12fe1a6c45289b5138921060e3897d0aeb071c27580e9121219ec2c4857d0d1215d41d78347069243fc86e90d509b63ad41cc89048aeb5ea427580e9121219ec2c4857d0d120d1c1a4875d25f21dcc48241c7838e06de07484eb1222242433d98150e7e1b9c2ba8f3f0e0a06dc8dc457581d213ac488890911c2183c47d822711f108767c69064838f071c132821d13c627c42878840843b071c13280e909d60ebc10e88f103622774284857513060a844638971061e12a2478c4eb0b1215f4344834706960d3433d851b252244140d18412843b09942c4857d0d120b8c275801f0b0e270c4e3899b0cf62384307824112a24114113892e838f0d2c1a681c70a6e546c38f84eb1386272447084a900420874474c13d2db23c1a10ec34b069a071c29b951b0e3e13ac4e189c911c212a44bf82a12db225ba0e3c50309d61cfc373831f075e14cc2ba821d11e6278c4c18543038d08762818533043a13ac1a4834d108223a434a93c691d3140c47485430e7e1b9c18f83af12c123a6470860f06920d2c1a688e90962235c9ea895291d3240c470c6e703ee3cfa463c2d71c5d2106275867b043a1b9c2c4857d0d120d24be889f10a8a059c4209335118e27dcc1189d52c4e107c8a548c991765822463c67b0e7e5f9cc0189b6908319ec39f86e72c3908762ba84eb075e210410e89eb2fa227c44c488a592be216cbb8421d89d615d4420867b0dce16242be8689068e0d3410e898505423cfc4b981f7024e12a4187928e90835864275873f0dce0c7c1d788f313c6260c0e3c7a1139e1fdc401887d0c4e255c0e3860e8aeb13ac39f86e7063e0ebc1a4834d288a58642ba88f313c61e844e787f710fa189c4ab928d0c1d1fde43785548f430ebc8c288e13046255c47389e5229a187c965457586920d34a22961909d61cfc37385890afa1a2418f834b0cf615d44f597d113e25dc421c87f922be453c43e841f2d162754c1189f68aeb13ac33d8349069a511415d873f0dce08744f48167126e3cfc38281f71176183c3f8923312910876b0c84eb241a1a6433d873f0dce3cfc38281f503ee22ec475860f28fe23844ad862713a5071e16b919c81d305f41a5834d01d2140cc0a85170a5227749fa84f9039e1c7c2b440e989d61b9c0be83af0042005c47880e9025a5bb44b897750542278c4c18189840a47b2074c8f109d60ebc14b80e9139e06240f881ef03da278c25488e7136a1d7497c826f13b626c447489e4831303a4c1088f1139e23cc275873f13ce071c4ab860f031218743108623236e23c44f2860f11b213ac39f86e713ce0f8c0af833d118e1c1490794790cea15d4133888b11ce3dfc30241898e7e1b9c0af831f119a58843d088050fee19e40c492ab2b8e2704a3041c78dce057c18f83470696189c46688c90f4222440c488a528f103a647888f309d61cfc37389e702be0c7c19e918511c2608c4ab88e713ca07b405b861f1082071c46696210f421f543fb867903124aac922825328c2018401680e9045a0874a384841875e0d241a5834d1082278c70a84b1085a586430b81cc91e316242be868913ce13ac47883470cf60d34947817d05c627bc196831693df05f42be801f0b0e0d1c00b834b095209ac3068269014a1052478c5890afa1a240af86e709d61cfc33d89ef0e0a23143cf83af2eea008408495f9255a07b4254936b0f7a09a44784057808a015a4f7c17d00420d1c00b834d220a4a0494849e78dce279c29585291385279e27589d913861cfc33d87051176231c3f8880528ce183c4a89451125d27660be8980939b151cb2247658eca0162479c4eb06920d34479490786920d2c30b861d085a241a4dfcf4129fe3d624d0c74706920d344d0887d0d321a6cc0e89c4933f07d4af6808d27ad266e28285071385258643c88670aa9257e21c95e291e71a6434d97f891af1874313895e8b070d241a686990d365172275c3af11ae27e427589cd0b0627ec4f385192baa21b444c899f30325fda2c1c8d713f2279c27589cd0a320ebc1a5834d11e627d49b9899b0e865804434889128f213ac4e685890afa161c2c186032c2523ce46b89f909d627341a488f324be27644f38519075e09bc2548fb910ce20bc9db982491e723cc4df88d713f2) (ReplayFast.packedGroup 6 0x5e1de85890afa1a2406d84eb0cf6392c0e38241077e107c39f85490e0a22ec43c89b501b616242be8689003e03a42758021002e1a5434c82cd132a271413e816912c604b447e81111fa10efe1a4914a877b036c275867b0e7e09bc120854901d20ebc1a5834d132e509cbe8937313e21b9438288c1117622b4b87956d0c4e257430782d905ae25e41de898884df0d241a6826f288a0ebc2a98347134a0ecc27043bd84fa4a6a137c3af09d6036c28d81b110da226443588ad01d209bc4bd869b2ada0b5c30784a9129609ac4cc88bf124509be1d784eb01b6146c0d8886d113221ac456886f0e9209042a4834b069a4dcc13783210d3655b416b860f09520ef443e86e504d627cc701893a877b09ac46b426f869a0d2c9b983af09d6036c28d81b110d222441378749130e1b943824353803e03a41a5834d131e4dcc4e3433d875e269214ac43904cf124c0e092de8483090406d85890afa1a2407484eb075e0d1c1a5834d04ce09bc891916f08ca11b48be89470e7e0a544c889d526e606c44e9853b10d2069444884150be24f9a14ac2670b1215f434484eb075e0d1c1a4834b069a608c217842d0962076c0f086170e461cac280853b13da59f40d281a7082a37dc2f884a92b0655c2137c0db0cf613aa133c0db0b1215f4344801f01d213ac1a5834d131e27249b9867b0a3614dc8be42418c9a26d4078c0db0b1215f434480e909d60d34c0582410529036e07484eb06960d34479899326e61cfc4ee85450dca09bc06d89cf230a608c3d0895713ca278c30f92070b86099a06dc0f101b6099ec0589b081b7138c1a5834901b644fc1cb915881b7138c275873f069a0d2c074899326e6277437280f104de1514479801f138623642c4857d0d120cf41a483bf0aea19e433a8423228213948a2853512120ef430e86230c4e10844f2887506a6255c133880911ce0d7ca9b802b01b50ef6137834d069603a44c9937313ba1b942a284eb0e7e23cc1d7887d10a220dc7aa83bc8aeb0ebc1a4914b083e0e5c43d44e381e20d1c1a4910f301626c4211c371077b26d44ed40f186960d1c1de9113077a0ebc275834d069603a44c9937313ba278c28481b110ce216499a86e509ce03c42a2873f11e609bc43c86230c42236400f833d09c619e433a88750f522024421835708461112271c5890afa1a240e343bd93c60ebc275834d069603a44c9937313ba14240d885450e7e219c37288f304de21e431389570c4618842c4857d0d120d2420f8421077a452c275873f003e236419e86790cea21d4404835706be54dc01595cb04be239a1dec3470692443a1a9c6790cea4b3a137c31d064637ca132c72325f109064d98439131906c63a48554803f007c0d885890afa0d2c120868922b909061a3834b069a444c2359154838f0d2c8ae401f838e06c41f180e909d616242be801f068e005c132826f09c66004344867b0482029ca39912306a2136c4c6426f84ca071c0d883e309d616242be86890cf6090400f801704de4cc465780a684df0d1c1a688c90a7909061a3826f048109960d8852509d603a41a6834b06a64dcc4cb8749075e06c41f185890afa0d1c34489150dbe19ec132912286ab1a6c16b86c686a706c41f184eb0b1215f434485370cf645f20e3c1b101d20d2c1a681c713324dcc4f9835313da0d1c1a4834b069a12c44eb83bd22260d44c0189bc86a713ac0d8867b0b1215f4344834d22dd0a5633d916e84df0fa48914241868e0d344df41c783620f8c89a41b7a19e11ac87941b186960f8c00f8347002e0d4c4ec81b1036e071c254826f06aa02a490b41c781d2264c47984eb0e7e0d4c4ec81b1036e608c4e781c711ce02e49de8934838f0c74c1189cf069a0d2c9b989dd0a261b942a2826712ae189c43c8582836f24241f195392cda06a487741b18b1215f4344834d069603a44c9937313ba144c48481b104820c34b7640e9838e06dc1a981c7036e03a414a88f309d61cfc484980113ba144c373857526ae21642c1c8bb280d15d6484980113ba1514373831f077a273c8c2982312ae279430f93be852b06dc0748909038e0f8c275873f0b1215f434483af13c6147c14a96ed06a615d4254830f036214dcc0789148aeb51e496a8fb8852b278c1f18347052a0d4c1aa913c852b0f8c37383af04ca0a541a9c60312690a561a5835522cd099628f83e725c65802120c3e30afa161c1a3834b11d506de0e385890afa1a2417184eb0042007c2c3833d068e0d241a5834d0cf614940db829504ca160c307824106a613ac0e38525036e09942c184a907c614dc29f89150e3e5b642ba458391c25f4439f83af11c258244c488c105ae5d722bac265038e0f8c29f84eb0cf616242be86890c150d562be85870c25099627581c7036e2604c0082e30042162414a85250cf615f4344801f0b0e0cf41a3834906960d342c182650aea183c120860b06a745948c5913722a641dc82290230cba03cc1a983550b66176c740460b87c615f42c38347069646440108347069a06a4a4b928e8b0719ec1a386990d36160a2bad80104ca5d3425442658a4a19ec39f83af2c122304456956d05ae261c4da8575130906de0e3852509d619ec07485890afa1a241a3860b1082099489b93f506a207640db92b112092106420860b06920d34a2281c70a4a13ac33d83e30e7e)) (q (ReplayFast.packedGroup 6 0x16d60eb85b48793075c1e4445d83ae11728a7c1d72df544fe0eb97d8a26b075cbd5512f83ae5fba103c1d7040d449e0eb964ea21f075c95f50f383ae5dba86ec1d72d5d152e0eb854aa0ef075c8e4506583ae5ba2823c1d72d993aae0eb8eaaa047075cb82501f83ae49720fdc1d703f5402e0eb93b29fb7075ca1b495983ae25627ddc1d7287d3e760eb920081eb075c07a473b83ae1cea0f4c1d703d13e3639f96069eb3057c37393e09b4307e46d04f5586ce321a451c1d713460e32341c59111461a0a4f7c51f13dd3c1e332951698e731dc25e8c729d7b12ec6d345b38b6621d2752c1612fc53a0626184b9193d38d664b84bd192537c62cc8df0850b0a142c54e1f8e5a15e49284e1b807a47a244dd58d113538261488df3802a085a6f8c29d203d36fe0768dbe9bdf0e2c20f4deb8b2600c41af4dbf9f2e00c4a744d89969212f45a84d7d86de0eda656c61d0e9a1922654c61d0e9a4c2c0578648967315e410b4a9d817218749bc4a63897e369245ac1f7097a1a6445a49fb90da18543f949f98a362a723d2c26b062502f618f80bd0f4a48ca4fbc47f06b127d64f88d890a1e35fa4f8c51b13e127ce4f78d890a2e2cea4f8c5091af927be4f7851d2d7527be59c8505166927b600894e293d7130c94949e981724ec24f3c6810a521c1214ac8c50ff22304426829490831a84af144ed89da2164433960089d713acb1f82cf0e3e21023fbc74324ca1fdc46243c98ca20f224f2c6070c12162a4f1c2b32ec91a1e34386850b15277614f86ca93b71014ad049d982f21bd4a9a83032f5a275e0da937293ab094438b92328feb1fd4437855a93a7049c0a949d18c0607d4a2d49cf811250424e5c38f1c51272628f939c938f1d042fc9480938b1df4a4c49c3804209c24e0cfdb23423eea4dfc6a70db526f63a6864a936f02dc4c249b58a42503a46bc63d11ad26ce91196aa936309ac18d49a98eba4d024d2c951029d268e0258e349343145cb6f499b8116486a4ccc1790dea519422b8302932f147c91e499589be54c24c9c08926cd26464be81ac931f1c7c9ee498d83f24a240d5498b819a008a4c4c1f51e7d261e04b809d12a126160fa92d29307532c1bb488d809a008a421c84311192606035964092ff1b94284887910ce155a2c1c11f0b05173625a96a08b97147cbf8456d8b9a15b42e5485b805201622dac5b51b7d1936326824089cf5a6442d84e6916b0b6445a832e802f005cb9f4177802e05da4bec0172785201e00b88068247005c091454b802e152a4bdc017270125e600b96c092e7005c7ce4971802e4c0a4b7c0172d65258e00b91c292c3005cb15495f802e386a4aec01728c5256e00b92c092b3005c9044957802e44ba4a9c0172539254600b91c08047005c011458b802e162a4a7c2051959252e2e1947692934c6497c46438c861c643614947880654ea49dc6a72fd6135c15a86d6926f1a0428d87048a17142c70449359bd637bc0f441df83ba077a47ec1f111f924be0f889a8877b11cc1de492b8c3e5a5a493c7472ded248e1f4972c922b07dcbb940cb8196013239bc2570e6d244e3a895bc886316dc21849118cd65e0a485c4db236124262cc93b8920f04ec902427f828209fa3efc3ff0fbd05ce20795a080b705cc02d43d78c620f5a482c0172015240e0f892a491fb1d0c65448fb8a2e57ea39bc5e70e6d23e625d962e91e71d0c91b48f18cc649ea28ac5270a2923ae066967291d31d2cb0848e782ce505a471c08d0bfa4a5a19ec74d0679238610284d10ad523660f8923c91af093413845b185d616c417648c985a6411a452c70907b9211601794989083074419d45b1845a16c2173c13f2e0d0b0e3a6861d25ca515a160c2e705820b0c0e647cd8986390a3d0c74519790d260f9874f06911c2e0f996a48e1314bc1f046c783c2096a33cc1f32de119d63a796b68c9b216c45b46238c3a07dcb6346218a2e4782307c5212739182e15e8f168bb71d042fd87028b131d04c0d45878c66096a2c1c017040204949609463012e039a2bec70b0e1a1c222bac1f10a465b42275c7290e420c249ec830289cb18e4b2b44e3873200ac15e898b298a1ed2254c30305fe17ac396445d8d9e1b4439d4423965a145c6b4442188fe11b4858441f8d4a16e208ac03101de04541ae43318e8a551c1984395872a3af21dfc5231179011e2d98046877b11dc2309126875f11cc238845d22550d4e0f881ef03da29ea1a6c53f09f50d2e1a58ea5073e43421a5c399072e3ac21a4ce1f2d490d1e2cc835c867b07d49d1426f8ea24ea2120c6a112bd005e32689270482005c13484a9075e269426e96a1136d090600b892711c60cf426e89b704820ebc30784a9129e09ac4de97851255090600b833d09ba26dc1d7920b11c5071e3ab875304e103c633993f881d30c740b0950081b71aa41684021861637da00fc487108a1f3200bc0170042036c275867b0b1215f434483bf136a007a00bc0db0a1e005a010c02101b613ac33d873f04de09042a485890afa1a24074834906960d344cb94272fa24dcc4f893e7229622ecb87841f22b900861a58347002e140c2f880db0a1e10441a940178b1215f434480db09d619ec1de8e4b038e09041df841f0e7e15244da801f0dca1c1400b88bb10f21a64c02401f848203a400f837101e1007e1a5834d279d) (q (ReplayFast.packedGroup 6 0x47fc29d570785224f8ab82cd152d4235fab7bd6f70a1e14a45ad56f7adee36a2b7dc3b30b6a5942b7bc5090a2e143c5a652a7a54e508cb78c01907215bb68238688add3260499c56e18a463e52357c6af0b715b7e27983c8ad9f5b3c85356cd864e07a2904c033203d108e9048422ad8b1c9c39c8652ad83012c09f83908f5b16b43d6950eaa4f1c84a9355c7854a571a469c04511a55aee2bb85810d1158beb17897893bb00a44ee56b392a2008c07a8150ad5f17ac11d4e899d12090c73050319e5e090c818502ba12e3c6c121902aad5740b478f82432155011e1a08046a35b31dc9468c5a9e5b46b479656a99a0e5a846ad52cb83ae4b2c0f456a3ae865c0475551ad87de46b281ed0d31d660e948835029a10e090c8144f3d9e7a40f412195ccad330a94adb5697a10e3c641fa9078ad17352459285232d0735249ce8d02ace704fc35a566d8a064e72989c5df0c2513b66828d0d1a06336c2768d0a99cb351c6118d491a064c4c67254d5a9aa0002b2bc21112c122d66a28c6d1a06353445a8d48ac9f593c14d829f1f15593e7e89647853241c2b22c5e10f6d590618b964706354cee891933b1f6922be45796e6ab5701d4ad5563f8a66582a251c4a30e7558ee2f7858aac5f00cc0a946f3813e02644b946ef860e1bbc37941b190de06c2b15c12912c12be65918ae505aa2be24c0c0331301589e2fd9442ac3f0c9c39d94cb9f3a532ab0ec6ef060d4f669ec9126ac33423435e9122ac27166cb08d13f0c19578e2f595e2ac1303f427b55b78dea56dab03c2a5060e05d40b8896e89a71d5c26955fba0ee02b27a8c19b1ea1578e17c823aab97419493a55c7860e0c5a7b5c3cd0f6d2ce611c823b00262ce27a8d3ab03223d427b3cf670d7a3daaadec08915e91aa63ab86a8ab3f075c1c75571803a03426e2cdc5042e004400a956f071937162bb857b1b8a0e32aa3c69b2eb54c0e01c91cb260554eeaec8452aa73504439d42cf8e520bd4167551789aa5daa7a8c57711453cf679e96a3074a3d42a80c1d7071544c676c9131074a464a79ecf3d1e920e7c73154ff88fe3edaa74cfb709064a42a71c5df29971bbc2c5454f8a9e1abc2c554c58a462ba293dd27b1a7952d60fa8ec58d360b54762549f94be0b5c53d494d8a122532a4ac73f134151cea398a748f731ee402c547395460b5c52d5471806a557aa31ca4d1546296c1508a6693f314244fc44ed8a3e13b2a2ec51b26951bce379858a85170a2c18386f508a54fd62bf93f4a8b7460c35e917e9fc7512cacf48778b5621da7dfcfe31f7e0e9473f5451882a14ccab54f6588da120c7b2543fa0ca3bd67dd92749ddf3ba477a846b1ddd3c8679086bb1e4950de29f97d70829087e10f9427a84e11fc2409098a84f424c24190bc843f087c7cc941988fa3e7a7e2cdb10a462d427d9c51b16bd39f62da838c9ceb39d47de8e7d07323f1273ace75074a0e5c73b4e759cea0e7c7d954178d7a452c1cf8ed2a8231ac4356858a86570cac11982f712a207a2a07c01702ee13fa2f4c5e90e754fd62c286b4a7bb1ad439d53d985ee07a29ebc66d0ded4f5665982d51a214b5679b92d51e554f3e0e981e10de20532253c04b094d4ec69d893cf22121afc87d53cf8d7a1b0487f53c783f206aa7d6d1a121f211fc7d653c38ea61a1c9dcc8070da94ede048808d141143160448b129d4f05240a581e886970d2c75390c4a767577c78f4e6b9ece39ac7a253b1a112421435d9080a7531af42c897b2a70744fc30944a1876612841dc4285860a1bcc14253818ece485a07bc0f724014d5e03580a4a6831ad489f53358b3e5612998d7a109be5f2298cc08916294c0e1a68538a5a74b4c8644883910643f2142c21305094b960d0819703d14b7e2cd86129d4f436c1d28ea6a5ab0e9473052d3a1d60f9486f52cf92a244ba965c4a107154b0683b80a8a57f54c436c859b100d25f64be81e8a56303e401152ad82c21b949f052a58b42525294ec1db03c2041a940ca59151a0b5c537527b85aa32e25bdcb9d16f62df4932c2d704c5497e50f8a1b05ae28b292ec01709f11cbe39784fe9987343416b8cc2a0e752d4839877c89ef402c14841df89ee077a926c01709fd31ce63984c7097e327a91bc17500451c3e3878bcf178e12f45e552098a4614245954c6b8976318a253c4a718d5481603b83dea403084c309495d92ba039a8e6c1d327054726194813d03d1470e26e87552f11470609f81f90a960532378c1210252241221ac3d30de25d1421a44eb84fa0c2427551b98a523e328dbc67b0a5215f28cec205027e5a0a8c8c3090f794166482825a9fc301141cf885a9fb30a5cb854faf8b224732441cfaf1106441a7d7d107074e3aca441d70b1fb20a5c2d28fe1110622143bc87ef210e3acc16e900500860af442d905928523eba7f0d70b210e3f647f0910b0b2217242d690049fc33f6414b9555055a3ebc82c8fe10fda1de4759802929be40127f0c2dd057a40127ecc6c1210d0d1e0a384568237120c08d924d068d3f0680f818f03d13ede7f08fc11fb211f47db4fc188ca119c7e04fe1ad523f828c2c07503d11aa635486d4a2cf1b9cbba516583fa05b418581aaa2bf45545e685f9178145562fd86031a95454e1ee83db0bd213f24d1c59b29fa5e6432f866107921832269c6a709a61b6a0ebc1d71345) (ReplayFast.packedGroup 6 0x50cca9a83d8a8a3469c79590d307ee433a8fdc7290b72587a85fc53f1171428ea28841aa14300d48fd96352c813ace88390d31d66563c80243eba1da3aa4864984f1ff90f961f283eb07e242827fbc1d7004539ce85f90971fee39cca9643e5a12e42ec1f290a2b0df421474e90791fe261b6015952cb0d751c401a9058a553194c1d981d72f7942ce30186e7255102f60af80bc9f473e8c859489b9e563cdc77d889b1cc15a5eb69909f006a5c82b43d0772e6949c6b4397212d2d42d60ed804ca11749c42e343eba1260fac84540a7a0ee029a848d09721260fdc78d4e81a16a4242554d06508a52a6e54d8aa9154a12e45594aa9898612d45544e3584c63a0471a488d80f625c4446509fa13e4232c34d6dd02a5619e90d88c4b0cb6194048808d1419619659a8089151d12962528ef4b0c70694055586181fa0a42c2fc40f0155617605c93bcb0b70ad4346585984061d6c19d58578c5a09b4b8d9396b0ab0a5c18d49538e521a8c4a958538672578c39d4237846e096a71ace3504c51896312843483bf077c0f44fa19f423e6423d9098b0a3051c1c48e570b6e0b42ac7c593309d54bea8c952f0f6a0234ac7584fab1a2192c24c63930916136353838e859b0b3425382cab09735546b88a8d282a2cc2c24c0cf04b5611e54480891659611629d84110155610eb9d8414b0831cec2da86b4a9535044166504f8b26165c85f4e73805600c47394fa188ee11e47d24df19f4242548608df1209d0d1e1a394a8a05340a478c583f8bf6346ac1ec17b03ad60ee17d817ab07301bc20841178f22045a057d0b7015e38024d0c5fb0e822682c1bc801306b2264c194f219e423ca2b29c2572ca560c6c188e02b06717ec32358318e2e176a920c5fb0bb64904323582f8c3e4bd2080c10106095f763ad8df6ad9f03f41495459ad9e423292cc95f08594686bee8d5a938346844e0847524b127068d0945913813eb67d690ccacbb1614b2e582d9a9238bc681581db03a0e3ac15cd0d0a12342abeece2f1a0d444e20a841b2fba157c2f44f5d8e864e227a9cf5d1ea6444ac14c95704b5145628a8b4c99f71ff444887fb0fe260a467d8cff26ba36f267dc5fb0b1233eac14cbef26ba2ea2c13ccb91a6a34bc3268ce0b04b2ed445e8be2b047115c7db582185f20c4ac0ed24b0b6959c631c9670b03754841b34f5387e63d4ac0cc0910491063639f818cb02b194430496ecac07181c37b83c8a5230764b01512b82ee1402447c01709f906560cf819503d11a2e2bb868a81fb03f44474fb7a5223edc240912ab0271d5434657a3a6da1614bd141df83be3eeac08d1b50cca5b3608080fd2d9a0a3ac07d5c3208d17a62f285e8b01713bc22a5805a2ba0fa47b151139e820fb48895803a23e600c8ac57ffaffe5eb27a3c7171e8d54e61949538b0070fa47af5801890636fabffd42f0ecd5fee39897faaffb1cc4395867112bd1c26384841aa30f11948c357fb8e5619c2b2ec57b0c1958264af843297472f5c5c08ac30f322e8ab01c1d1035536fe14e8dbe93bb11bc4ee55a78a52580aa79c4b929e50a562878294822b11b408a49378e8624da96dc1d325b503a60f780e88a9707e42a5522f8bf6569a3d7c5b70f5d27ae0f19608823700c408d43558e960d524a5c747129522962f688a4886b07c491742878c6210d20a0c141050d252609e967c8ddb1d244f54431899e2522065c13b0195012e025843080b71bb402d445989de0ff42bc83df003a15ec22c53e5854a0bc42bd85792cba08fa9e6c54727c91b2e0f693cc8443082c11040e98a8a03a22b9c46f0d950de62b9837880cb083403247a386421e8abfcc30b30215fd628897f48f03090c3c057978e8e5e5abcfc73f2f3d5d866288c8311fa2ba2b1dcd1d0cf63452a7fd1350a562d325e9cbdb17ae12f45e9538187c64e027adcf5b22e9427e84f90aaa9d319643e047098e121052452c0791149455e8468f9b090642b27aed1571eba0fa488e512b88d253fc89554078e7e5d829ead2770a01331e9ea82d3198d32d616c82d519694d56855908d07e2429a850c3e72141223e08081e88127024c44791f29b9712f46bf4a6394c636c20bac01d02ea372a67dd40719f54b5e3a29354a4bb419492e495392a658ea954c51f25ad4a4694894e925523eda89ac5530a3e5fe275ec4c1098e3af27ddcfbb22695fe628d9116a5af1d0c96b9600a5c71d0c971855aafef3b3488e83a522f15fc65d78bcf05b22dfabf7cbcf175e0b5c5c8454f8a9e1ceabf3c033024e02b2bf1cbcb04de2eba04ec07707b5025e04b809d00455f662788536af072144120576faede5e0c5e584c517e95e0e26084c3179d5dce1378bf497db5dcc5f68bf509722fa25f6d783096a2fb2bb9cbe72ee62f8abebc1290242008abe8cbd72d422ec2bd9d13f25bd1c3e259921f0e1d5cb630386092e595eae5df928d17e9261e0a689872d395ea65d796a1179518ae5d78bcb178e17345e246298c5218ac34395e0af335194bc4c4572b6d5e0e2619773897a2f82bb7cbc517ce131c5f155cf8b6a567a729c653248e394aa7cc3ff29f1503e28d95ce87030e041c1940e8e5f077439742fd85fa4e52bb2c0152bf95d76b8d8390add35ba47534301860a05c427b8300aeb71bd4afe57458b365bb2b9fc52316514b663a192d8ae5b268c9dc570f861a)))) (q (q (ReplayFast.packedGroup 6 0x2f444d841a880b5a8475981f50a361012759c523140d3a267448f369ca75a6418b489b87c6421405e8eb326662e343ac852f262a491c4c795272d8a1db420a91132ad6394c9a7801d301609ac44d97eea05f527c5594ad5963e0b5c5804a33a73a28cc044832f83ea2b541978b16946728cc5038a7306a65f6a4e7c1f5139d3fa6862939d308d3ace05e898f082a3acc13582612f5a3cc6b618ee7b0724a24b204eb3aa4e4d3c05e8415131e0f8c842826b1d665fbc13097ad0a7650dc27a889a9d6702f413584152a4e4d3c4c7850307c642141dc84b30a7650dc27a82612f5a5904182889b313246149468b9f157e62745df489bac82226c744ceb31d12090c81a902f2b1e3fa244dc89b1e62555477351fba26a5fb2850c63d30d942166d880bd2d2d36c605e81ea865f02e4bc741eb8c7a0f8cc3640bdad0e09b405583e3017a54fc75040bd865e5a1c327826d2e6a5c6c034806b04c209ac05584070c12559405e8651271e01f40a994a5096636c48428317219647ec992985107164b2c24c81eb1f6e46148509472a10b09b4055904d87c63a86b6183ea9b63054c25994a5065e5a1c327826d2e6a5c6c035826104d602ac20395652b3602f4328938f0be213541d99651302a572c2db84fb1f6e4d3c8c294731d4236c46d4949516993a86a3981f508090cbeb43826d01560f8c31e832f2a7e4212197c63d2d0e09b405583e3017a579c750973500d609ac203959b0ca24e3c03e8153294a0cbc2119325062e4212197c26b0ca24e3c32785f104da1354c0a95cb09f63edc82696f72bd607d41979448b0730ac418d568784da02ac05e9686ad6f34a466782d71b615a1ec1c9734a14310146948b4d2f2636a2202d6a1183a61d458c40bd84da02ac05e840f2d8a09b4019807d2b364d5c9cb985700d23a9c1dc97492aaa4dacb3193b1309502f6135826d017a05cc4c790a0817b09b4055840f2a4e4d3c20291cd2e7a263c1f1986f30b2529494481530a0601f4136959b2aca61041309635060a611499982050eb214bc73696872fde4a040978e11313e07ccb5b8c2b19d6355459886e701795ade3a582d715f65adc658589f9a22341c5898d0b2fea3422c22d56507d638a41c584990a026112c37c26d0c7a02acaf383e330dd61065c684d52ca21604afe853aa2a707a4ae5807322a5112e1e7844b0b15587e93d826318ce0b5c625529594a229ec16c8ab2a0b71d2494a87490d853ec65468a4705b229ba624c26318c20b5c6244669ac3e1bbc394849f0cd261027c3cfb1053e0a6c7c34fb19f620a6482d589d8cf6459ac4dc73f26d162665dd8bf505ae2e62c4bc49b30e614eac4ac1d703d2228c0648022b127075c0f48071004549ee93d82d305b2335abc0c3512f0162469e984e0997f32fc68182d71a99623e4748abab11b2544026588ba8224d3ac44cf5d2cf9621e6818d43150235346a294f318d9621618b82a72b6d410e1358b7aa07f40e481f9042a30b2e5c5f382d717693db6093898c9c5f254493c4cc78a3a38ba623ccc7188d32d668e8cb518b933960389184988f311c13144ed99ca13b47b6874526d2309ac41d3cf04b5311e62382d718b5468e8d1959b802a566ac40d2b527b13d76051809b12a139663ed8089169a3d745a047db8fb63962c3fc14709c161f60a4987ba0ee4e5ac39d5b72f5a4dca445c88b23c5613672682b329f93dbe9db8f6e9bdf09b4a4d97352aca4f0cb8d8dee93bb1af42c889dca17300d485c4f379e563bec79b958f1cc105ee1c7817b2b3d5bc624f984082f700640bd4e6d8726263c92396c51d5638a2735ce6b2de239b41d08e62ade30e8c1d38f48a62b0e4c3ac8415248e549cb628e7d0bd2006438449538426254c36a82b7219606ba1ebc3d72de147ee13690a123f60c5a197c24b262a0cbaaf5cb190a2e349a9dbd3b72bd55a5e136863d2d2e61b2198c7591a063534a1a8caf1a86351c281867b0dca0cc2b00ced308d63b22af9c4571da94e16352984c9f3b3e74930d5270da93e7618d831302da1d4c2d186cf2afa3e74009823d24c21a4298cd2751da949ce3a986cf2f6542ce82395f29edb5a848598cda99bb5a8466e96010c0649ca66ecc1b14e233749c28d129e2f3ddc78493a91e2d3c4e29f96a1226a3c14c39931914e13c167898f051eda4ea47b85879a37a0eec00450c5a18a29babb4c7b724b203341c754278e8a5da2778c6292e5139a6bab853692a71a944a947db9cba396c7318e690cba0af423687da9dd33b8c778958f1dd149c6136863d210a0f8c9385085a10a41e474e83a530dd506686490df07ce43ba6dfce791d723b4c6df8e969f33509c7cc94191f49561e7808f411ebe561c73355dba426576cbbe5049853a4122c3bc07307bd61d605b89ce9cfb263c71492471cf961b6af397be9f8f3f1c1ad575d87c6184c85dc3e30bc214fc7a943eba1da43242c983ea9e63226c7988f2aa17302a400c975ca1231944af185b5254d41364fc8a9ea01701cc0f44ff5a016411c15c4ea1a12642e4750986d1fe93c9e84990bd1f3e046c8264f23a1223c8c1f983f521753c8e79383f11e4561ce046809114225a84503569b99ba5a84b4d4cdd9836089c66e5699ad320c6ab03c3172c0e0c6ac38c2612f595efe854908d1fe65efc78f584f957e022c50f552d9e5640bc12190d287b3) (q (ReplayFast.packedGroup 6 0x3edc8c28cdd2d6d035605e927903f2012c94481ad1eba52948e691eb01aa087c135803512a201bc1f283311169087e06a80bd009649fc187821e8f5f2f146838d43150a61746a7421f84da02f493c81f9251206b47ae94a5239a47ac0a984b30c7a32bc9aa8d451502340c6a6982d28821bfc73940d5971a09b405e927903f2012c94481ad1eba04eca5291cd23d649fc0be898f26aa0eccbde80d50d1a5b9c84c8fa51ff23a8c4fb90bc81ab529494491cd23d6432c01a90b9054a087c4a885811e4e35fc03795d913e1012e05e80d500961dd609395408097035413580bd03f2054c94491cd294a47b48f587750096311cc488e4d298e48043289340809702f493c813b294a07e48e691ed171a0ecc0258e4d298e14dc3d796512dbe5cf2025c3b302a62e3405e9279027652940fc91cd096647b42f8850304da14cc20784032e7a594402585810792580c36f943d1482587c0fa92d88eeb0354a5280bd03f24a248e691eb02a61dd4c488e4d23da531c35a96b10eb21f6a3bac0bd03f247b493c94a501aa09ac5c683b30eea526c4c68313129a393429b87af0dea0f224a6c0d50eea526c31e83e32f7d1dd605e9279294a07e41d991ed01aa1dd472687af0ca21f6e2cf93828eeb02f40fc826d01aa529494491cd23d60ecc93c813b2f7a1dd4a1e853308065cf432896fb249659423bac40f298e42e239ece5f1ddd035672c826b017a07e4a9396c5269e035409381932756311c2bb83b30772075c753895b0192594206ad527269e3964729826b017a1dd406a8b8d0eb250d465f8653248e451c90b40d58eea02f4729898d2d8a07e494491cd23d6054c25992792a4e4d3c72c826104d6140c13696b125521cf406a868d2c3e2dec52081f5251a15644368615196a5dfc04693a12bed0356b6281f925521cf41d9836f04da14dc09d81390966263c281863d052e50f410882a50566595c4a6897130160f54b2885a701aa5df4bbf86bd0b225eac2b6888524261fbca6a82e1011a30cc9b340d597261f6cb4d903f01a91dd605e8e53131a49e409d81392d8a07e494491cd23d6054c2599527269e263c72c826104d6140c1f193d30a661054c4884552f5a0ecc1b787750d1a587c5bd9707251a15ec10b8025111639ec7c080431b7e055c81f94b3048644826dfce5f1dd1222e6248cb705aa34b23bac3e304da18f414b82a50566595c99687db02ae035481f8e7b1f02009c021805929661dd4445912081ab51ccb5b8dbf03ea5a8406a8d1f2f1e30723edc7db1dd2561c72fcf651e863d3272cc1eb1ca709ac05e81a5032e06a401a927912a2026c0378e5324f204ec09c94a503f247348f591ed131e5cf472c8b8d1cbd396672c8e5fa83232fa72cd6510a6e1604afe4e53817a00d40d492709c7f24147534dc79b8e0e9471f4db183b6079cae74c2f811a46125a5cf3d20852c76819824322052b560448af89137226c63b4a0f9a06353416c8c6c93c7549c9a7494d84765eb411c8585003a57f2141c1792eae0a0cbad489b9ae20b6468646699fd259922bad28913c50cbe7928f1b1cbe3be42c9802b048f010c2d6908a83d707acb4b40bd913602f4123826b065d10162cf8612865f167c30985df0bc63cc205ec26b048e226c32880bd04da531c1978b8d271e3dbc29e859f0c26005c2f18ee71e5d0cbe1358247113602f42cf86130bbe178c773975d07d5091e44d86510c9e17c413686090c0e622c33483932bce38a41b7826b1b620c5c19382612a7e054c94491cd09662d2c6178247065e62640fa96a1157e510cbef8bb90dbe46ec2a78eaa865f09b4044832f15aa3d2a197c089096609b40fa96a128862c748dd8405065d091e92f902f0aea091c1128e532c821b7c72c8a07129a283a72cc1f10a464b625a5c153040a4e3c2018b4a8aeb1f1c40087c910de40bc19a8a7f0aea281a6d8d6c30cd130be33480bd2bb92f4e14a93e696974a248e6973d259528cec0e8019003660f2334c26d11361824303988b04d636c433497ef250228cc862808915232bec16b8b30946728cc44d826d0c12181cc458db104d619a4a9f815304c24a04bf786510c9e17c405e824b0f8e20045489333271e14bc3d0989e95230c6c152831709c22a44c4b970e95230c6c15982a51e0a104a334cdb104d6226c5198317064e0c6c14b826d0c12181cc4586510c9e17c405e8b8d07720ecc26a981509662a44130953f054a42449448e530cd22aa429d837d1f6e4614a398e590112035c5a6944316952a4644d83b904d628cc18b83270c9e605426a83b3171a0f8c32880bd04c254fc8488e53155214ec7db958694670f8c1f5489b9522226c99987591cd9226e54883931136421405e826d146609ac5e995db185e5dbcb50984e985f28a40458acc94672a4444d80bd04d6098485f80bd04da5b0c18d831730720a9494491cd0a7e577481a826d131e38a4183836f2f5a4c94b9e89ef14652a4605e908515222e34136889b1ede09ac7898261242e5eb4797898f1dcd2a4644d908504d62a446178bd395862f5c5c98bb10a46051c5e9928c9e0b3c14bd68e530845444e795853f234d3c4e65f8f3726ca4a6a548ca91113630be05e90be95230984135889b210a02f413683eb06360a9415882b302a612cc7898d8d152230bc68c989b206b2a440448b3a9d671afc3608f749137) (ReplayFast.packedGroup 6 0x11ac8c049b19c623882238c471136119b6336943293e7419493b43bd9d5e433c1d2910086030c041de41b7836e44121d7c50919290c061d789f308fa0c024f9c3af230e44ca28ac9ef0a2a27ca4f8c5091ab111c64f8847108e643524f8d0ff08fa43321ded12d077a44dc22f918a936343e48828477219d14364f9850d0a4e2d6a4a9d16922fa11ac88e494d82de13ea3d2c50f16b51ce6a7f91168d0b0d2c6b1466988a6570c554462b8e521cc439a854e8c5317849024613ad9a0a421a5cebd14c50c062339124843f256c93c41eb83324b0207bcfc70c09012e1a5864f060203dc3d280f70696012ca4d95411319012e025875324b607ac07b8301043e0d2c1f886d50d461a944f294bb229e17c426e84b304da02acaa0859f277242ec7c397608697012c18080f7069618a4af087a52aaa558c4c6434b80961d4c10f84dd09be135c259830101ee09b418c979b0c521cac39c862d0c5e5784b1c8eab0696558c3094629ae52012a309c3190c5619a474483e322250fc6859955529490c0619380f700961d4c92d830107e2184c01095410b3e268c93c93b92e8604e42c285e32e0d184e07b89b087e3012c3a98301043e03dc13582611f390fae14f8772865f3f948948fd708d63ef2180c32f00960c9c07b875324b60fac72694fd2bc25d0c18085e308090fae197804b064e03dc3a9972c865f012c10f84dd01ee496c136832f04c2276429b83eb03f249b4ab1803528e25d0caa243eb8096087c26e832f24b603dc13089d90a6e137c26b875304da02ac73688b91ede3cda197c04b0ea60cbc130898f248e194ca19962321450cbe025821f09ba03dc3a9925b2a4e4d2436a89d92ac614ec20d40f781ee012c3a9826d0c520fc4197826b062e59f40f18139043e135cae581e1024e137426f83eb0daa5d0c35186a5094e167c4f293c3086638a42f087af2a3614dc7db43ebacfa078c093821f0d9e1a14c2696031eba58fa197c04b01ee0fc410f84dd09be135c13686290ea60cbc0a581490242049c15b94bb0daa61ecae586a30d4a27942cf853f0c265cc42f0817b1ea638a41f5432f809603dc1f8821f09ba09b4314875324b652947fa832f0daa0ae4352859f221e279409c94e524f25d74750432f809652943a983f1043e1b3c82697b281ef03dc025888b07e21d4c15986d52e861a8c35289e505620c34944859f2a46571a07bc3f100960cbc3a9894d0daa1a8c35289e5055648042f180f6929b0adc197c3f100961d4c944832f0daa5d0c35283050b3e178c9e1432f8096087c1368629064e1d4c36791ff07e244fc2cd9289055a0bfc4a6832f13192536025862907e2184c10f84dd09be135c29d8def30e2104a445c3092f3519a633496a88fb72d340448a9e8cd319a428d852916590cbea3898892c6907ae0f5804b0ea609ac3ed821f0966135c26f84dd0b3e193caf3832f03f2554c0a694a5131a04e472a95cb0a06468476a82b313450cbe31e87db2bce0cbc025821f09be09b49db90a08fb71f6c0f5826b009609b4af3949b006a087c327972309ae222c093967d31124734a52813924e63934b9e93190f5d22d600b85009117167c13680ab0c0e37ba3edc04b0eb7137c1dc421faf92054a0f5c1eb043e012c3a9955524c1087e01a804b0ea6496c136928904d6087c0fc92791eba2544aaf806f0eb655f40d495e12e86254c4f593e28eb700d410f927912a201bc7ae81390096054c26e84d724fe0fc410b95630af65d0c93a968c87e33bc4025421f806a012c3a9986f2afa498206ad5f3057102f61f38fa708da4382025c0bd043e049caa080bd043e049c025839303f209ac1f8819106260c9ca9e857701aa567c71440d5843e0fc405e8127023e049413580d5032254f42bc857704c20c4c19381a300960e4c0fc813f028e6254c408b4a87e35b0c02543319116312416c82d319a5087e0a9804b072602f4a5281f9251247348f5989124f2087c1c994c72b6638a210fc0bd00960e4ca5281f924f204ecb5883930eb239f206ad5e7009702f406a87750096087c05e81f9195e5ac210fd4a5017a07e494491cd23d649e406a804b035a3d74a63813b04da0eccbde90b881ab012c05e826d01aa049c3468331043e5bcc3ad87db04d6283cbf88fb1011a3ddc7b883f11e991f6e092811f024e07e4136818f23f202a4bee80692392311a3adc21f066202f406a812727a609ac623987f2365087e19880d50096087a1f2d1990486411210fc0bd03f2047c092821f2d7a2e34093868d04da263ca9396c507724d3c0a492c111725b9c1f2961f042e15ec93a90c713e245f21f2d6c503f25af4c2c875b03224aa2198c0bd01aa049c3468125023e012c0fc826d07ca0f8c10f96f306610f963ed8f232e420f923edc68d2dce0cc6861909921823fe4751858f1ba1087eb6283b30836063c04d8ff681ab012c05e81f923da035410f833104d6311a198c04b01aa087c13680bd24f207e494481ad1eba01f493f813b239a054c25991ed27de0c3cbf7928104c2595c037833089db330c6b84331995e263cb9e933f09d9087e05e927903f24a240d68f5d027652948e691eb043e09b41d997bd006a085c2bb90b8843f02f493f830f03f24fbc0a98b8d04da49e494481ad1eba01f409d8139294a47348f584b323da0eccbde82b3217261ac2c0837d1dea))) (q (ReplayFast.packedGroup 6 0x5c120dbd69d2542080407380c3018202fc9189339096606dc95a97ad284615fc2bc858511461354b289033259214ec20b48a3844a080407380c3016248c4913933904da5cec4519843270238a46a48c23164a350c6a5861f04a214743e995d4836f06dc748c20101ce030405f969d2542595caa041b7836e080407380c1017e5a7495092312cae5c2c9d588d38aee59420dbc2012d3a039c06080bf254212cc13488d32dba555401c965723960c6c818853f036d234e13482012d3a418c26b855101ce030405f92a101a60f8c69c95550072595c71492b127560c6c2c688d31d2248b482850638402039c06080bf2d3a4a849189227267209a4aaa962b1a724eac89a85770636228c7148c472de64222807c31b05fd35d66a18d751b0235ec4d78d829f3f424c2108f9e9e1f418c89e9139201e4ea484b4e5d829203d47539237224d396e72d8e5d275239ba748ce831d6a3a749d48e909dfb3bf49d48f0ea0a33fec86a9051275241e289ac14724b61382896cd43178a17f46ae51258b0a0f725d9c2a90ddd06de88e97d10a4a06da507c2d7176508767c08ed51cf60cbc00087710ef6474c4428a0f1f0e0af410e511d97c65a845da4e05a752381286dcbf30b862fd25e4cb89051e4a345be42fb80ea0beca9496ce8c9b2e845e28b91178e19345e45043acc22c7a07ec0fd21b5015674e90792112166402a409f8132027c4a84e19a2be3864afd4cd9a086531464142d385a60b6466c4e539ca6098a883d265189943963959640a1b76184ae184f6a1a30a7ca5c409d89ea0272796c25b3092596a758cf2d21c9154699c92270aa1234e88390db21a2234c75851178e521c7cb0951138652472407e8075307531ae6358c5a88a3170c228510f8c066062886d861256a04026f0d6252dd6378237cc63f0df1297634d8a5ca16b140485a912aa1f316dc1c850f38e861572818d03121dd0d5e2c98356a1cf0dec92c50e1976e2e3c5dc864d173d334e34f8cd2a17f312c34f8c9ea17719eca204e7d9a5a29d46939495163113de73e84f6a17314dca8f951d093257f2289c5131b5107ae055803303d5428e5cb8be7170a0a845d250a1956e2d9c47e8b74a123177cb78913e8d631ac4879433f867e0d04886508b88d2423a842d25525b601ea37ec6c10df9419639f87009ed73dac6335045ad7652ac45a50438a3e14ac579503f8b72005a63fcc7f192e14946414c7f8a3e146c63f503584b64a7482c4a9d898612e45aa43af875e146c2878ca494ab1d0454e43d98ece0f62145c457051503360668a548bcf026ca16423786164eba063c0c7046d09662f382588b631c542d842c1863e0b02819c01727a940be0f6935a92ff15144bf49838682260a805d4bb2d453fde28b92ac9f8300cc7e04fc786424f323bac1792eb50a2e081828a85070a0c308840d081e526cb2195651f8e126eb7596508507184414183ff081216741b184d509b612cc2f882172c863fdc12e965d2db6576487589fb09361e949d9852901121dd27fbc2172c4a09c499a98829bc35974b6d875f27b91e966f0851b0f490a0e3088283082617847fac59f0c193ece2948acc8eeb2dbc5f18be50c3e5124ac142839f66080cb2e833b0e3e097426a84db0c220e4c20187750a763fd414193950b3e08444b894c9285241f47f490ec9feb1354b2e859f2756085c94497648eeb1dd44c64fb384e23ecc9e7954123993fa68298ffd275243c21d7c3af192d1aae355927c9fcb18e41bfc37f1ce51b1e22b82b885030a04a0882d112ae1b1a1bfc37f1d113f5e2918be29f8f167c20397352c4a5f1267ccc3d19f24bc46d94fb39f6609c27e2c08915e53ef636382d0851f2ae42918b8882030a44080828e9c13167c7044fb38b3e4cd4b12825a851b03e4146466da3524262146d5a30cda0a327d8c08b14453eb6c0d9848970302245c04fa7811a280212cc259256918a6314900b2ef53e9682c82709f3b5624ad1813d225d3e1e35e8fae8c571c843154f6b83ea29127b2d67f2d021afc36091809e8705144754f3783ea5812798c59d07713c9ea7183049e4b586488f4f23a26a4a3257fcaff16a20b5c58c4f1b92e20552789c039203d36c60e98db086fb0df431a842c82d705ac03d4f05a1d64ec44fd4ef98b021cbc92e4ef1898612e46c24eef9336200a774d8271a513a563db842f0c6a0e3a4fcc9f90902119c7e44aab93f245a42378fca93f33f448b7846922f9126e4fc8aaa83bf127424d81de9d1303242194e7d864e0a320bbc177116939ce01180c91ed539b62db93c48aa31544a804e5f872e3a5272ccfb51f9a0e9473c49d793ae0a3a729c4bd1941048e09181aa9c6362340114117822e01626f7c71725d9372e3508c9a9b7f3ea4878829d20a52aae5558a9e9b7307c42ae4aab8a1e2aaa4fdcfc50a523eca2aac9fb0aa933be1508cee99bb136c1dc4a63a422407cab8812c8947419425149ef94c6435228acd831b9635ea286c9ef0a1a1452661d2772a861604926477faa1e009c3bf94988357076c0e981aa9317597c4c583a1074e3ae24c5d11f07463b3a064c0c9131531268c09123074a3b4a619c1f5302d27064e08fac97271a6ca7a4b4b898a12dc6dc414f833a053a02dc05b0519298e8738f3a833b06740c981e8941f39ec197950f1f01128e93e84f1094627ca4fbd11f22d6) (q (ReplayFast.packedGroup 6 0x435211fc23f047a2414897419b8292069c0c881a3024e047c00f812503364eacb8585770b1a15e42bd89730096522c7538905019209c431d8339046e0a4c94d89592d7a137c93b86b50e761bdc27d915307a20f8c4ad803f1302261c121913d1b9a3b824c3ce6f1b9a3d324c0d03b1b9a3a324acc1a3024e069cb85841b12b125ce00f804b2916257695b8ea692b3012c8aa8f77227a46648cd8ee1204e0fcc4d34935951a022459841178052045a483c321063a32ca478cd5d1a0e353c33c8a849147180cc1f4735a00a54bc869472f9d6a43541d291088d8f1d24363472d8af24eaa364c61f0d911c9e5f285c317cd1bce74b906d074a417a363c74d17ed19d638c957886d3542c1b4466badd656147934583adaa410a2a8ced323020e7c8a5453993f22aaa293d3812d05127630195b884032b340fdd6a1157d039ebb98bbe817f5ddc2fd8d8e81432b3c2938be4813f2dfc5c882a11741025e24e8ef480af0d0402b40558b5a088a00fc09f2aaa07ec0f1801f013e047c07380bf012e450c01f8727024e0ca439a832501a65c2caa98e210af6028494186d52912371c02a40a1813e007c05f95530af6049cb85826d0142039c0fd8727023e525c30881e3012e450c1948735064a0e0c93b86d504024d544d8833080ab311c02a4201adce3872073c1fb013e007c0d192268183320c63f939d18b902fe00f820101ce5a7405f80c1043d14362c090b883f7007c100809f024a047c2c1895d286204ec4c081fa813f007c1008986803f007c941809e89c71c54362434d898a551a04fc01f04020554b4e84e3069a027c9c6434d803e138c10081552d3a4b6c0a9920904d2241c4ac807d0066487c92a826d13161434b59806f1d2a395caaa82ab0db20d3417f850308e24ec4b248ceb166219d46b9450d803e08040aa969d25b6054c158920889c7080400f81552d3a0ee404f8de488e343647569055210243342719000869b1b649d884711abd097e34886d8843b16d41c740e5826e372a071c063078d030e30f81f12d5902b628d8fb2803f007c07280ad2946038cb748ea7043a1354268825f29265094bd680c2843b007c07280ad2946038c75396e904be524ca12872d2f5a05e42bc821d09ba137c2a0967a843b02b400f825f0e5a15fca5180e501c608040a4806d190e256410e84db0712450a10ec0e3003e02b4a5180e504be08040a493d92dd20f8c27085391d41038e00f80ad00da00d44b940c39a7205e4b3d40bd9992360c16b8d14815b02b40a4801f0066030c26d84d101ca080413680bd2d922bdcb758099081e15a439187270f6e03d41c49143004502f613480ad0292007c01980c309b60394100826d01a6038c05e85510562413470c41b79a0e330416b8d5e81c702b413480bd30725b0a06ace95071502f606184db1a7102b600f850d040247b413480c309ba136c268801f01ca09b4056814d294a06dc09c813b0de625bc03780e31cae38a41a680d5219623c4877907d197e02f486440d58402053409d94a509a2034c10e82b901aa115c1978e7b1f0200043bd88851f0e4a3a10ec2a5043a3bd43359606869b35d46838cc11abe0b5c84f40ad840247b413480c309ba136c00f814d294a06dc379803524a202b42bb91af2d820c6c7148c4720f9030e00f834d295a09a406184df09aa1b1c8268af68e13420c82b9003220a4ea488046c78b3e0804136953f23da52946f0450d84da1bcc308434d84d20d3202ac6c700a90d3600f80350186135426f839301ca12cc10080d3069a14e42a88709029257ecbf3806f0a7e1cbc2868e388e13034c100801f01ca030c1c984b309be13541a685390aa20ac482646c7a0fe422423590788aa300d4a70901f24a20c6c1f18e210b1a48b46e1453982925c2c1d68de5024202648a1896e869b00d41c980e50402034c37989731bca01bc1d985510a7200d44b9806f0de64a241098709208a1b1c1a647098a7e3794069850d2206433c75792d30b2e48b229cc20123da00d44b9806f0de63794a529289029a039403e80d32afa0a94872971b2d82160477a821d069a143429c88a326aa5adc57f8743251a513469345519bca053409d94a523da0e4cab192510aee15ecb288ef50636184c10e8e130662143429c90828a2354d429d41b78de64e32061c1b70186135c134801f01ca14442a88d39056e52ec82696e88aa308040a686f302764e3429f855100de595a2a8ce95071638a4969968a8a2306dc061801f056209a494480352afa5d0cb2040c3803e039410080c306521442061c01f01ca09a412f831b0966080401a8d392ac64944ba194bb0af215ec886901f2d8636fc0614511827a3f048f641b784d2007c07282012d62138401981491a72555489a81b705620aac288855123d624d470b8e0b1c0a38722a8c2b1209a2602288d6b1006634e489a81b71a725ac415896c2836f407c18d96c3188e382a061cae718b631dc9578c70803f12cc100826d2d3a039c99c9231254202fc06080c3021206dc99984db09ba15443848225256a5eb4a11962b0afe15e42c290332e76610c7149381164a35146a68c6d184635046ba8d470cfe55642888439003d1c2674881b709b61374100969d2666154407380c1017e4a8491882692c565c2c714803927564ac42bc831b05961c241ee8c471d6240a45e048a392a6) (ReplayFast.packedGroup 6 0x2afc1fc8ac100a2007c4fe864b112e227440f87f9106e0d5456884c507520dbc2438ac501724bfc564867b0879121e5638131159a025434e97e5085a140c4c0443d903e22b41d486c306de1a54ad74377859e2b0400f89fd158e04c4566820500a20254b6b8ad1098a170c10092e70f1a0b5c5628ab715763854067825b22264a6a028cac702622b343668051159e2b1c1678ac106aa2b442e1867b129622c444c8377158617e43234377929622cc4248851098a04c45668377087a2aec9a78721271d10f60988acd04824dbc5658e1515890dde0988acd040a14bc1bb8acb021209048f68aba86ef04c456685030a5e21142434355958e04c431a42cf958e04c456693331592242c55d82cf2c662b42167c131159a19ec25c83f9003e27f41678abe840311443854051958e04c45668b8d003e27f4560804f00a22b1c0988acd26662b1c0988acd04020ca6b6b8ad084032b1c0988acd171a2b0456484b70a8e09ac55f8745003e27f418e88f711ea19ec34c96851572080456280b906e2098455b86b30c4e20cc41c88350f12213445687d50e3a124436189e90dc61b8421e85bd0b824a8a100cac702622b345c68ac1159212dc3ac8205003e27f404a856b271e080455d82cf85ae5102100c32923da048409480c91d123a9cb9e84f5253609f45194131803e27f40fa8553026212cc26184b509822b445648ac10d4e0b9c09f923f06de2b1405c80ad2cf21874a988ace83f71a9c26b86da826307ec4b982cf15a2007c4fe81f52bae21cc40282011572607c55f825d059e2b4400f89fd03ea575c439880504022ae4c0f8abf12ba04c4436861510ce48a455b83770c3e491405b97870cb61dfc06f420182622aec1008147159108061678ad10d3204c455d801f13fa07d4aeb88670e9a154c2a1820109d609741aa8abc82630b3c568801f13fa07d4762813115710d56342947e82630b3c568801f13fa07d4aeb886b115a04c4563801f13fa07d433d8f3f06aa1b9c55f8309157904c634d886710d622b43a6854302622af4a3f861f0dbd04c643588ad003e27f447b88f502621b7e55b8ac70cf60d5412e8abe859f007c4fe81f52bae21cc402874d11d2007c4fe81f52bae219c4398805059e2aec434889110d6213436f86a71592210421b8959157a1b9c47c4959803e2564561882f13fa222c55c89870dca2b2c9b983bb07964c2c56246df8eae0c9400f89fd03ea575c4338873100a0b3c55d8869112221ac42680950e761b7c47c888b1572261e49b8ac691f3007c4ac8ac30eae5e6c101832110b21d342a18abd063224ec56486a10d3e21e41b7861f0c3a2adc562800907760f2c5659449283d0b3e3a68095027a3f4c47c82032f361d5c81182cf06320a9c8f648f9803e27f4474ccbd157d211621c8aca8efb1b5432986a30d4a2792318c61f10890dde8df8ab6812b18c4568809515820ddc26384bf159a1b369998ac886ef0ddc567862d158a09b44fe80951582185c398877d159a4ccc56486cd15551df61bb8acf0c5e2adc3168ac504da27f43188ad1012a2b04398874928aa4e244358867115a20bc359826b073e2afc9a7988e86ef18c456880951582185c3988a97113a21bc41b801f13fa0ddc4d78e0115920dbc9fe95af0966453456646318c6218d6b6b8acc8c63154c31880ad158d18c600f89fd03ea025456087230c2e1cc43be8acf247a4bb4433886d24522264bea86d50966135c5638ac92f722b1431c86350c622adc34380b71c1e09444e38ab9130a4fdc02887808efb007c4fe862d158a02e43178ab703ea025456086170e8659e447c836f05ce2b2204ac723012a4be456640958efa23a4562801f13fa02e40fa89b1012a037a212d2fb10061e2c41b842501bd23a620e877d06ee261a3bed61715a10dde5628639156e02dc3168acf0c2e1cc43be8acd03ea5ab41bb8ac10fe64e4c30a8ac910da12f4af6477d8c722adc191862d159e1d1c39186170e624be4b498ac1159212fc54b85c30a8e1a6444b9207115a249c9a78abb11d20b5455f8ab923221b9c55e4377958a18e455b80b70c5a2b3c30b873103ea5ab45609393159212f4af6978710d6219c43685bb109a48a430a865b01c2010c0138059269e1dc455d881506ee1a7a04ac9f903ea26c491c80b90e92185caf6940310ce20bc213836f008a57b4435884d00c6009c39888f711ea59345648ac70d322d2c04a98090ef92d2e398895d157e09bc16b8aaba69e2aea4fcc4c3158d26c605c86170e621e1430a882f10da109caf6836f097a5934564498193022b224c3c01f13f926061dd83cb15961b949e8495d92ba25ce1358ace92bb007c4acc9fd0a3e1d0c0fa855b10da22644e3884584ba2ada342c61f156d08c62ea82308b1b3f74a3343d1a64a0c620a8d27524ee03fc0a8423f8d0a358c75e8b4a847b254411f419b8292049408f81f9047901d62bc858d029605241a78075023e04940cd8981047b08fc00c80710a9639720cdc34f00ea049caa0834f00ea163411e8783033508f66e6834f10260d6c017898703463ad20cdc58d1b9a0d3c03a8eb502fa0d3c0d1819b108a261a03ac58d1b9a25642bc814b0292007cc3d8987005e0d6c40491f123a6167c77080751302544417183d105620c6203acedf12ba01d411e824d1c7a3a1a4acce211b9a373a1e8ceb51b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x524bcd97f90f7a37dc0f59077043e1c841f1897b007e075c29390a328c633e479280752be219f464c9785192d01d63b980748a4f468c0cc84a9031e068c11a8131029241dc10f81d7007e07ac1f193ab2f365c2caaa95f50ee601d486a409f813e2f3a11ac1312346063cb8584a90066012c13886df1c7d04c60198527015201bc25481eb03c25394aaa949b234606940d18199275615ecb8586d92366487c77a823505de253409890a304d609747138ced1b024bc46164527a3460664019809b12f10a1e36c91751eca0a1a1a5c0330696566c096434b8696026c0cc84b3006625e21a5d5552936068c0d28199031e12cc9d5857b2e1612a401981eb29ca02a40f0806f1f3a472409f92750db20bbc4a681310f7a0d2c3848e272b0104c61988130895312a4272c01f291512a6b62843da95a012a1f0d2c507710f6684490830dfe421a1bbc3a70ae215bca6942778dd209dc9974327864e073c0ed816d1e250a1e6b985fb179d071e0e3828702a501c6038837685ff0ff42434287838e5f2211ac16d051a0bfa0e3c16d064e137426b8235038e047c0928ea701920a1c0d38e6907b2115c3174287846a007c26f81c7023e05b41938ea7024a2414b6e814903d608dc0258270838f08d426b84dd09be05b419382e303f205f400f86b707c212a421e81c71cd214dc185830d03521bd49b998732b6e0f54272942f019e089422e959f065615dc2d394c7004a0d940ab857311ee23d4b6992132c9e0e945bf8c77262e316a0e3c01f07c2149ca1781c7046a137421e81f907c2149c29b801f09be135c25482870ece496c31a47678af619949dc4635846a137421e81f907c2149c29b86f5003e137c26b84a926e65ffc7ea955d24f1149e21e823509ba14dc1f084d702da07e419384df2b3e160492d801f09ba08d425486f526e65d2c1ea8fdb0c26254401a943c887b007c0fc84df09ba135c11a83e1095205b419381ad27de06bcbf9843d0616149c31a959f24b655ba31ad42f0c69149ea3285270ece548412c4767a7c65ebc39592150859149e193959f0aee4942254c16d064e115c254843d08aa49d437a95b7267e1604acf97fe8953115c19397d90a6e13bc183836704b2567c0eb857f256a3a5212cc42d04b210ba1f0c4a907c2135c22b823509ba137c0b6832703f24b2c86e8ef52eae56dc2c0857b1c9a0c2cbff8365249a38a428181a90a4d12a611a84dd003e137c0b681f9239a3f6c8e48139095206bc1ec862fa6e614da254c32702da4b2c185830d095214dc37a93730ece5c1c2c2857b07ba004c10b44a9861a0c2c0b681ad2fe638a43d795630a710f860f09278846b05b41f081f909523f6c7ae943d2392231c11a8257109108d61f081f909523f6c7ae916509be135c0b68327278e50f472a88c70c5e14cc86e813907c60b8c0be86b70efa1c8438f86d11a7208cc12d8951046a0bc499a8025042a19c42c585a711ef055c2b988f50d2e39ec74b8ed3247639e247acf5f22d63f34ab3917e8ae7423488c8fb52246593c2b948e99f8611bc8a5477d864e472485986d52e861a8cb838235065608549dc462f8ea64d2431789a30ef9231e1f081f909523f6c7ae916509be007c13888899a72012a424c72b2bc260441834845ab761052254d1cd07c3137c0b68327023e04947538905019212a429981a5108a137c26b812502da0c9c753811f120a03241f08127135a496c1464845829207e4ab5819b19ca508c2bc98428953137c26b812502da0c9c753811f120a03241f0812703f249b4254925b051a568c2c2819a87c3068c0d38d9900e65eb4bcc83e11dae15e4b9d4833803e288a40fc1d903ba4f6240ed07d21da1af487841c98c3e17ec0e447b98b16255c06345dda5be39342ee87b9297d1f4e00f98628f73166c989845c82a31a9c0a8418d9a160634589478d87fe4d1a119c01d002608cc82c40a7803e052c0a480a68eff102c6f247258746537a366c14b0d991b7e00f811f2b351b3600f987c8d0b010c3dc95188c6b012c318c01f04e1171e6f2804a82e705cc2078af68b83163c2e3888923c516f62de8edf1d820e8476d45bd8b7a0e8c1d291948b7b44ec1d391328ad71b9cbef44f18fa64912273c0c92641121e21687b7075a4d4221ec015003653944c843ab893e573a1d4d82904e10ddea0482590e750d567d88bd086532d444d08dac86034fa45af42efa4ea0c02167c1b528ca5012098d07b20fe420c3929078812b13c47dd4051958e04c45668329158e04c456682cf159e2e345608759012a13140288ac32e924e3c26885030a5e19ec5648acb0d321b9414a82ee80a32b1c0988acd059e2b3c5c68ac106a20f8c02880071d710bbe4639064859f2b1c0988acd040a014400f89fd012a0ddc56183a9157e0d5456882cf15820d4426285c304020eac973878d05b20b5c40e881f158a2adc55c8abb0fe2225c06791c904b62a5c0ac929b044a1c5c139827d05de2af21d4c631158e04c456683290752170c1678ac087531d1c5638131159a1d741bb8ac300a2192c44b881f07524be456043a986a213141d54377958e04c45668377157e0fe4560843d06aa2b443a385c3075110f61bb8abf158e04c456687170c3a187c5628ab71c2a50bc1b396d7246a1a74bf28acb06de0eec56884b30a062b2421c84e687532b1c0988acd06ee) (ReplayFast.packedGroup 6 0x7c51b8c3d0e9251544398805066a3072219c26b18390a9e1538c3b04d6307461d858d185a2dbc00f8a3703e618b43ac8603277a50e40588c372e7a10cc102974909a24e3c27984f519dd163660e8c3b003e28dc1f193d31c2a2b6c61b97930a2e022404942a7984a0a9c60e8c3d0b861d1c2c68b6f306657c444b9241115a18822c6c75d003e28dcb6c87bd15b60c245b781ed181e02244d085fb186e4d8470a852b18590a9e00f8a37184a30f410082d905ae08145fe8c05027a0a9cb3e91ed15b604a409080c9239238e4098827304fa16346074e398252048406497d700ee3a52153d19d09a257a480682a72af64ec2311cc310bf6188a2f5c5eb08b9389e3a0944e9c43326433e8db29c3b17ec9764e199c2609c2293c5271c2f291c62d8c792f2231ba709c63704b50d2660e8c3b18620d2451b4e0b80a207bc0f68a1e82c7293464c8c612f223222053c163014d33960b18ce4812b058c04a43ab82c60eaa2eec1630bb908760b1821c85f7058c17d40fd82c603f204bc163012d38160b18f128cd3058c334414f82c6053a6f0c1632121373e0b197448c53058c31441df82c6077a4f9c16313e5128e0b184a2833b058c0ce4a6382c6298a554c163155128ce0b18a3282f7058c0bd4dcb82c6454a6e3c16325c9370e0b192c09b5b058cc494d9982c66252252c163094935d60b1981c9ac7058cb674d4f82c658426a3c163222d06560b181948bd3058c2f44d4182c6603a699c1632c25153e0b1854e9a0f058cb764cef82c6573a676c1632595332e0b196fa9993058cacf497f82c625fa661c1631d4d268e0b189a283af058c0eb45b582c616d21e4c163079111760b1845c840f058c1034c8782c6449a641c16321b9308e0b1907697cf058c8234bc182c63aaa5d9c163203d2e1e0b191ea81eb058c07a473b82c61cea0f4c16303d12e0e0b1943e8a1705842854b518eb22d2e297938e873b0e9c1ce4b05950a2f140448b2895f736ac6959793169d2bde16b8afa8f4b0abc8ed454d8f4a145c294854c95a3007cb1a4acf8a4607c49cf92252f392b36158833a959701146e64ac984c62dfc5c58b83135e2e1a393c727178904ae05c812a958b2b145e64ac7974202245824ac581122cba561c1ed29b1239e5428d5d19ce35644738c2494e3004c8f749cb838e0c4a212c1f30c3a02e4212870a92fb1ca4a654675ad5a170c33a49558112515a446cd8d199633bc6414887803e29c232bc16303f225f2310c7150d85041e08384ff2df1139615d81b4891f2ecc18b44458726272a12cd42f2f5a0962074c01f1edd024ea3387fd1122200c3fc879f0ff61d140f7831d0a8a4e4437293c1266e5a54310920f005a0d0c03191f30cae03bc049888723fa20eca848445017203a4247813510f21d84313895489c7519c69343558a5e253a0f3d8130ad1078e271870283bb61941aa805083ab1af47e8416382c634e427241639586058ca5684e482c7489ca4684e50b3a00f410b94a109ca078c0f381d503ba4a0c0a68121075a058c446445987fa1162561c01f29192b0600f8a4089cb012c2724abf8932533255ec29b29092aee35e950c957303242174aab80862adc35d8aaa956f0e9c42d4aaba4de3eba4fec4bd2da127e61d68e2a93d300b401480311cc50136026896e8f9f00d498245b3868216ca08dce7f1d363b8408d8ebe858f0b1c3e74325ac720c924ebce030bf61d0496e42538c3e094a271c70d09c5116622c91f700260054bd143dd80e603241ee49b1855255a24d6c01f0155207e00f95a080e3079c03846cd83b6207a254c4a90d991c9601587249323049c7ce44a583a212924c3c01f2abd0cfe1a1833e818f18cc06342e583ee007c79b42c185ca0b024c0c95f2ed125fe1588f5092e7621418d40f78b2e03da192c32530a525763a1897e894b07842524959b0a2493a47cc1c3222923de372940691eb0c8439f869b0e39231e937885a90cb2bcc2948c96909300ec8e5477d948e2b9c5bf949518e91dbe2938b7e8ecf37e48c644ad8bc65284c4041c98e820722255c4ad095616dc1c646e9852e5e3236fd7e906d502b602880ad1fad19b62ce94f88c6b18d43a4874b1a1918d66b887511a2118beb6b853a8ae747ec39c4571985a36045e892f119d914dea4187f28a4f291c0448ae688e3010c2cb83a51b990d2e1cc952b0ede2192143c2bd2a1e1ed411ac77929bd087e1d3843f24de537a0f5c53f0a760ff402dc1b513ae4dcc02d419b9cce3ae41f48ec6828b61246998f2c807f12a40a286cd007d06664d38ffe81ab0e94764403f807e0514aaa80d50db2084ca4e970305623c1206ac145272e03541018205007e01a410996352aca5554025827104b6612431b87312c4a0664b288e4883331b641da93fd0331035601f8145272e01a410982ab056258d4aaa921f01aa012c0f583a92cba066a0f5c3b50db21ef411f8470833700fc0a2939700d200cc9ab804b01aa0ed4aaa86d9243e084c03780ab2c6a0aac13883a904b61cc439586711986550c2978199872a08fc14340d5a43e05149cb806900de55941dc80d4828b049c01f4131828a0b2a03ac0750cda42f203ac075216211ac8494075a352119c847403f807e58d49d58579033201b42548033033625e201fd3ab2e16555425480330696468c0c781a3033204c411a826b04ba)) (q (ReplayFast.packedGroup 6 0x101c1b3856515264a5c6ce45e784c250922b2cdf90dea007c992968930bd10be01782c78b2e54120d2c3e70781063e163865a82d308ec1928c870afe161409e9672829f48bc5c586031909046e0b6830b035d04562b281a5031e053c2688169003e0454298816f286a582c34e871f2d1213f403794e504e249d4a179124822b053c26881f90aca063c08d8115239a320a08dc1690c2104560b4814f09b606942b4856502360454865915f21dd04560fc8169029e137426d818f034a1594003811b0ad205f400f803522be370c054811503c201bcba6842f0f5e3e147db411b8bce07e40b4814f09ba134426d818f034a15940038569096605f400f915f23da4a244c681ad0a060454ba6943d054a09c4326811b049a50bc3d78f811e1e0cbca97873c822b055cb798365231e045489e45e7831e053c26e868d056626322c6d42f04e115a60038e288acb05a42e343659fa23964b7941a5829e136c0b481f909a215a4664857706ca06942af853103ae35d42b28fad003e012c4e1456983f2063c943456589560e245e0816d24950f6e00f89ec834b07e42b4871f031e053c26d84d102d205348e69289027656cc72a8e570afe160474a809709fa48520c7c14f09b613740b481f9024e0524b6e868d034a064c0c7819102de1634b7390f0834b05a40a784db2dba049408f812709a213740fc801f198603242b28531034e06943de84ab07b6256c039861887b71a3400c83db0c42485c2f346218096184230cc6190d1a38a4b7989ee8c331a342f3d6e71892621a2c6c8b90c523d4a2b2c01f029e047c0928cc3120a1a7465782708a0f1c2cb188e00889707cc472414f829e05a4219cde507710fee4828270829f3adc29883fb027e053c21943fb88965b5c2b2850707f614c4281801f13a646cc19696f3188e163425c8a871ac207cc47b458d9ada2a340f9874506664c1c8f0456587f60cb4298850302d2355c2c691b3036e15922c6c3fb003e2a140f981c72386339c660947d13a631c2283c50702a5159600f8a851ab22f140f986e52e92455496b45078896049c1fd832d23665b5c285444b82d2001c4c543fb82a60fec225816903f2049c0d281932dba0f3c8d985072cea0e54285cc472149141e664804b2986262c7ad8d0287f7112c1fd44ab83ae0e2a225c153034e1ef2219c4af2a0e1aacbb5414f827e07e48ef814f023e04940c9804901923664255858124f90fee1e796d72c910efe35186d6869307b47fb4151b06e1e82049c09302a25b5c61c415196de0efc6028093003e28dc0fa8349187617ec9bb8adb038e303c373931f28864d342818c37185a0fec60e875702a212cc26b914d302e4bd461a886b18621c6409b884d0796124c21b894c82a307e493386d90db6431cbac815087f7007c51b81f50dce4d34616937715b617eca218c370126188c9058c590966499a1a4c349184a024c1358c1d2d4212cc25d95310d4e30d21e7c1f9243d0efe92d80928693007c51b83491876024cb6b8c3903ea2dbc9bb85fb15b6071c60786e728864d3461b8c2d079e08ec1df83cb0bce03344ad97a0877f007c51b80932dae30e40fa8b6f069230ec9bb8adb038e303c373934d185a4c7c28185fb0e9a150c92d8c050642137c61886230c3a29546548c1d277e01f41dd87570d2a105c69986d68693024c3a983492c2e194a1a4cb8d1872024c26f801f146e17c45b78349185a181c95f43498e8607d428f808d0ab621a441583b9069e0fea049c34908660d241df8c39171a024a1dfc50b08960efc56d444b987a1d2c285801f146e07e42b284b3097a30d45b788bd089630b428392f3186e02c40b78b868897024c80883b906c2112c2848c368acb09bc285c50b185a0d240498c3d171a30e42b28c1d05b20b5c5fe8c051292183c56d456584d60d22285c34901262e3461c8349086630f43a48349003e28dc16c82d717fa30144a48b6f15b6264c044850b016202e461b91bb18610d2631882a781260fe461d8c39003e28dc0fa8203012630f4b5e8c35097a4534435886910da21343f2889111320a9c14b8b6f3066380c9bb85fb0b7616fc38b861915b6049c4a4967d061e4a240d78c05025e140c42092e30b1231ec35e82c4854f007c51b8c3d0406024cb5e8c35097a4534436889910d222445b795f13061024e1538c31184a30f40498c390aca09ac60e801f146e1d2426380b904de0b6416b8bfd180a25241a44565987a309461c84c70c410d2656d899316dd024e1a484d1186a30941538c31187a024c4d7826b1875024e00f8a37183a0a9c61880b9012630b49de8b6e812730f439f801f146e0a9c61880b9184a0f8c0b48adb0aca30744c98a9918761d645a8938f26ce30dc28180928acb05a456d834909a230d400f8a37054e30c405c8c25187a1d744d78c3b16a24e3c5b78c370a0602240b0902e86930a9c61e8c31184a007c91a9749183a0d2461d89af05ae30d44ac8c04854f309461e801f146e0a9c25984c7097e30e461a82052e9230ec3a385c30b1a30740f985650eda140c3909263086e38e461685f92716191c56d8895113e14c44488805186e0ccc37286bf0e0138e629a8e1515b630dca3395c52d29163661e8c25054e12cc263923518710a9e153858d0c4330ec61e8c2518722dbc2e1801f146e1d24a2a983510d916361538c3904d6) (q (ReplayFast.packedGroup 6 0x40e71b8e410206069423c80310a8e150c1d0954f06bd06967118103019a019c2a385431e2a168401b8e3b08ea0b1c1c984cb10a647dca56919f23fa0f8c72383c11c5903ce03385a3034a388c36b81cb102a21fc0798e33034a388c72085ab22a21adca558066839706940e58e22834b0694163c0670b42150406641a5819a00dc03385a1072639041b994ad23ba467c40c8e4707c60b1c71640f3819a03cc01b806719460d746e483931046205c0d240f381e6388a1aec067019a3c5471d85a10a9252b48cf8e472aee38b2079c35d08ca11b41e1839701e50f0e6ef80cd00ce381c71d82af2c590d761ae8809102a072a1aec5450a8e0e5c2218441000a15bc36b835c872f20f440b81cb839639021bec3a501c106fe08a9210819b0334081c3e71bbd03366e980cd005e15142a183c31c8e0fd40818e3b08fe1884a784103819a0f0c723859700ce0df471986631ba615242a28e41037e38ac0818e3708f20e842f18e2d2f4a52f4277844d06f63562081c3c31c8e39040df8e2b00ce0df47198dd3019a0fd42cb8663069e151c2a18abf0932040ca5e89111c5a10544918d850726157c2b08cee837f374c066802f072e06fa1e1ce4106fa38cc066834f1ba615142a185930786159471d847f03022034a9243c3819a164c0338dd3078638b449183a51b910f0e20185e126da0074bd2437d9ba60334033846d2e2a20fc3b4882510c2203c4538e4706fa0f0c1f48e2d0bc24b7a1e1cdeb1c810df62a2854307c60f0c71684032e2e38ea066c0cd072634e47114375ac4a1174a7642ff88ba52fa0a1c2b32e1503361f38dd300ce388c6ef8143019a38ec0c082ff2e9e374c71d818105fe019c2a485450a8e0dd41be8b451686133c2b1437d9ba638ec0c080670a8a151c2189557166e2d4c71683f70ac6391cbaf96ff0fbd0dd60c080670b4215242a3854316762d1c5aa83ed07ee38b472385e10c564e4a17fc0670b4215242a285470a860bfc1b18375168e2d6c5aa83cb07024d8a1bace3b00ce16842a4854709b252ac7198469168210c45a442ff8a9215142a18b27165a385459540cd9bca34e40338ddf0a92150c1ba80cd168e364c0888c8d05663842066c3fd00ce1684066837b085a12c4331895e819b0ff4066837d06c6019c2d085450a8e150c6da81770cc6257c17f437580ce15142a3852f06ea10c46d196f91c66118c26d8e3686eb019c2a485450a8e2d146c884db1b2e04446458e11027e0814bb6414386ea379403385a10a9215142a385432e4a0ff4299853506c6366c6da972b09ce050c873437586ea019c15981b286eb05f46ef83ff1c6e101471d8de51b920f8c1ba885f102a06940f28e2a86eb019c2a285430a5a11a41ba440580ce3794b9283fd0a660eb495285350a9215142a385431b3612c46da43ff9bbe019cb8e837487cf55540334375a54a38ca079c65d01e626aa1afc3a10b260d72163c825078106962a4854706e9019e1638e4f1ba6019c0d28e2309060ffa0d2c2c71ba61dfc2024067880a0b1c6e980670efe388a033c405058e374c0338e471c9e3724015859508b20f9c1af880923fa06943e78e2c87cf00d41f3843c88b306a4708443da60a38b2202ce3b00ce391c37f8e4e87ff0d5c6ef43f3834612a21abc01f007d0b1e0338e4f1c8e0b1c37f8e3a858f393c0338e47058e38cc1ab8e370a920fcc1ff8e2308b234e40f28e2d072638aca848e412e5e208a1ffc2c71c660d5c71b807d0a8a151c2a1834f0906186427797391b450fce72780671c8e0b1c7198ddf07e638421abc3ff1c460fd423b83571c810ffe1638e330a92151c2a184591c5a542441388571a720e4c70883f31bbe11ec26543f381f64daa163c2c71c460fcc71686ff1c760ff46f243f3858e388c2a49509104e208c3b488172e3e118471b8d391c820e4c1d683731c550b1e01783f510e106fe21e82c680cf393c0df840500ce388c6e983930b32248c1f98e2c80cf10141c981bf00ce0eb46e98e411c560dcc40c88251bca0f8c1ff83c31c59019e2028393037e393c2a385431ba638dc03383e307fe10247168e3b078611ccb8c882680cf38dc2ce84051c9e19b4716847d00ce1aec72040678726151c2a184c910a647f403395231bf911f623d95731bbd10162f38e23080a393c2cc86ab0bc611f471d86231bbe10143558e4f0b32178c23589230c5238cc25186bf2cba522236bc3971c81128e328864f09461afe72083971c551aae0df8dd28c5310142f381bf0c52393a1abc5470a861aec1d084c910aa0d5a314cdd31c4638dc2cc84770bc510162028e2c8c47179c20281bf0c32393a310c80f03025cca30ccdd31c5a388c2cc84830bc5179e20281bf1c9e16746e98e2d0bce524471d45e78a8a150c1f683c3104e218cb9d8ddf09025c5a202c1bf1c9e374c1f9878d1c450fce2f083f31c76100c20243f38a8a150c48483f308fa203c4318e110a5a0604a9f8dde8bc70fa41e188212a6d15966e98e3b07e6388a21ed1f506e506fe00f843d037e393c2b285e30c220f8c6fe8e2d00ce47f44048f97007e377a2f1c611081a388a2b2c43d27b5072e1cb8372837f509413085f100fa007c2b281bf00da178c95b8f55006a5c8a0dfc71b0a9206fc0e587130a862a5494b8d9e8acb509400f807d0be21c6c2a48545037e072c38985e70c22) (ReplayFast.packedGroup 6 0x136c2a645418b4a150241ecf4d1dfa3d22358c29b0d6118b63168e729073049cbd048278e3e25f2366c13b0299199e2c88aba8b671a9436d420b841616ca04ac71f01290eae39483aa803b004c00e42fb839e1b320f0c1db05f5025e0f08096894b199c252482585620acc7e843f78c820fda411c5851bc10256395809487571c841d541df83be2e0a053c57b1df100ce01980a685f7073c17d409783a2025a32fc0b91b290b2e13e82ca89b313642a646458c8a2a32079c65f01e50bfeb2e8d4705fd20865c08a489033188431480911431205e51682d51435204605f8bda901b3d1cb6347e5939e4e7c0e189b310d108de30f833d133a01f428182368f9f147cb3747af83e2148c2fd8e1d0e2e5f7a369c6730e820fdc34a86d28f4f080cb58401d803a01b482c47a3a7da319a3c7c5f91c4d1e3604d81f912f11dfe94d86ad2b110b4e1698cbb18d20b5469f42d385a6441a39cc5250e711dae0f781f314010f7ebd795b707bd1da629493de8e3b3e8485246d18a76104a03bc0c9004601dc3db425f8aee160412f4333a4521fc419946cf8d9e1b446a7471b83e60baa1a4cd59165235745428741069101de03b81e88e27199c1e44701a0924262251c59f1a8e128cb12845c8df30e9401585970f6a474c408887f06b617f472846d78e961d1c5de42eb8e8a5d448f042758dce09d417546bfabea567235dc42d157203e4bfe46b18fae474c15e8de3001a0152330c01f007e054a32ec0132c5d0da632e86610f7a5e6c910823f0406055409d865d2442054c96d80f506761c8c1b446ab9a72262a347c03902a519860a9803b13150da64c58ecb06d239cc72b465d8cba42940a992032aaa377487f905521f64ea4800465d8406487c3de979b047d19166b88b3126ee35ca154c2a92ab518ae1d38aaa8bb3198cbe643ed8bb20fb2314c08b011a0142311d8492ca918861738fa700a10a0e00f82828c330b941a98b1e8c0b59ac85245e78d1a57d47e844219f3e108484545e396c62e2450c97871715166605c83968b270454028458d9f96429c8b48ecd22f227748be456f875a001a2b2c851058d15861dc97490ac1158e01680291cc1158630884092e05152639495d88133026403680691c31151e87785458dfe43aa2a1cfcf21563b4480d906f023300a415e80ed023114d6acd87bb20b1046608c85150f1d14b63b88515a3a61f5ca75940c89cf010c3b244d9863256d437a93eb25d1133eafa8c6081b3022412280d90f91132e3ea835c899315dc2bf988a89470acc6ec447fa9da193c3288dce823707f408d447b93960c6a23cc24118c90f86b85804a8667057c11389d485cf11e458a847b05ce0f8459b8333167612f4137433388f22c541998b8d07c211ec1738b370d32007c50581f3164a12fca7a867b16690cce23d8479162a0b9c3a5801f141607cc19987ff115a0f8459b8b3d124e2c944858afd08fe12e459a447f87c22cdc23d82e70e96007c50581f306661ffc4568b3d124e2c9426d884d1afa1a7a23dc47b08f22c5223dc2e705ae2bf423d8b3b09462c9423f8b3d08f62cec0c496dd009511fe00f8a0b05ce170c0a8805088f70b9c1f08b37097a5a821f0c47907c22c5223cc2e70d6e11fa173c4c9167e0b9c58a805108f64cc423c8b2485cf2cfc2658b3d0992154c1738b370b9a2cd2265c26b09962c5479184c889972cfc259875309921b6c3538b3709764cc459244c9967e5b5c59d447f88fe132459d447f967e09ac23f82032d7a2cdc25e805108f709ac59e801f14165e1423d44c984d62cfc1fc847e896312f48a644a385ae242c57e41e38e82128c45681e30d8a230c38c959289471d0444b88c10c8911fe23f8b25167a170c3a3801f04ba282c56c8ccd112e22b44938b37028e2bf434d95992cee12cc91a8b3a88ff2cf4592801f04ba282c56c8ccd112e224c4569229248a11fc583822700a111fe23f87bd0b861d1c1848ae905aa19f457e9477028e2cda23fcb3b003e282c3a484c728aa21b444c826b167a170ca3a847b84ba2b621f0c32d07c22c9423d8b3f26662cec26396a088f71a9c26b953108f50f8626a8b1508fe2cfc23d972707c2128a23fcb1508fe0b5c0a38afc894713540a9447f8e96007c50581f30666200c437933316765ae4a2a447b967a5b5c173c2e710e6201400f87a114150b9e09f801f14160b9c1b78b3b08fe2ccc91f847b164911fe3a78e011072201465e447d8bf6014223dc91308f3130459a44758a2a3bc46c384b51b1911ce38f8339060511a627e978d002d0abe33282af2f4d11965f996a11779118e3a485368743118c1d183a11db9118e89c83a71d7d1186b798cc118e2339c13a907088b307e4b58444d90861812221c2a924a5110633282a90d1d10f635887b8880b47148a643ff802200644bc40c5818a1632033c06711e90fde03386f88583019c16041cd80ce07321f6c067277d0fa6033887a87cf019c3d143c380ce58821e0c06728fd0e5e033876a86e7019c3d3435f80ce1c721aec06711990b1e033887c850f019c43c423d83f2339411e41ad83f24a240d641cb803e28a20d2c99303863dfa081c103165a14a46ad41038a365cfa079c661079103361d68ca280cf019c08180f31c45019e03380cd006a372401592431c8238346f68e07074a0a1a079c067019a00d407989f91945)))) (q (q (ReplayFast.packedGroup 6 0x1f4037827b051b171c308427b9a3234a469785c7177629ec69d937f04e217f41b38fcf2242348423690b70196227211ecde5076506ce08a81911a1a06cc00f8049038e07e40a98d39029a135c71491d51cad06ce2a0812483230124bd04125832204944e5819d022a34a400f8a7b1a7a06cc2998d191776023430195d12532230a0d9c1151a7a0674281819118ce34a469a86e524d2068c94f8d2f0d320a520d1c0490345067602481ac832301240d68115024a2eec186801f14f601240fc8503033a5fac92d81b30f92064468c85331dd2082e2598152836704540fc8049033a5fac6978503024a0c346708bbb1a52007c53d87f9105a22dc69a85331a3202343018127299e137c686419d824a140c08a830d19c21b9c69480491a7a3e3446288c30ff21f1c0ce85331a6a22dc69781a3827e49e20cec1151776007c53d8d1903230234301824a824f01240a94125822a012494881252cfa319a092c049278e05bc0d9850303f2458c95d915b022a34a434082971a6a338402484b3024a135c7748d2f08aa3f4c21c956921ed04966948681052e1bac69e868d054249a465c88c50ff222dcb068d2f086e51140f2928e823f01246d040cb90a21e2c24981c50372037a064c57f07ad027e2a390f08093012412e809f0092049c065868d023e07e49d5970b0aee15ec06481a703220c2cac491b3243e0bbc1dc846119920e52064c049024e5c2c1dc8368813f049c065868d024a007c04f8c03007e5c2c06486bf200e442c86a91091d6a3cec3978193ab1a10ba064c01f007e027c0938125180601240a481f9067603246ee91a5190e40c2064c1f900920cec390934e813f052402481270616027c3bf82d0813f04940938c0300920c2c093801f023e04940fc8207019205240c881a3034e032c1358115013e5af49d5970b0aee15e42bd863b24ea1ad419c873b0dee13ec20d8dca830320f4121903a813f068c0d3970b12fe38a445c841b0302027a065c04904d6047c092812703f21adcbcd81a703460644be484df09ae081c06484ab2aaa300cb8581931c52106c8af40498092067406597c8833b007c09383e104e1032e08f8125024e052426f84d701960514396823c8327460c8bf8f611da245242c89596818307dc0fa8a7e809301241b58125024e07e400f8c03007e0304285812707c2047c092801f04e25c2c48280cb076a076466140c18d1a5af40a396f31a72311c84e90c31e52055c84c8ea3008a0fd46e6404986d6049c346812503f2007c024813f2d7a487c24f96f305a2300c6238d39007e430c75190c11ff2426479483f508e10126024850b024e047c0928115003e300c01f83e1018205244a890a50326067403c82712e163f9413d419d92a2076499684328327049409396c10aee085a060c11f024a049c0fc801f02aa0eb41fd96d3040e3a82024c50b0a5a052406084c904164a6c9a783910d5a01244c840c1822a049cb0f801f148207d4285852d075a0524259836f0d1a0494601820b009600fc16990f310ce20bc70080c1083622e465a8d791aee5a1463e40c1823e0494093811503f2064c0d3819d03ae36b44ad828d00e651a48d59217018114b6093970b0772142e1b58127022a138411f91b30a150dae08a83931a720dac270898a86d70e4c69c95e707260d0c09381251806007c01f8147027e085c093811f024a07e42bb85791b322dec11e819120610d0e1c98d391c5109ee78e8474848f5c2c1dc420b823e049406488eb0cad032e065854a8303350c6a48a8127f6352a08bd44b1fc6429202ac5410c7a012c1f082110416045c0c0824705620acc152827b0726396c02a858f0686170435e93a91dc600a446788d51e06079477f42478302084c108836b0a8218f473083930426084429680551df6163c12380291f51170677b8ee50052091a02acef31e1200a40218059048e1dc42c891d31eee0154921860a8a5b0adca148f170b1e0d0c77d93a91e190d0e7859071057a1eb20c0c5411ebd045e10583e1009614b410881172afa43b208bcecf004e0a5c10982110b8243b415285c51f9a0a94109821106d641b41c98297041e03b42e38343203245e402184810302045a1a1c393004e0ff480c915900860d0c03187648b8b40948388fd100860af407685150ee2375402c45c1842654f4876452d84160f84108852d0b8255f475445c19da63a142d6863d0d7a16442e2887f0d623a5c1528ea88a5b0f8429685c11ffa0acc80e45c18a5a009c10583e100961af42c885c111aa173c1528ffc8b9f3fbc80988cf03ca40522e0c52d07c23ff41588f7c8a5b0f841098211009618f42968591004e3754123452d80960f8410882130416009c296836b00860e4c02c877123a6543c15e8595a306490c837452d80960f84013863d0b1e09ec1c9824684f7084c108836a847703b415e852c84170f84109820b2a7a41f2105c04b04c20f8441f8d391bca0f8c1c98297042218f47cd8843215641f415290ad0b2a3a7c7f990a9209609ec31585ad1ca2196417190a50b8221fc0f2902d213608ec2e7820a84f742b47f990a92096165472880ed0cb21f7413d4843aafa41f241fcf1f0a83171c2a0809b006a09b401f8e2e8a8309ac01a826d26ae1eec2a0964100965c4c4c74541806a09b405280ab007e012cb89840b131e4fac0a9854121d6) (ReplayFast.packedGroup 6 0x17ec696801f28e6045457f83b51cfa06dc70a85c3017a60cc13e889c879b045457f801f28e602dc1e68cd10eb22d449c78503230a0224817921b02c2200c27143cd803e235a1dacaff003e51cc8c28089076a529c5c68cd1079a140c4a743cd8bf604240c592990f390ed600f947315fe4614b5b937704c233421becb95141e2f7a1b2c1b522310d462948f58850b2a745af84b516b1099e3ab97008383590414241a387120e2c2c092e0826b1a3c601411b89aa115a07cc0f9009204b207bd225255502860508051022a2fcc0d18beb17ca12d423281a317d62f940508051022a2fcc25a80f7061e0c2c5c593f7175503de0d18beb17ca0284028811517e612d400f8a2b2f362fdc34c95ed10d6219c426885901ee2f6408d853317e210e425a851b04cd046ebcd8bf7022a2fcc0248be503462fac08d82ef175605bc9068bf081ef007c515811517e601245f283e3076a49fa050c01f145603dc5ec80a103662fca050c01f145603dc5ec817d014204d43ae92f9003e28ac07b8bd902fa02ac1b28be503462fac5e68351096e0704c348f4483832f3407b801f14562f640be80ab06ca2f9426e8bf72f023c7c2b7974f282e3d7a09acbbd1dde519a07bc3e3003e28ac0f681a317d6250c4a081c117e64e7c435886d10e6213430a880528ce2ef407b8bf706fa071409b8133026a1fcc0708b9b010a01fc9018dd70ec903de9cf8873100a519c5de886d0c2a21a4448922310d6211c426874303462fac5f284b50a52007c51581ed24b65e6c5cd83cd0d3e044434089e7249223ccae0848b0dc6070c04280f7073203821bec1a317d62f945f9885d17e212d434c867b092a124c8b3836f086e2eaca32937307fa0f2c5ee96ef07662f320e0cbe503462fac0e0837d177a519c3ff8803109a1fe49778bf10a5e38542b3894f17ba2fdcb778bcc86fb0fe45e696d717ee2f940d18beb096e070400f8a2b0d325fd45f88e1517ba569405c83711096213c448883523721c5c21341c1840a2f9400f8a2b03462fac09781c1026e2e6c92d8bf706fa2ef43ae97f516962fc21bec73f0a521b2c084814c84fb14ac4cd41a383464ccc5f941a38346146c5f241a397ca068c028827d07ae2fdc261837c87af134c9ce8bbc86fb135421a8873100a519c9108bbc84fb068c0288743003e28ac0fa813f091a2f34260855d10ce21b443987f10c2a2014a338bbd04060f5c5c583cd04fa5e6c5cd8bf70d3619ec468814d04ba04245bb9795016e0df21ebc74303ea15744348891244621ac42389e70366044434095a702163e5475286e10dc65e542248597089909f6806827304fa51845d543cd928625045c5862506122eaa1dac5530a7e547c0fa85030e86156c4348891076a2fdcaca81c717162eac3738936876b01240fa85030e86156c4368615076a2e2c18793c700fa1fcc05b825d16ed0ed6261804903fa3b148f68b9a86cb18a40448bd88693188440c8820867f0ecc2ce87df2c4a10b2197c7390ae50a9e2cf8d4e830312740c04193aeee20420c0cbe502d312742fc8bd081fb0f04449405f87ae08240a6813b02721ef400f811500be02ac34e923509b634e426e84d104d609740c0830905660844b2b853d02d225c4c0583d5071603f20c0c3d725121ef400f811500be02ac91a84db09ba1344104875d0d1a060418c86f519de15a47b796f31ec5060608a805f0a7a1a7207ec5691ede1cf4153405f8d3a140c1eb923509b634e426e84d1022a007c3de826b04121d741f1852f030201f4c2f959b2aca276c86580352e6a11549ab805f28d2308c74a91c91cae0cfc714825d03265bcc07e836520e20d2410780ed1cf63e0401484e683270f5c91a84db1a72134400f84b30f7a09ac184864d11ce39ec1978f81134e4cea0c0c3d7246a136c69c84dd09a209ac104875d23da060420a96eb2cba167c35a8d4e830348d426d8d39032613441eb82090d9a0e2c71491cd0eba1ef4135869d04ba0ed4297866923da0f8c28184dd022a007c2598947114a0f3418482a50c9a239c73d832f1daa1cf47c08935134e1af40c08f0e879b5bcc07e83651ec641c43b78b0505323b520c9c69d0a5e0f5c91a84db1a721374268811504121d748f6814d239a04e464186cd1d2a064c1e68e291cb2579c222896f085228cc4f4868b09ee0b8c62486f3247643448944193841248d4268869d0a5e0f5c00f84db239a320c0a6813909ba045474a83cd080634e44b7868d03250f5e91a84db1a7213742688115003e1ef4104875d2aaa54f4a9f8acd007212a48e581bf0aee11140c9d6f31ec62c144fb91231da6460c0c9901c854f007c7b782a716522a146ae912d1586357a1dacd412f9d0dae0f6808b0f1d0bbe0249256852b519cae2933684f7196c980825083671d0c47c9412824b01248e68115036607e402481252d6102a600f80a8824b04540fc804923da32e40d981252a2e34bc13d961f052a026c0518f5d134a4b3c0f48d2909661e8c0b787e72f0634d214ac127022a346408a8bbb04f6319c0d98d3d1a5219fc25981f9009247b4b0f8cb92a2e34bc09b869b024a01f400f8a7b0a8234ec9bf82710bfa475c12688b3115222c4428878b0fc6226424a80dd28a6191c85b91e484f701240fc86cd2cae0494024811502a6007cb3e8f5d1bca12cca8b81b31a7a07e48f68cb90d36)) (q (ReplayFast.packedGroup 6 0x2f8c4c981a5076a02e405e8d9326561532271cd290e9e071c5a68a9f016e264c5f142e9844a0ba226cc3bb1951042eb6b81ad0216071c3a084d914462e945f186e703ea0974049861f024e496c5cb83210966135c8798be110ce1a8414344d9821601240e38203035a136467a8a670bf607d498f85090a06147c679960b017a05bc03e8f5d14aa0cf40f4850519e1136612e81ad09a74bc4049410b82165e6c101875704ba28345a681f5035a1d34028925b0126187c05b9785275a238c2ad80bd2662140c59484bb169224ec26c449da4221b32085d6d7035a0974049861f02162a7c8b08be2821706b43ab82032f360974049849d0f5e07c4291861f126224cc5118ba5016e26749638e0f111626142f9886710d201fc0428b852452488c085827a893b187c92d874102fa0b8c0af86e7063224ec24e852303e207245cb8a2317c202dc7e3449d953e4fcc5f141ad89a65b5c0d68b4f014236cc39f801f154202240f684d309c634ac12e8093016e4e843c287870666224467b9191193238847fb8dab09f6140c297849d2f3d13ee6ff932509a25eb4bcc44e389a606b45a7801f1542028404481ed065a1e8457d88030f16138c29580bd1c2a197c06f44e3803e2a8405087a1100606b45a780892435134e0d68b4f0142007c55081b71b5d06b600f8aa1022a36bc0fa81ad0a0601243a1855b10ce21a443687f110b2224430a84fb1a56134c050853309c636ac8b286e519ee059ca0f947926ba48cc1dd82430126515c1b38d9489f7007c55081151b5e07d40d685032619138e08a8daf0e8606b4281801f154206be03e8f5d1b8e02c49be41ad835e34ac269804909c606b20d7c1af017a04544e48dae835f04546d787510092007c55084fb035e36ac6ca960b017201f49b341af822a36bc3a8804903f2007c55084fb1b5605bcb0581af00fa3d740ca93690a0b033c04944fb803e2a840fa969f28bd134e2698be489ef04248f644e78a3e471a271c09b014638ba269c01f154202f4046825d012602dc08a8daf03ea12ae3a1851f265111d6024927888e356b44ab44658e1a1c5c32540ab880e02aa230caf315da14145784331809221220d1c499034509be88f90092a323ae2136c4db0ac108de12e8bfa81a701244c640bd803e034c05e80ab03ba3c7a069c11501a6345405e8d7f04de05a6259812681a705a40698d8082d302f4136826b1a2a0cc46a18b8d009235fca8b97a108ea09ba05ec0bd1a2a05a41358d8082d302f468a80d384ba024c30f801f151e02dc31e8bd102d215c49f482e7046e04546bf40bd817a007c54740bd97a2034c2308d81017a0b9c0ee81f3065a0cc46a18b8d1afe5c143a883350966264c401815303861e7c0848182817b0cb405e4461865a2f4423082e7017b0cc46a18191009207e405e44618e9e07cc1988d43264602244c9880303861e7c0c1810907c2529c6bf4331866236042388d15003e2a3c2328d830b86118205ed1ed01791196b6b846488e311c41348a8e88e311941988d8104ba024c05b861f022a0b9c9f48bd088cb0cc46c08d7f003e2a3c2388d830b86131cbc38465012511c61988d811afe007c54784ab1a2a09743ab8bd1012611c4bc244ab865a35fc9ba970505ce12cc25d804903f251b46bd433184d60cc43a996d71afe5c14238c4b309761b6c3538d7a866311c4136c26d05ce09ac68a946710061e2c54781f303ba4e8419844719b0609ac08a8d7f098e5c12232c25d1a2a11860a88bd088ab599c8d6444da06e3cea224cbad0ad62fd221cc2031e3510a62148e5f1d3110a61cc83a520d10fee15685a31be63c1a1e6c2bd0a2a1fa2111c299057a088c8e882dc8417168c156955a836f148c3f2412b84165adc08a801f230a04ac66883cd015606da1e6c20b2d6e0f3419841b784c206da198c2610125082e1058cb7064234b43a491850256334400f947303ea0cc4108854107f602240468aff017a01240fc967d035a3db418681530d9a04bc09c85030a66337c259862d0ab2349c68f886702ce16621fdd185025633442a0820b1a5a0cc41fd82b32bbd0fee1989185025633442a082111eda2bfc2a085231e6a012c8f480548417082c8c2801f28e607d49a1880310de01f40448aff009206b40a9850309663ee2105d185025633443a8801f28e609849b48092836f02f40db801f185e51ca0dbc01f28e606dcb5b8093016e0cc41058aff009259f40a98e550966140c3a185548417007ca3980bd036e5adc0fa80930a424e849ce86151a5a21b4bc541b7836e171c668412b803e51cc09581b72d6e0f8457f8049041604ac0db96a12d6d0f863a781f301124c8c4c988032d42070c3cf84b3030604240a941b782561d3c00f947303e6461408a8aff01124c8c3ff8803100221343cf878b1132037c9a2921b0386140c0c19333129e04240db8153096660cc2e1839f19a6369a1dad3230ffa1f1497b412ba30a007ca398d2d0e8e0ed408a812b15fe024c0f680b7079a187c47180bc876b5adc09580930c3e0fea161d45705861854360886d229904ae6968747230a007ca3985fb07c20fecb5b8125076a2bfc0958d1e87f746142fd801f28e60cc40fa937725ea2c6425989d287c3461465b8d2d0d36007ca3983310c3a347c1da96b703ea4ddc58c967d025e04fc69284bd07af574c64d43b5a30a) (q (ReplayFast.packedGroup 6 0xf2468697111a0a189c0b08d0b16a204ac65f867b0a5214541e180df19b61e1437a8179245220bc128946f044a0eec182830712e64dcc8ce845687932c4c00f9281036e5fba1aecd0b003e4a04688812503ea1b9479f812a857f07e402486cd003e4a040fa8c4700fa12ac65f80a3013625820e6c61f039a049408a82bf1a16007c94081f51a2232cc34d890730562574360954a857f007c94081f503f2012430f8c470b9632fc299960b27de01f41e693872fdd073615f8bae82c31b940b081cc857f2c4c00f928106c6187c6888747016e0e144718cbf14aa26849bb8d051a16385468641cd816e0d740e687d5057e196a1cec115033a59b42764385a18a022457b43818b36012c6ed96eb091d0d8e0f681f316250bf61c98d3883830e74761839b1d9d029e08a804908b1014e1529560809722242e3804b0c0e182402988071329014e5c68053081219b43278651014e27940e083ad0d5e15242dc4053881203cc2a6805321d503ce20684090339014e2a680f30ca2193c0e08409069e014c2c684d5155107061c082fd076e181c95f856106c6103420483930c12300c130864f0ca209ac07983c92a72153c2da8e6d254e047c92a81c108850e0617e83b706c61024336860909f20e04389953a85fb1024336860904c20bf499280172d5e0e1217ec609081a181c395826b257e1c7c683856108120e4c17e93d7023e110e2a683170e110bf6304840d0c0e1cac38f92bf1a0e09842b084090726209c1c295e305fa047c2a68708870b0edc1c2866d06c610346018153210a5f5a1fdca532b7a02820c1c01f03050c5623b84cc86070db40a5803b03f2080c0e7825f0ace0fec2d087a508860cc4234831524ce3dec18143158a9a0c548754443856e0fee1b6814b0db10db669c97a11a72137c36c819100760db415b8bb286db34e426f92da84bf34e426f86d92faa16841fd803b00920db41db92db0f6e0adc2ec825f24225eec1c843fbaf4234e21e6ccdb19d60b5c65843c7847e138485243798d360b1a1b2cc49090639621a0d14108d6452a16fc67b28750b766f792e2855f0abc73b80271dd50abe014802d1cc909c63a786d7177d09a62fc880c841f09bc029803f041e09c413490ee84e343b41c9859d20fa5554a148fe881e7167434480f329d909a6aaa854521e1042e134810a841f014c01f9575041e43b413891750b4a52747b095552306164476880272156087c80d4271807e014c10790ed1d5209c4874858f1e5e009c83e821f1ff909c620587d2841f00fc029820f04dd05962e985ab0682163c43a8045068247f43b0837902ca0f1a107c271075a0e4c87690d7068216ac15785a500760db486f85d3041e03e4829420fa1e243b42c7820f0cb22074a5742af8b560d042c7803b0b420abc1b6905321be083c2e982b70b421a3434886b70caa52ba16dc2972afd09c6aba917f04e216448c182b72afd09c66f283ad2aea4524768840b1ec2009c13840f9855603e2138d17f09be2354855945b056e1a32137cd39007d088e02484a8836b007c3dd4105a56e56ac6614053ab2200fe00f803f1e82432484680531f6a5554a9e82b12a7e447c75c91231e4a15ec8909009020a417c6ee93e52b120aec81c82e32a1e4764a884105857a0a6c35887e880a700fc7a0908d0096447c75c900904460934138832d020a417c14c82bd00a61fb416d4105865a447c864908d054a04140da826f2afa199400a82910576543c8e882de84df447c89186a913ba0d92111ceb92012010c846911f007e3d04864804b04de1ed43d987b10ef21fac8e78ab72236014c82f82a5020a088c891829f13ba0b742729118844700fc7a090c900960fec2519039276a44820dad0c9054a423486884432245041686486b708863c92029c043005a1de402980590f2a0a6407683cd29f6170c04480a0801f018400793b4807f432484690cb22463c9400f803f1f6a0a7c08282a520be3ed40768eb9079a4022082c01f007e3ed486490cb1e4a448c88f8035211a012c92890d11d72578480489dd0b5a010c88c822320be4f9408281b50d523e92228d30b28024b1a073c0e72fc619d45dd96a508a2039a0c9d15f0b86064a1bacd470b360dd22a3c6bd0ec515068c0916b08de3f32296c8e922810f8600f8d7116622a346888d7307c22f3a28ad28101162a44589450b8bda161a282d09f00de5b4a22fd0011ff6117c7ff41f783e607dc514442180de5cd21dac4211f3508be30e822e85db5afc02c4275808a1d92117c7470c95070e0a580f4830709d40858d29153e0ed467a87a10ff61fc43738183035a1d3c0fc80491072138cbf58d5b199e369454c86a11b260f0430f8093019e070c1768225028a50ba0e1c04903f21b9c0f981c302b24eec0f4807d045e3952271c13d08e909d60c18c97076a33d40858a9f1a5209d492d8cce84eb01240f9947d1b4a135cbb5422f8a0646245f14183969a06b408583b519ea060c64b8d2926461fec3f8815f28c209d413984e28307042c69481ad076a33d454f8b4d26461ff444887fb0fe2200c3c5879f02be07cc4ef89e10dce4e64a3082730a0a142c0c1810901da0ae433985db284e17cc117450b8fb62f8a282c3b502160c5a117c74f28f64da406e80b3016a08bc001800e89c73f4c66743b5838e2d340d6810b1a521d3c54f84e30126) (ReplayFast.packedGroup 6 0x7c5164611803e286a307c01f14d5182e00f8a6c8c13007c5344607803e28722fec01f14c917b600f89fe8bb3007c50b45d3803e28ba2e8c01f1475173e00f8a728b9b007c55945c7803e29622e2c01f1441170600f8a828b6f007c51a45ab803e2a222d4c01f1549168600f8a0c8b33007c52d4597803e2a8a2c6c01f14e9161e00f8a668b07007c54d457d803e2a9a2b9c01f156115c600f8a7c8adf007c5254569803e294a2b3c01f14bd156600f8a268aab007c546454f803e2a7a2a5c01f1471152600f8a3e8a8b007c5124527803e2802290c01f14ad145600f8a068a27007c509450f803e281227dc01f140513e600f8a1489db007c50844e5803e2822266c01f156912ae00f8a6088d3007c51e445f803e29da223c01f14f510fe00f8a7e885f007c5564429803e293a1fac01f14f10f360e48d008793149428f8512873b065418d438f8afe16141c7960881f300e407c4377855a00548da43158bf6003602a80ea8017163c1a79663085e202c440800b1d3a3ab421f8e8280170d3cb318153085e202c440880f10ae204c3c18809107600bc1fa858f245a373406b800b001a010c7f88de920020ddc36086fd2e1a16a432085fb274a0c541a78109200e23ec2ec819908be111a18ac3150dfe0fdc43388d8838b10a4830905d073e3a4a058c0b1038a53021c2c67b0d3212e4a7a43519a9a2a046a28d43097242ea15ad5a9273507be04684aa82bb11a46b4850f1ab503ae07596d71ade03ac0f7815d035a03ac00f851b038e33a43738a8b03ea565415a968f18f107be6b7801f151607d407581ad165e07bc0fd8d6506a231e4445839d19d10d460d68b2f02220ad40d68b2f0a3a007c54581f5158a062c91188691c8507ee3ab81fa856b03ac3ab81ad096612d44df8d6483df03ac0aec3cd1a1d03ae0d68d73014e2cbc0758d0f02ba35bc26192ae82bb03ac0ae8c79039a029c59780eb1a1e0f246a581ef1ae61d2c0d6835102120ad42978d6b0cf623ea15ac35102ba31e40538b2f1ae606b433d8529217a0ad48414351814e2cbc0758d0f1ae606b48ce8d650d3212e4b14415d81d6343c00f8a8b1ae606b4a7993331ac903ae6b9815d18f209740d6867f014e2cbc08880eb003e2a2c56281ed179a1ef41968319070a3fdcaf78d6b1a9614bc27d415d814e2cbc075801f15162b140f6832d1ae606b48c8838519d219ec1a840eb835a35cc0538b2f1ade1bb4436861510d222449118867245207c428e84c3137226ec00f8a8b09ca31e433d916719d213ac662869b1eae09745e68ac51852133405b8f3f0afa062c075815d0d261c5c2e886e10b1e043c9d3865a89cb007c54581ad1ae6029c59786ed10d2488c28e8111158a062a266cd6f125e2cba251c5fb2431110613f896e81b7110406d91b4893f127c87c449d8b065b2a247c6f31cb26004624421f8b1e009c10f447785660ac41528ed31cf2600474b44698a3627c222cc04924fd110e1fa80bc887b2eec5df88cb17690f8682797c6876b4f94b9b435d9f3253341da42bfafc211ac2418fc883830704765405580960152107c6f92a3107861ae82bf03c100ae78f8f5f041e0d3c73395dd1e0200ac2d6804329b61dc43bd91d3110a50347c39151057a3d8c35b960f1e210f5e45c841b0179083e01e820f02a500f61078f411dda0f5c0f28f4f007a399c7af8f1f1fc21dc48e992431e02562c78843d79e820f5c7338d39075a3d3c7b18f5f0b224ecc46a43d78052399a1e6c3cd165e4dd46b743cd9ade01240fc97eb1aca17340d643c98792183c6b743c9ac96007c545808b26d24d9c61480b91aa6154c19683c906ba07821e4cd7303de1e5c3fe87c53092089488780a08787022c9e5439d82be1b9c2948743096a1564987977510d6219c4348089109a1fc49119461255609cc2378fd310822e421c2c7410e7e34441358d7285571b9c8dc41cd86ba0734318417b859605ea098c96f055604c21b1c213055652a207ec69901f90b0e4b782a50261078644d97f102c2051c1028115093a069494d934f0e62007c0e682c306c6078412d80b1073a0b641c28d54873b29bc6878b131a0a18749f441e182c24a6c0f0825523910e1616c8a8d1ae624d4bc84363819e61240f091c88587045400f81cd285e149a15fc1cd02c2154c31a82bf028e0d7400f929b04e65fc41b183e10586612411283852d420b64639438594de59646878b13218a4c44b1b944d0a06148466d8d0b264e340a161c52705b229bc68790c5058634121b1c4e302c10d760b0827f028e04f4264934f05961cc49e7988324d60d74b71804c86bb05849a787290e42113c109843c857f306461596a10986024a0e6c1610096278a0d2c38f0b6e4d3a0c6c04b2e2105860b0818d15220694294812a834b007c9408161031a2a443a281a52fdd06360b0839d022a13b40b08c472cfa3d744e48cbe82c3058460c82bf003e4a040e6836316260d746868d112fde0e142fd8a55031a341470a8cbf0a56266c46291b702550d763d78bae839b058460c8d1119661a6c00f9281024a01240fc81cd03ea1b340e280b923823414684965907ad0afe1308d0e839b007c0e6928082c3007c94080b702c204940e6c35d03ea073465f84ab011a2eba0e6c0490a660afcb0541619626007c9408363039a343c02580b71a2232cc34d89070e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x5894b75860d0bc201341dc96e280f70c2419c83371465006e025859f2c4a5bac30685e1009a084400d828d2dc603241d680a50da1013607e82ad0096167c15982b70c1a1784b2e96db266a06ac00d837529de114c3ab959502160cec29d81cf03a2074c083804d00f652b44e040fd8356082418780d3035608241879595051a03f400d94ad081e0edc714823f02ba45c2104c23703560cb414b801b0766386c2a68208846f006c29d81ab065a0a5c00d82090686108a104cecd22fa429c8a291790cce1af444287ef05c107060258f6503821b643228bce83ff10143f941ab809618c402593350b3e5894c41417782ee3f447cd829b1f123de41ac8e7082ef05dc83882990e023fe41ac8ea282ef0a7414f87011d1e0d647f540ff9abe1cb43be40fd80960a0c270406386a6018a00dc01b0096597407e85df0bc2576207ec04b1fe9006e0d5801a80c70b9439e86188037006c14685330812100c281804b0be25974b7580a100a2018c3ad94ed08922fb407e8283026a1dfc0ff40fd8be20c5c12e90a10c3e1cfc2f895830c922ea407e8be880c70a34299801b00a2012c05096eb2cba102420185f100c6112407f84b306ea5784b7192fd1c522f2c2e28c33178503fe0a992770411018e02586b729da13847b2401b851a14cc025965d00c6005400d845724ee03fc99a8c032b6e05dc3bf94c9062d05de025965d051a10241f197cf1d41018e031828d0096597493a96eb08064a242cf88b480c70a34025965d24ea100c0bb806304134954933850080c705dc1469541025214cc025965d00c649d4b75840f0812100ca7681ff078e5ad44c585010c8a073439493b10872097419241ffa4aa3cc445a41778096597493a837502ee13849b5828282ef052414683752a8204a402596eb0806137caf096e32e8642d200dc28d0806012cb7580150036167c0bb41ab851a012cb2e85330806018c9b993350515018e37a817924ea1e1c27e4011826a012c149804b00c606242cf954118064cd43068011309218c413391cd071d018e0538063035607fcb858c4883ff5504b8595e7053e39620d5c063051a0f8c02581352dd6062420e82630f5a06ac3de869d041210242078403007e38a401583672b660fec25685c3208246048ac92b323fa20247cb95410eb106ae0258135096617c40d580a1051e1e545c441ab809606ac6558569036e2bd20d5c73f026a12cc2f885c30c8e227443781ab28aa36e429341ab851a2bcc3148089134200ac8768ca502e6101c1e84063851a062402585f101d6018c5bf81ab15ce0b443d78e1518ed06ae031862b16fe098c02580eb051a04d425981ab135231dcbc282368357012c09a96eb051a06242598631103a50bc067932b062656cc22a81ff1fb5018e025818900c606ac17f86308357012cb2e96eb031204d41a4859f2936550430696250ed649644c0814703560ce44114349851a101c201819c80c7062403182ff819e167c3b5406380c6012c318869d05fe040c8be42ffadfa19f43224063809603ac3a0828d07c6062420e8409081e100c01f802b0d9a5bcc01785f1215a392c8c0915d0b7e1ae4031835b101247f41e285d707d90b463758262859307c4b7042938b361b3c34641d9935a0d220c4c1892a82167c60181d9293600ac008970b026a012cb1296db054e1e7417f82c9093e408c1d98e2908ea5ec43d686cc83b3300c00a859f00961c8439193352cba1e747de829305a20764318449bb0a237120c4c49b1a721e8c09a84dd0f4a55043d1805f040a126c09a804b0be24734944818919da38a462391570dad1eb618d881c8f4b012c6ec47a393460a341f1849b2e16550401f848f0f46593c856904b053a3e6a3d1c1350966012c2f880eb0c5631dc6198c6e89375c2c0258c030022126a3cec04b2cba38223cbc04b2cb9076602595852dd607641648f270672353a3cac5c325d51e3e6138b690b6e4ddc56b4787851a100cadf4783a5a245323bfc45724ee0ae21a4c34900551df67908eb31ecd1dbe71480e889d3142498f437580960dd21fac4e907e91dae025860d2c4a5912366c6cd179d0d061a083992c011d8e025965d0b3e47341d44761857e00fa337d14b09063f0a200d01d09063df21a3cde5068e19bc20093248eb33f340eac1d51f350dce19180b706e506560ca867e87bb37ec1ee8cc28ea713bca8185851bf661dc661474b822a0c6a39ec1f309d90d465c48e0f16c5007e00f83508157007c05543fb803e0fea0fbc01f03ed191600f86448843007c2104739803e3e92060c01f01811cbe00f92948e5b007c5824713803e527a386c01f0ed51c2600f88168c33007c30c4349803e0d222f1c01f0bc514d600f85348dfb007c70b46f9803e382a37bc01f0fb5058e00f816283bb007c0ee46eb803e1df21d4c01f07511b5e00f88f08d9b007c49a46b1803e2972357c01f1ed51ab600f954c8d53007c53146a7803e566a349c01f310d1a4600f8dc28d17007c92f4689803e3d2a33fc01f2ac919d600f97348ce7007c9ab4353803e0d4a336c01f29c919a600f91d48cbf007c71240a5803e0292068c01f01a1195e00f8a308cab007c4774651803e23b2327c01f11b5193600f88de8c97007c46e463b803e293231ac01f148518b600f8a448c57007c5234629803e2942313c01f1431189600f8a1e8c43) (ReplayFast.packedGroup 6 0x22c2aa41e9803e00ccb6e811500be555405e802b0c6203a41b38e290346035203ac075003e13740f482b10f7a07320f4c2b12dba5b0a03ac01f0066137409096dd26660454a2c82e7017a01d4a6695e71a9a14a4bbc4075803e00ccb6e9459017a0adc03a401fae06081409489792dae04548d896dd266648d44c5853d02c2007c146850482ab017c318401f82aa007c1db96dc803f0ec4b6b8395031a1a4c0e6801e82ab1db439181552e0607a496d87b683d3081427a842b07aa07a4347895082ab08142198e5702a90616044879f019611bc2338184831b09ec68b82bf1a3a1a6411f888705c209840c68c1b1a2602dc14482e705fe340c25f83710d6608c43c442ff85c22e3411f42e1847e154c170812505cd0b8668d82bf05c2340cb1d82bf1a3a09ec68b85c3129622c444c983317610b8615f8d1d04f6345c05e84b9051a05f411f888709b62ec44d688a301123da2168c73f0dca145c38288c1117622b4143863f0d8909ee11f8553024a09ec68d88e1047d0afeb6b823e84f70b9c15f8c1b0c3e221c05b827a857f08fc1308d1b057e1d5468e82d11a06170c2688d03047e1d5468e80bd098a45ca168c23f04c2346c44384311a2602e430e828904f60b9a15fc23f09a21db2144c115047d09ee9f48bb084ef0224015423f9a32221c02a8d1b17624fec05e423181122ec2032c065138a056e05b815a842b010c0a0415b82be056c13d41418baa018401380590eca1dc48f8887504ee08c206fd7a106060ee203cc4db22ed001e316805518d201e405c861d000e2b949f48b7c80f301e4b6b82bf000e2b9203ccc5f00f2015400380df18c64ccc16840df98b6098c0a08c5b097e1a640038ae500aa31a42e180df30662df206fc89d0f16225c426862d03da18e405880df01122df20a0c26300aa31a43168bf90c3e333444b88ad000e2b940f696ad18ce4ccc63184cf129501e611f8c5e80473d0c31c80cf04b60d9cba386690a1601e40a08023042a162c14494a8847f001c572826300aa31a415f84db047e04d48ba85fb16f90afe02a82be847f10c463184b918c1001e08a812718ce001c62d84df04c61d2425986af0aba21a4448886b109a1354631869918c201240fc896512ce08fc1708c5d0a3205340978493092a10ecafa95d11eae17e42ff85f510ed0b8663084d518c612cc02481f923da0674622853308f108fe11f80a38136028c075423f98ce001c62d84df04c61d2425986af0aba21b430a8869105621ac4268c6118ba146403e84d518c61a6402481f90c5a0534097849506de2df49d0945717f261e462f400798ce0bfc11f81f9009247b4622814d027e318c35087430d5e1574435884d025e12541cc82e10726001c01f42ff872601240fc84b328da31aa11fc23f05c3319c3a18393009207e43578153029a12cc09f8f5d0aba0a3c0ce8867038e140c2998c4e847f18b462e8c67047e2df2168cae5057f31a4633862d26ee2df2153c14b0d510a7624e93108527325c6258ca50482327a135c0550c61042e135810a851f07e4145c1152d610a0e0e697f0850307b41e142718c7a09c211fc74309cd08de051878c84130f244fa41d389aa48820e8c26d003500ce02480328097012cac241c18096194a0d5c04b2669062614b813482bb48d400d412380364b3206cc1ed01b1041e14094a88207131c23140fd958e17f2075c0491c5d0326bbe803f074a484a057c5eb0d0d02aeb6b801a80bb158400d404d86420de200dc05d009a135400d405d9a72013402e83750966032400d828d009617c40758e2906de126406a81ad0e8202ac5a685a12f0a02bc0498b41265614ec2a697f68157012c026805d06ea03ac00d8e29093203540d680ab0f5e153a06ac03f189227dc23580d4815700fc026801b01d638a424c805d06ea012cb7580c90be202240f6802b015619fc254838d057e0d9c0d687412746024a075c0c90206012c075805d009a12cc14685f101fa100c207802b020e560c30f861d0f1e0d9c2e081b7164d041e59680890b5503f601f80c902060a341f191791d9a269c80b405d8036013426a804d0036135c064805100ba03ce0f881ed0395017606480ad009602842f8805d178a2f2c5e7867b05b901760268375019202b4259804b0be201745f190db17ea19ec8c0405d81421d0caeb92ed10d21c5c4488706809b006c09f804d00360a34025805d01e60e0c0a997d701fa041c20687df2109041e1dc805c81fb012c798958481e70edc02ec01b01e6017425787210e62373c06481c081e7012cb2e96eb266a167c07e80f30c6103f6910801a81e7188c1d440c9809a012c064830d02da167c33540c9809a012c0648631061e0a34079840f2c8503ce025804d019218c418780d28193097414680c9081e012cb2e804d01e6048c99a859f075103ce14680c908060d9c2998409034e012c126804d003612342f893350b3e084415282b32c4a183481a80f31f5638a401f86d70cde206c20040f3876612641dc40c9851a032402595850b3a1d9a064c04b01921cc439182a68193620c026c01b0312012c008837b067d006e00d81892a82167c8e6876a80370a3400d80f30356006c18795950096167cb1296eb0c1a178402680c92dc60dd4141401b8036012c99a859f0c1a178410881ab051a03f4206843881fb006c064c04b0b3e)) (q (ReplayFast.packedGroup 6 0x8fe5798629264a140c64b8b89236e1124c3341c780b608fc62a86e7038e2e2463f89d6838f071c2998b89264a3154136d2f1047709745ff41c78c52001c0d58d36801318a40e382630012001cb0f81f3070a325a004c00900b608ec11fc30b2ead08ee62586a1047500260e38c4b026e1a843148af3047e02dc05c8bff191a00241b78497086e4cac9b9888d06d6315211fc2790c51071e62586a1091a18a411f80b717fe09740e3423f830608fc42084b7051a31da0e3c741038e31541e087fb04d9071ebaa81c706350a36314819115e609e69f48b88847f1a8411f426d8c521e84003423f886e4dcc11dcc550e820f044498e031711079664f8c4b0d42329414986e50ac90746b6b8262839f0cb413541ab8bf62e220b9c5172de61c6a0aec63525e2189a0a1c1150e19047615983f082330aa4c1140ff87c626b4a2840fd86ca00fa060c43f01fa34f40608b23036e2efa066c5b1078103061ad80fd019a08fc21f8d3d0182265c4368899138e3084434882b0a3e03fc6918367077646f45df40ff86b603f4066823f1a7a03044cb886d113259a465640cd887e0d6c07e8d3d1a5a146c963886d1132033407e8d3d087e0d6c696851b258e21a444885331a464c9c6718589177d03f608c8b2301fe347407e8ce306b60dac21f411981fe14c468e8d2d0a4a0d6cb34828d22f503fe1ad8e151a46187421f8115164602e49f48bbe81fb0d6c07e8e151a4610fc0bc86f50a5e13fc1dd930b105e224c066c61d019903f668e835b2cd204545df835b0e8210fc591852b04fa227446292bd1c0503367018bbe813f09ec0448340813b1064457405d80925d9a025c06f037d00460e88d39002241341464011803617c4025815d0d3a140c0b98e1b051a00ac20189a90a5e01740088309013a134403d409d9c52003407e874128f2230c44c86490c2e187421685c1164e03fc5e1405d8096006c26d815c8097006c136805d06ea004414683e300ba06ac135824d0036012c01f809f08ee027406696d703990336be1909b06963fca04ec09d0035027e00d809d1c51017602e847f00360a34b7a81350db204740e78380806f00dc04f80cd2e160a5c01b924302860d5c08c8fa921da435c83e90531ffa08ec7f0411982863aa204fc35704f240747e88de5081652b4b8590ad052e3b4c0f2811920e20a9404f41e584f23f447698029215a5c2c14b901d1bca102c29c81e5068e1544176823b20e109e66f2840b006e52b41ab970b0b4a0a5c22997371a7207941c9846308ce09e422b917e84f319642c8846909021d647cd82791ef911a685393a9202d119e83584811f15118e2a1845708ce118c7c54467a7fe196434186ff0d7a429a231d04b20ce3a5c2a38fe088af1bfc8bc44559f9e45b48bf8ed113ba42aa229cde5081652b404f408b8052044c3c886dc80bb017404544499f8a18a2221c24d04d510e6044824480ab0854129402380aa008a1fdc05507f5064e02a8192835b01540d6418380aa060a219c0550e71060602a81808143015405042d380aa0b4a217c0550d8d02fe02a80be8133015404c442380aa178a062c0550189107602a86fc829f01540a7416380aa058a209c0550e4d103e02a8ac8875301541d4440d80aa394a204c05519f1101e02a86ac880b0154451440180aa33ea1f7c0550cd10fb602a8d8a87bb01543af43d580aa2bd21e8c05518990f2602a860e878f015462b43c580aa2c3a1e1c05518010ede02a8c8e876301546db439f80aa2d721cdc0551b790e6602a857c871f01542b9438d80aa15c21c5c0550ad10e0e02a851286f70154590437980aa32821adc0551a7d0d6602a8caa86a7015469d434980aa310a1a0c05509990cfe02a84aa865f0154234432b80aa3052192c0551b750bfe02a8cfe85df015461f42e180aa2b7a15fc05516050a9e02a8dc0851301545ab427b80aa2d82137c0551b1d098602a8c8484bf0154217425b80aa329a12cc3a70b5a010c46385c881f72ae407d86ba84630124153421d84b255aa00bc01709fa0ff445a41e986560c5a0f3c14b00761aa2070c0b501c10706281832f041205bc17741bf81d60292039c07301a1066e5f3976282f707d405c90e3073e0e6c9c44161824a2c7a00fc205003d055618d8ea881ff26846a8409d89a20512025c28d08121674b9d804b00361a743b1408b9a720a3400d808b013a100cb8140e3acaa096a04ec15d00220a343cb801b08265bd4297898b0db2073407f871d24fa3a02045c28d0036103cb814075824e018a019d2c5082e097c346402f87de038a00fc13d029a007c99996d7005e46c409a92352e065b744c581610d265b4c40f907c805f5b5c00f9333040a5b74019802f0d3a079c14688b92dce3124349402f80ea157c00f81bf00665b74b6b933304de00ac0178753011613cc346828d043a02741a084432b990276146868d02ae5bccbbf8ed31596452a045c1150a7900be019826f083a007cb6e96d7005600bc346828d02ae4874b73918322ba54248fe880918920d6a03ac01f037e4ccc1c5803300565b7408a876e803f4ccc10281150252048400f84dd029201d42af808b07ba17942bf85850bd2070435a817b013a330c378815482f715fc2f28e8907a605ea045c055003e00cc26e96dd022a07a490b969130061774137802b033660141d286bd1662) (q (ReplayFast.packedGroup 6 0x1ef40044103912246dc31d40cb8716002400386270bf6050c40640b389661b046be850681474b1c43488912446219c3f881f50e9a5e74a3c92ab2456518404280ed276a521c3df40618bf217cc089874d0f561ea43bd882900c250549be80b32a250186963886d0c2a219c41781f5010a53446fa8e0129ae48e2004c00901462e12004c0a300c22d8c31380cb0012523c0e340cb8a360022030c0090a36018405186270196187c00481f5258e383c4db886710da552c97688990b1e032c30f92290cb6010c92285d5041a1fc401380a300121d3448e89c70f02033603280cc80c304cc004851d0196058c4db810303e21d3491e861f10da22644de89b510ce48a432d85ad0d2e520430a8831248a098c0a78757064621ac42380a300c216b434b858f008608343f884b3074e09643698141068a1222030c51d136e07c491e886d0c2a20c404288990e9a52044339229248a1754030820d0c3e21ac423887302b604240bf8373025e53220b1c0a30c4d056e28e8903090a0d140ad414f80124dd400341338266097400481f10196147491e8873100a519c003413381462d8a089c5bb0c365542081c009098607c428e817d0146040c12e8bc88207028c48d891d0c4e0024065923d10ce1fc4914810308462d8c1a883930b7616fc30f9245305e26dc10a865a8207032c0518b7f0b86108a078c435096a06b2065c0a10147028c00381130012032c1ea80f12739032e051800701960024b3684588147044c1c5800904ba0f0c05b813304c6028c130808d133e040c20681d30019028e099826304ba0024089838b03ea032c10180a301af1f340d640a381ae028c06940d790d2488c433838b078602dc1ea83fb0a460ccc06b818b078e13dc4ec413381965e6a089c0cb0bf6006c87740cb8012032c3d780cb001206dc1c540f18a3a06b2065c14f0716002406583d506160f1c37389d104c21d0c0998113067209741e180f104b614243fa942a81e30e2c62c8729035a146c4c4826324ce12cc07886d4829f04cc08980090bf6510c0a7931f0a06058c5788319264e33620b1c0cb061600240a793fb02c6134c629416384ba032a0a7c133001217ec0658527061618d4373945d0c7504ce065800903ea0e2c293830b02ba09742e9411381960024089838b0ade149c30e830b0c6a1b9c4eb851b0c75044e00481f5022604cc1ea8aeb0c3a053c2818e1c829f00241ea83190bf6136499241338012058c09993fb191104ce00481630e9a032c18581f50672006c30e80b911c6060c03e816f029e314470192f51c8a1b9c44c84b306be04cc34a86da82df05bc299805c8307058c00481f514a9058e065830b00120f1c1db81630a3606b20b1c74301721b9c0fa855b26fa4d2c43382432452556412e83c2822700240fa80cb0226058c1e383b704b61b9c0b380b90e86517c284944310ce4df4121942082c700240b184e91915058e30e816300121d340fa886f075e156a0b1c89d1c05044e18583d52c4e2bc2065c009000e1d4419a880310de1e2c0658311273a044c0b184612f6e10a44aa8c8a82c70024003939d0a060cd44018837264a0eec0c1851d0c7602240b141838a4e0f549858aea8227002400380cb273a140c19a880310de0c44089932703b104ce0048263098602f2089c009000e1d4423097b70a3a325206bc3fb07aa379c12d40cb8012001c19a880310de049c2598912801300240658629000e07cc1ac874f171205442fd93432d8e20343fe87170a06224438186bd04c611ec22c8864819708ec0658b8906b218a430f80b7117e4bc49f4889318aa2bcc9148df702da491438f8c9081972e241ac85fb0e8218a40658c5506162bcc22481ed274608ea065cb8904da0d62032c65b00860184013806480130d64314813317fe187c05b8009000e1d3c0f9941b25f6112c1218b8880130d640998bff0c3e0c8c0d281530966006c8e692892f62080c0a68b870272032c1b68b8903060d743a085fb03ca00242778fa281973a7c0d28203029a04bc099835917fe187c31497b1189647349448b87193e1a840c78043016e054c2598f9b0052098c0c280590eee06ac3c994fb02260b1407783e70fce035c0654185a15e249a099c25d0c520d64003870b10061e2c3ff884d034a054c2598f9b1d3e2e2413c8263040231dc26a8c9f192e1a64a20846f030a124c2488133011509e65c48359003611ec2fd9086838f097400341a584f20e4c74f835912ea25dc3148049034a2bcc1318747038e001c38588030ff620043c592290fe222641468bff0c3e02dc495941b0cb652c4a4089930b7e16ec10a428d8c520d640e380070e161ffc42681a504c6012413c828d191a50bc87a802306de38d485f428d8c520d643a38af30172264c5c44279834a098c13c828d214a01245c4822308923c7a146c4b3244231ca13cc62900922bcc0f6810906b2001c3a7870b10061e7c5c484492586264a0d2c3030eb601241ac862918ee071c003870b0ffe213413c84b309ae4844ae481a506de42fa13cc60518ed071e0248af303570d64314825d17fe4dec5c44009838e09e462a86e70356098c3a08c4b0642002416386a1051900260d5826310a20024146c1fb193d09e65798629264a140c5c48e03089208fe90d889c835706ac0e38c4b0d362bcc3a0823f18aa0f0445d82ab192d) (ReplayFast.packedGroup 6 0xc600a826b020a095c071816d0062040c00883ef1cb2579c17182f105f2032c379845d01da055c62497c10fae228407e8abc823f0414071816d020600449c09851023e032c00382b302e7123c01f41058192040a071c01502da09ac0188103002254f4aaa85772bc204140718f3c820b54f42bc8104817f57243b9829b038900560b6803102061d5c19b8015017e2b34aaa80390db25d0c1338e291b62081a06dc309000d02fe0b6833706da00c200ac16d066e00c41b6801480f7001cbc695b3017d005603d816d00621d5c08180112196168c159957d002a05cc78389b1236a036c79e82f52fa616d4ad9417380f605b415980070206032e72c86f30532579a064c0111d1603240658243005501ee018816d0eae1b5435182672e861b6419b810304ba01ec003809707564e146d884a705f60bcc0ca95e7002205bc7e88fbf05363b941218f8282df0a7cb23407b84ba00c43ab86d50d4a099c081821327721114018959502da0c2413397432bc21d5c0818011003219fc11c8f3d0bde01ec1e9900a812f025cae4416d8206059669c96c282bb0e84898415b8062040c01a815b0db2558c36f898a82b700d40ad826a813736fc04d415b806e00c408181bf09ae01b40a28e2881c7612407140bf9cea572414c81c4814f1cac39882b3054a084c2c58d390ce2068c71440319a72040cb6180bf014e040c18d831730720a9415982e3007e396462486f306ca00c491d411f854a0bc4a7340bf84ba040c02f815b017e047c2e687af09f1047e05f810300be056c08f861f016e0c043a681f5275a27ec2ad411f82b631043d78ae0817f040c02f815d02b605940248163017e31049fd8408817f02dc0b6874d067a047c05f416da5e234020b2c54925e201243058163803e45920aec07d0206017c0ad8049033a4594281815d0a920724305415d80fa01248b2819d0a06040c02f815b02d2057498f8c4082bb5e141e6415b854e0d041a481f5016e056c3a181ef04de012408f807d01a606748b2830f0a0614cc67e84092bea13049fc411f8a6e4df42598503046e047a0adc341036e09ea0a8c01f0055053e135824d0b5a1cca0a1d5550ee21dec8e988852a1e3e1c15d82bd1bba41c209ac2a5056641c2099c2a5000d040e18a80111da245fc80d90ab0086040ca8782bb057a41bc6ee8fcf005201643bd88851f0e460c1bb859482070044768901b00861ed48e9877910fe3e1c8c1955510b63f3a080cd390245032e0088ed1007e45fc4d3901a8173089c12483330f8502ce3a3867b1156511a052c1ad0652165a035c0a9135a01ac83a409b8572001a037c06f006a02a204bc3eb1ce901e630f93788043007c1ab803703fa00840d490cb006a085c2bd80792936001c075805f08ea026c0378097129a3edc10481811fbd01e68f694e6804307f40038357003e37dc390871f006a085cab1825d0af636fc70f8d63020201a44bd401f80421d5c00f8309061607ec92d820306da01e4254810b21962b44353940b052249d4adb862f1f6d01e6353865d24ce19cc0da80a5060e05d48da83be8043007c184802106161a9c8fc402180be080c0a6813f239a5ec4010801f0612001c18586a7006a085c2bd84210c261dd40a98037029a04fc4d683e30d4e116c29d8fb72d620e4c0bb4021803e0c24346401f803e05b4010871f060a01b401a80ea803f2b4401a8673003e0c12017c4552305007e38f975280131d04295827d113a231498d40078012007c02f8006803f00240e8802f003e032c0f980090d6e01e40598379035a0f5421895f50a52519c1db82eb1006096c3c5828106aa0982059c079005e007c0658009026602cc173963d129e140c297871b15e102ce099801f01960024a3388030ffa200441b8891113202cc05e8c8112d625b429491b905be46dc218921b02061c5c37086e308ca17dc03f80b926a502cea3387fd1122200c3fc8009003e136c97c894f0e4214bc05982df2d2a5ed464940b38196519c40088990ffa224435b80090d1a007c64a8c9d2bea46e4218917708ca02cc6454133805e007c0658009271604cc577843115d504ce017801f0196002421282d712162b8a03cc02f003e002403c81ad07aa12e4aa3890b07a101e634c802f003e032c0f9831d065a002403c870b0ffe200c3fd88ad0f3e04cc576938b09b602f409a92f9129e1c8c281852f101a486c64a82d100fa0a549e083f7077604242038487082904ce34c84b92ad901e635b8079003e0cb4004890b025501e635b80090d1a007cafa84b900f1040e06581f3076e09a463e402f822a002200fc00903a2032c00f81f3065a0024081813312d231bc30e80b9022a2b9ca33938b261219e420e8803010a01fc3c587f9106e48e499e84270dba1dc48fe81650a2e00ba099c009003e032c2e1815102061adc999840e8207007c3a780cb197a1ffc40088ad1132040c2e18a9702a21c645c286b72bea131436141038d6e007c0658009022a2b9c9c58c6d1c2a05cc63a401f8206098c0068009026613249998379003e050c1db838906e21a340d695f52295007e00f80088287002408a83d51c2a096cbfa81ac8267002408a83d504c60f441a681ac8197032c081d6d70011032e00480cb022a149c294863a8197098c0658133071609742e9861f0c4e05742fd8e030616225408185268267)))) (q (q (ReplayFast.packedGroup 6 0x140c010826b049a004401a917f007e00ac80d952f1da100d601084b3080a4a341f64021806a00840694035861e0c2c01a825d167100d601a830f000e008402281a700ae03fc008816f1fa20a6c7728f8304863e4a034c0111fce3a7c81596d31ba1015e02281a7061e0c2cbd894e6808b00840ce4035861e55fca5b8014804300d41c980150d6e0d5c01096d90eba1e9a01ac357006e07f4022866d07b600d403780212db202a4348806b0e3e1c8c3ae8069020608f43db84a10a1a0e42022c3e3006e00841878ea0804b50442dc402384d600c425980230112136c01286f72d421632012c26b0062008c04484db00c6137c01284d5011e024404184b30102015c02283670dda4abc1dd8867031a216499583f48103117c95785a880af1a640318089011e020c13580310726011437692af0a3a21ac436838d0c9a192c2e7884d0fc22264117980700823aa474f86bd00ae084c15282b3026a056c74382bd0a41015e003818102220a8c139929a808b1a64135803107260e3c22386550ca24c743ff87fb109a1fc4c0380411d3e1c4c9a787310e5e4a6c139813d0596620c174860880831d9402b80410929008e1358031072612cc02280990102023404382e70162018c37b890d163e0e7c487931d09be13543ff8803004a2d54426878b106e1a64c038023168e48e413a8e0080474cac0118b5b04822c02058c26b09b600c204cc4db09d90116259855301960b942a9826b00620e4c2598081010e0264b50837b11fe24048a6874d09be135443580251636213434c9807008a4e243c18b170c7202c2022c7650082011464d4099ad422c62012c4b3013e1a24b508b23087e030414e40178096093400880172e16055418d90ed004a3ce477d820f1e5500960128017063643b40aa970b049a17ec0088734804b005c18d90ed02aa001c0258025071a0264044837a813300c41c9824d00223ce477d86012a650096876804b00620e4c12682d9020d005e01280310132036406b801706a606dc1c640179d5243b40318017009600c41c9824d2686200c3fe886f0f8a03f4083c56d10fe474ca8c8efb2662027a07ec6c1086a620c1c782250871035e031837b073e0cd4401886f2662035c13d40d981323aa48768213004a005c02580310726093499883dd1a0e036479d9007004e1a1206cc0110d7a16440a785fb2009026610980312a7a5e8406c882504260a940ad953d0566009400b804b3106054c09582250966026407e867b06b5026609580630131036610982a502b654f4159802500c6005c02580312f42620c0a9812b044a12cc06c809981324d0c3fe87c5048a5a840b94099820e145404c8160820f00440838d3d088e17ec0448f72820f1d0c94984a310d10366012804b00620e4c12680fd06a60d6c1bd838d0cf6146c08780d901123dd43428f0a81fb018c3a2934310061ff443787c5048a05cc04f929301f90266b5093fb26ee2c6204bc27f06c6031c0984025804a012c0188011294e4cc426d95552a7a3cbc9d8809f0bf6220c1dc40258062169466e4017806209940b680990a06095c3198637009600c41c980110306255c01281072c2a025c29f853b025643b47548017089a1af42c880c1029e05d477d40179d520f8c00895550cc64a247d480172a5a11b40cc402592ae05b40188393049a001c10b815506364eac01290ed1f52032414c86650d0a3fb20c1c16d0132140c39187310b46084c36a8183273a4d3c0c04183800e4d3c93d4181ac3e2b04169931115f105d69ce81738d120b5c3898089160105b612b804b01ff0044b55409984ae1cac025801101323b9c8144099813216944ab970b2c2a095c31b8723009600c41c98011012e4a148768ea901fe1134aaa866302da4a24447854c82db004458e8f3481ff164435e814f13f6400a04cc2570096004404b80ff2a5a43b475489a72571025e12b872b1dcd012e01a80970a6a1cac391867f006219840258367006e332a04bc04b06ce09743308037006a00c40b680a70342065c0eb84d52ca206fc04c809682db012c3308035006e00c400884110cda261c1ed8905020b384cb2840c9a1da3aa47d48029053e1a14803404b806a012a053c0370765025e336898707b659c482c4031812e198404b810500623a7c85283a3074e34e484a40318062025c05382a52e16032434783b4814f09740188097020a029c092c2b102a5029e00a86b7000e5c2c16c83951cd60b34560812715a9025e018812507e6005435b8097033e0a2a04bc25d024a00d404b810515a219d44d685353092031c04c80a6812f049412e81050062432c01b83f3000e025c92885772b6647341ce412582e6001c08280151a7200c412e816d2bce154c16c8125063505ce082801502e634e401882b318921af4af341739a7200c40ba800705620acc08282a500225df40b9417f800e0454102821103d105d6018825d052e1d2c0b6cd39020a38a414b811f04ae00c412e80150d6e608418d831307ba0bdc39d81f90755056e13f82c3018e52a208fcd3901930324082c25d062a005435b8105002242aa082c24d03c100c612680150d6e00c40b2825d03c103f61bd82d7057d01b601a806c806300c4081406d80da06fa018ce9f21da0e9469c9078802b34e400a815b0206262c0818e290062047a071c5fb071d032e28a96a109d9) (q (ReplayFast.packedGroup 6 0xe4b8593ab2a82555407c8e050aee15e494d81db256e00ec05f80710462047c12e8b91175e403c18d88c9174101c6067826b00be048a01dd65508561052015c049044600ac0ee80230092088c01580e92dba00e4aaa91cb01a9008e111804909b6006c0118de500724eac8e58577007622e4024814b1c0a076c01c921109b64c0c03b83b28077001426d80230092014426f810917ae10bc29f8ba31d4a51945ea4023ae1600ec0249211029600e49d5802311a500ee26d801b044601c401d9591083500ee03884df0092616c045803b06c20eb40f383fd01f5022e0388049242229c426d8223063214ec0918179012101c61358049242229c426d801b0446052c19d871f011614ec046812300e202460688cc2811b00ec19883fd2255022eb85841a80ef0eb409696510856070a039c2b7000d01a617e96c280b700c413540358726080c19d825d0f7a0da4391805700b601241ab8149024204a427083431a72006c1018069006a14fc0388415170e075c0394035806a0704bfb4071803614ec29f84f5082901a61c3807680b70e4c3de87a680af080c1c987bd2d62001c1c9836904ba0124346805703ce46ac24d8e2880af01243de80570a7e0704875405787260d5c02487bd0201014e5fa81f50c41012e394903e806b006c20d402fa456459c56786770f8100a6278914c8047033c31c80f506fd00160148005008e008a014c04704d6012c0154005808e09ac02584d509b6137c1c98035009207e4069819d08ea0f8c8e691ed2f96140c29981391906014c1088213054a001421997fb07510016023826b0096034c1c984df09b6012401a83e303f247b4be5819d0a06014c186853309aa0934935805b075a001474f8f9b00523fcc34290a8800b09ac02580d3054a0a5c0fc8049239a320cbe591ed02fa00440958057000a00bc2c7854080af04ac74b852d1d0a1f64764400582565f2c2a082972f9609ac0258069000a14b414b88d500ae1af40ea80ed026900160028057055d01a6135824d029e1a1401481d480b7011c135804b01a600d4008884480a709ac0258011000e5c2c0ab805b1d3e01a4029808c80b72b04169931f2c3d011e023805b0116007c004855300420e4c1848e9f000e55fc03880ff05e25c2c04683e30a7e5162046cf9b0e0237c4014801107c2204c3bd808d29ba3fe2046cf9b0e02120c0bb407181f2022c184957f0672137c004855309aa008494d8091198601c4adb853b0139016e101808b0012154c26a8021008e0ce4046853b02f2016c0a48cc3013256dc39b825513e661ca04cc0f900b700242a980210116023429f83e30a76011c184957f04065ec48e6814d0276029430981eb00b6160404c40a5800e05bcb858fd105363e447bc8f89134e39c2046c08b008e0c24abf800709be080c004855309aa008405497b1239a02340b78fd105363e447c781d513f502360038553059e184c2a6857b2e1604640d680a5263e0232054c0f90116011c184957f0672137c004855309aa008494d809119860274038c07127ea4ada04ec091061229c400f80112b6e1534b85841b07be02741f28f7081230c2419340478116080c00f80090aa6135401080110676024402389990a9a02a40a4954301625d042398ce50072076c0b88e31075a106c45c8953017902c6054820306761c849a78ddc8153022c26a899904060cec38f809b2512046c182808b003e004405483ad1bca087420b40a99f6e0f5a023c08b0012154c26a8021008d0246aaa809081330f2cb28409184060cec38f808b09be15d4346404784ba011a047c0290d09023616a85988117002426f80210966021c2fd808b011a2c242d092f103ea024cc0b8d67168102369fd851b0a1e13e4373867b0fed022e2fd81f126ee23f4b7085870cf6182a043c1ad00de10d44348891036e0d0415583c880df0f1413d83830dce2622035c50f2f0a2b4a023c53b00de1442004c4d50012136c9988021169a0e7c2fd874104ba2b742768b5509662d7c33d869901062c340238bd316b5011e12e8add09da0e7c023806b138e0b9a041c61f06461d0437384cb27e101ae1cf825d15ba17ec3a084ed003e011c85b8b470796048cbaa83092e15011e44988952452224492282252f32140ca23400989b60022020c1110bcd002612e84d5096600240dd81b9037a07b403585d10b520e3c071873f0c3e1a642a78529236e02cc46088bb118616fc4269229050e1f1cc03849504a6094437186e10452092c04780468013097426a933100120a9c1d8838f0e7e022402081ad0a5219ecbfa8f5907360bfc1848081aa6a01bebd6975480830104301860100120e3c0449331054e001c33e8007072612ccabf81ad0a5204447e8818b06ae1e6c7858e6f108e010c6e6848a808300241c7825d05de02dc0449331054e004405c82ff003e3ce418480070cfa55fc7bb400980de135400485a90d32194432a85fb26620084008839309660204041808f0dee19ec8db88c1109a601c0208ea92f96460a040c06f001217ec12587c7118646dc2a7400980de022452a85fb0112097426a824b0bf600244d080890f861f1c91488c3236e024c6d48d93017a02dc05c9245079633d4112978926e501be2fd8741266209740108c410b9a1a249d1406b83da137c2e6405781163df2022d61508e100d60ce81151bca) (ReplayFast.packedGroup 6 0x331c419400f83ee24545fa8b9917c619ec5c94001a662074c1fc800101420014093800f004e007c0d68087098612d41924027873e01bc0d6400f80020284002815324aa480c09381d304060fe4007839f04f60a2415f84bd214a0b5400383090059003e000801f014200140a98109024e074c291800f013e0c940c5922310d203c2007c523014207c400281532aaa0d5c084920303a6003c1cc833f097a27f4852886905aa488c00396a70612020412f400f800a003a00fc001014200140a9955506ae0fe41c782a7001f02243be400187f2003c000802f0006187c00f800502a6555401385cd0cbe0c02013c5fb000a006c08b401f805e01445fa81d317d21a643a080030c3e2fb400f800700ee2e6416a803302222f8a00fc1d317d2000c191830917c60204b0d8bee8003003c17181d307f20e4c0018001003e12cc09380510a46009c31084bd0a89009e30f80b7133a26dc70792c70be6009c433922904a6094402191112b62016200fc2e30006187c1c9801f016e07d48a681ff00521e0cc1788670baa444401392290f7e08d4129401f803e074c01d8833009a0c24185800700460104028404d90661514069808100a221742ac403b8c42074c2a2869900060c8c0939203214a014438481f1000e257418480810ab100060e9801b072600142fd815300765e1485290211db200040a191928077160c002812726ee0a146c4402d86763774239400f80060fe401d874d0c3e074c1c98323005a013448f8ba71242181c5d684bd096202dc0fa81ff0d32219cc1782870df6003a026c02d03a6006c00285fb02a6049caaa804d26ee045c305404d96222c2c25e806a805b000c978805503a600b4028804908ea4a240268503281e3d7402e404d97da1b9c3a6861f00c207d4029861103620132030c475025e1d3430f85cb0aae219c43992290782018405b81ff005226dc1b9807d041a08b40328167033a24b4299893880c31ac4310402d8dce1d340f8852302be1f3c01681530212240a016c15f0a4607c419184b3086a4c3c433886910e61fc491194612732061c08480ed005a5324097839706e602ec327907280ab080c09e91ed240611d408484b3008e0144056843503e203da01dc61f03a600ec09e920308ea011c0568be317ea2ea45f4867b0e82273201dc1d3003600ec5d48d01000a17ec0a99555022d00ee01d80551732335c66a808280ab02dc37387410c3e0e4c191805517ea24f449f8be919aa013403388510ff220dc3e8889904a649144e38be317da086c10c822d0cf60fa434f884104565dc42df843b26a6260a02ac005044e020c09380090d362d7a01dd2f10395003e05b861f258e552c4db88670b1e16ec91487f100aa4912004d24527924e62001c00300be09aa001c26b0012000c030933116d207ec5b884bb24b62d940508071026e1a8464d836f04060db47144003800600265ba800f039e307c00485d105de006c2fd801f1e72022456e802f8092058a007c093039e307c00485d105de0c2c1848add000e2dd4044852902221a040c5935f288d0026004803b001e5b5c0fd925b16e22d945ba80a100e224642ec802f00a256540c8800716d212ec9fb8092805f1b9c3a186a1026e0c7c2b587990a464e7c2fb80a310ce12d401782870b5e326a007c0090076000c5ba80a100e2246448b85d916f204543a086e700a2057c1fc809316d219ec26282ab0a5257e446280912dca4f84087810d0f16003c02780e080c31adc046403b80c2017c01d80152662000c620403b80be002435b80030e7e17441778add03da02242fd803b26c102465b480399186226446088ad0b86190a004c0910006304c004811515a5002632b832b0012301c9c58c0b03da02440018c13007230442978e15129e303454c8c088013026460480910006304c5b380092469026601d8091182e0cac32b85c316ce022411f983281231adc5b3808da662005201cc0390125022e1878006806742940118f9a8007154c00d8003065e15242ec85fb04d600cc045808d00420c3c87e408d865e1ebc2f6408b800615242ec826b00660cbc2fd85530036001c33e808b059217b2045c021232d00ce26384bd0b6e074c2a540038066000c1358b7900c30084093400384d600cc0fa804902c6000c19586e700c1000e0b4804903ea1d0c045808d229a4bd4c0b886b10d221b438b884d1122185444c86470b86024403e87f301ba02d4001805908ea054c3b8813f004220545b28b712a2a1a7a048d35903390236045804902c61d0c2fc85fb16d62d9c5b282a1000e0c3cb2180d30a0606ba045c0492f61018679f8092806700cc57082e103ea024c33d851b08fa0b72019c26b0066001c0db80610a4607d40508919258e044c43388690fe222440458b67061213ac5b2869b0126028433d82df1eae2dcc2e1953516d25eb40e997548117148c3a186e7159e48ac2b594610e0a5e5ca74406186924ddc5bc40338366022c9bb8b790f324ddc5b3937703ea148c15a87172d5a2da40e986e12bca17dc33e946b052e154c00d801f16d6246448b8b7316e2018425e84511d8a2db45b283cb2f6245740198414811706dc0504077af62008c90140718bb207d40f6859316e900ee29480928073519c40187f90f3e14a437282eb278211bc9b8402ba1c22ed2011c0070092052c11180230056))) (q (ReplayFast.packedGroup 6 0x77c0b78eba801300ec00140058006017c0018033000a019400340058006001402380150d6e080c081803500d65ac2002c0030066001400080030066028430f84b30012072c31085c5006a5ab404580f300a1002600180330142187c05b80090e9a07d48a6978700521e0cc1781ff10ce08342ea858f032648a43f883e30cb616b4021800b12520502005c0030066028430f92290cb6010c3f8820d006a170c06d8945019a2eb2004c003016e028430f8bcb17ea00d439f8a970f96022c09980db1126014494d8ba90fe203cc5cc946100b20022002c0030eae080c9988d392f360294085806f29921b5425287608007000c002811530aa43b4007818902a63f64b31800a801f000c002811530aa008c02a84db09ba3ea402881110825001600d800f002e0e4c002812702a6002e1ab80031fb202e48768019001600ac02281430e49005e00781532aaa1b6402d976f001e000c7ec898b00c1003e221801b0006003c0028fd909aa0e4c02a80030046006c16d8082801f003c02a8003004612cc147806300ba44d45ce400f801e137c00180b502c9003e26f80848007000c221800f022a007403c8153266654f4034801f04ca005c00781150df2014403c8443000608141ff8087003a054ca9e8073021246c4049809d044a41f49d8812b0ed22eb200fc05b0091003e001801f024e006c0028443001e005e00b907c801f0094001801f02a601cc2218097024e006c002805120fa62647b2800e804b000c06f801f8006016c0508075003a014c35580b0803b000c0a980730db1003e9ba8bbe8007015400184db0036001401b801d00f2009c04684df09aa0e4c25983dd005a003c0368071069e0eb40cd8025018a019c01e401d89aa009c23a80d301d604ec053808f0039003e00184db09aa137c02a80a109661be402880ad007e007c0079899258e21ac439884d100a012c8f380bc807f000c26f84d509b6009c046801b000a01e4016806d0102132494592171d4100b61d4808100aa028413884b30df2014400f800f313204ac949886b10d221cc4268891100a012c5c78bbf176e09041558bb92a6a2e7a001c0550886000c03c808d005a134408a804900d202ec099806b062e0ea4944961c805b34e4001803f00aa0284259802d09c204fc23a86f900ba626409595d710e620140258b8f177e1a6c2e1867b20b5012e02a946700a100b6221800300f20234016807101021324012928b0f6e6142016c03f00aa028413884430966024c1d48095005a185c040813f2bce11d4c4c868b06fa02b40bd954880931be41418baf179e2f141c28bc6807f015425982832fc500b604f8e288007110c001809300da023469c803700f21374042805509ae496c05584b3009200fc037807d08ba02bc069804b0b4e0144056836f077a02444888d311f523aa496a8563005a0d14077846d009e01fc1108ffa8093015405084b3021201240358cc300a202b40ac903d005a026432090ec81331b2c4818bba807f34e426e808509ae496c01f8e2906ca0dbc048c055014212cc4198b97176a2f8c5f081f301c9021626e84b300c1020e06483d90106140cc12404b88ba107c02580af2df20262041d5f30135009601b8083010a01e404080a912c602cc0488025014502f65c7869f176d013601196b0808b434c10f8f2a801740147fd800b1df5001e126804c8007000c0228006806300c40014017802e000a04bc003012e001a000c24d0001009e1268026817705fc0014023852e008a03bc29700ed01ee14b807a81730a5c0aa40b5852e11ea057c0af000d02ce220800681630734003401d803a000a054c95700050296566800681471ee4001409f828a000a04ec2330005026681a8002812b612400140938006620c0034091818e000a047d6710005023600193cf000d022614b89ea810f595c0034085920a000a041c27f000d0206227800680fb0ab400340798426001a038c257000501be159800680d70ac400340378422001a015cf33219a002c87e40199e3243b4843800b20f10016998802b04d6006414b831b049a001414b8023072655fc27186bf173a3f447fc8e9f011e4302015c019052e091a00cd331000e084401b826b00ca00ac9e781bf00da0064c248104806f001c159826b00ca00ac0ab82a50426056c158826b09b60f7400284b3000e4f3c26a911d006e0c3423a81f9033a0fbc09d8ccb012a1d8201bc4db000a12cc88e80a104e20c5c37c80ad00a20b8c00f800f31325a842ae8925177e2e3c5db886b1312044c33d96e10be61a6c42686e120e2601ca7b402b806e0d3c00284db075a50bc01e80a104e212cc12682a50426056c10882b307264f3c26a8de500ce0c340ce80eb0a060ff4299816b005608940fb9343251a1002033d11d014209c437c8051003e0214007989906fa5a849c49709177e19ec342901c80cb04940034057852e015a030c05b2f51014e02d805280bb016c07380a080b3093c1604055800a016a007c0a100aa003c5c740558142003c21e4053aede039a026c26b004e0da2020c7470c3e1c42017c02f000a198413b403b84ba0002019c25d000500be00a873f0062000c05b805b011207b49d080330f0a0ccc0a8802e806702240f6803100064e8430a886d273d00be05b807905fd00b60e58625255e20ca013c00104d5007e31281cb0d16) (q (ReplayFast.packedGroup 4 0x49c001800b0002005400282d5001e00c433e801100ee005a008c00306d2002c00884e4801f001c00740178ace030c2e3400f80020054002867d0bf6003c009c1e30b86040a007c0030002008400a800b000a0b5403b85670f5e13ea005c009000600040058015000a19f41b4800f001a00460028fd90d1e55f42de400f800a000400580110bf63f640ae81028017000c02f800309660004010802f002a0014005839f03ea3b1403b82be8017000c0028001002a19f439f802f004212cc01897850bf62cb401c80410e2a176a000c001000f017c0014001800600cc0138003000a001c00586210cfa000401981cb01421714c068aaf01e615141e780508017000c0198027000600043ab85b3000e171410181fb06da50741ca4001800600cc0008003000a001c00586210cfa12cc01980a10b8a1b245578709028e1512005c00300660004001800b2f35001e001803b0006003c01980070006005c00780050966015c03b8012802f000cbcd800f800600ec001800f066e1c3c0028fd900ee004c4c58003000a003c19b804c80272f2c5e794b51721003e998800b0db21a3cabe400b8006496c0028fd906720cdc259802329924a248e6810b0d02002cabe85a304160474374801300f6594c3778bcb27ee2e82005c0030216008caf08fd10112) (ReplayFast.packedGroup 2 0x12002c0078001000e0e3a000c0030002003c006801500160014263801300224292009c00300020054007800d098e002c0028021070657fc00180050002003c005801500230b5403b833e801f000c00792350022000400a80050cfa17ec0094011801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36449 : (runProg 6 (evenMask 217) (s36449,get4 s36449 0) p36449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R (R Z7348 u30 30) u83 83),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4754,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1957,Z5428,Z1957,Z1957⟩,⟨(R u62 Z2771 62),Z6336,(R u62 Z2771 62),(R u62 Z2771 62)⟩⟩,⟨⟨Z250,Z3794,(R (R Z7638 u30 30) u92 92),Z250⟩,⟨Z1265,Z4859,Z1265,Z1265⟩,⟨Z2155,Z5553,Z2155,Z2155⟩,⟨(R u62 Z2984 62),(R Z6747 u68 68),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u65 Z449 65),Z4147,(R (R Z7727 u30 30) u116 116),(R u65 Z449 65)⟩,⟨Z1495,Z5123,Z1495,Z1495⟩,⟨Z2347,Z5703,Z2347,Z2347⟩,⟨(R u62 Z3198 62),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨Z689,Z4440,(R (R (R Z7831 u40 40) u104 104) u116 116),Z689⟩,⟨Z1799,(R Z5331 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R Z5799 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7067 u83 83),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7390 u83 83),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z4789 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1993,Z5462,Z1993,Z1993⟩,⟨(R u63 Z2820 63),(R (R Z6542 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z288,Z3842,(R Z7663 u92 92),Z288⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z4886 u106 106),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2224,Z5574,Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4267 u86 86),(R (R Z7752 u40 40) u104 104),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5145,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,Z5728,Z2363,Z2363⟩,⟨(R u127 Z3249 127),(R Z6977 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4524,Z712,Z712⟩,⟨Z1832,(R Z5353 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2575 113),Z5835,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R Z7115 u92 92) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u1 Z90 1)⟩,⟨(R Z1075 u81 81),Z4813,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2104,Z5504,Z2104,Z2104⟩,⟨Z2870,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3876,(R (R Z7686 u92 92) u116 116),(R u79 Z331 79)⟩,⟨Z1355,(R Z5078 u86 86),Z1355,Z1355⟩,⟨Z2253,(R Z5610 u106 106),Z2253,Z2253⟩,⟨Z3091,(R Z6847 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z550 79),(R Z4301 u86 86),(R (R Z7776 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5165 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2401,Z5753,Z2401,Z2401⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z6994 u40 40) u104 104),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4592,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1892,(R Z5373 u86 86),Z1892,Z1892⟩,⟨Z2661,Z5869,Z2661,Z2661⟩,⟨Z3525,Z7136,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,(R Z7594 u116 116),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4835,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2139,(R Z5535 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R (R Z6720 u30 30) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4008,(R Z7706 u30 30),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5100,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2289 u106 106),Z5659,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 (R u62 Z3125 62) 63),(R Z6883 u68 68),(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,Z7811,(R u15 Z622 15)⟩,⟨Z1750,Z5190,Z1750,Z1750⟩,⟨Z2493,Z5774,Z2493,Z2493⟩,⟨Z3317,(R (R Z7020 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z4659 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R Z5397 u86 86) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,Z7169,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R (R (R Z7355 u40 40) u83 83) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z794 79),Z4758,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1967,Z5444,Z1967,Z1967⟩,⟨Z2791,Z6448,Z2791,Z2791⟩⟩,⟨⟨Z261,Z3811,(R (R Z7642 u30 30) u92 92),Z261⟩,⟨Z1274,Z4864,Z1274,Z1274⟩,⟨Z2161,(R Z5559 u106 106),Z2161,Z2161⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6782 u30 30) u68 68),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z459,(R Z4164 u106 106),(R (R Z7731 u30 30) u116 116),Z459⟩,⟨Z1527,(R Z5131 u106 106),Z1527,Z1527⟩,⟨(R u62 Z2351 62),Z5711,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R Z3202 u30 30) 62),(R Z6930 u83 83),(R u62 (R Z3202 u30 30) 62),(R u62 (R Z3202 u30 30) 62)⟩⟩,⟨⟨(R Z695 u30 30),Z4456,Z7838,(R Z695 u30 30)⟩,⟨Z1812,(R Z5336 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2537 113),Z5807,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7097,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R (R Z7423 u30 30) u92 92),(R u1 Z37 1)⟩,⟨Z1026,(R Z4795 u86 86),Z1026,Z1026⟩,⟨Z2015,Z5470,Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6568,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z296 u86 86),Z3858,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R Z296 u86 86)⟩,⟨Z1321,Z4892,Z1321,Z1321⟩,⟨Z2236,Z5579,Z2236,Z2236⟩,⟨(R u127 Z3051 127),(R (R (R (R Z6832 u30 30) u40 40) u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4275 u86 86),(R Z7756 u116 116),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5150 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u62 Z2367 62),(R Z5734 u106 106),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u127 Z3253 127),(R Z6981 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,Z4540,Z717,Z717⟩,⟨(R Z1843 u40 40),(R Z5359 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2596 49),(R Z5843 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R (R (R Z7121 u30 30) u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R Z7568 u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4817,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2109,(R Z5514 u106 106),Z2109,Z2109⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6648 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R (R (R Z7690 u30 30) u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1383,(R Z5082 u86 86),Z1383,Z1383⟩,⟨Z2263,(R Z5618 u106 106),Z2263,Z2263⟩,⟨Z3095,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z595 76),Z4320,(R (R Z7780 u40 40) u104 104),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5757,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6998 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4608,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1897,(R Z5377 u86 86),Z1897,Z1897⟩,⟨(R Z2671 u20 20),(R (R (R Z6003 u40 40) u68 68) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3533,(R (R Z7152 u40 40) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3759,(R Z7602 u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4845,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2143,Z5539,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R Z6725 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4028,(R (R (R Z7713 u30 30) u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R Z1468 u30 30),Z5106,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2317,Z5669,Z2317,Z2317⟩,⟨(R u63 Z3137 63),Z6891,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4381,(R (R Z7819 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1761,(R Z5317 u86 86),Z1761,Z1761⟩,⟨(R Z2504 u104 104),Z5779,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3324,Z7029,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),Z4676,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1931,(R Z5404 u86 86),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R (R Z6249 u30 30) u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3581,(R (R Z7296 u30 30) u83 83),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7361 u83 83),(R u65 Z19 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4764,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R Z1971 u104 104),Z5449,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R (R Z6507 u30 30) u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z267,Z3823,(R Z7647 u92 92),Z267⟩,⟨(R Z1285 u81 81),Z4872,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2210,Z5564,Z2210,Z2210⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z6807 u30 30) u68 68),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z478,Z4176,Z7736,Z478⟩,⟨(R Z1547 u86 86),Z5136,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2355,Z5715,Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z703,Z4484,Z7845,Z703⟩,⟨Z1817,(R Z5342 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2543 49),(R Z5818 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,(R Z7104 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R (R (R Z7437 u30 30) u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z1048,Z4801,Z1048,Z1048⟩,⟨(R Z2027 u104 104),(R Z5481 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6630 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3862,(R Z7674 u92 92),Z300⟩,⟨(R u82 Z1331 82),Z4898,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2241,Z5588,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R (R (R Z6836 u30 30) u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4285 u86 86) u106 106),Z7761,(R u15 Z524 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5155,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2378,Z5740,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R Z6986 u30 30),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,(R Z4564 u106 106),Z721,Z721⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5364 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2609 49),(R Z5848 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3501,(R Z7127 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z154,Z3722,(R Z7578 u30 30),Z154⟩,⟨(R Z1153 u24 24),Z4822,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2128,Z5523,Z2128,Z2128⟩,⟨(R u88 Z2900 88),(R (R Z6652 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z349,Z3884,(R (R Z7694 u30 30) u116 116),Z349⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5086 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u76 Z2275 76),(R Z5635 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3109,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4336,(R Z7788 u116 116),(R (R u76 Z614 76) u92 92)⟩,⟨Z1723,(R Z5176 u106 106),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5763,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7006 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4628,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,(R (R Z5383 u86 86) u106 106),Z1906,Z1906⟩,⟨(R u49 Z2705 49),Z6032,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3540,(R (R Z7157 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3763,(R (R Z7617 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4850,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2147,(R Z5544 u106 106),Z2147,Z2147⟩,⟨Z2961,(R Z6735 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),Z4036,(R (R (R Z7717 u30 30) u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1478,Z5110,Z1478,Z1478⟩,⟨Z2327,(R Z5680 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R Z6898 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4396 u106 106),(R (R Z7823 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1770,(R Z5321 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2515 49),Z5784,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1941,(R Z5409 u86 86),Z1941,Z1941⟩,⟨Z2753,(R Z6280 u83 83),Z2753,Z2753⟩,⟨Z3589,(R (R (R Z7332 u30 30) u83 83) u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u65 Z24 65)⟩,⟨Z934,(R Z4785 u86 86),Z934,Z934⟩,⟨Z1975,Z5454,Z1975,Z1975⟩,⟨(R u63 Z2808 63),(R Z6526 u30 30),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z277,Z3829,(R Z7651 u92 92),Z277⟩,⟨Z1291,Z4881,Z1291,Z1291⟩,⟨Z2217,(R Z5569 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4255 u86 86),(R (R Z7748 u40 40) u104 104),(R Z483 u12 12)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5141 u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2359,Z5721,Z2359,Z2359⟩,⟨(R u63 Z3241 63),(R (R Z6971 u30 30) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,Z4504,Z7851,Z708⟩,⟨Z1822,(R Z5348 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2549 49),Z5825,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7108 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3688,(R (R Z7446 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4807,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2084,(R Z5490 u106 106),Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R (R Z6638 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R (R Z7682 u92 92) u116 116),(R u15 Z309 15)⟩,⟨(R Z1337 u92 92),(R Z5074 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2245,Z5604,Z2245,Z2245⟩,⟨Z3080,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4295 u86 86),(R Z7766 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u88 Z1647 88),Z5160,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2396 u106 106),Z5745,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3261 127),(R Z6990 u30 30),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4577,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5368 u86 86),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2645 u83 83) u116 116),Z5858,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3517,Z7132,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3733,(R Z7586 u30 30),(R (R Z165 u12 12) u20 20)⟩,⟨Z1171,Z4828,Z1171,Z1171⟩,⟨(R Z2134 u106 106),Z5530,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6713 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3946 u106 106),(R Z7700 u30 30),(R Z374 u24 24)⟩,⟨Z1407,Z5093,Z1407,Z1407⟩,⟨Z2285,Z5650,Z2285,Z2285⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6876 u68 68),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z618,Z4348,(R (R (R Z7800 u40 40) u104 104) u116 116),Z618⟩,⟨Z1734,Z5181,Z1734,Z1734⟩,⟨Z2477,(R Z5769 u106 106),Z2477,Z2477⟩,⟨(R u127 Z3298 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4644,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,(R Z5387 u86 86),Z1918,Z1918⟩,⟨(R u49 Z2717 49),Z6096,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3555,Z7162,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3769,(R (R Z7633 u30 30) u92 92),(R u65 Z239 65)⟩,⟨Z1259,Z4854,Z1259,Z1259⟩,⟨Z2151,Z5548,Z2151,Z2151⟩,⟨(R u62 Z2976 62),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4128 u86 86),(R Z7723 u30 30),(R u65 Z440 65)⟩,⟨Z1482,Z5116,Z1482,Z1482⟩,⟨Z2342,(R Z5691 u106 106),Z2342,Z2342⟩,⟨(R u62 Z3182 62),(R (R Z6920 u83 83) u92 92),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u79 Z660 79),Z4408,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u79 Z660 79)⟩,⟨Z1789,(R Z5325 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2526 113),Z5794,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R Z7055 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4716,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1948 u40 40),Z5420,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2767 62),Z6312,(R u62 Z2767 62),(R u62 Z2767 62)⟩,⟨Z3613,(R (R Z7342 u83 83) u92 92),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R (R Z7349 u30 30) u83 83),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4755,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1958,Z5429,Z1958,Z1958⟩,⟨(R u62 Z2773 62),Z6348,(R u62 Z2773 62),(R u62 Z2773 62)⟩⟩,⟨⟨Z255,Z3799,(R (R Z7639 u30 30) u92 92),Z255⟩,⟨Z1267,Z4860,Z1267,Z1267⟩,⟨Z2156,Z5555,Z2156,Z2156⟩,⟨Z2989,(R (R (R Z6768 u30 30) u68 68) u83 83),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z450 65),Z4148,(R Z7728 u30 30),(R u65 Z450 65)⟩,⟨Z1496,Z5124,Z1496,Z1496⟩,⟨Z2348,Z5708,Z2348,Z2348⟩,⟨(R u62 (R Z3199 u30 30) 62),(R Z6927 u83 83),(R u62 (R Z3199 u30 30) 62),(R u62 (R Z3199 u30 30) 62)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4444 u106 106),(R (R Z7832 u40 40) u104 104),(R Z692 u30 30)⟩,⟨Z1800,(R Z5332 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2532 113),(R Z5800 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7069,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3663,(R Z7394 u83 83),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z941 u20 20),(R (R Z4792 u86 86) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1999 u40 40),Z5464,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2823 63),(R (R Z6543 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z291,Z3843,(R Z7665 u92 92),Z291⟩,⟨(R (R Z1313 u18 18) u30 30),(R Z4887 u106 106),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2229,Z5575,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z491,(R Z4268 u86 86),(R (R Z7753 u40 40) u104 104),Z491⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5146,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u62 Z2364 62),Z5730,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u127 Z3250 127),(R Z6978 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,(R Z4528 u106 106),Z714,Z714⟩,⟨Z1833,(R Z5354 u86 86),Z1833,Z1833⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5838 u106 106),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3460,(R Z7116 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R (R Z7473 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1086,Z4814,Z1086,Z1086⟩,⟨Z2105,Z5506,Z2105,Z2105⟩,⟨(R Z2880 u40 40),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3877,(R Z7687 u92 92),(R u79 Z334 79)⟩,⟨Z1356,(R Z5079 u86 86),Z1356,Z1356⟩,⟨Z2254,Z5613,Z2254,Z2254⟩,⟨Z3092,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z551 79),(R Z4303 u86 86),(R (R Z7777 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5166,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5754 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R u62 Z3267 62) 63),Z6995,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4596 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1893,(R Z5374 u86 86),Z1893,Z1893⟩,⟨Z2664,(R (R Z5986 u30 30) u68 68),Z2664,Z2664⟩,⟨Z3527,(R (R Z7138 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,Z7595,(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),Z4836,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2140,Z5536,Z2140,Z2140⟩,⟨(R u113 Z2946 113),(R Z6721 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4012,(R Z7708 u30 30),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,Z5102,Z1447,Z1447⟩,⟨Z2295,Z5661,Z2295,Z2295⟩,⟨(R u63 (R u62 Z3126 62) 63),(R Z6885 u83 83),(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4372,Z7813,(R u15 Z630 15)⟩,⟨Z1751,(R Z5313 u86 86),Z1751,Z1751⟩,⟨(R Z2501 u104 104),Z5775,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3318,(R (R Z7021 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R Z4660 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1924,(R (R Z5399 u86 86) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2733 113),Z6156,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R Z7170 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7356 u83 83),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4759,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1968,Z5445,Z1968,Z1968⟩,⟨(R Z2800 u126 126),(R (R Z6450 u30 30) u92 92),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨Z262,Z3813,(R Z7644 u92 92),Z262⟩,⟨Z1280,Z4865,Z1280,Z1280⟩,⟨Z2162,Z5561,Z2162,Z2162⟩,⟨(R Z3013 u126 126),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z465,Z4168,(R Z7732 u30 30),Z465⟩,⟨Z1529,Z5132,Z1529,Z1529⟩,⟨Z2352,Z5712,Z2352,Z2352⟩,⟨(R u62 (R Z3203 u30 30) 62),(R Z6931 u83 83),(R u62 (R Z3203 u30 30) 62),(R u62 (R Z3203 u30 30) 62)⟩⟩,⟨⟨(R Z696 u30 30),Z4472,Z7839,(R Z696 u30 30)⟩,⟨Z1813,(R Z5337 u86 86),Z1813,Z1813⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5811,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3397,(R (R Z7100 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7424 u92 92),(R u1 Z39 1)⟩,⟨Z1037,(R Z4796 u86 86),Z1037,Z1037⟩,⟨Z2016,Z5471,Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3859,(R (R (R Z7671 u40 40) u92 92) u104 104),(R Z297 u86 86)⟩,⟨(R u82 Z1322 82),Z4894,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2237,Z5581,Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R (R Z6833 u30 30) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,(R Z4276 u86 86),Z7758,Z502⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5152,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u62 Z2368 62),(R Z5735 u106 106),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u127 Z3254 127),(R Z6982 u30 30),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,Z4544,Z718,Z718⟩,⟨(R Z1844 u40 40),(R Z5360 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2597 49),(R Z5844 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R Z7122 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u65 Z129 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),Z4818,(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2121,Z5517,Z2121,Z2121⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6649 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R Z7691 u30 30),(R u79 Z343 79)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5083 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2264 u12 12),Z5621,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3096,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z604 76),Z4324,(R (R Z7781 u40 40) u104 104),(R u76 Z604 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5758,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),Z6999,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4612,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1899,(R Z5378 u86 86),Z1899,Z1899⟩,⟨(R Z2672 u20 20),(R (R (R Z6004 u40 40) u68 68) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3536,(R (R Z7154 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3760,(R (R Z7614 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4846,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2144,Z5540,Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R Z6726 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4032,(R (R (R Z7714 u30 30) u40 40) u104 104),(R u1 Z411 1)⟩,⟨(R Z1470 u30 30),Z5107,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,Z5670,Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6892,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4385,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z646 79)⟩,⟨(R Z1762 u106 106),(R Z5318 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u104 104),Z5780,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3325,Z7030,Z3325,Z3325⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨Z1932,(R Z5405 u86 86),Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,(R (R Z7320 u83 83) u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4765,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z1972 u104 104),Z5450,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R (R Z6508 u30 30) u40 40) u104 104),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z270,Z3826,(R Z7648 u92 92),Z270⟩,⟨(R Z1286 u81 81),Z4878,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2212,(R Z5566 u106 106),Z2212,Z2212⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z6808 u68 68),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R Z480 u12 12),Z4180,(R (R Z7741 u40 40) u104 104),(R Z480 u12 12)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5138,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u62 Z2356 62),Z5717,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u63 Z3235 63),Z6967,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R Z4488 u106 106),(R Z7846 u116 116),Z704⟩,⟨Z1818,(R Z5343 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2544 49),(R Z5819 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7105,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R Z7440 u30 30),(R u65 Z66 65)⟩,⟨Z1063,Z4802,Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5486,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z6631 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3863,(R Z7676 u92 92),(R u15 Z302 15)⟩,⟨(R u82 Z1332 82),Z4899,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2242,Z5598,Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R (R Z6837 u30 30) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4287 u86 86) u106 106),Z7762,(R u15 Z525 15)⟩,⟨(R Z1629 u30 30),Z5157,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2383,Z5741,Z2383,Z2383⟩,⟨(R u127 Z3258 127),(R Z6987 u30 30),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,Z4568,Z722,Z722⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5365 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2610 49),(R Z5850 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3503,Z7128,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3725,(R (R (R Z7581 u30 30) u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1154 u24 24),Z4823,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5525 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6660,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z353,Z3885,(R Z7695 u30 30),Z353⟩,⟨Z1395,Z5090,Z1395,Z1395⟩,⟨Z2276,(R Z5636 u106 106),Z2276,Z2276⟩,⟨(R Z3118 u116 116),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4340,Z7793,(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1729,Z5178,Z1729,Z1729⟩,⟨Z2454,Z5765,Z2454,Z2454⟩,⟨(R u127 Z3295 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4632,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R Z5384 u86 86),Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,Z7158,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3764,Z7622,(R u65 Z233 65)⟩,⟨Z1235,Z4851,Z1235,Z1235⟩,⟨Z2148,Z5545,Z2148,Z2148⟩,⟨Z2965,(R (R Z6736 u68 68) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4044,(R Z7719 u30 30),(R u1 Z426 1)⟩,⟨Z1479,Z5111,Z1479,Z1479⟩,⟨Z2329,(R Z5688 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z6899,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4400,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1786,(R Z5322 u86 86),Z1786,Z1786⟩,⟨(R u49 Z2522 49),Z5786,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,(R Z7034 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1942,(R Z5412 u86 86),Z1942,Z1942⟩,⟨(R u62 Z2755 62),(R Z6292 u83 83),(R u62 Z2755 62),(R u62 Z2755 62)⟩,⟨Z3591,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u65 Z25 65)⟩,⟨Z935,(R Z4786 u86 86),Z935,Z935⟩,⟨(R Z1976 u104 104),Z5455,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6528 u30 30),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z282,Z3830,(R (R (R Z7653 u40 40) u92 92) u104 104),Z282⟩,⟨Z1292,(R Z4883 u106 106),Z1292,Z1292⟩,⟨Z2218,(R Z5570 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R Z6816 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z484,(R Z4257 u86 86),(R (R Z7749 u40 40) u104 104),Z484⟩,⟨(R (R Z1552 u86 86) u126 126),Z5142,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u62 Z2360 62),Z5722,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 Z3244 63),(R Z6972 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z709,Z4508,(R Z7852 u116 116),Z709⟩,⟨Z1826,(R Z5349 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2572 113),Z5828,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7452,(R u65 Z70 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4809,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2086,(R Z5491 u106 106),Z2086,Z2086⟩,⟨Z2855,(R (R Z6639 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3873,(R Z7683 u92 92),(R u15 Z317 15)⟩,⟨Z1341,(R Z5075 u86 86),Z1341,Z1341⟩,⟨Z2247,Z5605,Z2247,Z2247⟩,⟨Z3085,(R Z6842 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4296 u86 86),(R Z7767 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1655 u92 92),Z5161,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2397 u106 106) u126 126),Z5747,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3263 127),(R Z6991 u30 30),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4579,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R Z5369 u86 86),Z1871,Z1871⟩,⟨Z2652,Z5860,Z2652,Z2652⟩,⟨Z3519,Z7133,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3735,(R Z7587 u30 30),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1181 u83 83),(R Z4831 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2135,Z5532,Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R (R Z6715 u68 68) u83 83),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3987 u86 86),(R (R Z7702 u30 30) u116 116),(R Z375 u40 40)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5095 u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u76 Z2286 76),Z5653,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6877 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z619 15),Z4352,(R (R Z7801 u40 40) u104 104),(R u15 Z619 15)⟩,⟨Z1735,Z5183,Z1735,Z1735⟩,⟨(R Z2478 u40 40),(R Z5770 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3299 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4652 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,(R Z5388 u86 86),Z1919,Z1919⟩,⟨(R u49 Z2719 49),Z6100,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,Z7163,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z244,Z3773,(R (R Z7635 u30 30) u92 92),Z244⟩,⟨Z1260,Z4855,Z1260,Z1260⟩,⟨Z2152,Z5549,Z2152,Z2152⟩,⟨(R u62 Z2977 62),(R Z6742 u68 68),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R (R Z7724 u30 30) u116 116),(R u65 Z441 65)⟩,⟨Z1490,Z5117,Z1490,Z1490⟩,⟨Z2343,Z5698,Z2343,Z2343⟩,⟨(R u62 Z3185 62),(R (R Z6921 u30 30) u83 83),(R u62 Z3185 62),(R u62 Z3185 62)⟩⟩,⟨⟨Z669,Z4424,(R (R Z7828 u40 40) u104 104),Z669⟩,⟨Z1796,(R Z5327 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2527 113),(R Z5796 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7058 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z786 79),Z4724,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1950 u40 40),Z5421,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2768 62),Z6316,(R u62 Z2768 62),(R u62 Z2768 62)⟩,⟨Z3614,(R (R Z7343 u30 30) u83 83),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R (R Z7351 u30 30) u83 83),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4756,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1959,(R Z5436 u106 106),Z1959,Z1959⟩,⟨Z2776,(R Z6406 u30 30),Z2776,Z2776⟩⟩,⟨⟨Z258,Z3800,(R (R (R Z7640 u30 30) u92 92) u116 116),Z258⟩,⟨Z1268,(R Z4861 u106 106),Z1268,Z1268⟩,⟨Z2158,Z5556,Z2158,Z2158⟩,⟨Z2995,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),Z4152,(R Z7729 u30 30),(R u65 Z452 65)⟩,⟨Z1497,Z5128,Z1497,Z1497⟩,⟨Z2349,Z5709,Z2349,Z2349⟩,⟨(R u62 (R Z3200 u30 30) 62),(R Z6928 u83 83),(R u62 (R Z3200 u30 30) 62),(R u62 (R Z3200 u30 30) 62)⟩⟩,⟨⟨Z693,Z4448,Z7833,Z693⟩,⟨Z1801,(R (R Z5333 u86 86) u106 106),Z1801,Z1801⟩,⟨(R u113 Z2534 113),Z5803,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R (R Z7075 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R Z7396 u83 83) u116 116),Z35⟩,⟨Z1023,(R Z4793 u86 86),Z1023,Z1023⟩,⟨(R Z2001 u40 40),(R Z5466 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2824 63),(R (R Z6544 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3848,(R (R (R Z7668 u40 40) u92 92) u104 104),(R Z294 u86 86)⟩,⟨(R u82 Z1319 82),Z4890,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2231,Z5577,Z2231,Z2231⟩,⟨(R u127 Z3049 127),(R (R Z6829 u30 30) u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4271 u86 86),Z7754,(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5148,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u62 Z2365 62),(R Z5732 u106 106),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u127 Z3251 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,Z4532,Z715,Z715⟩,⟨Z1834,(R (R Z5356 u86 86) u106 106),Z1834,Z1834⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5839 u106 106),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3462,(R Z7117 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7485,(R u1 Z92 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),Z4815,(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z2107,Z5510,Z2107,Z2107⟩,⟨(R Z2881 u24 24),(R (R Z6645 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3878,(R Z7688 u30 30),(R u79 Z335 79)⟩,⟨Z1364,(R Z5080 u86 86),Z1364,Z1364⟩,⟨Z2256,Z5614,Z2256,Z2256⟩,⟨Z3093,(R Z6851 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4307 u86 86),(R (R Z7778 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5167,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5755,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u62 Z3268 62) 63),Z6996,(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4600,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1894,(R (R Z5375 u86 86) u106 106),Z1894,Z1894⟩,⟨(R Z2669 u20 20),(R Z5996 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3528,(R Z7142 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3756,Z7596,(R u1 Z211 1)⟩,⟨(R u88 Z1217 88),Z4839,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2141,Z5537,Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R Z6722 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4020,(R Z7710 u30 30),(R u88 Z382 88)⟩,⟨Z1464,Z5104,Z1464,Z1464⟩,⟨Z2300,Z5663,Z2300,Z2300⟩,⟨(R u63 (R u62 Z3127 62) 63),Z6888,(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4377,Z7814,(R u15 Z631 15)⟩,⟨(R Z1759 u106 106),(R Z5314 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2502 u104 104),Z5776,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z753 79),(R Z4664 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,(R (R Z5400 u86 86) u106 106),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6164,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z7171 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R (R Z7359 u83 83) u116 116),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1969,Z5446,Z1969,Z1969⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R (R Z6467 u40 40) u92 92) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z263,Z3816,(R (R (R Z7645 u40 40) u92 92) u104 104),Z263⟩,⟨(R Z1282 u81 81),Z4866,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2189,Z5562,Z2189,Z2189⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6792 u68 68),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨Z466,Z4173,Z7733,Z466⟩,⟨Z1532,Z5134,Z1532,Z1532⟩,⟨Z2353,Z5713,Z2353,Z2353⟩,⟨(R u63 Z3232 63),(R Z6960 u30 30),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4476,(R Z7841 u116 116),(R Z697 u30 30)⟩,⟨Z1814,(R Z5338 u86 86),Z1814,Z1814⟩,⟨Z2541,Z5812,Z2541,Z2541⟩,⟨Z3399,Z7101,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u1 Z40 1)⟩,⟨Z1038,(R Z4797 u86 86),Z1038,Z1038⟩,⟨(R Z2024 u104 104),(R Z5474 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6603 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3860,(R (R (R Z7672 u40 40) u92 92) u104 104),(R Z298 u86 86)⟩,⟨(R u82 Z1323 82),Z4895,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2238,Z5582,Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R (R Z6834 u30 30) u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4279 u86 86),Z7759,(R Z510 u106 106)⟩,⟨Z1606,Z5153,Z1606,Z1606⟩,⟨Z2370,(R Z5736 u106 106),Z2370,Z2370⟩,⟨(R u127 Z3255 127),(R Z6984 u30 30),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,Z4548,Z719,Z719⟩,⟨Z1846,(R Z5361 u86 86),Z1846,Z1846⟩,⟨(R u49 Z2598 49),(R Z5845 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7123 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3719,(R Z7574 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨Z1129,(R Z4819 u106 106),Z1129,Z1129⟩,⟨Z2122,Z5518,Z2122,Z2122⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6650 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R Z7692 u30 30),(R u79 Z344 79)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5084 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2268 u12 12),Z5629,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3097,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4328,Z7783,(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5759,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z7000,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4616,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,(R Z5379 u86 86),Z1901,Z1901⟩,⟨(R Z2673 u20 20),(R Z6016 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3538,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3761,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4847,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2145,Z5542,Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4033,(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),(R u1 Z414 1)⟩,⟨(R Z1471 u30 30),(R Z5108 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,(R Z5673 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4387,(R (R Z7821 u40 40) u104 104),(R u79 Z647 79)⟩,⟨(R Z1763 u106 106),(R Z5319 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2509 49),Z5781,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z7031 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),Z4684,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z5406 u86 86),Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R (R (R Z6267 u40 40) u83 83) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3586,(R (R Z7321 u30 30) u83 83),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R (R Z7378 u40 40) u83 83) u104 104),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4766,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1973 u104 104),Z5451,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6520 u30 30),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z272,Z3827,(R (R Z7649 u92 92) u116 116),Z272⟩,⟨(R Z1287 u81 81),Z4879,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2214,(R Z5567 u106 106),Z2214,Z2214⟩,⟨Z3018,(R Z6809 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z481 u12 12),Z4184,Z7744,(R Z481 u12 12)⟩,⟨(R Z1549 u126 126),Z5139,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨Z2357,(R Z5718 u106 106),Z2357,Z2357⟩,⟨(R u63 Z3237 63),(R Z6968 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,Z4492,(R Z7847 u116 116),Z705⟩,⟨Z1820,(R Z5344 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2546 49),(R Z5820 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z7106,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3684,(R (R Z7441 u30 30) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1064,Z4803,Z1064,Z1064⟩,⟨Z2029,(R Z5488 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R (R Z6632 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3864,(R Z7677 u92 92),(R u15 Z305 15)⟩,⟨Z1333,Z4901,Z1333,Z1333⟩,⟨Z2243,Z5599,Z2243,Z2243⟩,⟨Z3068,(R (R Z6838 u30 30) u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4288 u86 86) u106 106),Z7764,(R u15 Z530 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5158 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2389,Z5743,Z2389,Z2389⟩,⟨(R u127 Z3259 127),(R Z6988 u30 30),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,Z4572,Z723,Z723⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5366 u86 86) u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2632 113),Z5853,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R (R Z7130 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3726,(R Z7583 u30 30),(R Z163 u12 12)⟩,⟨(R u88 Z1158 88),Z4824,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z5528,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2912,Z6672,Z2912,Z2912⟩⟩,⟨⟨Z354,Z3886,(R Z7696 u30 30),Z354⟩,⟨Z1398,Z5091,Z1398,Z1398⟩,⟨(R u76 Z2277 76),Z5639,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6873 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z4341 u106 106),(R (R Z7797 u40 40) u104 104),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1730,Z5179,Z1730,Z1730⟩,⟨(R Z2475 u40 40),Z5766,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3296 127),Z7012,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4636,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R Z5385 u86 86),Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z7159,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3765,Z7628,(R u65 Z237 65)⟩,⟨Z1236,(R Z4852 u106 106),Z1236,Z1236⟩,⟨Z2149,Z5546,Z2149,Z2149⟩,⟨(R u62 Z2966 62),(R Z6738 u68 68),(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4125 u86 86),(R (R Z7720 u30 30) u116 116),(R u65 Z434 65)⟩,⟨Z1480,Z5112,Z1480,Z1480⟩,⟨Z2330,(R Z5689 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6900,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4405,(R (R Z7825 u40 40) u104 104),(R u79 Z658 79)⟩,⟨Z1787,(R Z5323 u86 86),Z1787,Z1787⟩,⟨(R u49 Z2524 49),(R Z5789 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z7035 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z767 15),Z4704,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1943,(R Z5413 u86 86),Z1943,Z1943⟩,⟨(R u62 Z2761 62),(R Z6304 u92 92),(R u62 Z2761 62),(R u62 Z2761 62)⟩,⟨Z3595,(R (R Z7339 u83 83) u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u65 Z28 65)⟩,⟨Z937,(R Z4787 u86 86),Z937,Z937⟩,⟨Z1977,(R Z5457 u106 106),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6530 u30 30),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3831,(R Z7659 u92 92),Z284⟩,⟨Z1298,(R Z4884 u106 106),Z1298,Z1298⟩,⟨Z2219,Z5572,Z2219,Z2219⟩,⟨(R u63 Z3031 63),(R (R (R Z6818 u30 30) u68 68) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4259 u86 86),(R (R Z7750 u40 40) u104 104),(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5143,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,Z5723,Z2361,Z2361⟩,⟨(R u63 Z3247 63),(R Z6974 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,Z4516,Z710,Z710⟩,⟨Z1827,(R Z5350 u86 86),Z1827,Z1827⟩,⟨(R u113 Z2573 113),Z5829,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R Z7112 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3699,(R (R Z7454 u40 40) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4810,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2087,(R Z5492 u106 106),Z2087,Z2087⟩,⟨Z2859,(R (R Z6640 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R Z7684 u92 92),(R u15 Z320 15)⟩,⟨Z1343,(R Z5076 u86 86),Z1343,Z1343⟩,⟨Z2248,Z5606,Z2248,Z2248⟩,⟨Z3086,(R Z6843 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4297 u86 86),Z7768,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1659,Z5162,Z1659,Z1659⟩,⟨(R (R Z2399 u106 106) u126 126),Z5748,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3264,Z6992,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z729 15),Z4580,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1873,(R Z5370 u86 86),Z1873,Z1873⟩,⟨Z2655,Z5863,Z2655,Z2655⟩,⟨Z3521,(R Z7134 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3739,Z7588,(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4832,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2137,Z5533,Z2137,Z2137⟩,⟨(R u49 Z2932 49),(R Z6718 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4005,(R Z7704 u30 30),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5098,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u76 Z2287 76),Z5654,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6881 u68 68) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z620 15),Z4356,(R (R Z7802 u40 40) u104 104),(R u15 Z620 15)⟩,⟨Z1736,Z5187,Z1736,Z1736⟩,⟨(R Z2479 u40 40),(R Z5771 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3300 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4656 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,(R Z5394 u86 86),Z1920,Z1920⟩,⟨(R u113 Z2727 113),(R Z6128 u30 30),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,Z7166,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z247,Z3774,(R (R (R (R Z7636 u30 30) u40 40) u92 92) u104 104),Z247⟩,⟨Z1262,Z4856,Z1262,Z1262⟩,⟨Z2153,Z5551,Z2153,Z2153⟩,⟨(R u62 Z2978 62),(R (R Z6745 u68 68) u116 116),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R Z7725 u30 30),(R u65 Z446 65)⟩,⟨Z1491,Z5118,Z1491,Z1491⟩,⟨Z2344,Z5700,Z2344,Z2344⟩,⟨(R u62 Z3191 62),(R Z6922 u83 83),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z671,Z4428,(R (R Z7829 u40 40) u104 104),Z671⟩,⟨Z1797,(R Z5329 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2528 113),(R Z5797 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z787 79),(R Z4752 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1955,(R Z5424 u106 106),Z1955,Z1955⟩,⟨Z2769,(R (R Z6323 u40 40) u104 104),Z2769,Z2769⟩,⟨Z3615,(R (R (R (R Z7346 u30 30) u40 40) u83 83) u104 104),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R (R Z7352 u30 30) u83 83),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),Z4757,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1960,Z5443,Z1960,Z1960⟩,⟨Z2782,(R (R Z6423 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z259,Z3810,(R (R Z7641 u30 30) u92 92),Z259⟩,⟨Z1273,Z4862,Z1273,Z1273⟩,⟨Z2159,Z5557,Z2159,Z2159⟩,⟨Z3006,(R (R Z6778 u68 68) u83 83),Z3006,Z3006⟩⟩,⟨⟨Z455,Z4160,(R (R Z7730 u30 30) u116 116),Z455⟩,⟨Z1499,Z5129,Z1499,Z1499⟩,⟨Z2350,(R Z5710 u106 106),Z2350,Z2350⟩,⟨(R u62 (R Z3201 u30 30) 62),(R (R Z6929 u83 83) u116 116),(R u62 (R Z3201 u30 30) 62),(R u62 (R Z3201 u30 30) 62)⟩⟩,⟨⟨(R Z694 u30 30),Z4452,Z7836,(R Z694 u30 30)⟩,⟨Z1809,(R Z5334 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2535 113),Z5805,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R Z7096 u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R Z7397 u83 83),(R u1 Z36 1)⟩,⟨Z1025,(R Z4794 u86 86),Z1025,Z1025⟩,⟨(R Z2002 u40 40),Z5469,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2826 63),Z6556,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z295,Z3854,(R (R (R Z7669 u40 40) u92 92) u104 104),Z295⟩,⟨Z1320,Z4891,Z1320,Z1320⟩,⟨Z2235,Z5578,Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R (R Z6830 u30 30) u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4272 u86 86),Z7755,(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5149,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R Z5733 u106 106),Z2366,Z2366⟩,⟨(R u127 Z3252 127),(R Z6980 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,Z4536,Z716,Z716⟩,⟨Z1838,(R Z5357 u86 86),Z1838,Z1838⟩,⟨Z2594,(R Z5841 u106 106),Z2594,Z2594⟩,⟨Z3463,(R Z7120 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R (R Z7567 u30 30) u92 92),(R u1 Z104 1)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z4816,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2108,Z5511,Z2108,Z2108⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6647 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R Z7689 u30 30),(R u79 Z340 79)⟩,⟨Z1366,(R (R Z5081 u86 86) u106 106),Z1366,Z1366⟩,⟨Z2259,Z5615,Z2259,Z2259⟩,⟨Z3094,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u86 86),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5168,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5756,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z6997,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4604,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1896,(R Z5376 u86 86),Z1896,Z1896⟩,⟨(R Z2670 u20 20),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3531,(R (R Z7145 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3758,(R (R Z7598 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z4842 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2142,Z5538,Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4024 u106 106),(R Z7711 u30 30),(R (R Z401 u68 68) u104 104)⟩,⟨Z1465,Z5105,Z1465,Z1465⟩,⟨Z2316,(R Z5665 u106 106),Z2316,Z2316⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z6890 u30 30),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4379,Z7817,(R u15 Z634 15)⟩,⟨(R Z1760 u106 106),(R Z5315 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2503,Z5777,Z2503,Z2503⟩,⟨Z3320,(R Z7028 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R Z4668 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,(R (R Z5401 u86 86) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2739 113),Z6168,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R (R Z7295 u83 83) u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7360 u83 83),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4763,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1970,(R Z5447 u106 106),Z1970,Z1970⟩,⟨(R Z2802 u86 86),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z264,Z3817,(R Z7646 u92 92),Z264⟩,⟨(R Z1283 u81 81),(R Z4869 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2205,Z5563,Z2205,Z2205⟩,⟨(R Z3015 u106 106),(R (R Z6806 u68 68) u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z477,Z4175,(R (R Z7734 u40 40) u104 104),Z477⟩,⟨Z1538,Z5135,Z1538,Z1538⟩,⟨(R u62 Z2354 62),Z5714,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u63 Z3233 63),Z6961,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,Z4480,Z7842,Z702⟩,⟨Z1815,(R Z5341 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2542 49),Z5814,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7103,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R Z7434 u30 30),(R u1 Z42 1)⟩,⟨Z1046,Z4799,Z1046,Z1046⟩,⟨(R Z2025 u104 104),Z5477,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6604 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3861,(R Z7673 u92 92),(R Z299 u86 86)⟩,⟨Z1324,Z4896,Z1324,Z1324⟩,⟨Z2240,Z5584,Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R (R Z6835 u30 30) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R Z4280 u86 86),(R Z7760 u116 116),Z512⟩,⟨(R (R Z1627 u24 24) u30 30),Z5154,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2376,Z5739,Z2376,Z2376⟩,⟨(R u127 Z3256 127),(R (R (R Z6985 u30 30) u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4560,Z720,Z720⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5363 u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2606 49),(R Z5847 u106 106),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3500,(R Z7126 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z148,Z3721,(R (R Z7575 u92 92) u116 116),Z148⟩,⟨Z1142,Z4821,Z1142,Z1142⟩,⟨Z2125,Z5521,Z2125,Z2125⟩,⟨(R u88 Z2889 88),(R (R Z6651 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,(R Z7693 u30 30),(R u79 Z346 79)⟩,⟨(R Z1390 u92 92),(R Z5085 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2273,(R Z5634 u106 106),Z2273,Z2273⟩,⟨Z3100,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4332,Z7786,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1712,(R Z5175 u106 106),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5761 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4624 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,(R Z5380 u86 86),Z1905,Z1905⟩,⟨Z2700,(R Z6026 u68 68),Z2700,Z2700⟩,⟨Z3539,(R (R Z7156 u40 40) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3762,(R (R Z7616 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),Z4849,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2146,Z5543,Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z6730 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4035,(R (R (R Z7716 u30 30) u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1473,Z5109,Z1473,Z1473⟩,⟨Z2326,Z5676,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6895,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4388,(R (R Z7822 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1765,(R (R Z5320 u86 86) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2511 49),Z5783,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,Z7032,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),Z4688,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,(R Z5408 u86 86),Z1934,Z1934⟩,⟨Z2750,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2750,Z2750⟩,⟨Z3587,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u65 Z23 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4784 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1974 u104 104),Z5452,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2806,(R (R Z6522 u30 30) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z275,Z3828,(R Z7650 u92 92),Z275⟩,⟨Z1288,Z4880,Z1288,Z1288⟩,⟨Z2215,(R Z5568 u106 106),Z2215,Z2215⟩,⟨(R u63 Z3019 63),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4253 u86 86),Z7746,(R Z482 u12 12)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5140,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u62 Z2358 62),Z5719,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 Z3238 63),Z6969,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,Z4500,Z7848,Z706⟩,⟨Z1821,(R (R Z5345 u86 86) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2547 49),Z5823,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7107 u30 30) u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R Z7443 u30 30),(R u65 Z68 65)⟩,⟨Z1065,(R Z4806 u106 106),Z1065,Z1065⟩,⟨Z2083,(R Z5489 u106 106),Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R (R Z6635 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R Z7681 u92 92),(R u15 Z308 15)⟩,⟨(R u82 Z1334 82),(R Z5073 u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2244,(R Z5601 u106 106),Z2244,Z2244⟩,⟨Z3071,(R Z6839 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R Z4292 u86 86),Z7765,(R u15 Z531 15)⟩,⟨(R u88 Z1646 88),Z5159,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5744,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3260 127),(R (R Z6989 u30 30) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4576,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5367 u86 86),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z5857,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,Z7131,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3729,(R Z7584 u30 30),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),Z4827,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z5529,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,Z3930,(R (R (R Z7698 u30 30) u40 40) u104 104),Z364⟩,⟨Z1401,Z5092,Z1401,Z1401⟩,⟨(R u76 Z2278 76),Z5648,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3120 u92 92),(R (R Z6875 u68 68) u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4344 u106 106),(R (R Z7799 u40 40) u104 104),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1733,Z5180,Z1733,Z1733⟩,⟨(R Z2476 u40 40),(R Z5768 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3297 127),Z7014,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4640,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,(R Z5386 u86 86),Z1913,Z1913⟩,⟨(R u49 Z2712 49),Z6088,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3553,(R Z7160 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3767,Z7629,(R u65 Z238 65)⟩,⟨Z1254,Z4853,Z1254,Z1254⟩,⟨Z2150,Z5547,Z2150,Z2150⟩,⟨(R u62 Z2971 62),(R Z6739 u68 68),(R u62 Z2971 62),(R u62 Z2971 62)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4127 u86 86),(R Z7722 u30 30),(R u65 Z437 65)⟩,⟨Z1481,Z5113,Z1481,Z1481⟩,⟨Z2340,(R Z5690 u106 106),Z2340,Z2340⟩,⟨(R Z3175 u126 126),(R Z6919 u83 83),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z659 79),Z4407,(R (R Z7826 u40 40) u104 104),(R u79 Z659 79)⟩,⟨Z1788,(R Z5324 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2525 113),Z5790,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,Z7036,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z768 15),Z4712,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1944,(R Z5415 u86 86),Z1944,Z1944⟩,⟨(R u62 Z2764 62),(R Z6308 u30 30),(R u62 Z2764 62),(R u62 Z2764 62)⟩,⟨Z3596,(R (R Z7341 u83 83) u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7387 u83 83),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R Z4788 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1989,Z5460,Z1989,Z1989⟩,⟨(R u63 Z2815 63),(R Z6532 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z286,Z3832,(R (R (R Z7660 u40 40) u92 92) u104 104),Z286⟩,⟨Z1304,(R Z4885 u106 106),Z1304,Z1304⟩,⟨Z2223,Z5573,Z2223,Z2223⟩,⟨(R u63 Z3036 63),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4265 u86 86),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5144,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u62 Z2362 62),(R Z5725 u106 106),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u127 Z3248 127),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,Z4520,Z711,Z711⟩,⟨Z1828,(R Z5352 u86 86),Z1828,Z1828⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5832,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3456,(R Z7114 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R (R Z7468 u40 40) u104 104),Z88⟩,⟨(R (R Z1074 u81 81) u86 86),Z4811,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2099,Z5503,Z2099,Z2099⟩,⟨Z2860,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R (R Z7685 u92 92) u116 116),(R u79 Z328 79)⟩,⟨Z1349,(R Z5077 u86 86),Z1349,Z1349⟩,⟨Z2250,Z5608,Z2250,Z2250⟩,⟨Z3087,(R Z6846 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4299 u86 86),(R (R Z7769 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5163,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2400 u106 106) u126 126),Z5750,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 (R u62 Z3265 62) 63),Z6993,(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4584,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1885,(R Z5371 u86 86),Z1885,Z1885⟩,⟨Z2658,Z5866,Z2658,Z2658⟩,⟨Z3524,Z7135,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3742,(R (R Z7590 u40 40) u104 104),Z194⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4834,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2138,Z5534,Z2138,Z2138⟩,⟨(R u113 Z2940 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4007,(R (R (R Z7705 u30 30) u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5099,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u76 Z2288 76),(R Z5656 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3124,(R (R Z6882 u68 68) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4360,Z7807,(R u15 Z621 15)⟩,⟨Z1737,Z5188,Z1737,Z1737⟩,⟨Z2492,(R Z5772 u106 106),Z2492,Z2492⟩,⟨(R Z3316 u126 126),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4657 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,(R Z5395 u86 86),Z1922,Z1922⟩,⟨(R u113 Z2731 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3563,Z7168,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z249,Z3793,(R (R Z7637 u30 30) u92 92),Z249⟩,⟨Z1264,Z4857,Z1264,Z1264⟩,⟨Z2154,(R Z5552 u106 106),Z2154,Z2154⟩,⟨Z2981,(R Z6746 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),Z4145,(R Z7726 u30 30),(R u65 Z447 65)⟩,⟨Z1494,(R Z5120 u106 106),Z1494,Z1494⟩,⟨Z2345,Z5702,Z2345,Z2345⟩,⟨(R u62 Z3194 62),(R Z6923 u83 83),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨Z676,Z4436,(R (R (R Z7830 u40 40) u104 104) u116 116),Z676⟩,⟨Z1798,(R Z5330 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2530 113),(R Z5798 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7062 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z788 79),Z4753,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1956,Z5427,Z1956,Z1956⟩,⟨(R u62 Z2770 62),Z6328,(R u62 Z2770 62),(R u62 Z2770 62)⟩,⟨Z3616,(R (R Z7347 u30 30) u83 83),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36449 ok36449)
