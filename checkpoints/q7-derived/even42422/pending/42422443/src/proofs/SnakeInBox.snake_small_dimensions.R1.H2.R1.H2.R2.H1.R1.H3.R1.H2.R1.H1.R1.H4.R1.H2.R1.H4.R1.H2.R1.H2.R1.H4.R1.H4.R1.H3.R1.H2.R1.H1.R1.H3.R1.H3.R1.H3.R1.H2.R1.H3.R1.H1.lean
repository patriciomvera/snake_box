import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s37851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527037) (lf 8707854076080038838292) (lf 57349)) (node (lf 1826959) (lf 819744752580083736) (lf 1826959) (lf 1826959)) (node (lf 116561454579844) (lf 981870487116922908) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990891) (lf 1062972118746890278) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3326221) (lf 6936804525309719674918) (lf 10403029131)) (node (lf 102816082649227) (lf 16913031292) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300559) (lf 131955757547606) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 1062972120223285308) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182728842672787832836) (lf 3375425) (lf 1062970465587003440) (lf 10182728842672787832836)) (node (lf 12684927125) (lf 131948912312355) (lf 12684927125) (lf 12684927125)) (node (lf 64327135158293) (lf 119853210615884) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731804368) (lf 1098993765584724050) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627467) (lf 3342697) (lf 8707908141265799938108) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 100065759117336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 860278798225293332) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440393833) (lf 8560226075896518934540) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1204363) (lf 909407) (lf 8117369123332002562084) (lf 1204363)) (node (lf 105563922071704) (lf 878304192388087836) (lf 105563922071704) (lf 105563922071704)) (node (lf 963883583311200390) (lf 102266795671606) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241445) (lf 122607894986800) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797112474236461066) (lf 3408159) (lf 936842186350526506) (lf 9887797112474236461066)) (node (lf 91277957943850287122169870) (lf 107214598307894) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223439) (lf 954858784151928878) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 120959433171036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670533) (lf 3244363) (lf 8117477217419641045042) (lf 117108525670533)) (node (lf 65424633258023) (lf 837755296490422288) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 1117009263874277460) (lf 16443416773) (lf 16443416773)) (node (lf 16846315731) (lf 6936642381429482881036) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280076) (lf 3342709) (lf 1098992671441977424) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 864774697781821464) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556749) (lf 1004417076045676564) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712114409) (lf 828743699055116308) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13221601413) (lf 9445859000902036996286) (lf 9002857874867945439268) (lf 13221601413)) (node (lf 1351813) (lf 12215148598) (lf 1351813) (lf 1351813)) (node (lf 99740291233316286277107722) (lf 131953878499386) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257831) (lf 134153237332016) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 3195179) (lf 828760191729549360) (lf 11745222791)) (node (lf 1369155863667154990) (lf 1116998271643877440) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 101553901350691461298487312) (lf 8043645209526441345082) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642899) (lf 3342675) (lf 990899682509815864) (lf 14429642899)) (node (lf 66524279136281) (lf 16643981328) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430036119) (lf 105014501302310) (lf 14430036119) (lf 14430036119)) (node (lf 136905641320661) (lf 8707610877302113878028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121508719730837) (lf 3539325) (lf 8560235117180634153034) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 10469605404) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138553297944732) (lf 107763146154020) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846315739) (lf 7748461254658811691028) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13355835527) (lf 17249018049) (lf 8117504231320823922724) (lf 13355835527)) (node (lf 1368229) (lf 14228676692) (lf 1368229) (lf 1368229)) (node (lf 59929625501773) (lf 786508) (lf 59929625501773) (lf 59929625501773)) (node (lf 16712016101) (lf 107764488331320) (lf 16712016101) (lf 16712016101))) (node (node (lf 5570207763) (lf 3326259) (lf 1098981670956531760) (lf 5570207763)) (node (lf 12685090995) (lf 1080977173353726030) (lf 12685090995) (lf 12685090995)) (node (lf 120410953392339) (lf 981890278326222912) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 945870277333106768) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12416393365) (lf 3408225) (lf 9003002001051137835064) (lf 12416393365)) (node (lf 16711688377) (lf 113256140750864) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 860290892316508172) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023543) (lf 7674692288364302270476) (lf 2023543) (lf 2023543))) (node (node (lf 516119) (lf 13086851088) (lf 516119) (lf 516119)) (node (lf 96718788228421268019740704) (lf 864776895462899740) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 843877) (lf 1004400584578973734) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419772) (lf 990899680093896724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 155655) (lf 9445872513900345131196) (lf 9003074038853966594068) (lf 155655)) (node (lf 2214830097) (lf 878307490654584856) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 100067235512366) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 122606955397162) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3522833) (lf 936856485773312038) (lf 13624270987)) (node (lf 1053937981793255562) (lf 927848737299611694) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 113813078204559) (lf 138553095848026) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 122608835657798) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046451145187332) (lf 3522881) (lf 8707691962986127622194) (lf 10182981046451145187332)) (node (lf 846777896962130068) (lf 136352529055840) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14832804051) (lf 131948912312396) (lf 14832804051) (lf 14832804051)) (node (lf 7852679219) (lf 1062970465587028060) (lf 7852679219) (lf 7852679219))) (node (node (lf 1286173) (lf 3342701) (lf 1044943978355294278) (lf 1286173)) (node (lf 138001394393267) (lf 113259898847256) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294605) (lf 122605479002132) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528306077753) (lf 9002956940865608237068) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597587) (lf 2105583) (lf 882806693040685092) (lf 1597587)) (node (lf 352291) (lf 963877533110681628) (lf 352291) (lf 352291)) (node (lf 7047094343) (lf 116560447045686) (lf 7047094343) (lf 7047094343)) (node (lf 16443547845) (lf 14966882352) (lf 16443547845) (lf 16443547845))) (node (node (lf 85771370446980) (lf 3522847) (lf 9002812842170206535722) (lf 85771370446980)) (node (lf 131403384971431) (lf 927848738104918074) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412305) (lf 8043618185729653817398) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554573168874) (lf 127558315704424) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1677910035) (lf 3457357) (lf 8117513246216660074546) (lf 1677910035)) (node (lf 93696104730988573316399126) (lf 1134992876326060048) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 1117010363385905238) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 8707529812508821061644) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230805) (lf 3424633) (lf 1044956072983199836) (lf 121506572230805)) (node (lf 1423172670715281436) (lf 1116976278525280280) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 105181121531399715726983244) (lf 1004423673115541524) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16712016057) (lf 990873288056373268) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1105927) (lf 8658067553) (lf 945863684893851684) (lf 1105927)) (node (lf 56628540203047) (lf 13087752250) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461643) (lf 113262583201856) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781927) (lf 107764085678130) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 3359023) (lf 1098976173398310960) (lf 26939175854093)) (node (lf 11289668611578869858322) (lf 116561319460940) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16107839694) (lf 954865382027067450) (lf 16107839694) (lf 16107839694)) (node (lf 16040714415) (lf 1098987168514957382) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 3424599) (lf 7674737348549831868472) (lf 1253401)) (node (lf 1405189058732695576) (lf 1116992771199516688) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16711868629) (lf 105015977697340) (lf 16711868629) (lf 16711868629)) (node (lf 16443662549) (lf 936825693676109836) (lf 16443662549) (lf 16443662549))) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8560235120479169036368) (lf 8117414157133615939732)) (node (lf 516151) (lf 119857237147676) (lf 516151) (lf 516151)) (node (lf 794719) (lf 909817291058266148) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 882808890990231572) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1253511) (lf 3187075) (lf 8560280132286187012132) (lf 1253511)) (node (lf 1908903) (lf 14631329882) (lf 1908903) (lf 1908903)) (node (lf 12249124504285802504266) (lf 116562057658446) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449976939) (lf 990893079467360312) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3522871) (lf 115461874925616) (lf 12013707411)) (node (lf 12685041829) (lf 116561319559252) (lf 12685041829) (lf 12685041829)) (node (lf 120410819158163) (lf 981897974504865868) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279994892218925104) (lf 1004423677142073424) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1515673) (lf 3514795) (lf 909834889485434940) (lf 1515673)) (node (lf 12953526425) (lf 131948912312336) (lf 12953526425) (lf 12953526425)) (node (lf 138003542139091) (lf 1004411577950584844) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 9002857861673805905932) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319063) (lf 10939531280) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 954848888547278876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942183) (lf 107764958674982) (lf 942183) (lf 942183)) (node (lf 139105067245789) (lf 9002902902068126203924) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1138821) (lf 9445872510601273245884) (lf 6789167521225479897124) (lf 1138821)) (node (lf 4362346521) (lf 107212585041944) (lf 4362346521) (lf 4362346521)) (node (lf 6912925767) (lf 113261375242286) (lf 6912925767) (lf 6912925767)) (node (lf 7852597349) (lf 1004411579963850794) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3326229) (lf 1098986072358944806) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 878304194132918326) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 136355548954736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792429645) (lf 114362363281471) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108525670547) (lf 3260743) (lf 909834888814346290) (lf 117108525670547)) (node (lf 1098981675118133396) (lf 1135043458626453624) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510330785989) (lf 1135043453861691468) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255332403) (lf 1062977062656868447) (lf 8255332403) (lf 8255332403))) (node (node (lf 33537319477269) (lf 3482023) (lf 990902981850005578) (lf 33537319477269)) (node (lf 138001260109995) (lf 10201333784) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 1004406080929234964) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872528070710259515448) (lf 6936714443421567451156) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 2483134469) (lf 2056431) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 1400995) (lf 1080971123422527516) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 136351656640566) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 114355585286192) (lf 1892455) (lf 1892455))) (node (node (lf 10470137988) (lf 3260709) (lf 936856486041747498) (lf 10470137988)) (node (lf 1071961176664260774) (lf 107214866743354) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448785) (lf 954863182198439990) (lf 5436448785) (lf 5436448785)) (node (lf 7584211023) (lf 134153573490804) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691175955) (lf 3490127) (lf 9003074055346641010738) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 12885426192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 1135026961187078234) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306045013) (lf 882795696313630732) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88521223348365) (lf 3539321) (lf 1099005865581510760) (lf 88521223348365)) (node (lf 12953559227) (lf 981868288093667352) (lf 12953559227) (lf 12953559227)) (node (lf 105181121531399715324264476) (lf 1062972117538930708) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389615707) (lf 882803393432010772) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4764917767) (lf 8658034753) (lf 1098986072224727076) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 13087801408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173196812426) (lf 12885688384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584161895) (lf 1004423675128807474) (lf 7584161895) (lf 7584161895))) (node (node (lf 10035389090457605750796) (lf 3522863) (lf 945857082320945200) (lf 10035389090457605750796)) (node (lf 12282388627) (lf 131952334995532) (lf 12282388627) (lf 12282388627)) (node (lf 50033618231379) (lf 1135009369001033786) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913457) (lf 945866978798223434) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261038683667218452) (lf 3391835) (lf 7748569360841078079544) (lf 1261038683667218452)) (node (lf 16711622839) (lf 1116998268757737488) (lf 16711622839) (lf 16711622839)) (node (lf 16644751572) (lf 122610311200831) (lf 16644751572) (lf 16644751572)) (node (lf 136905641205973) (lf 882806691430072332) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 270363) (lf 1597475) (lf 9003002014245277368400) (lf 270363)) (node (lf 1564855) (lf 138548935098396) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 1004423674189283364) (lf 1827035) (lf 1827035)) (node (lf 68727732019261) (lf 7748479269057321205780) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1006739467) (lf 3285391) (lf 9003074047650059616292) (lf 1006739467)) (node (lf 1908921) (lf 16107462768) (lf 1908921) (lf 1908921)) (node (lf 44535523139655) (lf 131955220676686) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255266859) (lf 107764958855228) (lf 8255266859) (lf 8255266859))) (node (node (lf 12013756563) (lf 3359035) (lf 134153572876336) (lf 12013756563)) (node (lf 16443138213) (lf 1080981571400237142) (lf 16443138213) (lf 16443138213)) (node (lf 8929206034056162730178) (lf 981901273039798348) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419347177) (lf 1062972121565462608) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6107389979) (lf 3228003) (lf 1044942878306795580) (lf 6107389979)) (node (lf 1531963) (lf 6715317487938654404632) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130743) (lf 990899679557025804) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269911) (lf 136352529055760) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 1080949679992700956) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 909832139229970470) (lf 1925349) (lf 1925349)) (node (lf 139105067049149) (lf 7748569341049868779540) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1138823) (lf 1007735) (lf 936838887815643172) (lf 1138823)) (node (lf 6510092321) (lf 10940022812) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 11677728814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 1044928579018416170) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3277083) (lf 8707800042780114944038) (lf 42333143965709)) (node (lf 61026049810471) (lf 927848737836482614) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 7822257252446690033710) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408012) (lf 115461875818578) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 117108525703317) (lf 3457353) (lf 1044942877635706930) (lf 117108525703317)) (node (lf 31339772796951) (lf 864774695634010128) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319253) (lf 963886874932985940) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1099008059235991647) (lf 16443662547) (lf 16443662547))) (node (node (lf 51131384569877) (lf 3195253) (lf 945870284111102032) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 819738700165857304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 1004411578487455764) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554793) (lf 9002749779680795328532) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1351813) (lf 2023647) (lf 7674692301558441803812) (lf 1351813)) (node (lf 160535408844834) (lf 11678277678) (lf 160535408844834) (lf 160535408844834)) (node (lf 50032947060747) (lf 113262180548666) (lf 50032947060747) (lf 50032947060747)) (node (lf 6912794663) (lf 122610311200816) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301739535) (lf 3211559) (lf 8117504234619358806058) (lf 5301739535)) (node (lf 35737416622097) (lf 927847087293972544) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096337) (lf 963870382258569270) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 1004417079401119814) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893319) (lf 3195219) (lf 891820490707484728) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 14362001424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 1135043453861691488) (lf 14430134471) (lf 14430134471)) (node (lf 13724918087124272316500) (lf 8707601870102859120652) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121506840682637) (lf 3391869) (lf 8560226107782356140102) (lf 121506840682637)) (node (lf 12953559197) (lf 95667980976156) (lf 12953559197) (lf 12953559197)) (node (lf 139103053717661) (lf 860278799299035172) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599027) (lf 882806691966943252) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1237127) (lf 17249050873) (lf 8560199067492894195748) (lf 1237127)) (node (lf 12282290311) (lf 1597516) (lf 12282290311) (lf 12282290311)) (node (lf 44535388921869) (lf 13825065036) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 1098983324385181746) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3195187) (lf 936852081955274800) (lf 1204243)) (node (lf 16308920467) (lf 963883583041880142) (lf 16308920467) (lf 16308920467)) (node (lf 102157552558725185994768402) (lf 1116998268757835840) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722499121) (lf 1044946171204460618) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893333) (lf 3293533) (lf 9002947957855609290808) (lf 10268893333)) (node (lf 16711622839) (lf 119852807847952) (lf 16711622839) (lf 16711622839)) (node (lf 16644751512) (lf 1004384090159480844) (lf 16644751512) (lf 16644751512)) (node (lf 16980549861) (lf 8117396131735627300876) (lf 16980549861) (lf 16980549861))) (node (node (lf 221207) (lf 1335312) (lf 8560280157574954451026) (lf 221207)) (node (lf 35737953509409) (lf 819740900531290140) (lf 35737953509409) (lf 35737953509409)) (node (lf 12986944728738600452128) (lf 1098968476817285156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727329366077) (lf 891820488291565588) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2885804043) (lf 3457287) (lf 936839987327270950) (lf 2885804043)) (node (lf 10994520702000933650442) (lf 16644333688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929465358) (lf 131955623329876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1004413780195098684) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3178813) (lf 990906273405468720) (lf 1220629)) (node (lf 16443220153) (lf 119857706958938) (lf 16443220153) (lf 16443220153)) (node (lf 8929206034056095482002) (lf 1135023662652096588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445818464107210014928) (lf 1044957723190165586) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550643867) (lf 3178857) (lf 8117513251714218213436) (lf 12550643867)) (node (lf 32439015923739) (lf 702645111196188696) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1044957718492545036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 7674737324360576057356) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237135) (lf 10939990040) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 954848889352650780) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 990896932522786854) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 9002947938064399990804) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 90117) (lf 139104664395965) (lf 9003001981259928535060) (lf 90117)) (node (lf 8191210140627507527822) (lf 878301993096364056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 9298140883638609985564) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925315) (lf 1098983323579875366) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3440913) (lf 882806693174902822) (lf 11476770955)) (node (lf 129205167055019) (lf 878301994572759086) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 136353804124246) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 1099000917242314812) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981046451145187346) (lf 3408193) (lf 1062977062656868400) (lf 10182981046451145187346)) (node (lf 16443220133) (lf 131952334995552) (lf 16443220133) (lf 16443220133)) (node (lf 64327672045589) (lf 1080983764853276748) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011597586640) (lf 1099000918718709842) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14698111115) (lf 3178861) (lf 9003056046445689634876) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 102264782405656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817037) (lf 1004393986301149204) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440393785) (lf 8707800028486463782924) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1335435) (lf 115457138689183988937637950) (lf 8560090981101837107236) (lf 1335435)) (node (lf 1335331) (lf 89620667269148) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 105565330604086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443613413) (lf 105015977410608) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474035109892) (lf 3440927) (lf 6936777505910978658346) (lf 9887797112474035109892)) (node (lf 91277957943850287122137102) (lf 1080971125167358006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 981880382721572910) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399416036) (lf 122610312052828) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14295474325) (lf 3260747) (lf 9002920932959310135346) (lf 14295474325)) (node (lf 93696104730989123407855654) (lf 864776894657298448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295802005) (lf 1135023662652194900) (lf 14295802005) (lf 14295802005)) (node (lf 16846315699) (lf 882786900220477452) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736230924) (lf 3252619) (lf 990907379896516690) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 927825091357147160) (lf 68723839311931) (lf 68723839311931)) (node (lf 51132995575837) (lf 945837291984273428) (lf 51132995575837) (lf 51132995575837)) (node (lf 136905641238713) (lf 846758097833033748) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074183301) (lf 2105473) (lf 891820489365307428) (lf 11074183301)) (node (lf 1876133) (lf 12214362166) (lf 1876133) (lf 1876133)) (node (lf 99740291233317385788735498) (lf 136351925076026) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 134148203995184) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706439) (lf 3244331) (lf 846774590507466800) (lf 13892706439)) (node (lf 1369155862660497424) (lf 1116999922857476160) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16107839694) (lf 864793389479493690) (lf 16107839694) (lf 16107839694)) (node (lf 16040943791) (lf 1044957722384859206) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159239) (lf 3424597) (lf 1044942878038360120) (lf 12282159239)) (node (lf 66524816023577) (lf 16912449552) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577650839) (lf 105014769737770) (lf 16577650839) (lf 16577650839)) (node (lf 16712114419) (lf 8707628891700623392780) (lf 16712114419) (lf 16712114419))) (node (node (lf 121508719730829) (lf 3359103) (lf 8560280153176907939914) (lf 121508719730829)) (node (lf 1564735) (lf 113260167282716) (lf 1564735) (lf 1564735)) (node (lf 1135028616763703452) (lf 122608701177892) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846315707) (lf 8117396136133673811988) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208417415) (lf 17248952513) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 15637733541) (lf 14362632278) (lf 15637733541) (lf 15637733541)) (node (lf 51132727140365) (lf 16107044940) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712081641) (lf 122608701341752) (lf 16712081641) (lf 16712081641))) (node (node (lf 3422773267) (lf 3359031) (lf 108864805060656) (lf 3422773267)) (node (lf 12416606373) (lf 1117005970372755534) (lf 12416606373) (lf 12416606373)) (node (lf 133605092925651) (lf 1116998268757999680) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225344864161882050265136) (lf 1004418179583852624) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1253525) (lf 3440993) (lf 8707908139066776682552) (lf 1253525)) (node (lf 1515673) (lf 116554675683344) (lf 1515673) (lf 1515673)) (node (lf 104576584825608357357961242) (lf 107764958461964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 8117414146134136815628) (lf 8121147479) (lf 8121147479))) (node (node (lf 778263) (lf 113260637044752) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 864776896805077020) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876645) (lf 860288695038050342) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 1044942875622440980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 155659) (lf 9445872513900345000124) (lf 6789149506826970382372) (lf 155659)) (node (lf 4362346525) (lf 89620398833688) (lf 4362346525) (lf 4362346525)) (node (lf 5839118407) (lf 102266258800686) (lf 5839118407) (lf 5839118407)) (node (lf 8929278100447367282850) (lf 107764958707754) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3178773) (lf 945863685028069414) (lf 11476885643)) (node (lf 1053944578863022218) (lf 963877534318641198) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717199) (lf 16107044960) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478797) (lf 111063829307466) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321931657363) (lf 3547567) (lf 9002839868166017318962) (lf 86321931657363)) (node (lf 1098981675520901284) (lf 138549404860512) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14295916741) (lf 136347495694412) (lf 14295916741) (lf 14295916741)) (node (lf 7986896979) (lf 1062972122370768988) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944730714125) (lf 3285391) (lf 1098987173883838534) (lf 15944730714125)) (node (lf 103916399583387) (lf 116558433779736) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 1004400583371014164) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621024313) (lf 8560280119092047478796) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 7158066364012550996100) (lf 2105567) (lf 7453313358275015016484) (lf 7158066364012550996100)) (node (lf 417827) (lf 981891931620196380) (lf 417827) (lf 417827)) (node (lf 22012362822) (lf 117659958689846) (lf 22012362822) (lf 22012362822)) (node (lf 16443547813) (lf 122608834625584) (lf 16443547813) (lf 16443547813))) (node (node (lf 9463480452) (lf 3178789) (lf 6936804527508742930474) (lf 9463480452)) (node (lf 131403384971407) (lf 963877535123947578) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434513) (lf 864791189114060854) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554371817700) (lf 129755526979692) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1677910023) (lf 3359055) (lf 8560280139982768406578) (lf 1677910023)) (node (lf 101717107957927) (lf 11677319184) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1135024762163822678) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 9002677717688710758412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 103914386186381) (lf 3449251) (lf 1062970471492714588) (lf 103914386186381)) (node (lf 1423205656265465914) (lf 1134990677303197720) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 105180088500219139439820828) (lf 1044916484390510612) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445854497302812360888) (lf 1044916484390125588) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2617368583) (lf 8658067521) (lf 990899681167638564) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 12885426211) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173398212802) (lf 116561118134336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15503777959) (lf 122608701292594) (lf 15503777959) (lf 15503777959))) (node (node (lf 26940249612301) (lf 3408175) (lf 846777889042399280) (lf 26940249612301)) (node (lf 11289920813158002606098) (lf 119859854393420) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16107839694) (lf 963872581281824826) (lf 16107839694) (lf 16107839694)) (node (lf 8855513644349823500462) (lf 1099000917913403462) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 31337759301653) (lf 3473751) (lf 7674755362948341383224) (lf 31337759301653)) (node (lf 12953526455) (lf 864793387331960848) (lf 12953526455) (lf 12953526455)) (node (lf 14430150809) (lf 13154902111) (lf 14430150809) (lf 14430150809)) (node (lf 139104933028069) (lf 990868890009862156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117414157133615939724) (lf 3473791) (lf 8707809073069113884752) (lf 8117414157133615939724)) (node (lf 516143) (lf 10469769244) (lf 516143) (lf 516143)) (node (lf 778331) (lf 936838888822538276) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 7305757411287486660628) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1253509) (lf 3195139) (lf 8707854084876131860516) (lf 1253509)) (node (lf 1515685) (lf 1335392) (lf 1515685) (lf 1515685)) (node (lf 12249052440094493458444) (lf 117661569302606) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8255283307) (lf 1004423675531460664) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161191059) (lf 3211577) (lf 120959433146416) (lf 14161191059)) (node (lf 12685041813) (lf 1135023667417153620) (lf 12685041813) (lf 12685041813)) (node (lf 133605361377491) (lf 113256140750924) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 1044949469739221055) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 3539297) (lf 936856487249707068) (lf 1269787)) (node (lf 16711688377) (lf 136347495694352) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 1004413776973873164) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130803) (lf 909834886264209420) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319055) (lf 13087014928) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 963856087936237596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 107763280371750) (lf 942187) (lf 942187)) (node (lf 139105067245757) (lf 7674755343157132083220) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1204357) (lf 1056887) (lf 8707628904894762926116) (lf 1204357)) (node (lf 6509830169) (lf 1080971123154092056) (lf 6509830169) (lf 6509830169)) (node (lf 5839052807) (lf 116559910174766) (lf 5839052807) (lf 5839052807)) (node (lf 7047258149) (lf 936842187357421610) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3375385) (lf 7674737338654227218470) (lf 1155085)) (node (lf 61026184060971) (lf 864791194952532022) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297806) (lf 138554572243056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 114362364190800) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295408787) (lf 3342663) (lf 936856486578618418) (lf 14295408787)) (node (lf 1098981675520786580) (lf 702645106632753168) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 134705007206611) (lf 981897974907617358) (lf 134705007206611) (lf 134705007206611)) (node (lf 7718199347) (lf 1062977070374420584) (lf 7718199347) (lf 7718199347))) (node (node (lf 51129505521685) (lf 3506545) (lf 1044946177378549834) (lf 51129505521685)) (node (lf 138001260109979) (lf 131951596797976) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 107764958527508) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872496543863466164280) (lf 882795696850501652) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 8707691955289546227748) (lf 2483200005)) (node (lf 1466531) (lf 1116999920441557020) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 138550679928886) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449944167) (lf 115461539381296) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3309861) (lf 990899681570291754) (lf 1171471)) (node (lf 1071961176664260750) (lf 1080966176089964602) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 1116992771199696950) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 134153572876383) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691175943) (lf 3211601) (lf 882808893406150712) (lf 3691175943)) (node (lf 9076653869361651925158) (lf 622608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 9298239996915272777818) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582389332) (lf 7674584201973245181964) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914654638229) (lf 3187075) (lf 1099008064604766316) (lf 103914654638229)) (node (lf 12685107357) (lf 9298140881439586730008) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766869) (lf 1098983322371915796) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 8117369114535909539860) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4765048839) (lf 8657969249) (lf 8560181053094384680996) (lf 4765048839)) (node (lf 12282355879) (lf 622627) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 131954281152576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121098345) (lf 1044932977064927282) (lf 8121098345) (lf 8121098345))) (node (node (lf 82209907429036952849072140) (lf 3211569) (lf 1098979471933243440) (lf 82209907429036952849072140)) (node (lf 16308953267) (lf 136352529055820) (lf 16308953267) (lf 16308953267)) (node (lf 63228026216531) (lf 9298276008120105762874) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695761) (lf 1004418179181199434) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261038684137005078) (lf 3178845) (lf 8117504242315940200504) (lf 1261038684137005078)) (node (lf 12953526455) (lf 1135012667535654928) (lf 12953526455) (lf 12953526455)) (node (lf 14363033752) (lf 120959097626716) (lf 14363033752) (lf 14363033752)) (node (lf 16712114405) (lf 7453313345080875483148) (lf 16712114405) (lf 16712114405))) (node (node (lf 270359) (lf 1335363) (lf 8707908152260916215888) (lf 270359)) (node (lf 1564847) (lf 6862972507520915324956) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 1044925280483270692) (lf 1827031) (lf 1827031)) (node (lf 70926889558109) (lf 8117414150532183326740) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1812045835) (lf 3293443) (lf 828753594659766310) (lf 1812045835)) (node (lf 127555698213028) (lf 16107044931) (lf 127555698213028) (lf 127555698213028)) (node (lf 61028331806791) (lf 136353267253326) (lf 61028331806791) (lf 61028331806791)) (node (lf 7181262891) (lf 107764756766780) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161240211) (lf 3391803) (lf 936859778536783920) (lf 14161240211)) (node (lf 16443138197) (lf 1117010368419266646) (lf 16443138197) (lf 16443138197)) (node (lf 8043744303020015894674) (lf 116554675683404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 990907373118521426) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85232590957988797898440714) (lf 3260771) (lf 1062957276816310332) (lf 85232590957988797898440714)) (node (lf 33539064487979) (lf 7084252369413516525592) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407790235) (lf 990868890211549196) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577880279) (lf 1044942875085570060) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269903) (lf 138551552344080) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 1116978477548535836) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 945860936248999974) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 8117504222524730900500) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204359) (lf 1007711) (lf 945846087204601892) (lf 1204359)) (node (lf 10805813401) (lf 13087506460) (lf 10805813401) (lf 10805813401)) (node (lf 127008023109831) (lf 131953073193006) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 105015306240048) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932933) (lf 3391773) (lf 8560280133385698639910) (lf 42333143932933)) (node (lf 61026049810447) (lf 963877534855512118) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465229) (lf 7822284274044454305838) (lf 5436465229) (lf 5436465229)) (node (lf 13429788191944845590604) (lf 115461875032146) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876933) (lf 3490121) (lf 1098986073164251186) (lf 10268876933)) (node (lf 65424767508531) (lf 83569326358544) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832804037) (lf 981901273442500692) (lf 14832804037) (lf 14832804037)) (node (lf 16443662515) (lf 1099008066416705644) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569869) (lf 3228021) (lf 990906280384888912) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 819738701508034584) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057741) (lf 909808494965243924) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712130805) (lf 882796796362145812) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1613957) (lf 2023615) (lf 8117414159328276348964) (lf 1613957)) (node (lf 1315106069256880132) (lf 11677491246) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385855918146) (lf 116560715481146) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040927463) (lf 127556167467056) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3260711) (lf 8560226092389193351210) (lf 5301985295)) (node (lf 62126769446959) (lf 954868679756505152) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223377) (lf 981884780768084022) (lf 6510223377) (lf 6510223377)) (node (lf 16175194343) (lf 945864779774967878) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282175639) (lf 3227987) (lf 909834889216999480) (lf 12282175639)) (node (lf 1515577) (lf 14630469648) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 9298276037806919712880) (lf 16577650899) (lf 16577650899)) (node (lf 13724936101522781798484) (lf 9002749775282748817420) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 121508719763613) (lf 3416479) (lf 8707800060372300988486) (lf 121508719763613)) (node (lf 16980123837) (lf 100066027552796) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944788) (lf 1004393987374891044) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980599019) (lf 7305739396888977145876) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1368199) (lf 17249050865) (lf 8707773020082839044132) (lf 1368199)) (node (lf 15503646887) (lf 13825761358) (lf 15503646887) (lf 15503646887)) (node (lf 59929625469003) (lf 14227767372) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712016103) (lf 1098976173398679602) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3227955) (lf 945859281344233520) (lf 1543675923)) (node (lf 133603213631667) (lf 113260637192270) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 1135012667535753280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084153393) (lf 1044957722653294666) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1253527) (lf 3342685) (lf 8117513249515194957880) (lf 1253527)) (node (lf 136901614297241) (lf 6443073552) (lf 136901614297241) (lf 136901614297241)) (node (lf 16644735128) (lf 738667311078342668) (lf 16644735128) (lf 16644735128)) (node (lf 16980549845) (lf 8707691942095406694412) (lf 16980549845) (lf 16980549845))) (node (node (lf 221199) (lf 1597456) (lf 9003056064037875679324) (lf 221199)) (node (lf 70922862534705) (lf 9150404801462079504412) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695200) (lf 860280998456541222) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 909834886801080340) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2885902347) (lf 3244301) (lf 6936777503711955402790) (lf 2885902347)) (node (lf 10994736881380318601250) (lf 16643981379) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644900102929432590) (lf 136353669906516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 936852082962071612) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944596496403) (lf 3277117) (lf 1044949469739221040) (lf 15944596496403)) (node (lf 12416491669) (lf 119859854442586) (lf 12416491669) (lf 12416491669)) (node (lf 1744981) (lf 981902372551442508) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 1062964968028889170) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14698127515) (lf 3211625) (lf 8560280145480326545468) (lf 14698127515)) (node (lf 67623924949035) (lf 9150287705672744402968) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 1062926485121916940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 8560199054298754662412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564823) (lf 10201096216) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 9298113862040845713436) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1044940128051331110) (lf 1990887) (lf 1990887)) (node (lf 141304224653501) (lf 8117513229723985657876) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 155653) (lf 139104127525053) (lf 8707908119275567382548) (lf 155653)) (node (lf 1318945) (lf 878304192119652376) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1116978477548699676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 1099000915765919782) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3457297) (lf 7674674288259443916838) (lf 13624254603)) (node (lf 837765199679471754) (lf 878304193596047406) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858267791) (lf 14630518874) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 108864806051910) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981044251920580612) (lf 3440961) (lf 1099008059235991600) (lf 10182981044251920580612)) (node (lf 16443220117) (lf 131954482479200) (lf 16443220117) (lf 16443220117)) (node (lf 1531287651155091538) (lf 1117012562409111628) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1990771) (lf 1044956066809110620) (lf 1990771) (lf 1990771))) (node (node (lf 14698373275) (lf 3244397) (lf 909835989533933638) (lf 14698373275)) (node (lf 103916399648939) (lf 105563317338136) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 1004396185324437524) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440295481) (lf 9002947933666353479692) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597579) (lf 2105595) (lf 9002812838871671652388) (lf 1597579)) (node (lf 303139) (lf 107212853313564) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 12214435894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 13154902064) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474236461060) (lf 3473695) (lf 882803394908405802) (lf 9887797112474236461060)) (node (lf 91277957943849737030778894) (lf 1116999922186387510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465169) (lf 7084387493895012302902) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399416036) (lf 127556503724136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 8117504239017405317170) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 85767007469584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416725) (lf 981902372954128470) (lf 16443416725) (lf 16443416725)) (node (lf 16309182643) (lf 7674512144379207122956) (lf 16309182643) (lf 16309182643))) (node (node (lf 86322065875085) (lf 3375481) (lf 1044950575425060946) (lf 86322065875085)) (node (lf 68723570860061) (lf 954846689524023320) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1004418175557320724) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114361) (lf 107762072027156) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 13221666949) (lf 8658067577) (lf 909834887874822180) (lf 13221666949)) (node (lf 1368103) (lf 13087719478) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 138550948364346) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 134155384815664) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892968591) (lf 3309867) (lf 107764085309488) (lf 13892968591)) (node (lf 1369155863667154960) (lf 113260637044812) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1712334) (lf 8855301948771138011194) (lf 1712334) (lf 1712334)) (node (lf 16040911055) (lf 1062958370959122502) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642887) (lf 3359063) (lf 1062957276547874872) (lf 14429642887)) (node (lf 1405189058732695606) (lf 864791188308672528) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 135804116164807) (lf 105015306608690) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 846753699786522636) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6936696433977169445004) (lf 3383707) (lf 9003056054142271029322) (lf 6936696433977169445004)) (node (lf 532543) (lf 116558702215196) (lf 532543) (lf 532543)) (node (lf 138553297895580) (lf 891802892548751396) (lf 138553297895580) (lf 138553297895580)) (node (lf 16846250203) (lf 8560117993903508357140) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13355901063) (lf 1157563659344281792) (lf 8707800041680603316260) (lf 13355901063)) (node (lf 1515687) (lf 14362894422) (lf 1515687) (lf 1515687)) (node (lf 59928820162573) (lf 16643981388) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664621465828) (lf 1004411580903374904) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570453523) (lf 3424567) (lf 111063828348976) (lf 5570453523)) (node (lf 12416606357) (lf 1135020368882270286) (lf 12416606357) (lf 12416606357)) (node (lf 118211795902611) (lf 1135012667535917120) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991998988336) (lf 990906280049344592) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12416393365) (lf 3473761) (lf 9003074058645175894072) (lf 12416393365)) (node (lf 2039993) (lf 117654187327504) (lf 2039993) (lf 2039993)) (node (lf 104576584825608357357895706) (lf 107761535541260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147447) (lf 8560136003903971360780) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572614215221262) (lf 113262784528400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 9150449837458353291292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1004403883113906214) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 1062957274131955732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513899808129212) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 107212584878104) (lf 6509830173) (lf 6509830173)) (node (lf 6912860231) (lf 105564793733166) (lf 6912860231) (lf 6912860231)) (node (lf 1876069) (lf 107763548807210) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3277077) (lf 1044942876830400550) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 1116999921649516590) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532684431) (lf 16643981408) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930661) (lf 111063828521034) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268876947) (lf 3162439) (lf 9002857882564526833714) (lf 10268876947)) (node (lf 1098981675520901268) (lf 138551552344160) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16443416787) (lf 138546787385420) (lf 16443416787) (lf 16443416787)) (node (lf 7986896947) (lf 1098999263142862940) (lf 7986896947) (lf 7986896947))) (node (node (lf 33537051025429) (lf 3441009) (lf 936859786321461322) (lf 33537051025429)) (node (lf 138001394393259) (lf 117657945423896) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 1004403881905946644) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872528070710259515496) (lf 8707854071681992327180) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1089541) (lf 2105535) (lf 7674674287159932289060) (lf 1089541)) (node (lf 1351843) (lf 89620667432988) (lf 1351843) (lf 1351843)) (node (lf 180326886932550) (lf 12214599734) (lf 180326886932550) (lf 180326886932550)) (node (lf 15369543845) (lf 111063492804656) (lf 15369543845) (lf 15369543845))) (node (node (lf 10470137994) (lf 3195173) (lf 882806693443338282) (lf 10470137994)) (node (lf 131403384938639) (lf 981891933633462330) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 7822284278442500816950) (lf 6510223437) (lf 6510223437)) (node (lf 138554573168868) (lf 129755526299743) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3691192343) (lf 3440975) (lf 9003001997752602951730) (lf 3691192343)) (node (lf 135801968418983) (lf 12214255632) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 1080983764853325914) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867109) (lf 6789140486433576091660) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 121506572230797) (lf 3473785) (lf 1098999268511744092) (lf 121506572230797)) (node (lf 1423205656064114716) (lf 9150539907251877609496) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 105181121531399715726983196) (lf 1044957719029415956) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056315) (lf 1062930883168043028) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 8658034801) (lf 1044942876696182820) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 12886237248) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 981897982089117834) (lf 117660629778496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870068535266164902) (lf 1004411580500721714) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 3457327) (lf 107764488011824) (lf 44533509398541)) (node (lf 11289920815357025861650) (lf 10939531340) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1966289) (lf 981886979791339578) (lf 1966289) (lf 1966289)) (node (lf 1974385) (lf 936859779543466058) (lf 1974385) (lf 1974385))) (node (node (lf 1261025489527685140) (lf 3539287) (lf 8707773031077955321912) (lf 1261025489527685140)) (node (lf 1515703) (lf 1135009369000722448) (lf 1515703) (lf 1515703)) (node (lf 16711868569) (lf 122608834625599) (lf 16711868569) (lf 16711868569)) (node (lf 139104933028053) (lf 9002812825677532119052) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414155484147122316) (lf 3506559) (lf 9002956978249003581520) (lf 8117414155484147122316)) (node (lf 1581247) (lf 131951865233436) (lf 1581247) (lf 1581247)) (node (lf 778327) (lf 945846088077295652) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 7453331363877431509012) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10201645188) (lf 3219847) (lf 8707908128071660404772) (lf 10201645188)) (node (lf 15637880997) (lf 1597536) (lf 15637880997) (lf 15637880997)) (node (lf 100344827939109294114947084) (lf 119860592590926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742795) (lf 1044936275599810616) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013723795) (lf 3277113) (lf 127556503011376) (lf 12013723795)) (node (lf 16443220147) (lf 981902379597906006) (lf 16443220147) (lf 16443220147)) (node (lf 120410953375891) (lf 1080977167783411788) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107217) (lf 1044957723055947856) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959660571) (lf 3162467) (lf 945863686504464444) (lf 3959660571)) (node (lf 136902151184537) (lf 138546787385360) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733373595) (lf 936825694683004940) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 936856484028481548) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564833) (lf 131952334995472) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 981870486714155036) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 122608701194278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067180253) (lf 8560199058696801173524) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1335429) (lf 1056879) (lf 828752495148138532) (lf 1335429)) (node (lf 4362346513) (lf 1116999920173121560) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 117659421818926) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 1004417077522071594) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3424537) (lf 8117504232420335550502) (lf 15944059559947)) (node (lf 61026184060967) (lf 878307492667850806) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 138555109113976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 114362363404368) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321931657349) (lf 3375433) (lf 945863685833375794) (lf 86321931657349)) (node (lf 1499191) (lf 10200743952) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 1080977167783559246) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577896691) (lf 1099005860212703327) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 3539313) (lf 1062960575888064586) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 136349643374616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767885) (lf 107762072412180) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872528070710259417144) (lf 7674584206371291693076) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1155205) (lf 2056383) (lf 9002839860469435924516) (lf 1155205)) (node (lf 1351717) (lf 1135014318951071772) (lf 1351717) (lf 1351717)) (node (lf 58829174317131) (lf 105565599039546) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274567) (lf 122609640030256) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973575) (lf 3326245) (lf 1044942877098836010) (lf 1140973575)) (node (lf 1071961176664227982) (lf 1116999922454822970) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 954863183003811894) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927727) (lf 134155385471092) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838921751) (lf 3293521) (lf 7453331383668640809016) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 13825064976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 9298276025712291807322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936103172250681444) (lf 7748371178268217606156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 121506840682645) (lf 3219847) (lf 7674755370644922777670) (lf 121506840682645)) (node (lf 16980091067) (lf 1116976278525444120) (lf 16980091067) (lf 16980091067)) (node (lf 121510733455517) (lf 1098959680724262932) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255332443) (lf 9002812830075578630164) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 9666409167489918418951) (lf 8657969217) (lf 8707755005684329529380) (lf 9666409167489918418951)) (node (lf 11745419399) (lf 1335372) (lf 11745419399) (lf 11745419399)) (node (lf 51132727140427) (lf 136352327729216) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282196226605860044900) (lf 1062972119552196658) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10035389090458612408334) (lf 3244337) (lf 107764756480048) (lf 10035389090458612408334)) (node (lf 12550824083) (lf 138546787221539) (lf 12550824083) (lf 12550824083)) (node (lf 50033618214931) (lf 954868679756578880) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695729) (lf 990902975072010314) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261038684137005076) (lf 3244381) (lf 8560226100085774745656) (lf 1261038684137005076)) (node (lf 106115288719513) (lf 113254932774928) (lf 106115288719513) (lf 106115288719513)) (node (lf 136353804877976) (lf 127556167467103) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712114389) (lf 7674674273965792755724) (lf 16712114389) (lf 16712114389))) (node (node (lf 270351) (lf 107214597963811) (lf 9003056057440805912656) (lf 270351)) (node (lf 1581121) (lf 7084369465202851627036) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 1044925280483532836) (lf 1827023) (lf 1827023)) (node (lf 70926889492541) (lf 8560136008302017871892) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2885787659) (lf 3326211) (lf 846767993437683750) (lf 2885787659)) (node (lf 1400875) (lf 16107724912) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 138552290541646) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 122608701374524) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 3506491) (lf 990902974870536240) (lf 14161436819)) (node (lf 12685090981) (lf 1135024766928781398) (lf 12685090981) (lf 12685090981)) (node (lf 8929188018558074372242) (lf 1080980466318344268) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 1004423677276291154) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537361555) (lf 3309923) (lf 1098986073835339836) (lf 10537361555)) (node (lf 67624059232307) (lf 702645109854011416) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675210) (lf 1004423672578670604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880247) (lf 1062957273595084812) (lf 16577880247) (lf 16577880247))) (node (node (lf 1564827) (lf 878287699444989976) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 1134992876326453276) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 945847187588923430) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 8560226080294565445652) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1335431) (lf 974959) (lf 1098968476816900132) (lf 1335431)) (node (lf 12953329821) (lf 878297595318222876) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 136351119769646) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443580645) (lf 105015708942384) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3490077) (lf 846770192460939306) (lf 9887580933094851559428)) (node (lf 91276186993368266130636814) (lf 981891933365026870) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412365) (lf 9150449847353957941294) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788193594314358860) (lf 122609640964178) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14295441557) (lf 3162443) (lf 8117459203021131530290) (lf 14295441557)) (node (lf 31339772698647) (lf 1116976278524854288) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482325) (lf 9150566961834990714964) (lf 16443482325) (lf 16443482325)) (node (lf 16577880275) (lf 666609713886167052) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127537679366701088780) (lf 3277173) (lf 1044949475913433168) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 7084387477402337886232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555702301) (lf 1004413777510744084) (lf 53332555702301) (lf 53332555702301)) (node (lf 16712130793) (lf 9002758786880050085908) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 10000375941) (lf 1958111) (lf 8560136017098110894116) (lf 10000375941)) (node (lf 1315106069256880132) (lf 13087653934) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99739700883462732043010058) (lf 119859250413626) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577798375) (lf 129755190755376) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3309863) (lf 8707800044979138199594) (lf 11745222795)) (node (lf 62125695688721) (lf 963875884313002048) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583965201) (lf 1116992771199860790) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429659287) (lf 3277139) (lf 936856486981271608) (lf 14429659287)) (node (lf 35737953558553) (lf 786448) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134423) (lf 105012756471820) (lf 14430134423) (lf 14430134423)) (node (lf 13724936103172250566740) (lf 882796795825274892) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 103914386137229) (lf 3441021) (lf 8560280150977884684358) (lf 103914386137229)) (node (lf 139101174472861) (lf 102265050841116) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510666338460) (lf 105014366699556) (lf 121510666338460) (lf 121510666338460)) (node (lf 16980599003) (lf 7453313349478921994260) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1630343) (lf 17249050817) (lf 9002920925262728740900) (lf 1630343)) (node (lf 8486322024707295297670) (lf 13826023502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 14362001484) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803301) (lf 860290895269298232) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812111379) (lf 3277107) (lf 990895278289027120) (lf 1812111379)) (node (lf 133603213598867) (lf 113262784675918) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020455122562727954) (lf 9150539929242110165056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 1062972121162809418) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 3318163) (lf 8707809059874974351416) (lf 10805780629)) (node (lf 1581241) (lf 131948912148496) (lf 1581241) (lf 1581241)) (node (lf 1794139) (lf 860278797688422412) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 9002839847275296391180) (lf 16443547861) (lf 16443547861))) (node (node (lf 778267) (lf 107214597963792) (lf 9003074078436385194076) (lf 778267)) (node (lf 96718788228421268288241696) (lf 837755299040804892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095471648) (lf 105014500917286) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68726792364093) (lf 936856484565352468) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 5033517067) (lf 3260685) (lf 882803394639970342) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 16644595832) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300615) (lf 138552693194836) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 1004418178241675324) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944596496389) (lf 3309885) (lf 1062963868517138480) (lf 15944596496389)) (node (lf 16443187365) (lf 1117012567442522202) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045651) (lf 117654187327564) (lf 64327672045651) (lf 64327672045651)) (node (lf 1085498367919587536) (lf 1062972121699680338) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12550627475) (lf 3260777) (lf 8707854098070271393852) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 9297861658262689251352) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1062972117002059788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9150697582724241866934) (lf 7748569336651822268428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826967) (lf 13087473688) (lf 1826967) (lf 1826967)) (node (lf 125908377182341) (lf 8043744272225569259548) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 1044926379995160614) (lf 1892547) (lf 1892547)) (node (lf 141304224522429) (lf 9002956945263654748180) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 548869) (lf 9445872513900345131228) (lf 9003056024455457079316) (lf 548869)) (node (lf 2214830105) (lf 864780748853870616) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 1134992876326617116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 105014769352746) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3490065) (lf 891820489499525158) (lf 11476787339)) (node (lf 1053944579064422562) (lf 107214061273134) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717255) (lf 131956025983066) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 108864805265478) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046450943836164) (lf 3506497) (lf 882806693980209202) (lf 10182981046450943836164)) (node (lf 16443023509) (lf 136350381572192) (lf 16443023509) (lf 16443023509)) (node (lf 1531287651155091476) (lf 1135026961187029068) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 7852679251) (lf 1044957723861254236) (lf 7852679251) (lf 7852679251))) (node (node (lf 8043618171440365453450) (lf 3260781) (lf 936857587298205766) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 10201169944) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 105013292957716) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621122665) (lf 8707809035685718540300) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1335443) (lf 2105591) (lf 6936804524210208047140) (lf 1335443)) (node (lf 319523) (lf 927848736091652124) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 113261912113206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 13154115632) (lf 15906676901) (lf 15906676901))) (node (node (lf 85771370446980) (lf 3490079) (lf 8117369126630537445418) (lf 85771370446980)) (node (lf 96218744414351) (lf 1135014320695902262) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 7822257256844736544822) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051044) (lf 127556503011423) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1237015) (lf 3391821) (lf 9002947954557074407474) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 85768349646864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 1080981565830070358) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 7748299120674179547148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386186389) (lf 3408249) (lf 1098993770953605202) (lf 103914386186389)) (node (lf 68723839311901) (lf 981868287690899480) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718491165) (lf 990873288258060308) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018089) (lf 936830091722620948) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 13221798021) (lf 8658067569) (lf 936856485639094308) (lf 13221798021)) (node (lf 30239724199943) (lf 12483584058) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 12885524544) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 107764958773298) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837190347636870) (lf 3326251) (lf 936846584397054000) (lf 927837190347636870)) (node (lf 1466419) (lf 113262784528460) (lf 1466419) (lf 1466419)) (node (lf 16107839694) (lf 927843784262795322) (lf 16107839694) (lf 16107839694)) (node (lf 16040911023) (lf 1062972120894373958) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429905047) (lf 3408215) (lf 1098986073566904376) (lf 14429905047)) (node (lf 1405189058262908952) (lf 100062001020944) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9076798001593970114710) (lf 105015709261880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 107761535156236) (lf 16980549875) (lf 16980549875))) (node (node (lf 8117288054694580748428) (lf 3408255) (lf 8117513262709334491216) (lf 8117288054694580748428)) (node (lf 516155) (lf 117658213859356) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 1004411579561197604) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8707691946493453205524) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 9002947946860493013028) (lf 13356032135)) (node (lf 15637880999) (lf 14631067738) (lf 15637880999) (lf 15637880999)) (node (lf 59929625468941) (lf 16912449612) (lf 59929625468941) (lf 59929625468941)) (node (lf 1925227) (lf 936853738202202168) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3506487) (lf 114362363281456) (lf 10403094675)) (node (lf 16443187379) (lf 116559172075604) (lf 16443187379) (lf 16443187379)) (node (lf 133605361361107) (lf 9298276011418640646208) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991730552880) (lf 990906273606893648) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1319065) (lf 3490145) (lf 891820490975920188) (lf 1319065)) (node (lf 16711622809) (lf 119853210615824) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 122608700981260) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986798647) (lf 8707709956493916209164) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319067) (lf 117660831105040) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 927827290380402716) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876647) (lf 860290894061338662) (lf 876647) (lf 876647)) (node (lf 139105067245805) (lf 1098986071150985236) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 8707610890496253411364) (lf 1106053)) (node (lf 2214797329) (lf 981891931351760920) (lf 2214797329) (lf 2214797329)) (node (lf 5302181895) (lf 11677564974) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 122608701227050) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3293461) (lf 1062957275339915302) (lf 13624500363)) (node (lf 1433647) (lf 1135014320159031342) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 16912449632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 122609104093258) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537312403) (lf 3211591) (lf 891820490304831538) (lf 10537312403)) (node (lf 1098979476094877844) (lf 1117024662070427760) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14295916693) (lf 1135039055815114828) (lf 14295916693) (lf 14295916693)) (node (lf 8255332435) (lf 1099000919389798492) (lf 8255332435) (lf 8255332435))) (node (node (lf 18143888187405) (lf 3457393) (lf 945866985576218698) (lf 18143888187405)) (node (lf 102816351084699) (lf 119856968712216) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 846758098034458644) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955258445950943288) (lf 6789140490831622602772) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409392645) (lf 2056439) (lf 8117396144929766834212) (lf 1409392645)) (node (lf 1368227) (lf 107212853477404) (lf 1368227) (lf 1368227)) (node (lf 22012559440) (lf 131953610063926) (lf 22012559440) (lf 22012559440)) (node (lf 9003074085041038983332) (lf 114362027737136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 85771370446980) (lf 3227941) (lf 7674674290458467172394) (lf 85771370446980)) (node (lf 855780147877691534) (lf 102265520914490) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965261) (lf 864791190456238134) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 129757338959980) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 3457359) (lf 9003056040948131495986) (lf 5838675991)) (node (lf 135801968418967) (lf 12482723856) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1117012562409160794) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 6936714439023520940044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121508719730843) (lf 3506553) (lf 1062977068562481256) (lf 121508719730843)) (node (lf 1423205656265465884) (lf 963853889584152600) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 105181121531399715726917660) (lf 1062930883168428052) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389615723) (lf 1098959680723877908) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2617434119) (lf 8658034785) (lf 1062957275205697572) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 12885450816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576127045770) (lf 119859653066816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1908841) (lf 936846585403932722) (lf 1908841) (lf 1908841))) (node (node (lf 10035389081661512728588) (lf 3506479) (lf 936849882931986480) (lf 10035389081661512728588)) (node (lf 12550856883) (lf 13087014988) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 9298140900131284402234) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 1004417079669555274) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330428900450345598996) (lf 3359067) (lf 9002920936257845018680) (lf 10330428900450345598996)) (node (lf 12416639129) (lf 105559559241744) (lf 12416639129) (lf 12416639129)) (node (lf 16711852185) (lf 115461539487826) (lf 16711852185) (lf 16711852185)) (node (lf 16980582645) (lf 6936804511016068513804) (lf 16980582645) (lf 16980582645))) (node (node (lf 8117414157133615890572) (lf 3539327) (lf 8560280156475442823248) (lf 8117414157133615890572)) (node (lf 1564859) (lf 136349911810076) (lf 1564859) (lf 1564859)) (node (lf 778319) (lf 990882084351082532) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 7674692292762348781588) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1138699) (lf 3260675) (lf 9003056033251550101540) (lf 1138699)) (node (lf 1908901) (lf 16107044899) (lf 1908901) (lf 1908901)) (node (lf 1695823) (lf 13825212494) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 1062972119954849848) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161207443) (lf 3326265) (lf 129755526299696) (lf 14161207443)) (node (lf 12013838485) (lf 117660831187030) (lf 12013838485) (lf 12013838485)) (node (lf 133605361344659) (lf 1135020364117164108) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507192074449) (lf 1062963868517261392) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6107144219) (lf 3195235) (lf 990899682778251324) (lf 6107144219)) (node (lf 16711622809) (lf 85772107743256) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855819) (lf 1004417075508805644) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130775) (lf 945863683283238924) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826977) (lf 131954482479120) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 85768350040092) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1004411579695415334) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 9002920916466635718676) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1597573) (lf 1056863) (lf 107763145768996) (lf 1597573)) (node (lf 6509830161) (lf 1135014318682636312) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883271) (lf 119858445107246) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693605) (lf 1004423674591936554) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 3490073) (lf 8560226090190170095654) (lf 15944059559941)) (node (lf 25841409253391) (lf 107214598144054) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 9150404811357684154414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144652) (lf 122609506746448) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10537345173) (lf 3424585) (lf 990899682107162674) (lf 10537345173)) (node (lf 31339772796967) (lf 819738698689216528) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 9298276019115222040654) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 1099005867393450088) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129237020685) (lf 3178869) (lf 1098989372907094090) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 138548666662936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 122608701046804) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710125199416) (lf 8707601874500905631764) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1220741) (lf 2023663) (lf 882808892063973412) (lf 1220741)) (node (lf 160531180961796) (lf 11677319203) (lf 160531180961796) (lf 160531180961796)) (node (lf 58829979623499) (lf 12482871354) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274535) (lf 120959097602096) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3162407) (lf 7674737340853250474026) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1135014320964337722) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 9150539923744552026166) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893331) (lf 3162451) (lf 8117414170323392626744) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 14227767312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 1135039055815114848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681428) (lf 8560027917512914272268) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 103914654638221) (lf 3375485) (lf 8117504250012521594950) (lf 103914654638221)) (node (lf 139100906021021) (lf 1134990677303361560) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 1099000914557960212) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 6936804515414115024916) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1171591) (lf 8657838145) (lf 7674755351953225105444) (lf 1171591)) (node (lf 15503581351) (lf 622659) (lf 15503581351) (lf 15503581351)) (node (lf 59928820162635) (lf 138551351017536) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 1098976173398417458) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10035389090458612408332) (lf 3162419) (lf 891816085010481200) (lf 10035389090458612408332)) (node (lf 16308986035) (lf 138551552344140) (lf 16308986035) (lf 16308986035)) (node (lf 102158438020456222141603906) (lf 981890277923455040) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926084186161) (lf 1004423676739420234) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893333) (lf 3277149) (lf 8707800052675719594040) (lf 10268893333)) (node (lf 12416639129) (lf 116553870311440) (lf 12416639129) (lf 12416639129)) (node (lf 136353804877976) (lf 666609717040283660) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104664461525) (lf 7748461250260765179916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 778273) (lf 107212584452112) (lf 9003074071839315427408) (lf 778273)) (node (lf 35738222010417) (lf 819740899189112860) (lf 35738222010417) (lf 35738222010417)) (node (lf 12987084341976450695248) (lf 1062939679261450276) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68727329366109) (lf 8707709960891962720276) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 5033271307) (lf 3350935) (lf 107763279986726) (lf 5033271307)) (node (lf 58827831894059) (lf 16643981347) (lf 58827831894059) (lf 58827831894059)) (node (lf 43435743043599) (lf 14227865684) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 1004411581171810364) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 3522875) (lf 945870276460675120) (lf 7748434236364146507923)) (node (lf 12685090965) (lf 119853210615843) (lf 12685090965) (lf 12685090965)) (node (lf 8929206032956583854226) (lf 1117009263874179148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419314385) (lf 1044950569250971730) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537361547) (lf 3342691) (lf 8117504244514963456060) (lf 10537361547)) (node (lf 67624059232299) (lf 8043483061248158040088) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191345281055680184474) (lf 1044912086343999500) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781975) (lf 1098986070614114316) (lf 16577781975) (lf 16577781975))) (node (node (lf 1826971) (lf 10200834072) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 8043708243428550230044) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1004418176765280294) (lf 1876131) (lf 1876131)) (node (lf 141304224719037) (lf 8707800032884510294036) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1597575) (lf 974943) (lf 882803394505752612) (lf 1597575)) (node (lf 12953329817) (lf 878301993364799516) (lf 12953329817) (lf 12953329817)) (node (lf 1035945575865442498) (lf 138550143057966) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 101161445556272) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797105876965343236) (lf 3359007) (lf 107763548422186) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 100066497658934) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523155985) (lf 9298023799943902789678) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 120959433957468) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537312389) (lf 3195211) (lf 9002902918560800620594) (lf 10537312389)) (node (lf 30239992635415) (lf 10469212176) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803989) (lf 1080980466318442580) (lf 14832803989) (lf 14832803989)) (node (lf 16577880243) (lf 6789068428839538032652) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736280084) (lf 3309941) (lf 1062963874422947920) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 864774696439644184) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 936830092729516052) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018101) (lf 9002776801278559600660) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 11074117765) (lf 1958079) (lf 8707709969688055742500) (lf 11074117765)) (node (lf 1315106069256880132) (lf 12214255651) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 12483035194) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 129749620613168) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706443) (lf 3162411) (lf 8560280135584721895466) (lf 13892706443)) (node (lf 62126769446929) (lf 105564055797824) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 1135007169977778230) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 990900776048754758) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159251) (lf 3293523) (lf 945863686236028984) (lf 12282159251)) (node (lf 66524816023607) (lf 16107044880) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577650887) (lf 122606687084582) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028083) (lf 7674593209172499939340) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506572181645) (lf 3506557) (lf 8707800062571324244042) (lf 121506572181645)) (node (lf 16980091037) (lf 105563585773596) (lf 16980091037) (lf 16980091037)) (node (lf 1135028616763703452) (lf 107764958658596) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980598971) (lf 7674674278363839266836) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208351879) (lf 17249018097) (lf 7748569349845961801764) (lf 11208351879)) (node (lf 12416508069) (lf 14228414548) (lf 12416508069) (lf 12416508069)) (node (lf 59928551710733) (lf 14630469708) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145189) (lf 107764958822456) (lf 16175145189) (lf 16175145189))) (node (node (lf 3422724115) (lf 3309875) (lf 1044938474622779440) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1080977171206242382) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222074355730) (lf 963875879816708160) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 1098989367538212938) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10805780629) (lf 3375457) (lf 8707854095871248138296) (lf 10805780629)) (node (lf 12953526425) (lf 138546787221520) (lf 12953526425) (lf 12953526425)) (node (lf 51133398278219) (lf 1004393985764278284) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040563618513108) (lf 882808890453360652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 188431) (lf 10939367440) (lf 188431) (lf 188431)) (node (lf 96718788228421268288176160) (lf 9297996768450533867548) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 12987084341976450596896) (lf 860285396503117862) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 114852675792889672658419804) (lf 945863683820109844) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9597722763) (lf 3293453) (lf 9002812839971183280166) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 16912769148) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967755) (lf 14362083414) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 1004423675799896124) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 3350935) (lf 1098992666072973360) (lf 46731190542357)) (node (lf 16443187349) (lf 1135026965952036954) (lf 16443187349) (lf 16443187349)) (node (lf 51132995624981) (lf 1135024762163740748) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837136) (lf 1098993770618060882) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14698111123) (lf 3309929) (lf 9003002003250161090620) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 95667712540696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1098955282677751820) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8117504218126684389388) (lf 2039929) (lf 2039929))) (node (node (lf 1564815) (lf 878297595049787416) (lf 1564815) (lf 1564815)) (node (lf 125358554259650) (lf 963856088607408156) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892515) (lf 1062954526560845862) (lf 1892515) (lf 1892515)) (node (lf 139104664527069) (lf 8560280123490093989908) (lf 139104664527069) (lf 139104664527069)))))))
set_option maxRecDepth 524288 in
private def p37851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1252199c3d106650cde1e8833686730f4419c44f187f613c21cec3cf07390e5e1e78396872b0f3c1ca425d845e0972145c231051547d604391f489f30fec27c44f387f613ca212c3f70849151e2e9854686630f44198433587a20cd216fc23305bd0a36118828c88470fdc211441f87ee107a210c3f70841113e1fc844e88a30fe422844f787f613da1f2c3cd07c90f9e1e683e687c70f341f1457d8ba215f22bcc5d10af115de2e885768af717442bd51f187f247c2213c3f7084d43761ad90dca59b0fec96652b984624ae2950c21d254149261e89248a61b01049034405808a1012985c14f2613258c44ac9ab1129228645081e491cb26ac47253078d7e1bea845d08b21214c1610e83e8a607087c1f45301911e267a324c6490c821eaa203c625080d4bfe34f86a10c154bf60c19222884f019c3258426a5f708cc3df87b905bd4be606080bd005543761e8877102760cd27d4c5c910ae176a7a5cfa921ba06547a552f790ae166407f92dd250e4bc2979c3a125e54bd63de85b7101513d61fd84f4a117422c2808f9aa5e7166496c52f184160e84977c16d033d468e28091a2a5db213c2e692eb09a2253c4a889c51376257c4a385db03a614d296cc21925b14bae0b887b709a2158a974c7bf072d177e2e485dea5cf174c2a852e58d761ae430552e387a204ec19852e18f1a4b7e4b189a9935626a296ec5c9041a16642ed44f58e4a13d296ad2d5179d13d607a84f4a5b74b6c602859517e54b6e2cc85a31a154b662e488570bb649c41ef52d787f21a1430552d598aa0e846214399879e0e62463c8ff118d4b4e07584f6a5a3174c2aa52cf85be00ac140818107354b362e885d309e14b2e324864510810b2e11582caa5930fec07584f4a58f1efc1cc526990b649a2962c85d07cd4b0e1fd84f4a5830fdc31f8422a57f0f3410f83bb07cd4af605b82a287370f3c1cd52bb879e1efc1cd52b98d0a023c14542b587a60ad295bc3cd043a0f8a13cc22900ea09e295ac2b125671b1c361860aa5633dc47ba845b1ed54abe23184592321343e6818d0f0b0a3422956c45d23554aae114807d04fd4aa607080330a0248f449ed2370209223e4ae888e847b089449e898b116208f2448c8ff11214a9e2f885f30f954a9625f8217254702dc442c9651322221406a42a18d660f2c15e80b705414a861de885d07d14a7e42583dca53b172442984bf0bb91a6e30a87d90d354a6e30b92998cde08a403a823f04fa22fc4555297a02e1b648235295a50a2164420529387ee17542e98426a52301f413e48d79366235a947cc610d1e323a946c0f509f10c961e48324a4df0f14937528b810a1132944c5d30d5a00ac0ba820291932714464528792c2226e4dd889aa50b1eec3dc860aa5072f04058c58718bd02b6056801101614a06042844ea4fb467c93e918c87d70f341f5527f82de159293ec45f1ed9124e2ea80c5092549ee0428450a4f31f042738578a4ef467c2338f6ca4eb186c33c86a6a4e7172410c926f0bba49c6483896792d2259a937c21907c149b63db817106fd49ae1e787c724d31ae442044038ba20f3c3e48840839f011420141cd839a079c0e752578bda495c34d52678d7e1bfa932c7bf1081498e0e180aea4c3216c403525f930a22ba92ec7d708ce1a6a92dc8050d5149662fa85ef0845495e4c189b312d949563eb85030e7508fe1128031047d494e33786968363029c0d281b10405494645b8982930b268c4c2524f836e029a926c7d90e75492e0c48124a4931dec0a38334a48f1b342635245804a004420152438c0e17cc20352418de21bac420523f8a020384083523d8c3208fa91dc20d03ca176c44f89c512bd48e61f9870701c2137291bc8b1111b262c4465235825e1d8c919c15324631e54917c89712d226ba916c6bd0dfd48ae0f581e9056a20dc19b52298d7e0ad2913c3c9025a1d941938795244b238c4e289a4a4471ef42bc52218106029a90fc665243b1e74381c7a710811a761fc921c8d331a742f186988dfb1bf44148702a43b1a14047844ea4370c0c1748fb4a4331f1c1cb521791ae26cc4cb44938d92124a908c3d30d920ad2159c3d3056520462ea86c9092d203e40788251021001e0038003242124762ea8492921b26cc48e486990d22432494c991125110161fa8404917f26cc45f497b88b643aa477c13d040521de43b88ee90e321c449e486d90da25ea46ec87111b9243e436890ea42b0fd42918400a4270fd43168402a42319b421f520f9242268c49d48b9917226d446c520d8d36482e48e89b3130548264da88b8880b18a4202520787ea187c20144058a561012157c3d3055d481645c89b51181480e291920187ea101279bd2011e62187c79b48b7936622da46dc3f50805230e46d89a311854806310862d1ee547fe4b291fd93222212356c141028a00aa354c6ad0be21aa28fdc143027e00aa09cc139026e00aa1f4c3cd07d147e63de817b0af147de05b82b901a90f7e1e283dea3eb08bc1538284a2c71b7436c9162a3e7450422e913aa3e305dc0bd8450a3df20ac41483f707f2125a8f6d13b08be4512399c6110f121cca8f5c1eb03e6072a11dc225047547a6416882502f20e628f2d1e523cf12bc25c84a319d547965b08d0909762d725b0c4ad0962126c5b051e380be018c10151e18082101a8efc21907b9) (ReplayFast.packedGroup 6 0x25149e1c95f0bbd04ae09581290596237443753bf82da4efa9e0c17502ee00aa9dfc3a527294ef6284855aa77704b40a953b982f24aea9dbc5df26120552440c88113114ed63b98840a76710cc9d8c6b708f14ebe3e183990e3f1c7c42053ad843a218c1f453ab90da22b29d4c82905694e9e02e806ca74b43ac22e90e4a7471f1c1cd529f816e1acc94f53a1874e212c1ef539f84124e649cec3a50d694e6e05b82b901a54e662cf88490bb94a9615e92a4a72f20c41cd53958f660e029c9c67b050d4e4610c88570bbd23be2e988eea71b212c9c6538f90c61c029c6c3df27171f949c4c98b12054e1e48c8964a70b0454085802aa707094c19b81f924514e0648d8972a6ff252429b537d842e4dee2ef930902a54de60208400a6ef0abc15a86c305154dd60d09373913625842ec537181ae4dbe8ff85de8acb1edc2198564a6db0f74997d32f02a54dae8fd8336a6d302ec23d53678f9215f29b2c21f06d20faa9b1c57d0af613842e2536188161d9e3b481350a6d1ad63d9816d078e167c424820d0b92257c4b088f11136262c1c0837f033e06843f287e324aa01d4337870901be026434b8983117e235c453827d05961d9c35a896ea6bf04ec19a533d8d624cf216ec7c302fa0b741ce535d913622829adc13b066d4d6698f85dca6af18941ff535582f615ea9a9c64b08494d463d88564a69f086c08c81c6a6634cc437246e9830a1f242bd46e38dd22054371534da68a4d2e48389670bbd4d2642a83dea68f221c483534590ae0f7a9a1d28703414d0642b83df267f49c42ee533d817211e299dc03526730214057533783424a1c2ee53358d62102c23d499592122652999c1df02994cc699485dea65f225c483532d82b6080a995c16f0f6213442b1532992ce264a444c88901a94c9e35f82b2a64b1b2415942a38d6e0a8a991c61f07fd4c863d88562a63f1f9498ec98b12c14c6e48389671f514c6646388a4a5db02dc06a52eb90ea257a967c21d07d54af602b805904054ad643988a2a55b087c1f552a983ca25ca94fc0d30dca22264448994a5231af437c527f8172035293bc84924e7167c98a5269817a0aba92ec6bf056123de47b896aa4ab1f8c30a87e4a49f08cc96741b1807a06c291dc5c9247548f63b192eca4570f4c95a45db909e176a913c61524a9486e30c924ca3ef185492e51df878a49ca4e7c341244d273693b919a9397172c97549c988be4ab24e3c7bb24d127161e592bc93870f1494f49bb844a4aa24dcc673252126d62e5927e936707b491549ab806648f24d1c6190475264601a924e92d3184c11d495d8602486a164c22b059108de112823687c30f141f0427b845209ea13fc22904fd09f6114827c88870fc42214931842a47da2eec5c90bb90c9e1e4832684a3089c128424d844e0932127c227049d092e113824a85470f2c151429d87960a7221fc3f1087d0ca61e4832886470f24191437d878e0df2152c3cb05490a7e1e5829e8473089411c42cd84560b32485c3c523bd0f761e283dc89b70fcc26d441987de106226bc3f309ad137e1f984de89b30fcc26c45658b96159223cc5cf08f1226648588989213242c48448f7921623da474c90b11d1234648588d09113242c44441e592d2079244ec9691139246e4b48930910f25a444348ff92d2246a44bc969112d003647f800c916b23fc45a488191fe2202470c8ff11c121ce4ae887292b325744ac493592ba24d243fc95d10fd24fe4ae893e80ab264402a498f9322263a497c991125d24664c88918919b264446649439356250a4a4c9ab1291245e4d58916931726ec4dc495193762542493c9bb124d23ce4dd88f292df27144b74875938a21d24a7c9c5129d25164e289449257271449548f1938a23c2471c9c511c505ce4c58172933b262c4ce49579316255a47dc98b11f523b64c588ec92ab268c4aa49219346248246ac9a311a921ee4d1887a926726d449948eb936a23aa469c9b511a5229e4d988a690cf26cc4334937936624da411c9cb104525de4e7882292eb271c4114973939a208a4b8c9c9104525be4e188228bdb25cc2f6496d92e217b2454c96f0bd9229e4b685ec914b25dc2f648a392ea17b20f2c8a703c9227e45281e4913322a40f248799146079243ac89f03c905ce44c817280ab21e402a400d90ea0032439c873001921be437800c90d721ac006486790ce003298bc0450a5248021c1c3c707050dfe1e3837e87030f1c1c045638b96158a29ac5cd0a6914de2e6853688f7173c23d443d87e210f2220c3f1088110ee1f8843a89bb0fcc26e53158b92176a2ebc5c90bad17662e485d8880f0fd420352fd8ba24bf27d4c2191f514ba61e792e8a447174491152c5879a4b128f0c3f523c14b5e11892d6a58f0f3c96352d387f64b4a95fc35f257d4a7610b929ca4df215c93752ab8ce64aaa945c3f925154a36392928ca4f70fe493d53138c2e08fa92cc05d24b149b61e3926ca5030fe494052438082490a0e7c3f5039d49e62e89278a4530f4c91453118082236a901c61f240548661e79218a3f316dc8fc5215808a4852158c3d305610ade1e982b6892f175424b428584620a12144c23105110a1e1188286a61f0fe48f045758ba215d2200c3f508010ffe1fa83fe88a70fe4229444d87f21132225c3f9089512462ea8490891f175424744958baa)) (q (ReplayFast.packedGroup 6 0x534414f94cb1bba36e401994c31bf6184c11d88b3111e041c27d8dff1bd23574a598e03188e48fc6f9845f1be2159c2dd47359bfe37a46ae8ddd1b72530c6fd8613053e00cc11d88b1133a06240cb8df92966380ca54851b297252ec39a54b99aba062414f81971bf237a4a598e030a3652e4a618dfb1bba36e4309829f006608ec458899d29521ceca5dc7cd0b8952e66f48d5d053e065c6fc94b31c06529c6ee8db9298637ec3098033047622bc4c2872f0ca61a52a59c62929a9376e40083c0994b0624a5d4787879a0a7c07c81ed03ea0e7c3c381c51aba06545df47878f0e52e46ef47878f0e380ca618ddd12ef0b9c13948d18c5253323c3c39f1bba36e4a618dfb0c260a7c019823b11622674459888f01f20f3c1e6872929520c44a648df3247e140439d8781874a30d214fcddd1b72530c6fd86131a820f3c1e183d3079a3604a6b833b05ee0bfc1728de71c06377c1b18239116223eca6c87810f0e32941ba83731bb652e44bb8c0d050e35746ff94b30cce0a7c4684ca5879e0f441e68ca5173a0ea4a27812d040e239c44b814ea9b7146c20354d9a9ae0d941e68c54a9af530c6ee8272a9ab149c1ff54d383120f3c1e681990782379aa68c3bf177d533e38c875ea99b149c8f054a98e1252a46ef54cb81c2037c6f98ddf29930f3c1e894c781ea1c9416f54c58cf21a8aa61cde92983187ca4454bb8f9a0f02a54c3cf07a21c1438382df01ea37ca901c0452405529e33794a91bb5522e4c2869492ef0f3c1e68c35296a522a468cddd1b724c4c45789850c2e1a543ec94a71c050a7e359829f11a225daa5cc3cf079a30d4903948aa947307415c8b409bbb090c6ee93111bd1481e1e783d3294537766ae8ddd0602360401783031c060ba46ef826b1bc652e4a5d92071bf61844a5784fb1bd252fe02394bd8c5a4802a5dc3031c0609ac6f183cd18aa1e241378dfaa9733774181826b105a20ec13787aaa40f37a402392069bbb35741358de3079e07b40fa83d1079a379c6ee83071b0207140ca8bbb177a2efc19f83a325aa1d3c5e84ddd9aba379c1358de303da07d41e694b91b0207140ca8bbf07ae3772a5cce0304d6378c416883b04de37ec3d58789079e0f3496a94b9022e2e52a5cc3d1079a52de62a833d186152d61e783d3272552ce6fd8e031bce20d441f882d0df637fc40486d529631f6464954af8e12037ca5782cb11be235c4478997020a0d0c39c54af867e0cf408293010e7152b630794ab8daa1a5aa54c3cf07a6199c336828d011e37c243dc87b115d529e2028de8a94b13ec1ff54a381060a12a50c105246e25a2a4fc5e70ca9527631483fea93700cc0829499a46e08eaa4bc5392591525638980e509b5524e6f494918c5214841ff548f84761ce4a46c99d1161522e1b98ddaa91300ec46d54158d665052a43c3c70f6625baa42c8e31201520e118822f056152064319364a8ff217ca3ec6630df51c7e391871e8fcb1ecc3f242d985b203dc38c830ea8f700cc11b54798c524c42a3bc67b0d454ec605d93b0a8eb21c42f6540b904e20dc37d494b8ec604bc29b492f842e02e4a0585de902b02e44a58945125e257c23d881528cd51ce10f83e2a8e306143e48578a80f2124a03546f842612ec9db5347a68e0f82a36c16d0f660dfaa35c85728cd51a6104895f12ca21d48fe818b019d519e10b84bb0bbd51963b48135064d518e1d28c40a8c304bc3b18534a8bf05f4145545d916a2292a2dc2c70e520c42a2cc36110c20faa682c5851a09515e2ef944f11d323a44b55455a3f600ac1688334a8a70ec49bb528fa51e322a691c5930b1a348a9a1d343262951461a09442a89f0d040968765064d51362c2859f1791512e0a3854696fb16145be54498426054aa23c7630f215116096812f1855510e096943aa8834ac44e4919081df03cc0778202a50713842ac4c03a506166c2ce8583180550fe36a8c62a87b048c0e24bfb8b3616742ca8bfaa877213c9bdc21326f550e61ae83eaa86f0d7441483eaa86b003ca19c019015d50c60bc83b3038950be1e78179040550b60bc839aa7a30a2436093d0a8571b240628494a84f509c64853f7826a4fdaa14c0832849509e64684bf1681509633d8288a7730edc9dc534584324d1294fc209108e026494f54238132082425a939923fe034a9b7c21726de0352a10c035014d507e2e4812f25d6177aa0ec4c727ff1b249ff541b855e07e419c54198d060a2aa0bc4cd21f9505615e86e4a827054ca08c89711cd3016a088c050b4e342aa08c59f0b362fcaa07c03700d9503695e806ca81711e4a04c92f12c9501e98a931d0fc5501627c852ca6b321249ac5403a5f20ad2a00c3fb07f215da9ffc0c505694ff60bc81c8a7f713a407b53f983be03529fbc76906494fd624992b926494dfe9bf892ca7e705fc10153f1904a20a42bd93ef83e624729f6c35307d64fae413882927c14fa644a8878a7cf0f1c478887506fe049c1638334a7cb07cc2bd53e390da22a29efc25305620abc41b93dea7c3094c15a93df83f20cda992c0c526494f7643988c4a65f4cbc1f053db8082101a9d7c3cf275d4f6601b92bd00554f5e98e9314a7ab00ec20053d3912a24141f053d18d0a24729e7c0650a82191c212534184324d029e6c94912c54f2e07f819ca79325444b0529f8d1e4a7a9e3d361278b) (q (ReplayFast.packedGroup 6 0xf3408083a706c62e72a9ec3630ab5333e48489b097bf333c668858717bd01e616688e11149012e1d38c44801b089c03c804b001954ee2f886010ebd54e631f8d40aa1709342f482ca92ef25dca858dbeaa6f18042f987cd0d55548e433888aaa4306fc054550b85c6397c1748d631ce2481ca918e0aa9af22dc1274eff8f561e2496a4e99853e0f4c1e6952092ef532411a89770bca1834a6b86190c2e3a647588eab05da0bcc38d8e711b2600cc77f947b115622cc49b888f2a6e13ec27f8e9f0ffe542aa9bc4db020a041c297814903323a7c3d0851d0aad54d60a4806caa67008400980aaaa6301b4a97c019015554b60a481891be300d46f84eff81b23bfaa95c6010be6201435555298efe15624bbc9771d4a358ca948e24a49b1404383924caa530a7c1e883d3079a481c70582912a4f2cac6068c09057e306c3318c1d067e09c472f552586c62dfaa91c29f07a60f34712952185220f5c6064de79bce2682a75c2910581539e1e783d329cd486e0b181249d271e2439c4e8582d201b24bbc2391ac622ac45888af115a22fc45b899d11aa21b47428eab29d63aac14f86370c9e08d41228655243625dc7584e85806a0a7c31b951b1c163a1432a8e25053e18dc148824f05820934024833f00da0d8c72f4e85aa36382c14f8637044e1b3471286dd05223a4c12789b900a63a2c742847d098d547e705951d85223892a8dc3cf07a619eca73521ba9923a643c487071cbe0b841728e711b26140490d51f78cde47daa8cc55f0881545e01082deaa2b08e4a89d25f0d2d544636a8654aa1f016ca79550d857a1a5a1d7c33d16590a7e14f8269075d542e3d0875eaa13180414655078f42199277fc0e11dfd541628e855a9dff0f3c1e894c905be1c6c77f55038efe1ce2a80c07500ee382ca708e8aa9ff186c37986a6a9f71bcc26643af853e09841d753198ce64c6495554d986820d0c6114df3879e0f441e982871be60a121d7d4d9075e535e75286131b7d0ebea6c83af1d4921e647288789bf717e435143af853e53646df94d7075e08e414f8dfb29b23a1431a88ad10da53ec32a878904ca397aa7dc29f07a20f4c36694faa9db21b432a43af853e53646df94d71d62188c02d82651c4a397ca7687cd10021ffc7388e9f07ae08e445888fb075e0664a798d92a9db0f441e994eca9fb188c3af86010d4553ee02d825d29f317bca7bc5f90d4d53d607482dea9e700dc0b1806ca45f48bc0a754f18cf24a02a77c6230ffe1d7aa76c05b04ba53a62fc86aaa9af535c7528dbf1d5637ec742863504ca389472f86d50f1208e49d5d3ab0ca9498e01a808524c5535ea6b94e91d4953ae36a8e24a9d320fc41683cd1d623aac72382e705da397c73886fb1c4a0f5c36a8c52a9af535c75254e781060a32a72c00f0155538e03a809ea9af0f441e98dbf29ae3ac4755826500b6389472f825d0daa17bc2fc85fb047222ac45788ad11ae261443686550efe538c27d850d0a4a3a646c9871301ca00cca5083410595538e755875f0f9a538c34a866f1c15538e1e783d3050d535e1e883d30c62535aa70c3cf07a61a14047828ca9bf22d44b454dd88ae1a5aa6cc29f29120f4c1e885ef29af016c12e54d5914e53464558238a99b19bc4534ba99752336666c8cb2a997004c90054c38bf2113aa54c55f17d9336619e834119b1529e2e780bb03c92c5e58b833f1631528606f94a0a48f11bc923543389ba380e49f88b29bff21cc4594dfb87a20f4c6fcc64b00ce09726f9c5f9003209726f4c67924f5360627d9200853f37a414f92151b0137c6a19806c9bcf22d411d4de3808a14a42004ddf80ee22cc43f80a29bbb045c2ad4db988fa1a7214fc29f09f64f546f44d5d8ace49ea6a0c539194f01742124c9989f6156a3c3c6d50d290a7ea658ddd1b7200cc3c38df91be222ac45988b111ae223c4ce8107020a37eca548e03053e379c40194c2853f3574a6587871bf237c445588d7116226746ee8db9006622cc4478107020a37eca548e03299a37fca5388af130a0a7c6a083cf07860f4c1d083a70d2a21546538de305ce377c16487130e221c340968df3064e144c4728c990d6625c2653d4cb0f0e37e46f888ab11ae22c44ce8ddd1b7200cc459888f020e04146fd94a91c060a7c1e783d1067a14746534d5da99637c445588d7116226746ee8db9006622cc4478107020a37eca548e0303120a7c1e783d129a2379c1d08195059a35746ef871b05be534e00980210151534614f82f905da378c6ef833d059552a614f820b29521cec39c83a710960d0c6f383dd1bc6241417088e51bbe513c16554cd8f0e37e43ff94c3a99637746dc80330f0e37e46f888b3111e041c0c494b98a3a1712a49c705059937ee6ee8db90f0e37e430686191bd2535470147879bba36e411294931c0626aca498e03295237746dc8619299600cc45988b1111e26743c34df19bba51ec6dc4735916608ea14fc29f2926380a14fc7351bf237746dc94c31bf6184c14f8033047622c44ce88b3111e532ca5485030f0f041c39d87cd29a51cd639a878726f237a23c3c51b1bd11cd66f487870a361cd49ab8de88f0f357414f80f903da07d41e68df9038e065c5df47359bd237746dc94c31bf6184c14f8033047622cc44794cb0e6a041c27d87871bf2140ca4e8e028f0f0f343c38de70e6a) (ReplayFast.packedGroup 6 0x17549458edb0abe2fda761c0410a36101cace4dad907a20ac2ea958309852fde2e885d519d2128468044779d5256647618d7908ee05242e981ef03ee17442ea85530a36142c2918f071df236b40e381972b6a3b6c2af8bf708162ff2adac5d10baa56ce22595b18be25222437c87110dd56be23b81492b5b174c2a955ab8f561562ad4c84f262a569e96f87948a6314c476d55a58e121ceaad1c12f04262124985931488ef11dc75455a18a1e55c2acfc05d252511de23b93d4ab3b20cc41585d10b7616f4acdc1c310113c5e0b2887d8f564b9a23bd2cd1df2524478b84771db621f434488331056174428d8f07100e116ca65c55f0fae341a966c50b0ba2174c27992cd0be6532aaccc5d30baa55a2ac6c5211d5155de38086a2a9d317bca744f138c4a4c4243ecf1310fa1894754556b8ba255da43ec87d1af24c44754487d9e2621f475485212ad6188c23b8edb1e0e117404985d303de07dc2e89201080a004c6d681c709e6065ca548ef8aad71ffc28e958c90fb3c4c43e8f072ad63aa4ac5c625262d55aeac5809303de07dc2e885bd2ad60712acbc6252a9b146c1ff487d9e2e11dc76d807708ba5664aa68dad032e028c43e888d2b2d56660178dad2a9b3aa423b8f172b323be429184fd1db620ccaa655998a2e55c2acbc02f032e140c08455958ba617442ea844d0896008430084f888ef17442ea8477251635e2ac9c301101956362e885ba8e6b21fc39a45338ba21754047868508a511de23b958d1b5911de23b8531aade3c4a23bc0f908ee3aa429885330a365642299cf170d12024c419882b03de07dc78381c7100e119c3eb8bf48a631484ac84477832e3c1c0c485d12b1616f223ac5330a6211dc23a92a8aa07540c2ac5213808e484aac8c5d10baa113422580110be24802ac7c9a90f29563690a8ea8ab17146c754558980661864a4cd4990201561e458823aaa53174ca944d698ba617446b455858b0e2e9a980d3010e752ede19a833705a62ece12d860a96ef2ddc5db8bb10b3e2eca5dbc5870b262eda67fc5d30ba233ec2c28cfeab071becac0c62529114a7642984bf253a55fe99486e6aafb108420f800f0bde236aabdc0eb09f155e64ce897caaef1ffc2dd55718ba61744ab8543da87a4b52abac719259955ce0e285bcaae303ac2794d6987f64a326afcd69084e357aab7c5d10baa55b633c844aaad7174440285baaad30174210556798ce31842c28c5ea65f04bc4288343265d55963e4818507354e969d28f46aac71c443d982ccaac3166c3c892df2629557e10f836d07d55576117822d04e54d4e033935296fb17242cb872f0bb64b7c3c84b79876a4b1a5bbcb7716fa2de2932c85b24c9556e1ab8336aab3014c127551980ee1174a8c55578bd6137244fc70f0e260dfa02ac055113d555649b888a91bf091c49f88deaa9b133c2bf954caaa70e14145554b900a552aaa8c195247d553e3de8574aa9b15d42af845d19e1552e33d86aaaa9319ec35355478eee182aaa2c1950491550e33c844eaa831a14228553f88ca1b4c34b549fa93e1a52923c66d08be48349238696aa4b156ca85885f1081547e34c86970e5e527aa8ec5bb02f61712a8dc5bb0b8a54460bd857caa17156c3b78552a9cf0dc414554dd8cda1b4ca6e520d80ee19b49065493844a250445a89aaa8970d942ad486ba41221aa906c45f087d364e082873909b605246c94e9f928222440824d938a5e1dfc2ab4ca58a5e15425e9c55d09bd2e76417882711f71d6440447d5811a023c1cd470d8ef6512a1e1c5f10bde11f42118019089d0ea603b866d08be483421f42c98ace4b4a03dc07b09f636fc4bb829f1c8e358c6c983a9062e397c1e180df05f23ac438482c88787364ca3d8e711c8e364c06f803309f622cc447810703323a7c28e8310875300cc06f829f07861c3203dcdbf12ee0a7c03d8e471ac6364c903803301be382c1d4951d0e191e8e30c870904760b2c46b88aa8e1b1c34455823b0bca178416588b904991c3645b88d72a150ea61d48d6312ee391c14f83171cbe1c343d182f91d611e8e14f83171cbe140c74f81c307a62ee407f95248e1b0a7c6b183c3a40e547a1d4cd6307520f4c60943a9a40e382ca8e829e859300cc30c823b079e0f3445988b1111e26740838ca50e750a36138830e84f705a41874249a932041a123c0e50e26137203dc07b1ce10646a53897280f701ec6b140e3853e089c1e783d30492091c45288670cce01bc146407b9b7e25dc6c980331c8e352c14f830906220ea45e98eab0c2e08ec45588b3116222bc45688bf11ae223c4c2886d00f6382ca7385f10c0238943af877f0f463a9431b951080f723ec19d80df053e0f0c1b9866f03220b34164827b04fe1f543e8870d063e0a4414c829700f625cc5ce81e5040e038a5e9d51b0c46382c1b98bd2a7bb4f749554bd381be51ec455836511ae524c3af43a99b260a7c1e781ed03ea0f4c3e687590e9e0ea4755951b0ffe382c74f81c906e60664a8e8bd2875300cc6a58617047622ac45888af117e235c47d89850322382ca7386670bf2389434a86d50d9a1994752419181be0a7c1e183730cde09ec13f82cd07560eb4164869505320a5c03d870d0e2221540c8831f255105ce33c86aa81c70dcc47d83a90422212c1f08907120207944b780e300f61ec40b94b9d879e)))) (q (q (ReplayFast.packedGroup 6 0x20e4ad54c3d8ba6175473284271bc930162e985d51abd2f7e30085f30d552b562e985d51b75234611482911371146628c95708e6717442ea808508a50bee56a82fb0e662f7c4688d9697bf09ac23b8ad50e660bec41588390f5636dc6c687890ba217549458d9d17be30140e18e010b7930166d88db7106620ac2e885d51b2220243ec8d171a6a10cc6884bdf9b6e36343c486111b0600fc2e88bdf03860c346b48da50e0e30142dd86a909f61b3439c95790ca930162dc93db1b2d2f7e419882b03de07dc2e885c1015e20140418d9107ce0e6c96a4ad585f61ccc0df85d10b7a147c17d473385f605946ac87330a52359a399c043297a359a26ac2290c1e533217dc8331056135439995930e66135417d830715aa3c6c78787dd1d052b5656a87d70fb60c047404ad59e161f641808e7e85f71ccc26a883d10561bec23b88390ba20c1c17d87ab17be2b547228e210f1234e469a85831a212b5656a86d51e3639bc3c48c9495ab2f7c2e88d3315aa34da5efcf0b1c723c3c73586d50f1234ea56ac5831a1d1cce26a816508ee20cc41585d30ba217546ac8d831b6236a430787331b6e201c3eb928b1b3a0fc4336845b15aa2b5c683855f1b4a4a346c5870912da261477c473389aa05946ac8da91b6217542e8928b1b3a116c419882b06062034ab344d582ca20cc0f781f70ba213546ac8da9007e37a46ce873305e20c0c6c58399039236440578cd3010636946c2855f06e630f2399c16509aa17446ac8de91b3a0fc401f8da908ee360c313882b107236dc3088bdf05d20bd46c58d8d0f5608ac38487890e660efc3548e350d551cce3c4861107e2360c05792db180a020c3998d851e2e265a5efc16509aa36dc6ac803f1b5220cc0f781f70392364405780831b0a0e6c6c48bdf1b1538d6366866727c6195226ac307060220cc415880b0c4e1aac33d958109a938ae09180ac9b1336dc23b8833105607bc0fb883905d20b8c0e48d91073636341f38efe97bf20cc41581ef03ee17441cf87db06e607244058bde99a71434aba44d5860207dc419839b08ee20ac41c8e0f1d4639d418382ef05f63ad43d5880b1c96398c3ed83730f12334a0b2c1652ade05946c484d51c56380628d8d9689ab11dc26a8d8902ca14cc6c28e011c5756446cb4e019b52360c3078e011dda36da700c4670cde08a43eb8d970a1636941f98e009c13144caba4d8989a605947048d891b85382626a81652afa36242998e0f0452362423b860f0a6656847048e2b1d3a3a8c1f984672956260cad78e289c5711dc31b8635060e3812704c66f0452183c74e886f1d460fcc23387d71c031c1c92b44d589aa36c26c4c5232b2114ae383873889a7059423b8ecb09a636c46c4852b2b2a3bf26c4c5d30baa18dc31a8e008a57362430982250ba217542958667089536264558eda8a570fcc45387130e0e39541798f1a89ab3abc291958c89a714ac6c48e090cde01d40b2852b006211dc30982250ba21754aca844d089638d400c85f90be24a4c715863509a6119c71c93171c51134e1f985d30ba2175462f8c5918ba135420a84d3256952ae33788a70e261c1c72582f31d6938260b285330a563822765d56f02c914ae0b2956f08ee3b6c45789850c260594299883d1056175437d852b1b0a36c4337953f0f0f130c6d0452b907a20ac37d84770f0e14ac76d88af130a184c2e885d52b22112c3338eaf2956119c751452b9db622bc4c288ab0062184c11285d30ba21754aca844d089601bc00c86670bf24a4c29586d5295632046438c7114e6119c77a8ecb1d8114ae45a8613044a3bf476383f30c6a3abc452852b0e0e3c6aad7ceaf1c1e19bca554787907a20ac37d84770a3e3b6c4578985116621fc01886130ba2175422685bd0b76112c03781890f9a199c04e80cd09921e1c778558389863a5a0b2c1651af255f628f958caae720142e053e98f123152741c3011d05380676384271c014c6e33d828a9e2f19cc4534dbb8c6e18d46dd84271b8d3aa610c885726360f826bccf171b2e36b49f445278ba2149c6bc8ea8a7d311dc2148da0a59b2014ab94ef98d261b546c4416582ca36a46ce8ef91b2d3c5eacc8d989b07174c2ea86370c6a360c2138d989df311742e985d10baa4b346d2855f1df2366467d840b19d13be62e985d52af9059677c81650a463c5a0b2d5831df20592765c4d5082a219a68ed3e90299091e25480b926dd059623b85d31d1e3ad4123877f0f120594731486f8ba6175431b86351bda109c74442479d6a568474e84fd0abe01dc41588391a3a1eacacc8e8904ca37b4113805305ca392c123803105f6370a123c3f1048e03944374d1d8ba6174468e811d0ab138162e985d51c0a109c765557b8ba61744abd5583ab0656320b2c1650ab156b60b18558ab07148c7514407808a101a78bc82b10723c5cad64ef99df25634ac14f078ba21634783559d8abe317aac6c5d302c6154a994d3290dc9560ea4e8d969e0f16646804ef98a4a3bb62908d969db7184c11f42478abe091a23bc4772b1a56ba761c5d10baa4a2a754c8d103de07dc2e884052ae535e640185ba97ef1c1c980923e88ef11dc75445318baa131223bc4771b5a3bb223bc47717ee35e422c84650a612fde23b85d10baa4a2c76d84551d863c1a23bcea908ee3b0c78395af0a163be46d68eed0ba2) (q (ReplayFast.packedGroup 6 0x41a9f1c01900d94f1690a8310a4d317c42f7847f25721b2c934844ea76f0e6ca168181015d4ece01a80aaa74320c423f87d5089d4e6e02e8422a7331cbc1b28c90a6fb1c2406f82cca6e320c441492db19260d741738c5307320e9c0bc8bcca4b3120c92c5339820e002c051533581be2ff2995c96f134a1e4296dcc9318824b6c1d1930518a54c6600c8288a62f20c41cb83990552022c14452db979a518c64952bf82ea03da95ac6172a294a7e1f89318a51b084c9db52658426507a91bc20f26e13a4e3088e929bcb0fd46f251f9806255125bec84516f920562528814925f12a449751e1841e4eea8efc4b7253d410e25d937c9b5318ec6d44d85841a3612676c58719d93c6e1e792649e2f00bcaa84f0b8c1e5372783c3cb294d348e2c38d229dff02ec9d9456582e2159277cc21527353bb625193349dc7163499545db8b92176a4e7c84f139d364643183ea8287050c6c84ecb8b463c1a6d6d30d1b593b1e09d955a9d6f0e94a364eb58a1e525a741c20b27413a061069398937308a44dc49ab844a26aa485c857121539be42e92be9cd717448fc4e6586ba0f0272ad0bb0522425a726c6350c6e424a722c429208538e6020933897ef14045fb4e3580ea19bc13e4e218ace1142708c5811f51381631d863d108137be2da8dee9c031d941924df78bba502423d4def89c237b60bd85789bcb07ec0fe81e903e24af401d813900d9378641b88310e4e4b926e3c5fd0bea19926ddc065084136de0f881e9038d36a633a861b0c15369632184229b2f01841014b5b96c22da45ad84a519d52da625d84a116a92d765b484bb097212b45ae4b699b2e2da42578b5a9b2f12f42588d089b23096419b4d8d8c6e093a6c5c211029d362611783f70c964a126c2c5872629360e4aa893a9b031a1404785b708a1357e360860a9ab3215c8ef4d4d817212ac358847a9a7f1c6c3af4d35811a15b42284d33905220c44034d178ba24fca687c8612abd33ee10e83e699db05bc676419f841a067a676c20d034131b615f8b3c976b0cfc19e8bb4987b213ca234c0588ae11c46764bf780662fda5fec70905952fae4278213278a51825d5c5d30ba216742c38cfa95ab174c2e88beb17fa160c5ff488d8b0a2eaa43ec39f03890926019824890df14742df4055a922015429884291d2d1e964a289a489a7130c77143198abe555ca8c42fb89f6134c0198613086a01542e9823b063222b4436861305f6175432a84290d9a560a399c5d30f4a05a42aa44d3886a370c1308dec886b13ec9ea43198efe15420c7c62923c1041691b810480ab56646f7818f2b320c6473b80550bde10d4602803511b63a2218cd5990632193c17c8d351d1110d6acc831900aa17ec327861309a610d40198195047622cc447810102923a246998d34886b174c2e880d901c213e4437431980aa17f470284352b320c6221ac5d30ba21c1c384886f251a223218cc3191b8e08946f7805b1c0a184402a85ff0bfa17ec2fc82fb0c9e10d443e81651af2301401b957b0e6621bc75b83f3114e19cc7088083005603640748d4d111921f618c8dc71c0a184407c803315aa30f43c4823b061e22c46b4899d016a21ba21ac611115610d428cc033047510d64cb8def0c2201542f7864f1af200dc7448265187a1e246c08738863309846f74055ab3e37bc02a818f84c2371a02ac055111a345c30982251ad221bc1f9959f05f6193c0c78e111d120c646028ec31d6e19cc69a8e050e0e535218cd59f1d1201544468d17187a184c6b4886f0c9e00c411d88b1133a34d443e8e0509f61e24295418fab3e37bc02d864f031e53cc6bc418fab3e14cc75b818f1d11080601a9220831f01544468d6910de345c61e959f0c9e063c69a87071c09063e1fa8613006608ec458899d115608946b4886f07e637bc11782fb114e199c3368ec70c4a182c38d8e050f1202d6280873880ab567c6f7805b1a1e0bec41e820103fa171c41c85d10baa08ac1638d17187a0cd412e82611b8e0acc30985331d6e0fc469f8e050a32037c019823b115622cc46b887f19a621bc38988a705960b346a68319180a01dc4338055086a10dc63640558146027c0b6818f016a01526a6c5331d6e0fc404188d70456229c166866729cd14666f782611b8e184c163822b05f6193c0b28d79180a14644378713060a020c2998eb707e220cc0fb8399047222ac4538667051534fe6f782610c9e1ca4187830b01f205946028083037a508269dc2b304b922362e985d5111934ce2e985210f4a155217dc6350c6e18c417d8d17ab3e2b52687c5d30baa35342138d3e95ab09946f7410580660412446ce4d084e3782437c5d30baa37dc2138ebc85f720ac2e988390c9e0bec69945e98eaa154a17dcd171ad218d4acc8ebd1a1e360c43782fb01c218dc61e85e102920414446888f1162267c2f48e0504760bc456a4d358a4221f22f4c5e10bd23a4a43ec82b1072527443e486f8c6a18dc27d850110de527470242fb85f600cc56a42fb8c6e18d432782fb005e3014437862d2621345e31b86351a1e360c69a8def1a2e00cc1308ad49a6b18c4acf4d179a1e345c41585d31072193c699c5590aa61eac290886e9a2f360c41c86350c6e20ac32781492b3237bc726826115aa528427d92e70f5652744374d0f82c6174c68785250aa5343e327882b0ba6) (ReplayFast.packedGroup 6 0x408a802c76516f93fde032854108491f5636a919e8db71b6c36e86d920091b6e7fb86d51fe91a5e3ea82430db6551434b54cd87620eec620951919251a5e41488370d2e314c1f59365191607a459f8b93097626b46489451185e050c19b833500da09a4818c03b05da18ba34bc39f106e26b464888510d2e193c134903117263b1c59f8c2f042a0cfc3b29514a0632144108834307ba241444a94cc8d2f0e7c4d68c9110a20f145378a730c1a1abc1398b3f0572085460d86c904a631c461785cf094a0cfc3b2903320620f744838901110e246c34b896eaa8b1b6c3ea835d073e314c1b28c912a8a05a45c9554590a20cec10883dd120a22540a9812d069a30baa9fc21109425282a42c84f27c7084c2ef53c58356029a9c3c12d26f54c5e5e0868f17a141b658a8b3d0426525a82ad205049d375682a86d91ba9415683686dd20c9403e22f8478a017146c9bc4dd58daa418a36dc2430faa17c441488370db637541d883eb03d207ac10f89ad20aa09a419b900f0db2402c8089377208241bc1a09259962a0af45bf506f98120af4596501180224f8a805d02d2016132c3649041050e40441488b7f1832404ea288c08a01f40cc80792590d920a1c8379013252f0a445bf5259a3ca4c5a837d041050e0d04809829118114156139805b20aa1b6436a906300b617bc41b806d099600ec364862f04ba0bb419a505580da00ec82a862e9bab1b6c1218dd50c3e40e4364906f09964a5a837c61f209d414e62382bb181d408ea27948507b937564d6941f0ca641b436c8dd4a01b31ec1a18c4a9bab418c9e290389ba70cfc5c049ad905220dc3a986610f5522a69c385de8db70d743ea824304e20e7c17c86db05c2408c1b2834d06c6535483686d920c641bc38486d71baa374c19d860d0d5e099492c900d20a6014c1f78639115226b410883dd120a54c648b842e935b308c3b2842f0f2a24644d648a984561b5c62a8c31057608441ee8321049e24044b792090cd622a236dc3650ca61b6c19d8c55069a0d8c6188b95025a4db6108936caa47213ca4b55198d6a49caa8ac3dd2b1e2412a73c2112941537698585dea9ab2e1415f8b14a99b054c093812d066e30ba3dac21929411a5e33580b9019e11e423d845f00ee18d434b8983121a229c3da8440a97b2cdc15f8c4aa96316e405654ab9f5249c448554a190ae4d2c485541f98aa4f4615f8b40a3af455c3c491d6a0832d0481fc2bd183940f660f82bd168540e681c82bd05762cc281ccc0d057e2caa81ac1c30159409e07784f88fab20a43ea903f283e0f9441882432072314c81383d72062187440494b12069409e41483e518a620c481e90270c3a20248208c930cc232441a1872f172631e4835c11d062540e6414941f07ca20c481c906b0c3a187c40493d118ae0f5c8145497ab4e177aa36c253066d4f4630e868f0fb251b481a506ba07220a4a0f83e5106240c41eb906b11f6315a835d03107ae20a41f2906aa07320a4a0f83e5106220dc81e90270c3a202481c8c570cc20aec64a8c1f067e0d0c6198b97276f094c76350398c3a410441483e50fae40ec3309039276e0c4a81cc68f0db24f4481c53b798aa1cbc9db546d87ae311aa0fd41f0c3a18ac314904ca83f20c441488090486507ca4b946d1925525e41888291012090ca0f833b0db21b5ca4b836b07d20d4c102946d192a323c61994a10bbd51b63ec946ca92f090ca0f946d0fb2525aa53c7650f2952864b187652b1d525e41888291012315c052c2bf168502860528003014151b6138906ea8c70b940e2541f848609c481e53e980ba4b029e8c2bb181e4f1636484c2a74312a46385319a5be177a838c179073141ae3478c46a07f1f544188829207e4e84404931907ca090c836903307ae19848388c5718aa1f6c189872f20d64ede28f8c4aa7431874315906ca6331f54121827120d94c5e2659064a5b72d0c1d18b2ea53f25944c786dea07f4604310903e8fab1f5494f86d510520f943278c53263218ac9d0902704e6016c2f7883110521d6498b8c9325b609741d382a9285a2f3298bc5f110521d6496d82cf262d4e86315864f04e61d4c648833f185e094c9cccb3f26e30ae460d53198daa20a41f28c530c9e20c441b88090f56324c648931907ae1f641219034a633090c8208789204d4a7e41487d507ca090c81f903307ae4154819864f105220dc83887ab27d13ce615486ca8fab3ce436a82430faa18a481b875926e14176822845f1e613cee2328f308fab4c64631864f0be220c441488090c5e324c94f87d90faa4e8482e845f1e7601049db905b81064eca3eac83120ce115c232905d1e761f54020928120b64eda98cc829263218a481b875925b54c663278831105220243178c9325b64a7e82087d7273240ec28d8c78a0b71b2424593d09e73416c79c5269810602aa82dc24320ab18a48274f9798ce30dc1d18c469e73090c327862f04ca00ec8078637044e41c44188829101240fc2f8860d06ca0d341b1905524d21b7483293a12a62416c79c93c505ca3e5c0ca929f098e01b43649318a53f0dc4809942d253e2f3c3958bd0a4d3324c9cc87db18f2146c83550558c9e18bc01d900f044e20c44148809207e17cc96d86dd20ca49a492c93d520b6415427d83f100a654c479c8077242a3e5c188802f032a0b7c06c93f3aa46))) (q (ReplayFast.packedGroup 6 0x214c25c82132062194c62a87ab06b20cec9c38c22a5330b3c5bc5297825a3802941c2c71c0148163298219206147b642b933f1215475e427821328ad474e42985dea37704b40a751b9874e30ca85ec1df08f542de81c9099967e425e9b88c52a127194c818508589421ed2836c30f05aa0f02829c76506821e52818c853253e177a807cc7d0b36316a7a1c4b3094e3d0c8294f8390ae4dea7bccc8b095a318a7a1c6c918b13cfe3b2812d246539368f68f50836317dc0d84de5a506156a47fcc0d06862dfa441c291064a48144dc46d78c72106234bc18502fa13da207c60d04710ab628d92150a163ffc07091d8846b403c06741b18d2e06c420786c9055a20a441b8b3f18360ae4629936517260d741f58c8b03d212ec11a866104d2324419b9451185d08d615686c910522cfc60d82b918a64d9411a85ef106e1b5c13983e507d6016c0f4825d00da40c419a46d785721b2e1ae8c52881f131c2074651828e0cda207c69703620ab4207866119222cfc63884a50be217bc365828f0c1a20dc13882692736194411f88ab115e22dc46a908505820d0c19f8b93276e30ba328cf791e7e5344192440f898e1a5c0d8840f055a2cfc63884a5017217c42f786cb051e08d4306939b0ca209cc19d8883047e22ac45f88b711fe05a459f84a51c9a1abc41b8b9320221b5c205955f2112320401d8de50a8e3d0628584008daf129405c90930dae11ea441c23504e60cec1ae8f791f023cfc629955f042a3db445b80cf02d218a4455888317263e144d5889502a119462f7939b0be21b2c147860d0552094c1328c2f1e8208fc45588af115a22fc45b88d510da38d447f82c1215e194485b4f41905220dc7c08f551eda18a43d58f850f123242207c2ad167e31c425285f10bde1b2c14784c7081d1b5e126892d112a4782328c33f0c6a1952207c60d0bde474c7c18edb273622ac45691bb116e21b431a955f0caa467c84c862904ca475a156c829081e4d9441b82ad0c9e198432886d90dae09c413483eb03d20cdc7a086c9208241bc3b29559057a2c541a0906c9e8320a41f581eb07ca40447a14651855a1984414840f26ca09c413484cd106e20a41f581e9066e40442f88f41212e1b24820828920de19448ab9099217a0d0494b509790520fac0f583e51e8717c42f794530d953d067a08f8323ce55e43648f43052212f45954651819a12bc59942ad9052103c9b2860d055a194411f88ab117e22dc26686d50db240442f888ff0d920a2485d8e350522425c02d9551233923fe2f885ef0d964e6c14791b91c6a42ec1548325212d194636a882926ca08d43288f72855b20a42079365046a194426682ac8ca300ec036805b06ba09ca207d0390d92522c147860d0bde479c9cd86510c3e09a4207823f115622dc47f9595098e422247fd0390d92479c2639186881f40e436491e729160a3c47f840f081a4a64a68824ea533131c79f48ffa0721b248f384c71ef1194632886d50bde40e4364939b23ce522c147860d253223fc11f88ab116e131c84b9595237123fe36a90390d92479c47f52998daa40e436491e7051e0aa494c48ff898e3e02328d0390d92479c30686af0ca2193c3308269283e213436f898d122e10b447f94d1916e534247fd0390d92479ca45828f2b2a131c84c46518bde40e4364939b23ce522c147959f0c5223fc13284c71f06474c84c91bb1db6194420794d7a9ae22aaad0c01b00d923fe81c86c923ce20a435788370f56507c42686530dbe10bc47f8992ab3f40e436484c705595656207840d049d564e15f8b32a533131c7c092992175522e62482bf1669503615f8c49291631320d8d40d0361564625d884f237d55665bf9451183130ae6138c2b2917102c6a6540d90524dde98280ac855b467c36e91ae8497522c45741b1812606c46298b3f0572085460d86c918e202e425280cf23fa2594a358c8a83631a5c11a883720721b2412581b100d236949db84c720721b248f38093046a563c15682730c3e1984a0f884d26ee0cfc89e53779662312405c8c51237f085c2ef9149a3fe033a842d08522920c9631c9558855b563c134915520720ab415480690d92479c14780350bea183441f89ad0472507c4558653067e22fc8dc90bb1892102c8df8c4d2842086c94441b1806a20fc41e940d00da404402b825500b209cc0d8861d0625092e81c86c9098e05a4132827120721b248f3828f006a08d4306883f106220f4a06806d2022012402b805928424ddc0d8817907321b6c019823b115622dc192831506b2092ca0f8653212d0c961b282e70649362e0e18d32864b507ca6a8653109a0cecac78765025a1e544d789a51362225c471890923c20c9459882c70422362c1ee80f9073e0c428dfc9b900de021413e866f237d563e61182bf1659563646988ad047555f610594e3874e270a47dc95112051cd6018873529c5074e418882911f5055635a8e8082a305540e98150a60b0ee498241a38b3e3a0494381a2aaf7108c06082aeaaf340448f286c9051155d62978558aae3156c2ac85090a8d559e1c2830ea2c721449b65155a2c6455c36a9154aabf014c6c6555b8a3610029e2c0812789555e04280aaaaa300ec036540da02200d49e29011107e20f401a89912819551602c85469e773cec8275519830a0e72918c76524624782811c8510422) (q (ReplayFast.packedGroup 6 0xd3c9af55eb8e861eaa3cbc769026a20c441b894911ca1e5aadbc2d326bd4c2e10980ff26164b7264fc59518c5326e0978beb288e1404a6e4c118e1a0fec27192b28f2f14d49fb84cf058e1c9a3c9c79710261e4a496c9db13b2182a43ecc9b193d06c63888c7e82ab0554af581b10d7e1d46adb8b3c82ab06c435e8b69125a086442b887d02aa06c435e86bf10521abc41b865f18220ae45a08b3506de02ec3d5874b0ea215345a18b372bea2ce2608c8290d5e20dc60e8c1116560dbc05c87ab0e961d442a68c1f18263054afac597081637da496c87d2bd605540d886bd0d7e20a43578837181a312462a865d188e57d49b4892d125625244af95e718ae1d2c3d5835b0a9a308c9b08c4cabcf2124af355f588161534626487d83621af45b4887cabe3166c623487d909e57ac0aa81b10d7a1afc2fb85f50be617bc41886af106e197c43e82192bea0ae459a8363048609cc034806b27360974a2a813b26be00842ef82cf12be2584597892b13164ec49b4843108162ce42a3854b166e13dc0c1857b0afe57ccaf88b42abeb197c42786bd0d7e17dc2fa85f30bde20c43578837165630441b18243017209cc034806b27360974a2a813b26be0084497946b059e10c44af8961181624ac4c5847b081630542a3854b182613dc0c1857b0afe57ccaf88c1eabe70e8c3d991bf8e5e1f8a43ec65f109e1af435f85f70bea17cc2f788310d5e20dc6068c49166202ec10b8363048609cc034806b27360974a2a91bf02764d7c010892f28ce024c16382cf0862257c61a88f112564da42058c4d0a8e152c0b18167189613dc0c1857b0afe21f462b95f18d4257be47a86fc90fb1ecc75b872f280e21f45df55ed818e080aaf5c1552bd320a49b255e78b36175aaf2c5950b2e319a9b9c16d094208342cc9372abc70edc40455e1810e0a22aefd4091dfd577625684a119dd576e2be81f10a8d575e44d819e993b02ec388c1350e21326e64e872f19352e8e25684a117454f5e9eb87e4a9cf0d0ca73471188161da438855d58a1215f2282c5590a0a156a9bdc84926f52da62568b68ab7f0e9c5e554a1a8a2308a8c5d1b10852462a4d6cc490936311a282c4e10e1911e602d806c82ab11e459e81b108f22c540aa82130d7a1afc4188b3516562ccc24e89ad1682570c1a1895f294224ac1cf93b11dfe10c459d85050d42074a282c39f16864b6c1d38185163e15ec1cc85b5059e2cdc8028b2c82ab11e40aa8b3088f305540d8865f0d7a1afcae495d52bae06c435f95b7042e1af4adf95c312ca47f44af892b12c6250c47295d110621abc2cd95d9057202dc62484791dfe10c462780cf01322efc0bd857b0afa16d42678c4b0e5e1412aeccc0d0686539c1cf83a3074e302c5dc817907320b1c16792971811575e0d886bf2bae0ae44d68c54abaf30744d6c36513595756ae686a10451574e2db9354aba3311c15c8c0eab9f312415c8c10ab9b307cae5c2b918ad57265bf82b9170956de62882b9183105560d881552b6e1af424ecb351666127459e522fa45e1e42ae3c385050d56de0d895b72b8e055432f86bd0d7e17bc4148837162a2cd42e780bb1682090c1ba835d04e62c7c1f2805b040e0e7c1d883bb167a0974ae18b2f1686257c0b687b327cd571e0aa81b10d7e2caa47ac6bd098908a626286fc82ab06c432f86bd0d7e17bc414883702aa090c1ba95b706ba0f941f58273073e0ec41dd820503d2091402d825d066a0b1cae080b711ea571405b86bd0d9a1abc4af896112ca23244c591fd054a033c26282290dfa1a24ae3809917a22ef42cd87e5108a2f3aae3ca57178230dc35a8c66ab8b570c64a8e81179d23d65e58c61191e30fc04c8eb7019e221c47a55c3909e177aae0c4a509623162adfc4a9096a3162adec0210036031a51dc33b07c928de98585d882ab06c435e86bf0d9a20a451b8a3b182212941ba835d17720f941cf83b1077630646058155183d56ee1679248ab73051c19c55b78cba1d4c9bf53ad8afa14242e2423592be259449591fd04694dce9b9819e86eb0ee49d641b190520dd49b281b0ab6b04d429a55af985e4e84a288c90ab4f32341a08c2cab3f094c13953a1a7422cfa0d8c3750362189c30d86230be620a4acf95a707ca09cc02d806d002600dcad5c3b105be0c3aad3c35d06e9567e0d8837510520d4c1f283bb0d5156561d88c40a6ff20a441b836b0f55424e25c9092a51b2cf415e8c18a40b04b4426945128921b7444b89af294d42be424859726291c469bf847a86eb481462981b10c4e186c311860d167e0ae460d928d172620dc9db8c2f167e1b2463884a50172173c10a83c514e629bc35784cb1916215ca35896312be2524472892b26c211ec640840d02d2058c2a6827319220914154833f0eca0c8c85794a11f7e25bc388837501be19c403c528d8d9231c462984a5105220dc645946b12c6225494687ab06b20cec8f08c2ea51b322c9468c90aaf3167c1d394aaa51b0d0c428928d29ce514407c839f185e557e1a68312aab3084c81854d1867e529aa2bc5a31ee14cfe129834d04e548160d8861b0c461a2481c86c910521abc41b91e5267e21546369205283e1eac1ac833b06de563c9c394d4a67f20a4357883718a24cfc59882172126507c9b8c36f0f553d0e7a18c190d92128c637533f90521abc41b8c51170a) (ReplayFast.packedGroup 6 0x1af435c839f106e25d419a94b707620b4cafd92e509520fb44e88a1b1492522e35a95c2a5d701e4427882907ca0fac102821d283e1af40f48155106e4bac50d8a1917864b9425494512bee2eea975c079109e20a41f283eb040a0874a0f86bd03d217240d88155291652dc1d883bb188a307c63a8c33078e05b405b84a9025a4bacae154b7906e25d419a83bb05a62a04972548b80f2213c41483e507d6081410e941f073e07a40d881550b3e4c544b1895f112a23c4a45940d296e04b4a2454b79486308451f86b4a91720dc4ba8335058e3adc1d88a4905a64b92a0fc39f14de29cca668bcca81b20a41d893ed03ce0fa29f6c6b910620e641cd823305ae0a249e1c02525c94e8607c819ca4b304b40a6506f84262df2820c6530f2940f633a86a4936f05e41d982cf073125d6117823306651a3641888290d19204ea4387b3074a26dc3f147af92a225d2387c63b0cc91b7e15d8bb88d1b2024208c6750d4d01e60d88079281a41ba03cc1b1105240e49b292592742507c097904128b20814946881306d6214c25c85df12ca263c4af88f112c625242e4821d27da0f9435783c90ed225bc29a85370e1e1d541dd93c307e60394208937f207a08ac32787b30f5e1b7c3468078a81b06c4414903920825164102928d06d6214c25c85df12be23c410e93ed07ca07a441b940d06694e868208549102541060d8882920724d9492c9041251a522c0d8882920724e8441b835307d607a4afb548ba40a41baa0fcc15057a2ce29d0c1b120822134414903926ca49640aa8837251a084c9d085df12be23c4902906f06a60fac1f281e9043a0cd49f6940d858e4f0e81c83bb076240f475b9372a40b0d0490253a1894e12fc9e18b349abf1b146af4813836220a481c936524b2204c9d0945906d6081410e83e5251a0e7c42993ed0b3203fc96e896312c2225444d819f03b205329f6cbb9057a2c7a9e1c6c50d8224b29d0c1b1105240e49b2855aa6e7302c608c2bd165d204e60982bd166d08d610c8c1083631b2435f81b102aa29c453a92b3105220dc11a881317264d949db8c53185e152c640854f1922322c59f82152742304642b833f0bbe10344b148138d7e322c35f8b3f041e1b2463886af274230442a48c8108f704bc05c840b102a11ec29b892b10264f0a608c6bf0d924e8459f820f14e229d495988371922213cae18963182232043cb8c2f06821032608c6c90d7e31c49d08b3f01721abc1078c912b86257c495847b081229c460895aea4af0b5c1cc4f43979a0e9c6494eeb908a1cbc3c8423582aa06c435f8b3f1916085c36493a118f231c405c86c30d5e132c3538c6307fe16542ec8235233d35362cc80ff0bb24c240a64c6d802e00940574c6b877e20325c6c17916f11e5e1a68b8c881b26a43cb8729288d06c60d8840d18da31425c6c25327d91f3e418883709c61d24393473187f60fdc532870d148910360aa86c70d8606c463586c9051e3d0c41b840d057e08648e9896312921cc43e79373171a1534a6a4b8d8d92103415f828f03623d0c10c91d312c6252441b86c70d7e132c0aa86c318d61cc43e793732b1e522c429833d025a54fca6e839f01f20d943a1830d22b2225c2a491510a0252f23e7c25306b24fb2398c28f03623d0c206821923a6258c4d48853106e507c32994d12b1e4edc1298b8d0ab110360aa86c70d8606c46358853051e3d0c598946712c6245c2068d1d085f193c217440d83621b24a458b3110a6519c4af892b1a9a1034204940d12c626a4357892f042e293c52581550d8e1b0c63587050d7e132c2e4828f1e8620dc332941f0ca6424c775866d296e53549db813d0a96563c2a394bd0eca13ac4b7878d189e1f3c398843324ad52de0d8941f02aa1b1c3618c6b0c120a3c7a181490ab65144608958ea8a71ca439348b991720b329f6c2d306654c5e2be8c4e9a3b20a441b83652bd531ae49682bf18572934528860a971f5364a5b4b8d869a194244bc23307f61c9430541b18d861b1c364815510521abc41b936513662e345c88c6f185a57e42e784a3079204b444b945906d62cf410281e903d608741f280b928a62f2c0d8854709c613ac63b8c8501fe05bc68e4897972230b464695a70ca62134a5389af112e478459e4b8d936620a49b286c30d8e1b240aa86af0972580ca2c836b03d207ac1f2945318562e245c095fd162a02e45c7871117192e3e42986af106e151c2758b8f125e10cc5c34c2b90520dac1f29459043a081442984b90b921abc2ef896312be22544a4892b262e51149b98c2b029a0eec1d8955918d631d49f68c38aab30f244b189490b924d8405c9469178d4dce59a8b2d26c22ce298bd459040a20a41b583e5073e08740f486af106e151c1fd854907760ec4b0283c9025a581c3279317166a2c7c59b9373165d4c5e25c955910a6177c4b18895029a4c5c5e180ff18d14c5e42985df0b9202e4a349316ac0f0dac9bf955d0e86182ab02cc27177630a4610937381fe4dcab01c82926ca156435f86c702aa199441486c30d9220dc1ae936507ca0facaae81e903d6514c2a383fb0ab6138c30553ed8ed2521a4d9c35327da094c4d954538846006412a9452ac030d74affc3bb07c957f64fc89fd0c1529f653c8a7d0c1557ee52d8a5d0c1557e65358a6d0c15297e52f8a610c1557de1698334abeb))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae40aa93ed185511ee33186bb0d7a1ae4357945926fe081452187410a9257f449695f92bf6274423d881294870dac41483e5073e5574a2c821d1a3a297cafc95fd125a182c16d8a1a93a31284afd481394ca298c97247af947a28e49724079846a01e40d887af1a1e42623d7c079172606c411a8829167e083c84b945906d6087464583e5283e21241dd8c92863b128420587af0bbd0b6e2cc80ff041e12ec2ec8d4d12c20764aeb4235836208d4a5b89fa846b528435e82db063a152ca5b81b10ea22da440982348f5f50249b442358362274435e86af0f5e4fb411a94d893a3313459c82b9182924beae88b329027055441b8e112a7e4fb452892e48f5f312459884a5181a31246268c9d184514d63ff86aa881b462c8d0431da96e0c740d889fa863b52dc0d8875105b65284a5b94bd0362055418e840d067e06c441b93ed2a7e5362206c15503620b6ca5094b7297a0c7410c86bb0d7a1ae44188829081a045c29a87af06c653643b28b7d27860efc3a394dd10120c34376889716d23efc28091508f5f4fb4a504535906e54fc9f6440d82aa06c418e8219109e1034536853527da503440982b913a21ebc59748139772302c3d7c599074252aa29ac6bb0d7212745e8859929560e7c1d08a43188910360aa8837027638441a7953f066a4a0c97282cf12d6286c98b89090742242a18ec84f0b921aec35e86b910621abc41b8c0d149a294462483cb0c1654fc6118765081a0c745df8a7b186a2cc449794cd0862257c4b794870f6e315cae98c4e863b20dc52686bb0d722944305953f18461d9460686bd189202ec1e5884f0b921abc106859925ba257c4b7831d18ae503461a816d0f6e48ec6278127026a37dc626431d8eca213c35785c9181a0f2c96e895f12de23244b189490b3220c439788130f6230d462782d7030a0e7413a8289011e0a942be831d099e13ac29a8c4c881b20dc52686bb0d722944305953f18461d9460683cb0d7a312442785c9106220a4357840d14f630d49958c57077e1d1c97a880b189e15fc3d78c46a6571cbc995440d906e293435d86b914a2182ca9f8c230eca303435e8c4901760f2c42785c90d5e2efc106859925ba29b44b1895f18ae10344b7940d189a30d409e87b7189e37de2758547081212846fb553f869e56daa6ec219109e1af40d894d90eca1e444d7896716d2177aa6ccc0905722cb2a66c2170952177aa5ec1b1182552deaf482daa9430b6c03c81b110524d9484c548b84160e9c4e18ccf1dd5515e04c9456a65721146068c3518460f2c3d987652655514e0978851074e4db2a06c3b514851ebe2e785650f6e1eba9f6c6bb0d7206c40aa892d27da0ae451c49d193a22c7a9f6c6bb0d7206c40aa892d25ca4f9e15c8a3c9827312c60982b9166d4f0eae68b4294871ae441882d714854c5e5238a4925c94bae2d99278a5b70fec1fb870d14c94a0e35d86b914be4b9496e8a1a9c230d344ba4b898b36318a53dc17907664fb2536ca6d16fa1d946119579177529de924855494db312cabc8bc494874fb41cb89f783020a223e7c6bd16b51ad65228a4125c915862ce8c62893b29fc540860a85b701e40d881550d6a1d444fd8a3f0f9e158459f8b310d7a0b6c596849d28a10b6e35e8b6916561af459a80bb068627644ed92e5079620c441488370f6a0e7c4fb8b1f05b64b6cafb82d30e8e202c97a8147027e37842dc84f293ef0d0c52181272bed15860d886b513f628fc3e7875100f2425c35e95cf095215845c789f68ac306c451f8751042601e484b86bd2b9e12a4ae1895f109e1abc4978431017217240aa8831106e25d45368343181a29441e592e52bee049c0f8814710ea31345f584cf0ac24c5a536c83712ea06c451f8751042601e484b86bd2b9e12a4ae1896311ca213c0aa883114da0ae43da8a3d2bb2307c1cf92e52bee0b4c3a38127061a03e4a6e4a6d906e25d410995c312c626a44188a5125ca57dc1698147189a2fac61e84cf28a528feae48b1493f7528c62a47cf867606c435a875100f205544fd8b3f1656276c4ec8b310d7a4b941a68b2d025a1d9451f8b37093a04b410995c3046a258c59c88e525061f3a521c84f04261724ae187b529ba257c0c68874947f1af459a884f042620a49858b7d163e2d0c1df874725ea2cec5b48b332bbe38424fdc1b10d6a1d4419d8079212e1af4ae784a9069a27de4fb82b9294127de10995c312c622548f08c0885b71ae44188179285a0e64118828905b64f0a4e8cbbf05722ee235ac0790362055441489d1192229ec53b8b41191a1af410b8c7309520d741f583e5043a0e7c5e7940d0776310c64a86b52b89274603c81b102aa20a4357883713a2322c59e8c1914d629b45c886bd041e0f2c9728c6f0b9e0d741f583e503d208745e5940d077630fc647816d108a1eccafb8c2d025a1d940c849d180f206c40aa8829109e0d741f583e5040a08741cf89d117262c544fb89fb16de1af4a0683bb17122e0c5cb84a90d6a177a4e8c35d10520f941cf83eb043a081442785c900f206c40aa883713a22cfc5958b1f0d7a0f2ca0683bb166a2cbc5a180bb02da1ecc2cf93152476257c09693e7165927461ae882907ca0e7c1f5821d03d20814427807903620554a0f86bd25d60d044e88bbb147e290c613940d077612a4610948b18652746427941f0d76) (ReplayFast.packedGroup 6 0xf7a5cdc6b708161ecc9c09368931b21345cd491b8d62213432986e7131a264c4a4891a982b00cca4c42d98c0e0b6248dc91b18290b6630482d9005558de2fd8664ac6b1acc4b75633966e312c15f8c78ac6317ec615529fa53e43aa6fdc5ef1bf501862128061123958be0228400ac5b1a04225562b9062209437d562990622094b0086fa976b213425c8bb496b32d9c2598b58ac4f198432d9284ac4b21449a5c2192695588e32e86572509580632c865f2509015602a8476aa0f198c084c85f0e01040e0848005020537fe6ff8236a95b19b4a564fa381c2037c88a463b8c76541a5f1c19703363e8a5edcbdb17c52dee5bd914297ef18645fb524d8c2a49328efc2bd23bd48f62c0923c8c8b19fc3224ce5909e3392aecc7bf2bb1425e3759096abef2174b0055d38eea57da3cbc7750f2d4a5e1a09296a6d31adc9b4553f8eea54fa11ac7c3046955fe3de95d28ca31dec32844758b9e11d2a8fc6112a3d55864229560825704b4095554580ba5512a0dd57f23a549f602e805928353d4e23284571ea5465693e919508ca115c7b55621a28a44f42328f50ac3f1154872561d8076556ab0dc67d089533466238cd1178146567ba845923295866045838f01e2061a6d2c05d1b49585e8f384ad09363452b0ac5910b3a346a2b8c08d0ae2061a7b7c5011edd5836b068fa4a653118c873529f9f4a140c87846e18dc2573a79cc85326511b9637295ce97bb214c94f85dc8c8b191479c4a37842628da4cacbdd18a11b864ca86e0a6931b949a4532f84224cba372c9950dc9584e65e8c529877312c5e283a118754bf697e954286570c4c1958310ac23143c995560fa28e140489f560da1e21404874560b8e0e1cea824d0491f26140482856078eb6581a9bac20d26e958263868558ac0f1d3c2ad47598ab6154409e85468e8f1d643a341d3906220a440481d30e8f1d1c9724ad1ac0a12b425c8ad0ac0b2b342578b0285530aa45b4560385ce20225a8c72516a121ee43d8236abf72ad45588a91067e3562602c6d3180957ae22b90e4ab87570c87355e9971e2e12abfc8532afd4ec6a0493b0abbf161c67855db845a09040154dd3971e374c5ca514d9eb611648a655d9876a0e6a5bdd13d085244e25b8cb7116f533461d08c3689e703bc2794cbd99a22f325b8c34316e12ed68e986532afd2e6e32986e695872ed465e8343173506c60d88ac2abaf05bc2c3819eaba3090c35355cf90aa0f82a0dc5470ab12e6619f8343173106c6a0d834303610c8e3b28322995305bc0b68ca88dcb215437255cd912a5122ae2c26b0619570e876842921c556de30d86a6a6974d2c937533190a64cc2994d3290bb128061a1833f140156be10c934d90ae4d325eecbdd17951b8642a86e0a77f1d3c3d54cd1874231025eec3a1187d2ede1a68975176d2ece1a68975028e1944afb8bb293ef4ba44fb92c697b72f6c1d183a717b92f6e66883a1180d2dee5ed833d16f511b62ee846d124e258247bce8111ee4efa485c909121532f65da8cbca31705fc8c54ac395862852ac7c51b297d2d4e5908b52a88319f423f844a893b085c24e52b18e5e165ca0349c9a56251044e484672329127604c849caab3014c12852738a3e156a5a5c12303992c8e422927296432c8459183a51695545634787e499cb214467254dda1720a4484a4b2187460e9c59054bd842e570aa5bc98b0fbd4a0e139806904b945268a485dc96a303d427b4b499856151a52fc2cf14be0e625a2c765067e4a0a36bc0530dad2c7601a806c962f2c7458b834306822d1258ecb51163a0cf45a45497842e213c25d9496a9430e9c496546385a61c9a4e7c6dd139d420684084a1095a2b1aa29c831106e576aa0fc0bb05492dc65b9833f16e1506e0d8833f140533964228ce495872b0c19e8aa4a7af167c9eb540d82f2518c1cc53ed8c461a8a9e1c74705a60c2a9bdc26b04c20cda454c8a90859330e42883dc97c72f8c66183a519c94cde2c38cd6a65703ac09253178eb6202a8eec68f23b9462e8c5857ca5072144a8a518b8af613a42e250bd843208341098b72a157050ca2a470f8c3a1c3a84cc643083d068e10681a2a12f186c3874d39909634e2840cacf09362b72708c5a70b2634026fbd081052242aa6a6c8bf11a1347633e844e993b020403f8202988b003c00880c6985701842114c158ec6102c85e853696d319fc1444a958116080a0bac21b022e0d8c0e4806b00d205d40bb802b045a08cc1844a7b826a1d02536c2cf16f2297e0f88334948700840924a0983e60e724e8c8450b364c52496c3430b3a52aa44bc34328a5204e09383388f5f0d741f247418b0e05bc91d46b587f651c457f449d8b3a4cda23dd48712bd0b5e35f8410846b0ecc16b9070836328241a08a9482ab08c41178233283501e611a80790cc634740aa82351a1e24b20aac23500f2198c35d86b902aa06c468e95f88363055411a807908f6198c35d86bd0d7206c441486af106e290c3d585490e821d3440995fd2bf61ebc24e821310920c7223dc155046a01e423d86b50cc6347235ac6bb0d7257e223dc155046a01e433186bb0d7211ec68e95fc88f71ae435e86bb06ca198c41b88290aa6225c3d5955d08f634743a789d10c161ad424e8a51025a0cf49bd4897906e050c92481471b4a225c2a34a4386ca08d2496c0790d76)) (q (ReplayFast.packedGroup 6 0x28e73486932d2a36d41fe86d30c22173c2e480a31b8209aca6f8e610f12195449a897e8147494c6ca851f0146348474d5253aa8e01741fb86d30c2226ac45788ad130a21b49298e0d00da08c404781490056547c06c949aaa8f1b4c2e785c9006e36544d588b3126b24d4260d62f098139a6aa3869387fa00b4b4d96992d360ff46da86932d3a13ec2858ef30e0e103c49b89971d265a44734826b1b9d5a76b4d802d07fd1a4e01694a51b6a18441fe86d30fae135c4ab8959130e267c34985eb0e755a6eb4a8db507fa17342e48ea108c2360c74d853919f95a5e23084652d2e4802b4cc46108ca236cb4bc0411ae55a56b4b8db507fa00b42148e871d7e11846c1969507fd5a5e01684292a9a3a1ab49c03f014d5a2e33b86790ae959fe33c860aab0f118c6bd5547805a5532a81c93f133d01f62e785cb00fa19cc221497d8b9a172463f45a98d4e1aac35e885b0f7a21043b9954687fb00b46da842929123ab4743805d0b5225f46e08d211d360ff428094f31b2934866a085390bf6192c27a92c9258637ac7248d9501b200cc3d183171cc205a42a9497d8c22389c36e826b1cc21e244be94df0caa25e446b89372a063a6c6a085390bf6192c27a92c31bd6392406c8d20aa07172c2e687070a02137c6ca80e505de3922a6fc6371d8b09846f5497d84d639844be8e9b0e0e103c49b89971d2525f62e685c90a7234622d4c429005a52247438db50c2213ec7628e9b0a12143c6a085391d42365431885a91cc21e2471386dd0caa25f44ce873d0f9a53a22d4c02d1b6a172c2e4816904d637040198969116a256c4c089a129be540c2d485ad08c606246f88d64aa0718c42fc86110f9a1cac35186cd0ca9537e30895029d8b13ec383840f126e265c1fe8dc11d2609ac73043fd881e250445a8611047100b66da85ef005a187c316862507fa3c446eb84291d8a350477d93d509f6148c2078daf128200cca6f43fd87fa187c6a78ef700765a24aad8f049a9f142c9ea43fd8c5a353cb4583fca41719b421d920b0d250ff69ea84fb07fa142c76884570876556c49196971de5371621d967f09ad353e214862d0c1a17bc6a796931b8a4f541fe95872d2b142c75d558789f6329c2858d7108ca00c4aad95872d2a5a5e4ab84d69b8b37146a08dccad2b14e477956938c5a5a2e01d84012d265a2a6a7c4290c5a01049bc968b1a9e5a4eaad96909a9f17c49bc850b09f64a042f78ebb00ba329c2448ff71a9d5a4627d840f128222d4b44968d2d1f148c6d3568d806625a2b45d55b0a16373c6e6968988c2360ab43c01b024955562448c2aaa4322d4989402d805a36d2931d3131b813b2649b840e9c07172c2e485b71a0110f62e785cb0879145628a92d29a430c5c5fe44d78b961724764440f8b96173438384d6805b103c2f785cb0b9a3a9c2148e8700ba329c29c8e9b0e0e3484036802d006e00e46ca8dc10a02135c7018968a49b555491f4d218b92058c0b4854d0a96365473085010f123482207c61b1d5a498c232846108ae3594750840f1d1935760df81c31b2a4934739440f810a17c46ae8e9b2a42250445a840eaa431c1c2e585cd09be03846ca803d2a41498e30d8ead081e22ac45988af121a24d44c2843b1d1a5a246b29687097a1a643ec87d71ce6498c75056878b9e1724b4356898b9e1724b1796879e021302b17c0cd1c4d103e310840f1b81360e2e585cd0e0e13f4b178d8309ad58be2e585c90fae13f42d444d98a02524c26c524b810a00aa051c0370e0e172c2e68031262622ac459893710fe135c26f84fb00160364051816324953c56041802a9e031b647134ec98fae16a26a7cd4f0bee17d42e585c9006a0214015806d0a96059c68b8d1a9bb301fc042891c8877173c2e5866d087510f603b843c9b6b3accb178db50076236c2f7860d0c3e18b478a8dd9085200cc7648ca70a723c0411e84d92d0b13ec20045ab832e16aa26cc5cb0b9a038426c5683887a59fe4868952ac5f3accb3f962ead0303ac015567f8a463aca057c123015d59f6291840685971c4c165567b90ba0f92220c66d08811a563ec86150d2947b610c91ecacf31cfc3a58d5eacef0f443b88840aceb1afca835541811e5502b37c0672cdd59ce1df880e8cbb197432b860aace31dbc3d551e3a3c60972b37c64b084559b635f92292cc7598c158548f8c32523ab35c7210e3a2102a0cc77310821c842a3438d871a5062b34c62511b5599e05e82b2accb14449ab5663817a0a2aac6d2c10c7e30ac033922885835634160537790c64ddab30c7170e2a2102b2fc7b10b161f7ab2ec10f023e4be2665cd2b0746332a151c0bb0545575e1d395d6a0831d8c820565b8c361992b2cc76d0ed6182ab2bc3e103be241444a964aa7a7085419e93d323c159564308361259d594e42f92ff0ed61cfc3d55347842a4d1ab28c35b26b54d1e9a380d4ac9f1dc49db564d857e573ab25c20f02a557fe42e83612bfd49be429926eac932164403564781260712b22c84d097e49bc4b189651352263c3c6881d0dcd49be10b84bf0bbd22061a1926e81431a6444080a0ac87071c049807aac830ecca16528987ee01740359288ac7f191c420563d9c0a199284cd353056a1b2484c4115822a042c1e992f9040605dc9c2563ba90600ac97c805b056958e611782b6a93308549a45381842a) (q (ReplayFast.packedGroup 6 0x527421d84f70a72009c24a8d5f1c7f187457c4e198c3a1d7a701c6c50836125264cc02d0d7a121c3878af99d4e10a4743443b89f601f421d802d0ab652746a5802d00fa17242e58af9093204f45218495083637f429f83f90b8e2104340860b0c3a326221dc02d0b96172424c87a115f210ec24a841b1bfa326637c893288772be41fc87531abd01f6016807d0e8600b438c85f309f6171c64c813d148659841ff8d4a80fb1264249891d0d7a00b42f9863b0b961724696802d0e321c6c38284af08761b4c36e8e191c7e392403e8e029c7f17cca524e038b9617347468e9b1aca039426f920f087901f62e585cd1c063c4c7468e9b1c1a039426f920f00f93866a488eac9c0750a471f443b8b96173476c8e531dee039426f893b124210ec03e843d1e223864a148d769bfb0fe4311967e9b6b00b431186291d5a354e22b8e8c82ff05fc0154d3d83e612242be4d37868248c2690d38b07b92c061dd83e8805b172c2e4802d19dd028e0fc8546808b07cc2be402d9aaa01140518b010d7a0fec0168d3715a2354a580c5cd0b92126424785391a41028e0518d55008a00b42e48499160216a41fb8d3d123a1f040f98b0b1af71ef42be4d3d9aaa349e35e8b5c960312642e685c91a561ef42be8cfd03e612bc48e86bd1a4d028e6aa8b0109f6011424c8d3d014615442a983671af620c4362857d03e6329c2484d7b923a123c0f980c30afa109441788250c7e1eaa051c0451a7a12640168d550b9216a41fb8d7b005a2c046aa8db50932028c0228e031a7a20c4a8884fb297534f624c802d014601145808d5509f617241fd8d3d0a7213ac24786bd2c0a357a69ec5cd0b9212646fe8d3d091d37f62e485cd0aa2154c27a90dd19720d9c9a98d410c7e394c73683171bf9380e27d8e031cd254e4764c48f092220c49f24e698aea15dc41893ee9b5706149b34d558b9e17245b08cea9a2712645738ae90f821af468f4b01808a028c01685cf0b96172424c8d371aaa344c68d854b0a922ec46978b01092214e46d54b018b92172c0f58b67097a34b4580833b068636446704dab8b92172c57c85cf1a262bec40b8491123a14fc41886c11abe2ecc3938cbb058e414c91292969aab2d6c24c802d008a34dc2e48d55091e0fdc6bdc7c11ae727a42588acc9aab00b40228d370146171c4148831107e1af46aa854909c258f42ba851b1d4d355635e85c91a3f347c2578cf29aa713ac6af4d3d8d7a349c2578cfc8f83123c48e8539083607cc260857c8e0714fc42045a9a8a6123a260c7c10f8a182a057c6bd1239011605180af1d4e02bc051802d1cd2130405180af1e0a00b46da85c908c616a477b850b19e6480428180451b5516a62e785c90982028c0578f0508c633ac2e58d01088a2b346aa8d3707f200b46da85c72d121c0a057d4c11b6a0fe42608d37015e173c2e48ceb0b9634042228ea10b523ab43eb8d0d0f7a201c42d8f011a1116a66a585cf0b9233ac2e58d01159a00b42e385a8815f34dc260802d1b6a171c6a9846108c634f49868d4b1d5a19e46f4920b010a550c6f486791a960fe42e385c91d3613f47648085015d34f61fc85c71aca35ec69e88db0cf2004400a92529aa734dc26083f9005a171c6a99233261a236c6b98011002a1194784867924a7550c2d48450a467130475040af8a5a00f4057520b8a7615bc92086a69d932b9c2d44e69a62235da701cf050a063a9c6d58d5d808a480269bc5cd0b9234866908cfc898313042e685c919fa13042e685c91a4312c45b24d15895e349a260c5cb0b921304677cd0109622d9a49ac5cb0b9224d25acc08d08a12c0640f81d703c6205c9194a43906e121c2a349358d7a24ce6968d01096e2d622a0c5410912080a381c5a91e211a4e2578d1e8d23005401381248d17004452144c18d221a2c49984c08d171a446da802d0146159c345954d1d3614046ca8d4b1d4e15ac34985c7088e2b4401b83f911461ab42a3863f090e1c0c33249338b9e17242578d148d231a2c27d856b0ace1a4c051802d1b6a0ffc7538e9b0a0236544998691098124ce6a585c70d7a058ca9246919a960fe42e785c70b924a0456d8d6511461a42345c56b0d260fe4051802d0b9e171c2e489330a363a9c6a5868b25022b6c2608d651146585c348c46524823ab2345cdb50ace15ac499851b1d36103c4a088b51a96028c75385b30b6a152c34983f9005a171c2e4868b159a1a4475686a32482228e31e87730c151a460518ea71be209bc9318d648d1736d42b389330a363a6c207893f0e0e0fcc0518ea70b661524349802d0b9212c425789350cca2c043518d370c623ab4348868b114524d62b589330a36352c0518ea70b6a1a4c1fc802d126a1bc475684652676359249ac6bd0b8e172470288410ee627a430549338b9233cc3ecc4b116c51a4e1fe84450b9e172463744c18b9e172467543fd8b96172464240a39b6a0ff4b4a86931cd2028c22b84651d1a359404287d909823a6a3ecc5390a12159c710860109e1130699d81bf1aba36544cb85011d91028e73486932d2a36d41fe80a31aca130474680851a96173c2e3805d006a2c74054816702b6380c0e181ad040639cc24487d919dd13066a586d30c22171c90587d91ce6017401a81c300da029c0b3815b1939028e73483fd0da6173c2e480a31d1a10ec48f89330981) (ReplayFast.packedGroup 6 0x1f86a6b823a8f83218c37d475d8b3e0834a034717a4de49c4b26470f83d20faa349c951128d15069728700891b08349a1448b85da49220c1c63f083d05fe0c1817e887700d4925402d805a355219cc8010d550776178839880fb217c42d875e805b00b403e879f03ba15044148825104e17342e48499067233f421d848b0ebe216c5ae448b8b9a172419c8cfd091614e449a448b8b920ce424c802d00fa209c41288290a8207743cf85cd19fa10ec679882d0b52156c2468489293a059c4778b5d02f61c3a21dcacd159e14342d4848d088a106c3ae860a867300b403e879f03ba15044148825104e1ca440d81d7102e172424c843b0a42143428e85a928e215e46f68e4907f211140f881f30c461fcc9f6886317b625f42a58e030c1608bc1198b07157e2c2c51683391402169c349443b805a01f43cf8541093210ec42d875f0c46187437e443b805a01f43cf81dd0a82171c24c843b0fea54743af8db50ace154441488270916123221dc1dd00fa00b424c93f10876392431187f3298910ee03e81dd09324fc42a0802d0c524c3cb4b875f0fe62b420eec5c90b9601f438b843b0b9a34940ee854b17620d0c4998ce083bb17242e5807d0e2e10ec2e68d2506761dfc4138821103607742ad87c11976492432882c7048a269c67093b72b76328c6668b67097a0ae469689c510b6232c69888f307460dfa3e0c5c90b961c5c21d833f134e338221dc71700fa172c2e487e10f8234c442e885b19c210ec69647c18e2e207c4d88909134a238c03e88250b96075c0f185c9134e33843e08cc2934f01f42e585c91267218c49947e18e2e207c03e802d0e52206c2e581e3102e1724499885b10c634c43f08ce0903f00b4394881f102e1e423f0c825134a269c471898b0fc21f061cf83a70746300466691e9136e0b1c7008cba887700b4394881f03ae205c36986d908751c5e03e802d0b9617243cf8d2e8d271f8c9c48cc28a83172438b87c100fa209401687190a8237b434986010f3e527472487f327da218c2ad953f0962207c2e48b6316d62db45938b4715f22d3a3e0c07d104a00b438c85411bda1a4c2e48cf3293a2d74387c85b19311a4e3a4802c8a8300b428e807d005a1fd440d81d7102e17342e4854119fa171468a8d2b1a321ca442f88631a52337c11a8ccb0e1e27044848cc306860cfc5d7953f197116a62478d3d1239150603e802d0e3220a441288270b8e12642468d3d123a15b4245c7f5105a1e7c24585c4891b028c24a448b8a82086c2ad407d805a172403e897d091612342f985a919de147468945a9805a122c03e85cb0b92290c016848b0a3a00b4246807d0b9233cc2d486bd0d2516a638a871b0b8e1724b30840307a20a7ca708d431a8a332465a8373062e333a246c48b12fa01f401685c9093234242d4851d15ce347c6af87c1088a182c3bb848d1c05347e2e4807d005a122c28e84990c4618749488d1e8b530fec1fc83f70b513426245807d19df00b42e585c91487147468d4935805a18a471f448b8b92122c38bc5cb19dd122e4be8499091639a429c8ec8891725f438b81f309161234417853b0af11c5e222897d00fa00b42e484991c06290c41788310e2e1ef468480150bee2b3446d86ab126934261fc802d0b92182c6fe8629126a1d746794a438b8e00b44be8a430932380c22283f900fa17246a38d270c1618a46848e4919e5349e03e85c91a4d351e2e3802d12fa290c24c8e0300fa17246fe8d279a122b9a521c7190af207c40fa8a432cc134264be85c7093213842bc81f103ea290c420853f092924f6a3d803301be24f24dec33f137a26a47754ccf9a8e0be46a44af9867e522a568d5871e111e3e2e2947086db0db410f83e680fb01f44be470f8fc6168467e47038c7e329a03ec07d0b961724677443b87c2333c3c7407d8876126403e848d0e06123c22283f90eee07fc2e3802d2cc213ec01685c9293a35cc71f860a8e0720bc2a28d3c891b07fc0fc85c70932210424683f7083600b42e484991ae61304311861d0df22d72246c5470ade123a21dc07d03f213ec01688370d8a1b04246854707f61c6438187a108751c0e41b807d03f212342a3802d0e320fec35e86c10d8a13ec387843b88762be2248c33b07cd01f6381807d0932380c27d802d0b8e1724248853f1a4e2474566949d15a21e846a58ea72cc237f437c8ead0da63422568c02d09f652742ad8ad1193205ec10d8d4b11dd32662e48d0d09f62fbc2e285a51d412b462e387bd1a962102248c02d0932124424a949d19321e8457c4703893200b438187a115a2124478084948e0701f424c8e0309f600b4a4e855b027a1c0c5688491092a290c38c85671bfa3922568c02d09f6527403e8e53093214e429f8ad1090e354c73487ff1d592b463de802d0b8e126448e893510821ffc0fa85788e0700b427d949d00fa394c3de85c709322b4435e84951a961c0a736c5f70c121d7a724ce491d41394e03e849909f600b4a4e8e53088a39b43cd87a11e0224d431195769e0300b427d949d090e2be2736c02d09f652747298c9900fa394c27d802d0b8e126424a853f126a188c3af8d4b2cc124d67248d4b1269394e24c891d1aa636d435e903d1d5939262308eac926b171c420856b1d4101f624c807d126a247221dc62924020054305407d87f201f424c84fb005a)))) (q (q (ReplayFast.packedGroup 6 0x117c26a911108ca444c23391170d12431436a805b218a1e648878635045e193c1fc804f04ca0984883901f00f23b6c456886d0caa1dfc3c4911b0a3a156c0ad806b02ce1334262802b0df6216c2408d170b75329669a8202804713540118cdf20f930ae340856b08a11e6623e966e85935504992844c804713540118fb1005e11948898467222e117c8888227194a02242408799089e1a742b385f9214a3e8c88a8c2b00ea0fcc887805310e623141644ca589aa09146778ca5214a117c8888685011e332e9088288994b1354652910f218a2db414888c124120c92652c4d508ca444c22f911108fa33ba011c4d52232338401147998112120422642c996da4312011c4d520fa1194889804f1c96119c88b845f2222008c2b58799243a1354233911708be444483e80230ace15ac66584652226013c72582c919de11bc23e8481088a111c887863900a6329420c8913118e22d4684963d0c424c4c80f4d0989aa41f491490c516da0a248524cef88ca135426291128f331bbc23f84c28593209c37b8d090985008e665846509aa444c233911708be44440118799104e1bdc261847d19de44541648d138bf617cc3324cef899e1d623ccc02309aa117c8889541214a119c88b8ccb0b7a07042dd8465222651040278e4b19de1e64420962d1a1311f43ac479989aa1a244178809060e431480f82912535008e23384d5222e332c2de81c10b761a2442c8023105e1e64404402389aa117c8888467222e392c0278ccb08ca444ca2085bb10b20fe4420868108a2008cb134cefacd60b22670c4d519bf09a488c4ccf8ada06a42de4ccb89aa119c28f911689ab135423393d5242a146c7d94cc9878611f446d800f0022530c21144d588ce117c23293d51992004426a88db0a36332c89244d5a7aa146c9ea846709aa148489644d588ce332422f9121011e429c1f793d5291218b430f9021225626ac31a88ab09aa1c1c6674cc9ab624f5428d846719924f54667c50b225133269ea84fb099e0384b0e852124263322665d12107864472664c45f08ce4484810912d2252114438389ab0aba50ca663c61f2a9932e62b384f6996b094c15a4ca38ee2594264cc5991ab121e60968879252d325e1b494728dcb0cf415d86e497c705b41d281a086db21841b64baf867a4eea5b6c2911c692dae2e993b496cf0ec43d74b638e3e0b7a5a3c5f30d452c9e15f84ab269107561c382de81af00dcb4040d181a2075406b4899879204b444c4b1b83e20e6253dc84f14f52c2e43183e4960f1f0c92b449d896a127257cc8472a292b9e1a583e295a31fbcb144acd87620d741f14a95850a021c54a4a0dac1e3ee24e0c9c11eed282e5068a0b0055290e23184611ee90b2e07282ca945b184c11c4a01a08e116482249c1a36611948d049a78cf211424d2d17122d610a48b3471189461ac4388497d8cb6198430549518c0a17dc35549479ea244f422c913a926b1e8caf449338c0617d435148f38bde1092473c5f90be21992465c2312c7122863b8833490d70b441984821a782071240fd2e50df5093e435824e8143185ca899312809f389402780a11cbe207c41f83d3079a40e4410947f2731207e14f83cf07a20f4c1e68c0d1846207c18b8287050a391c300951690430f441e994a3067e53622f0cc25188e0cfc63240a1879e38940278eab0bc24ae49038d631d16117c41088a1014239c415d83d3050e199c17a92b51b7d2286712804f1d56228436a82711d4922861e6804f1d5617849038d63079e0f4c14392b91d16117c333883f105a314c95a86fb04da36fa050c2bb057230dc1d083a3014120860278eab0bc2481c6b183cf25723a2c22f83d3181d17860278e251c16207c2f08e7105ee17847388eab05ea36fc94d807a8bc30f4c1e78c0b079a303441a882d073e0e8c1b98c1f2c06391a027ce25079e07b40fa83d3079a013c1cf94b51c16207c74c8c0d1816397c1b983a11c8e2ee4172964712ed013e71294b5103e0f441e983cd2a4e389473894b5103e0a7c1e883d31142302402782f51cbe0ba4410404f9c4a52d440f83d3079a3034a80829f048a36fc139803106761784027836306ca2dfc8b18c1c91430a7c12288a100f60bdc13948a192ee391c752829f105a0f4441d83d305ea0c0c72f87ab1d620c5c3c48c968bc3382c14f881f0bc1208618b8e46903f0a7c1488e0a8f470f546e9473b8422085458d45c797c63c740cc8f44882b2fa467c859f19e50bee37f91e4809b013475140518de61aa2026c04d24263742026c05105f611dc02685d50852130c774404d809a3a8c020881f05f73a8c986804c80a35664760404d8ba21754751804d2b663b5a026cea3009a1864a488f0e809b35d403b8ea32b323b041f78031044a08ec4598051104221cc02982fb2922013478742fb89f60bec991847680a353040b2404d919600c411d88b1133a22cc44788ab126e22fc03b83ef044a35442e385d5104221cc8fc949b020e1ceca47805300a2013473f8207031621d445081e512be23cc4738b23289e1e8c7288eb71ad24aac77a8e1709b60e1420a8cc691c718646f3960a9043038406f882091971c2438388219ca235a477a481f907a20acb3486fa9037038428088178e0e13723f9c6252989178e03a85e18fe6178c2f0827da0aa09f23f9c23b0fc222ac2f388bf04f9) (q (ReplayFast.packedGroup 6 0xfec386834b14be2aaa0a5c3f707f62a0c3868a8a8177209c19d8341029602ec5428a5f150502ee41383cb247602cc05d91ef1552297c54c4a1d946628745158a311e3a0f2c3d896349477286c39488df073e009430183a506ba0f9c1448a4903ce0e6a0c8c19128022c344fe87290f5a363c1cf88251092172430385f50c0617f4109931512c6257c4b089a913161f7c3448ffb074e294453e88490e52084c98a8963135244ac51d8790a2571d8c3b287309ff720c43d68a33143a0f2c78e879112de1e341a186b30c9e29443e08a309e3b0fdc1fd87630eca3c720c8c8310f5a20bc42485c907ee0fe41fd816b03e207cc2a384971ff6167c4fa8a33143a28a45138213079604bc3b181909ff70fdc41783fb03e2151c0f388250f5a1ca46c78ffb14a23ea41d3896313ea28cc51489a9068630f27fdc39f07d13ece1ca839703ce20941f341918d6e064246fc3f507f20fec6c787ad0f661ec42ba8aad076245ba248c4750e52147475888df1d6203e430385f5004a180c2fe80172bfa29a410987b1280e0e7c05581cc88eb147423a8eb102461242576caed0e1a2a72565d4b712c1237e2c2859b159512461fa8a690b0a3f8223ac72909f60fec2928475073e0bb417c8491161a3fec7d980e51b1e1ec446f95629b1f1d74a03821313e9124642483f707f20feca00857503e220bc3d68547066a1d745148a1f13ea28cc09787630682084c917447590920fdc1fc83fb09223f347e58d8f1fa23f4c2cf8a2f13ea50042ba821302d607c40f9882f0f5a20c42a38497145211d451344918e520fd42488b0d1fc1124642483f707f20fec6d594010aea079c0f8882f104a151c24883a5074627d45198a2914a204bc109876307ce0cec917449190922ad45028a2115561d8c0978213074e48bc2488a50964f1ac459348c38e26230a373c85505761b9a894c2bf057a3e8c52889ff1a1e2a32543c0b9016e2a1a5eec4a70d622f72887c33b221d44863d8884b0fc544760fb8840a22f1dc419948d9862e0b2c46c920920b9230e07282cd86e60b3446192aaa22b05e41ca511181c23052887c3e70361429e11286170cda517411d50a59a1e29422f1c0310bc541f630b951304752c6e43083e4958f0b3c1998331105e2c6a543ca871dda2b1a82ec6392ab14156417880895133a9410a8a8901aa02cc7744a8992622a22827caa70e1a2bd2544cea524fe2a226bdc3f907f635ea81cc5b90eb6203a810c3f707f23b02771c59f041a212477193c926292c365178b0d14693e8e5288fa31e2a286a80fc3b906be4ada7d1ca5115ba276c1048eed0c0e17d430185fd07ee0fec52e8a810b9e02e44d98a45079257e42548e8112be25ac7ba889910ea27f4093813526ca299441385469eeb0fe41fd816f02da29a4574cdab14912b76afb8a509423082456e8ab114222ba42e780b9078e05b47ba935d27953dd61fb83fb025a04bc577caa10e1a2bba7a2c1e707cd3cf642785d695cf08741dc8ae69e730eecb3d4b099e722c244298b0e9e7321344278b049e2b0d7468c43bd843a0ef49624b0d9e2a2c3278eca1f0e1a28a278ac58715fd3c461fc83fb2a9d3c3e3589330945f28bc2c9859f15f528be517858514553c1604c8be29e0309d447b4ef5859e0c2a776c6c91dd92056205881526c13bb61fb83f9018a125a775c1f103d20722774c3f707f21af424b4ed78c0e17d430185fd2bf13b0635e848e9d6305eca004eab8b42162457f4ea5a7ce276a751c5831591204606288109d33086c08b81c89d170b3c45046578bde17ec32b881e8f4b1d8c1a194610f4a1e4273fc21d07720722738c4b30d1e3ce2734c213164623a494b4e5faace0c4a729c21b285d394682e904e86ab087c431835507d539261d192b09c8f0d44add4e3f8ff21fb44204e358c46355270bc54b0b89382e29c852c9c07191c3bd8ca69c031a9c4e44de78fde53a26e9c3a30fc937462a58ca69b7f167c10693589b73191c3b78ca69b6b1f9c351456f8ade14b26bac6bd1b4935ce33a8677108135a609683412891358e64e95ec9a4f349c1f44d098d7e34226aad2b30c1619ec1594d53854e0e726a8c8250e4d1f569ff8d1d0d3a0ac23a5c08701121a1a224c0bf08911cfe39f874b0c151b6636c86dd0fa91b668ce86d9235d352e62a93d1192135269ff869c9a8f20941cd4d45846201741fb80351e29350e2328f3c9a5b217c2a04d2ba3161702670c67b19c134a603b809e9a4f07ac15a4d1f9a7e0c2268cc3b9256d345637e80790d56342642d870099df209c41b870099c34c6c143808705691126224891c99bf1ffc9f64ccb80da00e41394ca581723bb4a04926e96db08342c385dc91a7216c98344b7896e5052460c0790df514f63bd95b889e7159c5a844d585fa0bc492440ef81de159c28484f3197214f43008ca48047135422f911100460224046804f1c962304101815b202123060b390108f3311f4262460f8a3a1e6c2a8402389aa43143cc907d08be444401184652226337c76d901f04d6441c12690a50d0a1a742408cca849b1b5431b860f16da0a44460920910da234c1268655067e53aa66fc0230daa18dc307846509aa444c0278e4b08ce445c22f9111115622b445f886910da2db432a90a50efe1a1434e8db91a6a11bc240910f00a61064297855902ce4cb23ccc0230c1e) (ReplayFast.packedGroup 6 0x2adc397868f2365159604d8a608253026c0948a6082d7374c98e8fa8825329642b286070bea026c0b5875f07da0fd439785a1235a0fb42b28a590b421e540948a51013605ac2dd85c50c66209498241298e6204a442287312be626f455047b1a366465c22f8f768f2b0fdc1fd870d013615423a0c34120dd1cc63d982191c911cb610c884f0686326a395c57f1d623aaa2b2c16b1501128625085a70b462baa250cad70b4a2b220b5c56507f639ac50d8a590aca3c442bf8d7b03e60dc41f6809b094205ac4278b091dd21caa0b5c5651af6079c0b58a5110ba2c02395c9eb01322842250c3ed0e562144250472b9cde29440b5c3a10aca35ec0b589db0c0e17d430185fd093a57e205dc84d01751c2e1a182112c991ad62fa86030d4d15965348ed715ba026c35a8fa912be253c52c856514ba3bb453083ed247a3a94754833f0e611ad62c08ea283c31344ada414b8d621acc0f08eed029518ce1fc83fb0afa54742ba447381323db20d8c907110e24c204dc3ed013606342a58a64831b007c00b806c81a70eec405409b9dae026c25d84ad13c1026e4ed884f013655d4239821728ce25948fe86330b721474385885b0d6a29a452c8a1b0362026452e8eed1dd228f40598ef901a629440c688c08d6b216c40286b48e170fd41fb8dc7099a10340b48b7b0f12467235aca6914b2286c0d8809914ba3bb451e8ef926062942319c09b2aea0fd41fd875b023a14b2250ce6f14a112464278d8488eb4c242ed44738b663c4221bc21313a106362fa85fd2902199204dc09b1dae0d8c540818d086e3bb42398eed06c6181c2fa80250c0617f453e8a5d210a0cfc522825325c60b3c14593de88e70864424854b023a0e7c1d383a31436299452e8a490436128409385df0a3a258c1868949059e4d84522443788e6086430385f50c0617f453e8a75147a0aec21b44739092276ca3384bb12ca47f4544418d9502026c1b18ed714a2087c1f1847314a252047d183b114ea21242e486070bea180c2fe84b923a6259c53e8a490f660632239ca5106c60834a3983b9143510de3598bb4863b1adc18e43ed8c0e17d430185fd14f906c61fb83f908de10cc20584c52369064643192ce82530fdc1fd87630eca2bba093c3b327f902ee3298d3681373b5c1fa83f907f602ec5408127031204a452c809b1b56170429680f903622bf4a508fa307da294204dca5902522a04093859f1092083498a89611316226c4af88f1031213ec0c88a51074e55e44968ab50f662f8c75b92f11b1e495404d94ae83230f547d1859f10923dd40c843ed8b3e2124106931512c2226c4b1889507ee0fec1ee8aad07da053cad1812d15d90fb61d880250c060cec1f183e50512079c6a343dd874a4bba0f0c3f707f62a643868ad8836321242cf816f041a4c544b0889b2bae3e8c0c8c9db041a4c544b585c9147a0f2c05b923b113204bc398418d947a0f2c359912b12e504a65408127017600a400f8025002e282c2cf8849041a4c544b0889b03120fd41fc83fb13ae3c1404c8a051b56283c2e0816f274214b2093c6070bea180c2fe95fd1502212405d85c907ea0fdc1fc83fb0426049c51981230a5a15fc2da931515a62bf44b1895f112a24acaba8af30e1a2a940948ae3031a3ba424b8b0f0d5e01e4738418d87ee0fec3868aa5025a0f2405981eb03f221d42a389f102e2209c8f08ab50766443a094c4ad025a084c77f8a8d1f460cf40a9412784262a0442480bb0b920fd41fb83f907f6049c4498895128a258ca429315093215fc29681231e3a28bc6d594010aea3b2451081f1105e289ca43854708e6252c5144127950202ec1fb83fb2c12049c19d83410362346450f4127842621242e484fb07da0fd41fb83fb032214b42bf931512c6257c4d4894f1ad2054c50f89d5024e07640f0812f025216d454d8a97153a151c3d8935126421d844b78437031a1e443ca863309b61cb4a3a419181f2048c0a7812d143d0636385872b0f2102ee39480bb142e2c44109884f031a14747588aff03224c542c18ad68323258c4d4819106760d0c68c8a50831b02ec5888a170e5228d428e884f042617241fb83fb031a3e8c54783cb07ba26bc0c88341154e1c3457a812f08ea257c2488741016e27ca248c3cb15fe50040b589f3016e21d223ac84f04264c542ce8ad687bb213c10983f707f20fec4b38d85290a2bfc24c94010aea3b240b581f1105e2b947838547025e2bd20c8c84f07ee0fec0c8418d909e084c1fb83fb068606340c8c791187a1d94827418d935e26c44b389091b0a0f7435a83a1156d02ee39484910a3a02ec7d18219031a06444fa8f1d06865584512419187f20fec1d395790b3e363c1a187ad0f6215d4507418d87f20fec51983a70b3e363c3d687b10aea2bf205dc47509221474424872907f20fec0c88575161a02ec52890bd1f52258c4b0896b1352262c484818d14662bf41d39120831b06344fa8f1d06861e420c6c3a729c644841a18a0e81770fec1fc857510921ca42e488df073e28ec41388630176285450789f513fe284c3d88d85074a0f2c359895f12de1d8c3b28a31140502ee431839f07f60fe42ba88490b92084c98a895f12c2262c50e83a5031a02ec57e8b0f0f621f7c3478ad28177084c98a89631352218c41380bb187a1e4c3c887651462194c5514a3187ee))) (q (ReplayFast.packedGroup 6 0xf4c2fb955d0bea58f440a854d1579249e1b18365140e514456048fda90608c411782af03d650da475d483046208bc15781eb10521cc4a1c8ab88f2b0de410b8a3911d60afc9a68a390f2a23ac15f82330462431c1b990a091d7232c538479594720de43ca8233045e08c4a41925d055e20c45048ab290ab1cc4117823124ba2b7a3cac217057e4d341cf8795148d0de651c873115b6232c58186b10b9e08cc117823129060abc4f48893106e20a441880b303e607ac0aa839d153e2abc1bc9439157d0de61e48233045e08c415f8855042a431c850907906f20c7e1bd831f06424aa2465c22f04624972462c3bf1d31224e51c8731118a224c4f448c594721cc425f84ab15b5224e25389e2910b0e8c523479f94320e845234795846608c41ca839703e620c44654791842a2c9a3a0c3a327011cc606286c911951a4e34989ca8e5717dc30286a68e1f12ecb1246b586660cc4413870e877b1d6c1de8e6f0d2118ce08e830e831b06140c64607846608c41da92e88c071b0c15b45fd905e209c1d88f45073117d600a801d00d90fa61f4946a8bd3213ca5345c78eca04b444a88e51352053c94b879101f2516a2b2c53926a5137e3cd879f108110ce37686f52cc10fee701935a87f343dc87f8fa7137640621fbd0e72c3e43aa1fac5c71e950fb67b09177032e3f3a1ecc20d041608245a7418d846608c43e4839c813708342ce84b501324522014c1470ef655c2012c61b0d45007e1b5866304e5005e04d8365031a005c3038029004a180c1fa83f707f20fec89c913b227e007c1478eed07b215746d582df0516441c85680e50e2629744dc840b118a24fc26f43d9803e3bb41fa809b06ca005c1fc913b14ba29a42198a58803f00943018289031a007c2fe825d01360d9400b83f5215a420c866829114790eb642b934a831b063404d835b0aca593c00b83f51d4a43320f0c76903c1005e00b83d9075a0fb430385f50c0617f41fc83fb2bfa1ad453095f91502165c96c839f07460e9c5248a1b1b5605e42dd8e98802f276c1d6809b003e00941fa801707ee02ac319806d02ce058c2f4854f0e56198cae184c51dd21af40f9947f1af64b32395c017004a02ac2fa860307ea0fe435384cd232918ce00b802501560eb41fa83f9274a17a61ec8215075a2b3c54384bb110a51aa1ecc09b14a2343c0c643ad87da026c30385f50c0617f41d68a511a1e57f21d6cea51dda0f6c1ec83ed01361dfc1d691e50bd244a45098ae10a9a593c31945e99dda47941f6809b13ae27944f589ef0a9a593c8e989e70bd227721d6cea51dda0eb404d46b58136153c4fe463395462c149e38af08bd34f349b04565a14a026a283c85f0cc61eaa268d6710aa5128642c93be817302e42548885299911ae47588ac88d320c440543ed803e005ca9a43e9a3fe24c21d6c6bf098a541a173c5e90f55052e42493148137026c52c41298eca1d0204dc09b0296126481090808137159404d82e70942159409483ed0136181c2fa83f507f20fec1d6875f07d216ec6d58ab70e5e465a1d6c129029612841d6873110b60fb430385f50c0617f4afc8a491e7a1efc4b08809124e1a2423443e987ea0fe48c843ad89420fd41fc91910e521f34250856502520fb41fa83f907f6200c8c7916908d63dac76b8f3d12c6250c28380e1032a00bc1d688fd111e04040a483e888d712841f686070bea180c2fe809308d624a44b28f3d2bf10b9e2bf88931e220b9a250c4a102520fec1fc8ae88943128404d84d10b7617d4012860307ea005c1fc86ab01562722268c14b1dd207cc77680250c061e5414495d88943128452e44b38eca0cfc3c844a1886629a21f4c09b0ab5052e0a58a7485cf12842d0872b1469052e2b281290bea180c496814b0c660b9c7888aad0b1224ca173c57f029624b42b2812907da0fd41fd82e72c1a0fa44de92a1136229445588945067e3aa21f4c09b0052005c1fd8e6b24350b9e2bf812901360fdc1fd87f510060b9c6bd8ab103ce12cc1f48a512bf61c342a842e792f615fc2b2812901360fdc1fd8aad0b7a13449508aab14a22ac438684b32bf5052e49683ed01360fd41fc83fb1b56052c35a89af13aa16f49508b8d14a20b9c4e849d5935e1ad41fd83f91b5615941f6809b07ea58342de92a1171a294417289d1867e43324d7c6b507f60fe46d5809b0b751ad62b285f50c061ad4499c6a712651ad61fd83f91b56224a0a5c92d0bea180c0a586b50d4e26ba4d8c52f0136045c2aa49af87f60fe46d5856507da026c4d789b112f613f4268893315fe2a742de87bf136d1ad61fd83f91b56159404d86070bea1d7c35a87bf12f6134454e89b7145616f42d1893292f70fd41fd90e882970fec1fc8dab0d6a4b6c0a5493387ea0fe44bd414b9266052c496856507ea0fe454e858913a225ee880897b21e9274649683ed137a4a845288aa104322ed24dec09b0b7926c61fa90f0926724b42b283ed0136181c2fa83f707f61d7c499904f135f1cbc3479104928b0fdc1fd8aab0e1a2a42496c12907f20fec5748633125a294415f89da925b026c2fa860307ea0fe49508c6d0b7a380246fc82f1015224e2ca858915f51e560948a488e630ed4524463387da159404d86070bea0fe41fd875f126618cc6d58eab0b762a0439791dc8c67181c2fa809b0ebe0fb42b2812907ea) (q (ReplayFast.packedGroup 6 0x122a3cbd33f04a61e5c1208243027e1d0e4eb8a108e631da4ada4607874652aa1a5c34b0bfa297c19a88250e61077618181dc8bff166c8f642238ea61d0c305418d8422214479f401f879a218cb35401d85be0b84ab2401593b2079400f83bf1432005400f801d0c0e291c0b681e5073e18242fb86050bfe57e442b849d14a9007e00a8a7e803b07944a28a4c802b055400e89d9057a0ae45388015149900764ec801d14aa088c3e68951003e0634431922c831b07940aa8a7123be0ee450c401d893227640c680150039088e52681e5073e12dc535401d83ca0e7c30485f70c0a17fc52a95f9096e293200ac01d002a5204036418d94e207940c68a190772055435981e5073e29341118a54831b06340aa484788ce43ba31fc215168912de25a859b2681126e423868f096d0a6e26684948173164c31f401f803e02e425284b1158902e64f1801f0936277a00fc9d9003e29ac52d8155057a085c05c42238d1e52620c6d1df14a9007e4ec801f1466088c5358a19031a07941cf81550b0e293415c93408447007c111418d948e0634533422383ca0ec4523401f946629c411189d902aa0f2c119822d045e02dc15c8a1914b629ac526820902da173c00f948114f227e4427948524ca0a6a111ca3313b228d453582231432274c9cf4a3594d628d44a281e4946707941dc8a3314d628d60f2839f2b5e2932519c155146a28cc4ec4a3587720792519c2b9149928c60fa81ed2c8501960328d96945f06143e4947109ea0e62069c85d0eb6034a4eac9d5038d28ae50381c69453023c342828891f7030c0154815867e330a3f9c5b502f6205231fc16f264223ecabe44878cf2189431f88db001e0044211842508a2121c45184c12482210433288590fe5289e30c8e93291a08e226ec0e109b928963de880894431adca0f4a1f906e20a43d54a1d8c16271c3324a1b844a37fa50bc59b1ce1222610788891319190e321963e8d271a4c0f04017802e34b250ac0171aa9284e00b8e348e7f005c39f4657802e195a508c0172805283e00b8ad081af005c06b497d802e25f221dc0170875130600b84c09147005c451481f802e207a0bfc01702fd208600b88208a83005c2a04a0b802e58ea504c0172c51281e00b93c0940b005cb004a03802e588a4ffc0172ca527f600b965893eb005cb2e4115802e04524f9c01726d527c600b96788cbb005c32e4747802e1d1a0e9c01703a527be00b8bb693db005c5d949eb802e576a4f4c017215505d600b817493cf005c6af49e5802e37824f0c0171b51277600b945493b7005c9c249d7802e4aca4eac01727b1274600b92fe9387005c97249bd802e493a4d8c017245526be00b92949347005c942497b802e47ea09cc01702711ab600b86ac8057005c015460b802e182a164c69d0592586cb334971825e3e0a4a2c3bb14fd250e119822f069e4b8a49fc8310e0124ce0fa911c82d7212c0b5422b841a08aa14cc21505311d0642587408dcf1acc373484d909a410238bc2190e2d18ee30e863a925b0d4474549298d7e32d20eac0f103a9249e01889a290d7218c933473b84321cea09fc13f10d511263608448805b00b46cf48fd805a38c2449c02d1d2921e60168ee690ab00b47274813805a384a3e8c02d1b951e7e0168d6c8f2b00b477746e1805a3b322fac02d1dc1171e00b828f02aa4be2115c84927ad04ae115812a8b470f545b8453d876650321f0ce45208d0ef61a1916286f712ec91b43618b4658521a9c20716450c861a091e0863f0cf481142bb90a2534214dca6312d614f444c8a4085330ae41f041e583ca17d214bd4850682171c4b141e583ca08cc116811711f90796190823304620aec9748155045e1e545238a1914d605b4106829b112641d41bd8299052e0c7c52081e506a6293218fc155052e0a642e483cb063e215c370429b8b922864106823304620aec9748a4702da05541e5822d0f3e0dcc1bb8a4d1cde0d844fc8a79109e0ef419d834b14821d942e38879053625c21dec2bb046608b418583bd061107962e48155079608cc1178857268a241c48081e5102625ba3cac9d90576055415c86e1abee2932190c2bb2bee08cc11882bb25d2055452689d90f3e0ae484e42bb8f2a08cc118892714fe0aec42a83a7072a05e450c42bb857629fc49386090bee18142ff832106c657f2190c34d14820d9453c833b109608b4108892913850aee4938a7f109605541e58233045e5574327893313f2084449f91170cc62904538833d0d660aecae7892d0dc241cc70f90c112021f44190896e927f24cc4fc8a7f124e08cc1168a79068624b4184830b074e39b40918a18926708b41198163061124b60aa822f046237dc86549298b8e2412493c795149923f61b1830891d708cc1178359222d224e0aa8233045e08c485190c3052241ea442c02d1cf521564428a4c90271d844094815843604640e4479586ba08b4119830b06120d842928e6c86a708cc117835306660cc4413873183d20f9a348c8490bbd0db610f92c486c359541b040b990a602e21b0c233045a0d841b6830906161d543484379855e20a40f583ea82ab055451c8731119613220aaca3906f2055444988550952232c4f6415593b228e43ca9483106e0554414881515264d942fa481594720de43ca88eb11fa249c118822f290620c441e882924ba) (ReplayFast.packedGroup 6 0x149e026871e894f01349d74477809a4af2238c04d138d10fe02692ca86c301344d742fb809a4902101c04d24d507de026921e83df013442041c3809a080a0c9c845237d0596026966b204d046642d86630e9e1284417876d13fe202202ac385059e34ea026c16500aa0464026882b0ba620e428d85510aa64c8c9b841658a62059474b85d523c905960c98e8f1d2e05946b384592b323a2423885d51c5203345aa416582ca3a5c08c804d107a20ac0f785d51c521c041b08e6307d626b41eb81c31ce9064eab781659d2e20f441585d505f5015621f84a700aa359c7618e8f0232013441e882b0baa11dc293956b2b323abc74485311d2e1be460240558232013428e84a703ee064c0b2802f00a907de03b807503ed015608c804d1c12129c74e80e12b323a240c9805500a614cc7318477044e0fcc4338873115622f4b46905d1b860c5c1788e4a888324344c292468387070c22045d18e120c5c99a92171d25162e583860a808f011ca6d45338232013428e87328a4f046428e804c894f0464293804c8883046402685d12ae510fe08c804d0a3a064a18cc90d126e0c62205c31705950d860b485d30f521562005c4410016205a0fec6192b4907de74785331c1d064e3d092e6831f165c2c08c888233181463081930ed21744302811903fa04bc45c8361031e15fc419882b01a61d6c405839f0816215c0fb936c88174cdc5f041fdab0a2dd20fbc33b117220ac419857f06c21d6c40386a10d3e181419e834303fa20e428389ef1965064e08c818f0c0a20ac41c85d103260cec0fb858b094e4b3c2058343087e1d5428341f7823215fc0f781f71119064e08c857f03de07dc3398193111b22344fc41938c0a15fc0f781f70ba217542c5843f024659540e4840b073e064c3da4787824639fa339d529023304644e9443f9a0a3442205ccd70b0a336a0c9d5dd0b0a421467441198c0a15fc0fb85d1023223143c3411983260524302857f03de07dc2e885d509f604649a781c9251614c401a9599015649a45ad806f1b423b3c70a8eb90ce60efc0818cff11162434205843e93a7064c0c786050afe20cc0fe882b10720d8445c8a230a9e2fcc4ec833b13a62f8419f8bd70eb654fc19b880704b627424ecc1930c0a15fc1b088b9106627640698be093b322e41b0857f106620ac4ec839f262d276684289d8831f18140c78c6093a722e45198360831f063c0c9c6050ba202c20c7c18f0326274c091858b8c0a17443c38d011a1a162c67949d38326063c08b818f032622362bf883310560efc091880b0e9e4b423c3c7870b2e1604683478799f2161467844a7911a2e9a0c9c6051781063e302857f03de07dc0c781c7178215fc0fb81ef031e071c0c985d10c0a276425387870baa065c2618d6e917318142e888b91a1a34042c98bee917328e45fa858517d91e1e2bf81f703de063c0e389d90c0a17442ea878703271814630418f8c0a31840c988b913a6063c30285d10baa27643c3c4a70f0d274e419882b0afe31aa45cc193031e274c6d8418f8c0a31842bf8193031e28d42e88605117128e62c3859f1a0d28d6419882b19a6201a0c7c1930ba21754945857f106620ac0c78a39146a3b7251cc193031e28e430285d12b3928e62bf883310563bf451ac9d30eb6201a519c8330afe034a4e9c6050ba24a3c45ccc5f0b0a319a0c7c1930c0a174445c89d3031e3bf4302857f106620ac4038f030fae140c67c418f8ba218144e9818f1d3922e62e885d52516181476984ff18b5064e2bf883310561aa40c9880b077e22e24e9c55f09fe33c245cc361032615fca6985d10ba6134c27c8f130a59129e2538bf10b0e340a1b0c6050ba20d8445c85992bbd22e65f6858117d1134e30085f30d4d064e35486890ba2175494586050afe174c0f781f70c46200435381c90bf21804a69943509f24a4c0c98d791172274c30284d30b0e2f024e9c6050ba2317a0c9c57f03de07dc0e485d10baa4a2c30289d30326366473b8ebd033252a20c9c57f03de07dc0e489d908e2064a4ecc6050ba217546748ceb0b0e2f9a0c9c5d50f0e15fc0f781f70392064c269c6050ba234045f7855f033239f20c9c64f0baa134c30285d10baa157c6818bed19d21ac40c9903093a707dc2bf81ef039218146ce88b99cf206645e04605917218142ea8a3308aa560c4e988b9146618142ea84c308ba11547898d6e93a722e4519845b13a627646d68eae917317442ea956f1172112a519ce8f0c0a175426189d91d9e3c4c2318d6a93c7189435346058c0a20f441585310e0118164f185d50ba218142258a33261a3a3a519c9d31ad61bcc2318ece93c717542e886050896115422e845b1466278c37989d3261a3aba4f1c83d1056278a519c455107a20ac37d85d52b02131474b49f9877e0722302c83d105614c4302845508ba278e74b89e31add181630286790a623b3c2318d6b1d1e20f441589e3a61a1c024efc00f2a5d181641588b913a61814757845b1d1d27664ec846108b63b3a4eccedd08aa3bc2302c5f10c0a1804986881e93a7274c6be845d1db9274e233845b1ad522e62f885d10baa4a2c22692451d5e119c6b343618ba20d845fc8bef0b1230021b0c5d11d960d84679476997562b52389c76927ee1cc429b871311720c922b7c56b0add254609683bc928b2124821448b85f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1e3218b069ad70fc4853418fa89a063c63e4d67abca403a6b1d19b255e3dc26afc7011ab31af44da4d5582fe15da4f4c1f513d125ee0f8809112f5351e311875e87270e4c07882de9a7715bc6f44d2d82fe2d62500ca011e6134a69d58968802f217c67780170c461eaa22ac46308aa3daa688c3c11a0f0b3cafa4d058ce61d7a3bbc7770c9915ee2bd857d0a124b0a67fd4910f5533e6014855899e306941e04b6387820b845b142878d060a1a676c44f232933ae7a9914c99b7336c7af4ce990be195ca0586fb0f561ae41114ce38c52236a66dc45f22d1336617482f50669335e31e877c99a7022c145828902fa1afc5054cb584b62ea2659c85b101132be9cd95c299571c8c1854ba98d3e1a844d18b04973f1fbc33b86aa8a83216c3508540973333cc6ac8cd48b7f2ea42df8b99173d16fe2df8cd8964f2c9c1f54c9b8cb21bac379861b002a326c3054c9d8a7e123a64dc679123a2d6a644cad726bd31b630d86aa803f0f3400f86730a5931ae0629099187b1334a154c05909e4b84a334bf9861e01541e04bed8a961df4570c67315c12fa6010828497cf1a1c3054add81160a2a3e1c39d0f862b72399c61b2cb637ec3fd87ef0e652f8616783c0976f1dec45c4bb58f861f1c4be4bb3879e07bc578c20315e12e9e4178ba683f720ec1e781fb0a8e143ca63850d061d2ae655c87a8975744f43c491a0961f216c58781ee86333efc8a88f5522960c648a9418183020f02324c6490f561dc412e4ba78d0e2b5a5b8d4c70a592d8e3e4951896ab0d7485b47cb907a1f2a1f0c3e120992c9e42e86a89647216c37d418185d20e740c0817d13d52c663c48e54962306ac38f94e510812c3e32184250ee62742586c6f925852c2656c8de7084524fe412893e960f019421247fd8a1652fa2e1c51b0b851fc63f887fc8c0b37cc0f595e10bf21812582cad703dd2c0e1a882230f552a0600c8a80960317142e085091b552bfe3b8835109412bf642c85d495f71dec2ac4af5a79a5182276c4ed0b752bce33b8af18f86182a540c00f15012bbe5b587770c152bb60ed809a95d705a41394ae989a2156a572d50b0a5a14ec2ac46c3995e1b0c6714ae384262c62570c6f90a592b7e1b1944a95bb1f1c30549d9807e49a23fec7fd03dd16fe4ec85be95b7542c0f745bf868232aa277c4ef0b7d2b66321842295af1de43ba860a95ab1304569c17f0af52b461458acf8c020b7a564c68103dd2b165b592d69583088c33b84de957f33841584abd8cf6182a2a1c5430ab10e2e1c5808b26352ae61c581c2939f273c8eb4ab78fde1fec0f74ab5940a2032361c341174108d636189d7046a0a2a559c087018d2ac625086a8955f086c0e24aad905a20fc37d4aab83721564705855a820f4c040834aa98d561ee43054aa790be088c552c9fd0f55057e0ac815f03852a8e1f183e503d64ea2550c80b105e19344d14a9f907a20cc3554a9d8d3a465254dca83105e128254cc08d2a852a5e974921911c12a5691082b09527287ca3f4a9183ca07cc0f589f503892a3e3139476951b216c4604a8b83ca216c0e986fa94b329647b24a89848a0a7c293832d107a182a543c5c10b8a1304aea4a85848622e4305882f106e1a1a541c74f10b220222c5c1e50486162a540c01b141529fe096821714fb504ca274a7983e607ac0e44a75905e20943d54a71837206b40e14a6b8ce6149c1884a698b6a08840e145358c4614d2533c6230d562926350885b08661f9c5244a6593fa0d82531c5ef0bf23452530d4e9273529768088a5b82b6059c0e14a598f123da20fbc67703ed295630d94f70cc929461118a1e949b1c7c0554a49887e182a523ca0703852916074802a94830f3c16a871f00550416082947a947b2cc4596833f1681288e51188b294771ab42a34a3582fe15e22bac4c10ae928ce41388370dfd04de00d80f7026e2c72511c02f111e21fc99c4a1d8cda543250dc053143527a641a857a92db00c46944921823a0c3218cc0e1032e00bc18c888b020d002e30a866d07e2157c383896d0bda2484438800a938f3cb481781971f1d06960c0817d0055057601e815702ba1c7c4e380a9034a11da4ecc33d068632ca4eacf4721ce116487249b59b4a570a470c2430d55227e87395eb21dd1f169d88e808f6f1acc15e898c8ac712ec1d643c790be198c9834381a90a49c4440434b817e132a165d56516a1067e1e9821b11de01ac503412b821a046c2e34045888a1f14022849681fb0b3c1d8834a81f7152c014400d8f6e08342ed895f129e26d41f8816f0ac6258444d88f112c623941e3884f19da067c1c0837f113e01dc07e80fb0256525491d8941001a2384a2782ca93a70a040c093970565271e00a871f007a276c05442b78b8e0ada4d7c02f032e48fa4d6cfe11fbe13f47f348c58116070a45ec7b3074a1d7245cc34d13d11136227844d0d0215e211cd6370ebd013630b8238803f013400f4065809a0192321c04d0c85223602689d490e7013450e4487809a121a219c04d0865137e02684de908301346b1483d809a35ca41cc04d1ca520ce0268e3e9057013490e47a9809a2a523b4c04d16c503be02680ee8eab0134a0c4733809a58f208ac04d02291c7e0268c9c8df30134b354673809a5982302c04d23c5175602696768ba701347024533809a3c6a298c04d2a49) (ReplayFast.packedGroup 6 0x3cbe81d8f91032e3cba63ac2cf1a0e20bc1cb4c3998ea31241d18c38a0fb06e40d68840a0f719b483e4f77898215f27b7c725061d3c8e7918f6f1eed41e60f981ff160d41ce42d8fe09e973d2c837cb3d01322f2a3c6c84f2632213c3c6505d827a1d52827d3ff2b19412ea6387c916a141166288c8d067e30b2820c9ad185140c64d1880888e712c4239502790b6074c37f4ab590b62ad2811cc0d067e302263dcad726b530a66148c7b067e312a810c5991d51231604388c49ddb19cc72f4699895a12c459e44a7894e3bb2026c69924be013255cd5e115713b9e59984bb18c1337629f8ee6956b005455a4cb7996e0cf466e4cad86820d0c656500f940a4982806c75b24c13fee28e8f109fcb217c7f0d5ef0df53f7e24081c29fb7247477080c308493eb65b7833d17750ebe1d78b149f47315c1d68c8e95972124565814a875f0ebc59844a997962c7c2548bc2995732ac7834f838cde41f27bac54915c2501214bc213052d2f962568b3297ab2c545a08b3d28a22cb25b9c6fd11ea1f022d1c5a317aa2dcc1a08be49c03166c7004f7196620eb459e4f6b811211424bdc33306622b5c0fc867912f53d860fc897a9ebb2cc45a0834316293d4e04481c29e9756bc7a2cbbf01322cc279fc64d17653cee8068b8a958b53845624b13842e08345894f1d8a3e147418947578e8a1d5c3054f1ba28a45042338f509e2319cc70c4f07861653d41894f058d7e246a0c1c61f1ab9018603081829e07117c8a54effa5ae129c95c446b869211ac11d4efd837e02b26ddd66f1b750f9e10f886307cd3be69e784969de34e747364eef8ba6182a6ddc651083e36ec32383369ddb4e8c3054ee987622c2a773c1ef0c861df239ecad706651cde07682de8bcb1cf42f2873699f7218c67d446388c644f2770c9e7091d3b761d68c529daf4bec4054eab89fe45b26b1c849048d27364e68a43948646ac2328f7088ab11547558d628f971f2c0e24c7d98fa312c1d38bc49da73cec8234ecf99ea08ea51cc1f114713b360dd81af03853b2e33c8d349c6305fc2be4d398da63eb25fdc1b70356070a5d3c837174d03b60768e30935b2fec4d685031a713b2641d882d0f553b0e4f384969d7b06547a84eb99e463f9422f8fda9b6b188c41e8db4997338843008cb8908f3d1c42390ea9d1f3a3c8724eb190b21eaa564c8012cf519f633e8ac89d5f1004aad84510a1615e2755cf6d08ba46321b0c361156e0792752c3d10ee220f2751cf4921e6117487c4e9da3e63d42582c3d116093a668bb8f7f032a3fca74bd42b15393a3e74790ee9d2b33d411b4e8f88be3d1a745c38f2a120b7a744d3252572204273fc77112e939f61478a2897c30c4c5f0830e99eb00c40198f22994331945c38c47070231822bac4e70ae92e966798b57097e33d2372cca119ea335465886e5174939ee79c86a89cf3275c15a4e779e8e00bc7d24e758a1e5512738c43f0c152d1e3008b4695274114825845d1e6128e60f481c4942b198c549411986ca04620c6c34303191e5e1a687969427005450a4a11802a284a372c2110dc920860f28820822b086c08a445589321152302c2a70c091ede25e87b69413167451c44b390a212ca3d2c8510f49246ea418a109197232c50444a38946246a4f6c77b13d926c600a89b09cdb083493b40458d8201124e9c0bd13a51c8e42792dc895712ac99e43938e460e4a731c5670a2217c422880210be613da72ac6a10d3e0054305443f848a10fa729c21b2511093e113824e8dcb1acc3724a7b80620b024eec3c914f525d64ba89dc83a707940e94e4f8a1a533a6d4cda918a92f9e00a8be69c97218c9564e49a1d63dc4066919a87d312ec1f44e4591c209ca71fc6ef0dee24ca673cce51092339a4edc1e513b62aba22ac4551ac534e627f91a695873d1c873846521dd27ce4ba89f288c745042318f50877b4db41de8d388d872b0c3614e359a5a070a718c0f1038538a642f87aa9c3f0b541ca4d219096348270ac07b14d5384e5b883109c1f18043418cd703dd382e37c857497cf270c5f34e058b3638125fdd1ad234626b220acbfb082938269d685c0882b10542cb859917e93816424931f2bcd38064248acb0bb92ab696f85e893a31a8442d89d113462daa32bc6632aba27fcaae885b155a502c32b8a9308e21cfa6ffcb91191a0d0c628400d8b0e00326b6c85f0e0255746b64cb590b6091414f822f19692bbe57781ee9b0b475c619431f9b0a0c7a6d2d57f19091e4e0f2864f0de628146d2879297530f4442d8ba90dfd37de4a88c509b5732541d18c429b2f365c5c2422b874a08aa6bdcb85172235ec6d54df387464db25d1cb851722365c5d14de79b1e25426f0c59d0bb1203642d880c9b1f363c6284dd39ace31da6e5d5f118ad371e6bd8b848f9705ec3e54dc38ad216ea6d8cb5b219d36b61d387b4974736645d191ec9b5736645c384ad23d936a65e783a71929012e1d0804a9b4b1ca46594da194061e846594d9f875a32326cec651189936665cb859b170d365e5cb83a31705363eadf8c8e9b0b0e8c61f4d7d821e047c0154d7b972e0e9c5b747cb83ea24cc0bc87ca9af314048b6411b823604340154d7398c256bc6234cf1940e33c26b7cf5d08ce4582125c24b047527fe4ff876d094135b635c86bb14a110fe14f843e840717e4300877d0405)) (q (ReplayFast.packedGroup 6 0x294c9058fa321d6169c8f7520b93f6521459e82b918a139d673a94f29d0b00d44ef8e84a4134e947cb90d49daf3b5c188520780ae031a190c32128224a5a8ffcb31165a2d044a88b14a3f707cc27c51f988362742253c31114d60b7c25392bb29d147ce5b78bcb1776475c5e751ef96de2f2c5dd9149a8a22f3a14bc84f052d3b76b45858e8413367c7088c691dba02ec7b8419d841202640ce4d51904e3542838c84f22911a0e14482850d0641c28a4c853192123ce47988daa28b45148a451ed95de15628dcc02105aa4c6a7a1cbcb2b5e2efa6cfcd9f18a91e067a18c528e3b35ec6d48d8f23ae2eec8dc8c2285871b5416146df8b3a2fd2323c6df177d0fbe3c08c5684fb0a44029827c849f0fbc1488053049d094631b82508a8b1514323871d0ef9374e4148831101116862d08dd2a3c7190c2124573811a15cc49946df8dbe2f328f0c3d70d25348e614910099ef348c2cc859717a133563fa87e9126532c66588cf7067e33528efd5ab06253a7e74f92389a47323c2d28bca889f023422744159ba610542d08c60831f348c0c78c848ae715cc22847c385da1f0a8eec33f18912b4663b95af18950e3e04580ed071e2b4283ccca90a8d36d6210910e96e32dc41864cdb875a2efa65fc45f2325317e66d917297b320bc4128db4959f32fc5ec859319750e161c28acf2b8d2fd6642907918c12e868ea91c920c626ec7fa4ae388ce2fd22d8c1970b61128e62e8c6518c6128c62c4a45838603b4522473b8e762b8a5a7c73b1742083c5a744f983f203dc47d416582ca56f427c40b998ce2f0462380b918bd2e8639d8ae3174146fe05c8c84a30b345c0154b13a30a2c7a52bcb132b51294e6338bc11666294c52b8c371de231828dac7b51b95305e62782b9182d46ce6458c911726510c61751ad815a06e452651ab84a64ffa8d3cd99168140fe03c90b707a607ba6ccd03f19211a4e6268c23189e1a4c61a4b299b322e42571c21715c5029e00a802b1652029a8d1d1a3170d359e5a18b31167a05ac59745a19ace168464751a398ca30948eb8c60889b11342bb5185965a2cec59e8b3913ba2d02115cc1f1772302c1158c18a203312c3da8c769d17188c6824c89a202125a603c3ef2309116622c919c9803322463d4aed95da12725f9c5790b1d2fbe29094be866b1dc419a4a09904e2fca2c7ca0918062fbc603858f1801383e122829f0dea1bb470787689cff07bc32684c0991322246444e79a1da1e248784e0f84b62222153c2a71565347e4fe8e2897db347c1894b6981c213fc124468b8d164cac91189a69653281c07b4a8991d62a22524c69f149108d611882348017116c0054a0994122ca2522c08b1d150d461a88e7e8f2f005473c411983ca046233fc0150f2d106e362841a8c0b07cc30242ab8cfe0aaa119c23314892af61188abc8e27209c5f64135826a1c4a542c22d15092aae10d8aaa94cf08bc5334b038cfe383a00bc0170df9007e431801e95131dc458141fb87a207ea524c22f149108d611a8b68948308cc520400b89fa002a444c233151112f625e88888a83150437e5197933a1792052cc57014a324a579caf32859463e58985daa31b32341158c42a2ef307c5a182bd192545b656b8334a2cf11a481e51639f6e066c0cc8f1ea29b0ad455f81f3258d3b7676e8c8a839730341d68c188243281c0e54111824204440154e9997720af45e643ed87da3a627dbcfb7226e065c7a743359ec20cd28a5cc472b26318a38bcbbf17962f3438b8b1ea0f316445e5503b81322cda7a9c079157e42da708cb85075a2e42634cc23075a30b23c8c791166d30eea9980ad27720b7a3c8cc69189631e461d87909a9301e415890b69a632cf464582bf18a133763fc87ed19ba20ca589c21316252d666a48a2885570aacaf0459596b23d4c4d3446d8b2a11b2660c2530ca1275e2e389d7056532a6413903a96a72eac8ce4b4d827627be56b89ee82df32a40b7816d067e3302594ce111a612c865a98b21169a0e845944e0b83fe20fc48e417783d641e2048c177012127a62fd89e91c1545168a2850309fa3fc2890d121005e00cc79951219f2a00c479243eda2420fb28a4d145238e14047f951459ff2473427f91d08367143cb0441a78366069c23b4161806e05840365051802656822abd5450aad2c9659290510c224132895c8fb092944a60b48b1ca18f37e484cd325218d108684c80c1018a108216ec9b105ba0aba863d0c72cde17bcabd4d319a1a164469851218332066c792511d823e1ab40d442af8b8e0aba88bc20d0bbd443e99295411021441e87584ff21d14406061825ca1eb06a400750c7a64a59bc4d89631055d3f7e1ca89ac81e714b49d280f31fbd430687593291e8d42f60f981eb038942ae2e382b2a14f0224aa150a587a220f247dc0bf11f5428e02f8494a13b125405f89a688d320a4234508581da1da25f9c8290c99237e41388de8eef4bf4ab6441b88361dda0dacd351fbd06a60da81a903852fc631e883288b3464c22c8f7297af268c4054b75832a3e2a592c6190c2646c2390cbf316ea2fc459280bb17ad1a5e37c92c88ae3209c2b84395aaca2d441cb83950e421a5a840c17b0aed003e00796868ae320bc41b8aee81e703cc2b840d18132034281dc82f106e20ec5774b598cf22d62165c2cb298d38d633c84811c69) (q (ReplayFast.packedGroup 6 0x1f2c8f783e9028e2ee41a6946c895f17745e54299853257dc5df429997960c7450c83d50d720a645e786470c9e28ec9c883ad0f6a258c257839f135219643c985e917522eea323ca3b05322f3c35c8bcb075a25c45e3864728a22eea083c70901be041a323c3d5063a0d3433f86510c8e32d454642998d720a642a48bc7147625c45e546b982920c7450c83430d710a665e58149063a286458f8a3b2bee2efc9c8896b12120a645e687170e161ae67d68bcf0d722bf214cc299179e12a61b28656853328ec5e58bc52bee2efc9c8896b1212258c4d48857163e0c7450c83431102539c3968299073e2f1c5dc83d30d8a1a7c35089d10ae2095c25446c590b623043c992668bbb17745e046c197723a6497644bd82922f3c8f784bd13662ee235cc7b90f7625f457f46af825e592a25ec0b70d660af425e44af979a2efc15f8b1e895314ccb3644a5841e21441a19657268d0c765e584a5179a1af45e18b1f063a2f3c03c8a92894b129418e8bcf00f21abc4c6899312ce2c7c9378bca863b0c74252c4a517861af45e684af178112962528b1e863b2f2c50c84a916de0c742bf86c1179a1ae467b854f17891ae635d86b9106220a439f96490d421bac1b38aa48d8312a45b78b1f042e01e441486af106e286436286c12836193c3d5854d13e22f1c6528bc28d8b12a41b78b6e8d831abc58f821700f2285a18ec4a916de2c7c03c88290d5e20dc50c831d179a4a74327836f0f5615345e38ca517861b143608222863b12a45b7831d10ae343c5df431d89522dbc58f86bd17861afc5dc8217063a1b262a68bc689532f2c03c8b1f0d922f3435e84a91786358c5e84a1797a2285c5e046c990a601e4937896523fa2bcc5dc86c9048e2f0a579c4bf04264bb2254cbcb00f2286435e86b90d7612a45e18af3179e1cfc03c88370cc6141c9bf833b19b52bce58f8a93909e091a51dcbcb0f971f2c5e045dd86ba57dc5e88a3b179a17745854a3babee126c5e849b18a962f122eec84f0b362c7c10b87cb0bba25844c589b114761a2442782170f9617744b189a910c652045b78a9317724c1c327905313662eea549c2170f964a8c2ee4a69a3fa4bb251dc689109e2c7c10b87cb0bba258c48b8863085e23024d8c39f0fca223224dc59b10921f2c58f82170bba25844c589b1163e166c42487cb042e17744b2898f09362ee434789db0f9a1b34354941693b701e44d98c9717762dbc4ed88612291276e64b89b307ca349c1b5824523e526c61cf8af9111b0ec45de487b8d662ee23e5c4b5163d1c86096894488eb213c4248c94829f084c23a814e83ef42246a1908e804b40f40fb80248e3b1dbc51d471bab4e2e4204ec03110f6027213ec63904f908e63d0861d04711656a48803b2ab644b22abc03708f10b7e247849503f21652136c2670e2a1c6438d866304de1d24184803702c6155c03642678cc6196437886f303ca188c3058e550ebe37f4133871d0ec2013c41e42678de2196472a86630f5e188c0f2860b0de61d7c55e86eb02460b7c1368267107a07b403d80930f950b7e13786591caa198c311875f02462af40f28af30de61bc46fe860b0dd60c2413489b10e42223485282de911b1c840f2883b0ed219441978fdb111a00d44ef907d02ea01b2446c51d16951c86010801b01e254cc4ed905084cf1d84327872906760d8c13389b108b21a64873875113f61ceca91471d8cc6193c056872908b2147422a4459966631946028c60846319ec11886bd15de0ef4a1295e100322c3c24b43bd88422042104cdf92146097200ec01d04ca0d8c1ae8365069a0cec5ae83bd27fe42dc10443bda9f202e465794f927360d8c80895430d522d74132905106ba0d941a680b9067642dc03c8d4b1ea646cc15a8a0b076a194c5488037134a3fd422c8f81032a1c8217fcb5b21cd0bde6168c51025a0ef200ec0b9003a1a7c42d86a102c31c0468a8d58803b09941b1901106ba0d941a680b929d200749cd93ff02c2156c7fb82f71dce439a17bc9d5218219e44d384891a6a29a20b0c1510d3224ba00ecbdf29d202e4677826506c64044828826b06ba0d941a6801502c21af49ff8ec1092a44aca1289a71bfa07cc0f581f9006e00741888b632ae222320b0c0b92b860d8c808954316b602e449f826506ba0d941a6807902a22a0455f922902c207cc0f594310ab22c049b1858f2335072e03c8d588173560405c836506c60f441e983cd0932054471240b981721bcc1b28a5481733a141ae834d09320cec05c82f905fe0d94262826502d2581c2ad851d27fe07340a882f707ea072c7b88d8f07d22efa05cc01501721314132816906ca156420d84cd0dda27420a8c9fb0ea20b94a288a3e8173133426281512b0205a4808826527fe09ac1ae836520a20d3424c833b0dea1bb405c839f05ef47fc17b8e1118d2367ca288df685ef27ec3a895c919ca4e1c17240b997be50941ae836506760c441638769003a269c05c81cd286215fc10282f71c2231a46cf83211ee10bde4fd87510bb6258c44a82e51ad228fa172cc0918460fa459640b9964a2b7c1ae8365067617042c7852d099e02e49d28a931d9e46448b788ab2166353438e4151ab0205a4808826527fe50941b2855915be0d741a6849906761a2407c82f705ca49cc0918e75105e35ec1cb81510456133444a86cd12c6) (ReplayFast.packedGroup 6 0x22c010824116f24e4c1308f048d5f19ecae84647a84a17a613082d68bcf159caa045dda982446a2d3d313014222b42f394ec8b03023452e45378f660e946df45338c3a1e8428e849b1c3112f645f88f88973374c59144af83ca216432d86612061042e08592be8953209c82a449b8fea1fa43398eee88072d5c25d8cf28497185c12543f5981e318c15e8b32871b14fc583423f8062377c11f42ab871a0aac0f743d190c64c1a1e4c1f91df10f1681d8c5a87230fd40a343599e0e0c2c16a839113790d5647d89f3106e380c24b431da31a32520abc5a70b3a323a08ac15702290b9e30e81ef140a341216ed22d16b50b5e31382dd05ae2afa16ec2410c4e0b7433d82e70d7e1a9a173c62705ba19ec48d817d23722de447042a1991e314482291be853b00fc934803f0c4e54cc16b90aa83c353a440f416b848a4ffa0a3cbcb1476051c5b78b1f042e0a6c5e682a117a21a444b291fd02d62ee4a408931177d05ae14d8bcd028e2dbc0b59481177d05ae14e8b1f042e0a845e8869112d624244b0898b12c626a4472894905362f341e98bbb17a2051c5b78b1f042e0c740b58bcf067e1d942598b7d19861ca45e2839f07460d8c490906b177a0b1c16a82410646091448d416b828e2dbc5dd8bd110920c74a3f868905ce1dbc5e38bc10b3605ac5de854f03c10b9e0a38b6f06de217c5e8831d03de141c3d687290a9e0b9c3ef429d86aa2efc0a38b6f163e085c1508bd10d2225ac484895f11920a6c5e6835706b20df45dc82b9016e1d045de8c75158e09d4122829c86fb0d5c129892906ef04fc03585c686b3051c5b78357177e04ec58f839f07823d0c16782b907a20cc21aac14716de0a6c1aa8bcc85771a7c35089ee8543051c5b7829b179a52045df8359075a4e444b291fd12c626a458f82a112622ee2150c33b0cae2f3c0a38b6f29022efc150864f05750d660a38b6f05362f34a408bbf272225ac48489631352239442d8b1f042e0c7450c82b9177212a45e782a10c9e1bec34f86a10576330c1cf831b19522b5c5e38bbb27ee5194163824522990c6e1e9885b03de14cc4d182572cd90aee19f867f17750a860a38b6f29022efc42d831d14320aec5dd835704a64edc3ba87791caa1bec32f813f00d61d0a14dc14716de2c7c18d829b057e39bc5df429b86360a6c5e7814716de2c7c10b91d312ca263c4af86cd14320d645df871707920cec19f839f1776100c09d82a10dce59143718bb90e521a24a368b9d104e1de481842a1977a2efc19f8bbb078a232442985c9163e193c3c2867f17721acc150837712dd0d6618d81471cde2dba18dc31b17762f440a38b6f163e085c8e9896b1212257c46488530d9a17241a7849b178e1dec3288359048a0df49db881d17723a644e2449b86362eec14d8bcf163e085c8e98965131e1edc6528bb923562f0a201c14716de0d3c58f92a5158e0f461298bb886fb03f44d983d117790c6e14d8bcf163e085c8e98965131e258c4d4894906362f1c3b38409109a0cec19f837d177d0f4643d948686fb051c5b78b1f0f6e32945dc8bc328e60ec4744431b828e2dbc5e8829b179e2c7c10b91d312c626a418d837d13610f2658f8bbf057e3d0a1bec39f163e085c39792b109661ecc4468bbe8637051c5b78bd112c626a44d8814716de2c7c10b872f200a12cc19d9473177d0a6e0a38b6f163e085c8e9896b1212257c4a7896312920df45dd831b177e0afc2a7829b17a21d045de86c903c32f1439881e1099e1e3c5e4429b828e2dbc58f821723a625ac484885306362efc15f9381073e257c4a7896506fa2eec366854f178a263c4b18949063a21643a7854d178e1d9c0f084091792289434494151e1e2ee45e180c505350c6e0a38b6f1cde0c6c5e8437d828e2dbc3b8837d1a1e0d6658f8bbf057e0d621bec14716de0c7457e854f0f7e1ef45e28bbd179216044e586c886b32efc0a38b6f163e2f443a08d0717790c6e24d8bc085331dc49f04247976a2a220a3cbcb04262c7c0a38bcd09720a645e8884927c625948fe86c112be23c44b189170b92052418e8247057e2efc25e89b313b62184a2c8bbb073e07ac1e49387056609d41d88bbd0f660df418d896f0d621b445e1842d08121772123cbcb04262c7c0a38bcd09720a645e8884927c625948fe86c112be23c40a48359048e03545e181db23564c948f78fad04ea2efc4308b670f5e2ef41cf939486b321244a281df26dd0b9e67b8bc4828f051c5e7840305ce2f1c58f829917a22f2c18e83590e422eea1acd47f2a0e1dbc42f83d106b219447528a670a0d100e0a38bcf05ce2f1c3b7885f14762f2c14c8bd11092084c18e833b27c625844c585070e5215245e28cf728fe1a24565965f0f662f242018bbc85cf2f2c14c8bd1109228ec10985df12c6225458f86af028e2f3c331852f10be052419d84af0ec20b9a257c12f17960a645e888491476084c2ef8963129214dc20484af1782166c2628b1f067625948fe89611316051c5e7885f14762f2c14c8bd11092052418e947f0d1217745dc8931177e2c2c5b3839f0fca2ef22eed1ab1d123eb45b38bbe895f051c5e7831d2a0d051e51d8b1f17960a645e88147178e12bc1a185dd177d12be42482130bbe258c44a86ae828f051c3bd8bbb06822c7c5e582990e422f420a3cbcb0efe2c7c0a484af177e)))) (q (q (ReplayFast.packedGroup 6 0x20049bb839f126a2ca48da82f683f7138c29c853b0c1607ec41e43198dd6541c2ad84fb00a6196400a852d04da20043a48b291bfa115418c8c2506823192093d24911121942030c1cd028d014e138863d024e43e4772861b0dd61bc400a95070cb209a484a86510cd6149c3058abd015a09bc33c90b91efe418403082910bc6014c8db466b8ca24b8c2ac463d824e454c87c8ee50c361bac37886892a0e196431e893507ca0fac1dd855903d207ac774866b272609a4a6e822a8cd72afc9fa8a132cde1d5231ec6590dd6541c8a98ee50c361bc49b2863d0cd609a416b82b102c63bb455e466ba1f228f4772861b0d5e0ae46118269212a0c5c14891252172149c55e463da1f21baca8386f126ca18f49c986af21720a4413490948c7b1bac1348abe824f3b94335863d22a63b943ce8d19208a24d451e82170bb2086c08b8963024e245c10d86eb0c9e0054134806b00d2056c2168abf140e28ac20495571d82210231ecee50c361bac00a869d0f3a18f43bd8ad70eea19ec33c85591fb64f7c09d821b022e05d40358069162228aa34ecee50cd7186c00a82fb0cb2011a2bac5fb24f22a642ba46698cc61e9c32d8bd70049177642f86488b4f451c8a084fd227d16564ef94f28ae3182c29ac25b18f5139658e805b04e5009630d8dfb0049127e02095568557021c1554441893e12d46374333822e0cca19bc42128550cce0bc83cf14b60ecc0fc8179079e086c0e481c5006a46b218dc67913c50b0e67582c285f3069495d42c3a2ae3c0c7aa40b58e0e02d2152c1e51b4108ee2578a9a833f1ffc28e853517be53a433a8ac129dd05761e9869f0d420054376831b0ae2108437a932527fe36d41de8e8904ae06141da8efe82ab277c83e80ac82170be4133409fa13a55b2041c04710161aaa023c6771551001e7b08ba7066d000602380070bba44bc00091270852446c88f803b15d64e9a000d0c9008e409419991310c2e00044558519223648547da40018002448c085800720fe22dc192911f1992446a000c10b02aa001c83f815d1e9a446c9868041225e000445588bf116e26e41928d8d2152447c0248083040223cc6a2809f00d9000619991310002446c22d912d008e409430b85191bc63ed2000c15d1e9a042c0239025066644c430b800720fe067c11d911b00024c3489794ad24a236320cfc15d1e9a0ccc89888af130a52b4897800720fe39640858155115622fc4dc90a9116e0c9488f8083006a080438193e900ba1214729806c82bb0ccc8988047204a185c98988ab088222ba085c047204a0ccc898861702163d340119313116622bc43f898502ba448c50e896c82bb001c83f82911cfa42a2085c00720fe0a4482d90a880e300dc0b19610800f09a489790c9000e1b7489380678d9a1332003d11b000e5604898400784d244bc003911f00ce10a48934067a236011c812803b00b608bc72c806d00ce01c47a680a10cde19b4854912302b6059c34e808f2a8212048c2407180ce011c812911b00b600ec036822f1cb24c449bc815d0be23ed435a803320f6448a033d11b0076016c117802329124f547a685f10d6a448c22d8594800f446c00391272cde1214033864b084a08bc01d826500da49246fc90c7033e01c401182011e9901c688d8071224619b402392b52049001e0389123008e4094134912f1e16115c4c18007131101c60338071219208bc6649127019a3d34020808508764cec03688f3013f1ab49ea84e5021501c688d8269225e4324199913100b6091402390251cb6395c132910b00e23d349bc8633163901c636a861300623b6c01187350b4e028445988af0f161e14334866b10fe2354411809f0586233403882a48d6b021421d927b163a4cec27481390215001e48688b52cde25a423780068667560488d40ab8ee23ac2023c0ab1e9a1ad40239131004609ac885826f04c2432450a940b00f20ccc3e085e08d6b432413780ab1e9a011c898826b221644bc36a8b3f019a098435c910d07ae314c58d8aa30d6a51cc6458d99185e51445c946b981563d34135910b008e44c489786d5167e098483f824d019a449c35c941d0d891ae61dc83b10776051c6208c9311ee322a055c261015602b413586b9061a0ee436289d90d811b1685b90c88d83432403c82b08d7302b4055804722620c040df910d225a203c3ee86b919262d0c62b82bf21911ae61358d188d6309bc37e40ab84d61ac4186803f008e44c481a80ab015a2764896808500fe0ee4891845b264e24bc86446b1807e011c898826b0602443405580ad1dfa27640428cfb2ce644b488a912308b63e5a323ce7b216d011e0238f4d1e26446a023d0c9008e191c854868904d61ac4130907f05ae0a4485b8fb31e72346411546b1808e191c854868904de0984897907f05ae0a4485b8c1b16560ec41dd83b90dba3a6460591770a6e3062023c6470126189c135822d008e00e4130897a808f191c85486270d1209ac885822d008e218c0c8814721923ce47258b0b00f225740cb912d04de098483f86b116ce1c6c380925d0522126460f853718151ac679c945903ce347c53a86791c11011e35886470c4e09ac11690c90d72198c68f8679224624bc22e911b008e44b235cd0c900f2098415846b18c8e42a4135910b04c2432483f829105ae1abe81189fa8c8f19ec47086af0c8e) (q (ReplayFast.packedGroup 6 0x1bb403d87ef0fce1efc0798273196a32aa079c07b0f721efc3f387ef0d4200544d1882f02ca1bb434f801f04c2193402e8ccb0ae204745b8407b8eb6013c00a885b0d3e1a840b286ed02162bbc2ac80150d3e1a8442d818f10160c040b286ed0a5a042c58281ef0a8a2bbc03d83b505ae0efc01c839f02ee1264029815b02ce01a42628e3515a6125c059816f01e635ca0b7c9fb125e051c3a880b116263a740b7809926e9063e0b286ed10b6007c1398245087e0a7c72a950f15c105de0b286ed0d3e1a84085885b002a0f349b28b0b141e47b20b2c69f0d42216c00f816082ab10fc104410b802a27f43a6850680f7091414f88050fde2b84738406f839a0e42029c0530b2a02b42dc81f503da27e2029c0ad0b721a8434f885b00a61aec1ff4053815a0efc02980ad0b7238ac4ef8015039200d450340539e2638ac05685b92a66216c0db80530e9a4bd47ba4053815a086c0f580150d3e1a8442d85b904da3c4c715801f0ab22bbc3f38d3b1556125c2628540803f007c029806f2962007c037851d00a6024cacb826f1dfa01ec81a86630cb2186c37586f30de2005454f80ad2a66011c35581b9035a16d433d93a3071a150c16f8155157e094c253406f82ca014c049801f2b2e09bc77e807b0cc61964375810b00dd05960298093003e565c1378efd00f6186c37586f1153e54cc29d8b0c821700544e8855080df007c029959704de196430d86eb0de20054037860b008e19e4a8d406f81263bf481a8e1480a7007c331805302c649ca029c26f0dd61bc4029806f14d601bc00f959704de099c138831280df1bc4375801f04de014c33188051ff60a343788663003e09bc30d954b100a1bac0298ffb02ee1bcc00a86590c16011c33c818f00de565c5008a9f03f606ec1c6848f2c820b84982894702ca531c5c78a3d0882042a0b2c01f2b2e005437886f30dd6186c32c826f00a601bc0bb860b0cf2280440281fb0376198caa58ffb008e2a7c0c7838d091e0b849ef877b05a20cbc2bd81650386015c622806d02922d8408541fb803e2014378801502ee196430d866304de1bac0298ffb0c1619e4543818f83ce06bc0c7838703aa0d341f583c0831f06bc5808e65061d05dea95801e82173f748d0808393764662037c053003e09bc37586f100de54ac535406f80a6007c13786630cb2186c37586f30de22af4037861b010620147fd95970c9e005454f8b3318ca1aac5ef8c670cf22114085827b061e2e1c1a68d371849042e1638c65108a1d84170810b024e4f7c1678fdb18ba303c61b8c590b9a0f2c5cd410b98ca30941908b87227a4d942f04083802a067c5998c6506220c4caaf82c706c630941908b8680df007c32c861b0dd61bcc37880150c162a7c59986792b823f6c29f8ec080a7007cacb804e803f007c008861b11b6008400c806f0cb21bcc37880150216014c041860b157a39544eb867908922b54960817705fe163c982892e82ef19e433383f7230e42c413e82692111020e00a861b0cb2011c00f801111b6198c37586f30de22f7c0418177009e2f7c00a89d10df215443bb826d08a905de37986eb003e004430d88db002a1964023810b17be1bc43008b050cc605dc4e882fb0ab2154408e871282ef0f341e9892f1c5d020e010801900220054041912a8217005430d8659008e007c00888db0042006437586f316b610548958bdf0107013c587401f8cb2186c37586f30de200540858047031e07ec3008bdf0106007c22882f716b60c7448e8ec1195205da17bc6f300a602c60a38bf50dbe02c200fc6f10c3619640fd8601031e2f7c041810b0cc61bac379801513d24bac2ba84e728e20c640f981f5092a121c00f41fb831e042c05680150c36196402386630de61bc43058e550cf21054029858f05ee051c6f286e90a1e0fb49b283c0831f005430d8659008e042c0c78e5503f6105664d81ff0c7907ee379841500a5063e08580ad0c02063a085c6630cb2186c37586f1002a011c137810b0ab61544991821b027a07ec51889d11d162dac17d866b0ef620e439b8adf061d07ee3318ddd0217048c32c84e30c3609bc00a80470cc61bcca608a3105f618f40fd821b021507ee00a861b0cb2011c271826f298228c431e82fb0cc61bcc2a1869d02171564572877b021607ea34ec01500d601a45268a2a8a87056c2a1466b83e64ecc0e3463d85f6005432c861b0c1619e437986f119362d6c0f981eb071a3b022f1c1f303d6071a271c61b0cb21bc43008bdf07ff0efc0414319863232a4ad6431d8dd61bcc55b84511c15007e00f8ddb0a59063e0c780150cb2186c33186eb0de2156c2a8936511462ecc1e0831d156d063e00a86590c36182c33186eb0de2063c26083ff0aa2228c27589330af10ffe30d86f10cb20ffa0c7c6590c361bc40c783ff8d56020e00a87570105063e00a86590c36198c37586f10aa2228c5d9818f13a20c76991804e831f1bc4331855b26ca186c3798689028e063c6b383ff1c9109b67898e2b15c107ee029826f0cb21baca83861b0de2193c344801517aa15642ad81fb04da149409182f70ee62ecc18c831d1e72274449a8e66863b051c18e8c0316ee2b3c38d8c8f1a6e1f4c8ac4319898224cc93c42f78cb2186c00a860b1caa3b72136c0150de2186c32c826f0dd6541c2ac855b03f6014c296831904da) (ReplayFast.packedGroup 6 0x38b2071c1ed1c3a05a40fa8d8701c6140c71b877f080a4ef471940e38efe07d46c3829f1b7a0f3c71d803312d222ac46b84051c66532470d933526fa1c2406f804f0a1622c44ce88b50c6e186411383d3079a07f4124949b0f9a0e944a88abb10fa229407182771c0d10166de83cf1c7607d46c3803312d222cc44788ab126e013c383850111c6137491f87cd0aba164c0c485c31c6d0f3e0f682711c3907d690a804e83db013c0f694c11c7507b619d829f048a193c0f68e1b03ea0bc413941f58c9e07b470d81f51b0e5324719804f1c8218443c480b5134222d4b4692131b7907d619d829f048a0bbc13941ed809e144c20285130b2a0a7c327833b009e09141e781ed03ea0f347208ec90f1209cc18094bf287a388a289c29f058e0cec0278d8709c639042e884fb297e0c3a271d491009d12f6034806b0055129e01b851f02c6043a0ccc6fb207d04960cc8146821f4144092402799aa547200dc0270036043c515419983323f5c794819b2001121e1f980e127e506662438199032a3e32243cf67032e45f222bc4570332065c7b2445796ea45ea21cc0e11d3d105e6bc917487e3484c7e443ab839e0c4a1c8c43f0cbe126c1c84395a4f64f542858e391bda58ac26642ad9cc614449008011002632e211ec6170479019e243845f055a3dccb0e8066855b00d41568067009e04640ad91ac855b402c033c0670c2e0894243845f08b619b41f891a91f1601049bc921509f6142c29082ad1ffe47648ed803313560e3438388ab0872229c49b886709b60124297841711e646f2166ce2b27a9019e243845b00ce46a4909906880cf121c22f84a7209a3dcc03385951fc5019e243845f1ee640d48b8822d0d12276485a82cd2286019c31583ab0f9a1a3c178911911860dcc8d28513072a533c8768b1b19d20f5c66243aba286276485a90ed07ae0eac1b982f122310eae95584bd07550b8e2dc85b716a1019e243845f1ee6115c8ce903521da45c44ec90b5236219b403388d104c24232033c8bf1306019c34a42cd85fa45c44ec90b523620b341719118859b037c38482cc894f121c22f900b1e6e5532243c4871ef6119c8e1961d197d121e2439192893b12742e285bd0ab6542c42c87f11449127628e94b90fea1fa456d4487890e48547f64487890e484c82c4487a6f20104a3c91c52ab6142c8e191c10fae0e342c88bf6871b524c40d42ab91d60e320ffc1ff055511264a18b4c88831dd4a31443f803e2ad20a5c5970295105601d93a6879320dc1e443ff86ba3ba21fbc17d1c3d0a9e39d8b4e80bf017c15343ed87e2301a09ac13528c90ed61208a848743279c7ed439183ca40c21c6c77111710e1e0ed849c865f1c0400f86fe863b1c0405c86fa8297084c0a54289918a0a22090c1e50436048218cd62b002a216c4038745103d0c3629f842085ff4ffc26242fba2c63edc7ac81951f8503ce65480f285f319eca5a8ab885ef007c9c742e1843628aa16fc62502e50a368238613233909f659084bb17b509b66238c0f07d23182133c3130236503a118c30f1cbe531a0dcc34d061d06de23e939a835b3f9c0db81ad099a3fe40dc8f2b1e2640241188fef08ae401c369803b035a4f5400a84291fd20174805850b1aaa400c7fe855f1a0508c680381b91e5600ec98893d50bee10a47f4805d11e610ec2a5905083735604804961d2006119c8049007035a50fc7d741ad9fce560411881b91f3206dc803826700b63e7402e8fe90c6a012430986cd201209b4795803101421f84337866d051e06b2136c9df04cf3f9cac09009007601b411881b91f321b346d9816702b6099c0508a4d1e55099e0db95812c56402401d86670cde19b47cf8fef011e334c75742319fce560401d900904623cac233955b200508c6a4485f12b02402401d81b71b6608c400c805700b250d4538900308b63fbc8f8962b1d5d08c6a4485f12b02402401d8401163a08c48059002846300546d9845b08c23fbc7fc80851c724a0493d848102722fec3f9420980ba332a0fdc26105ae4ffc11441c984c22a3c16b95f7216d06e69098fe6836f53047f341ad9fde28a47cf418f806a555a0bbc6bd0a61028ea299511092e20bc051416f98ae307c1f48b4282cb53a45ef86ab157a19e486393251911058630d90970cca2fc46fd409b803e02e404d801c82332c746f8805700b229c204dc82d02c9014e029807b8d425222029c0530d421a7c42d801f002a01ec2bf87ff100a1fb42dc81192bee058424c86ed01721314582815d02de24bc3a889fb028e3cf4427896311ca05dc78e851f04820c340a8806902ce056c0c7809b1ac2397404c8a3c81371a8434f885b002a2c1484291330166026c51e418f8d42216c00a83cf05f238d411841778ea224bc00a87ed160a16cc2dc88050ffe063c7a2809902ee0f5c59683cf13ee2bbc16393f71671063e4fd8015160a3d443578935147a0f5c05b8921182e308c4bb89dd15de31320bbcf4501320e84597416f803e014c03d88050b720464afb885b0d3e1a840b080b90fda1bb4262815d09323d1c0b790d5132a334496a81772c4a3d120bbd5f70b721ffc73c92d482df216c00a8b0502320f3c4fb8aef05aa3c742ac824100d2059c0ad88fb148a0be203dc07b00a6216c00f801d0172059641f8700821700548fc40f393fa156203dc01f02ca))) (q (ReplayFast.packedGroup 6 0x126e027849a833f013c0cf4533809e14ca367c04f15810b9e02782e68d93013c8f1401d809e00721c7c04f071d1b1602791ac8d83013c73f46bb809e337235cc04f22391a5e02786968d6b013c87a41a9809e06a234ec04f210906d602781b48d2b013c82e467d809e3c42076c04f01d919ce0278ecc8cd7013c5ec465d809e2fea32bc04f0cf90d8602783608c9b013c4e84643809e2c0a31ec04f15dd185e0278d048bfb013c3f845e1809e2c220afc04f02bd17760278a5a8ba7013c39945d1809e2c3a2e1c04f15b1165e0278a488b23013c533457b809e29922bac04f153d019602780648ae3013c3214545809e21ca219c04f0865137e02784de8a87013c41e4541809e20ca298c04f0f51149e027876881df013c0774521809e1d52289c04f0df111ee027867288ef013c68b4471809e23ba1fcc04f0ba50fd6027853087df013c293435b809e11da0f7c04f03dd070e02781c286970b1c39480f906210aae2cf820d1d024a1c5f1429b83f22d220f0c20f01a9060eb3187968097343c3b890dd06b6012c0c182f10a0d060e651818306960cac3a9874f0096217ca9f80150f4207841a590dd0096328c0c1832b0f42217c00a953f0ea6270c444881e8307013c3b8835b0096217c366834b0a9e4374683953f002a0bcc08b87ab0cba060c2ca84710cfa20f41408c5f14a5012e1f7877106b6050c86e804b069601ac155813b05e609f43a78d0716ba133414090d884fb013c10d871f0809012e86e877106b6050c1f7834b0a9e341ca9f813b062a1dfc1d283f50a9a13d41fc804b022e4dec189404b84fa363cb09804b05350fe60a490cb21c2437c86d83470c2221dc4d080b529e60f221fac26919450fbeb2790b686970d2c86e82ed07dd0d2e86e82eb0ee204ec66c82ed05a2341c651835b002a052402d8269094238a42a783c10a9a13d40358487055623ec1a591e507f10fbe651877106b64edc02d82690bba42da193c211175d0a060a3804b80960fba114c04f105507ee4178af0822b081c8dd40b1850202c41b28ee7022a09140fd80b106c6468a08ac3f500f20ad406082b127fe04540588327045219ec35586252252026a193c3f527fe04542628d08822b2ccc0fd8c2501620cec3278663022a31920fdc34d016301e41fa847b053211ec1fa81fb0cc60f1c058824505ae09ca058c47b07ea005403c81fb0cc60f1c32b94e909c61d840588b871666083cb3a849918ce1b34612812d18c221242ef896311ca0c9c194833d058e311c0c885fd14a5138e0278ac11c5111ee0fd8c6507ea11ec271867f1849138e63280b1170e138c623834310a22ccc096904318c1138e23d80b1170e01e41fa89b309c64e3a23dc0b1170e2ccc10783f50c9e007c23d8c47136621ac271cc2518c21264a28447b81622e1c1fa88510686063491a8c25198231721ded29709660b1c394831087170b1c94b42d98686330a141c863065d0a060fd835d229507ee8a583f5136602c4afb8f1500f22e1c5ae8c2518c2319c0a3945118ca516443081eb16ce0acc7808c36822b1d94a4b8c60816311ec1fa8281003e02c4684815d098902c659983f500d20054058811503f611ec140801f2b3e01aca408c6109760e2c14182d8871707ec1fa847b0502007cacf958129024c9484c84c52cea17845bd40b187ea07ec23d8281003e567c0359481071603142e390a7098a2d6cb3a893f1a1234ac8c580b10bc2454a1c5c04f07ea005423d8281264e01ac0fd806902c6296c0bf961907160c22141c04f00d601a4b3a84c50a9a056c0b38e3507790a06035806908f652041fa8015078e0a0c1298269260e1bf4114885b09324c94140811b05b1121e027821b148d0b6662392690bc2318463387b51b5a0e7c202814685030fd41408c470bc231847cb87b485070fd40fd827308f6197c32c864f245202f40fc81f324ba0f1c0358069290200545998c4718ca49a410a837d02360b64612860b168a0a0c1cf8a9119a107ee23d83f504de07ea23dc47b22950dde1bb82b488f70fd44d993651a1e325c421885d1e2a0ec46328c6316ba31846128c67186e051c3b285c90a6e3a04367847a87eb0fd449795f718cd0fd63e6892f07ea1b341ba83ff14a5104e78a814680e7213c0978beb12964994209814d00e600bc2434391809e196400f801510b611c41c84415809e2932202c21b10410fc60f984811eed0f3e3e183c08623571418843c987923f54a608fc887933f24a448629035a00ec1e48fd72ab63f4c40787d7079e3c842338c66879f0fc47c8822507923f5c7e483cf291218a40d684051f9618d401d955b1fa64f542858fd100163f342f8864f072910167e483d3a9124f5420a85ef1ba10f3e7e4803b07923f5c7e794912ab606b47e9880f08c21f5c5af84bb1a190f36a0e90b6879356047e443c5809e00d48d6818f079213121d2c1e510b22bfc2578ea512f90a260278288853f1c1c28080e11b2509de402967a8493278450f4227878a051a0fec06900d606920fac1f5195a2e2a0faccb7175907b647a84cc83331e240d640e39162267405a404f809e5604071804f106a20fc416883b079a53040cc40e383da387413580e309c63902071cdbd03ea361c019804f053e18641e78e3b0c6e25a4458899d080a38cca648e1b0e12038c39c85031c6e599471e8d6b055a) (q (ReplayFast.packedGroup 6 0x66e03d8e8d050e0c6c0518e9b098a11f42408023081e24ec4aa83211d4205042b68045088e3a6c207893b12aa0c8475085cd0b920dbc2da819b19fa06ee5ff809916c9066e74d840f126e265c4a088910e0e08b40cd81e920f2147c3108d951d4e3c5c7498e7305ea39820cdc22d038600e435640a380460c6c0cd8ea108ce17240518cf2833701ec74680230b9617242b385091a3505061438dc10636008c03d8e8d083e050474d84671d42159c1fe4141806208f4207407b80460a1c18d845f00f6107a051c5cb0b9a172467e84e11a0101ee22f85cf241a248c4ab84d710e2103c2e4807b1de6013c3fe8dce80f7146c679404f8b9e4834a908924804713ec143831b0c2a01442e784350146066c26280231d3614046ca807b075213142e585c9090211fc6678d0d1a02057c735804e80f70c6c1438615098a008c028843d0f32120423f8ccf02be154c939950b009e151c0e0814103ca01ec04786b880f70704739870d0b92383464785cb0b9221642db93b90a4e1c4c66640238b96172403d843d0ace13cc2f384810b7616f40118b8d1c1a03bc66681bb06e639ca03dc5cf00f60ea61d48e8c846b173c2e686d6833710d40cd8ea0814710d40cd80a31d4106d600a807102c640440d380d681470c6c3e684fb0b9a172426285bb0146159c23f856b088a31fc3e685c50b7613142e481b507ea4a3a051c4fb0f9a17142dd84c5050e1cbc21a831b0b9a172411a843d19fa342c051854d1b8605dc266443d88be3a3211ac4fb0f9a54742628051090a120c2ee85530ab614e4a8d84cd104a51f20cdc4fb050e13f4281819b1d3648546d1419b86360a1c23387d70afe024c2e785cb0b924f546ca83751b82066c2d7895312ae24344c391f71c1a08d49068e8c846b01c4047830105de47ac3418261048608d415a419b83360c0473943758fae119c2e585c900e206242d7837526250c6e02882871d5a0c6cb0e8f090a0648546d7431b80a23ab4143961d1e1248546d7802f032e0f0c6a78efa80ef01dc2e785cb08ba5a0c18d43c3a49a103a190c46709ad0bde6e48dcf055a373203dc5cb0b92159c680405185ee0a1c03d958100a20f0c4498d651b2a0c8427585ab0dda144c379843c8a27147c28986970a2a14ec2b481ee8b57560427bc4cd112510f621e958111260a1c03d83c305ee35940288d95064213ac28f85cd0b920ff48378c7718fe39ac3968c8e887b560420fc0b11c4d0c86750845d087a2494491891f116a21c44ab890f002a0c8474d84fd081d0c86304889306423a1c750841f0b5613da304c627124e370227bc50f01d613dc260935500e116ae2e785cd0c62106402494f2883f172c2e48071031254dc2d743218a1e3ad429c83210bf618042f98609083e120c2bd855089d71bd43fc86a8878701ecac08e8c86432f7c75a4051ab0201ec746828705ee01ecac088930b9a172402884fb0a02140c74d8ea10642496c40286ed0dea370c0f7853b18fd0c8614382f700f656046b28051112613142808e9b00ee03e42e785cb0b9a17240f28e73032a0c842218925116a249c6e08627028e321463f90bd0a7213ac7614321ab02224c07c86671c4e1c7c31380b9062501466b280771126173c2e580511162248c2218667078501464498d6500a201dc2e785cb133a0c8449284430bd63a4c05c8e60864322d4190867b0787249c6e086270e3e389a190c8b5118e38347138edb137237041488ec48637172c2e4845d0b550146449805129f635da028c31b00a253ec76c431b8a063a9c750861b0de60584012879d29f210441b0405180ee3a9c37985cf0b960144a7f87cd0cce239c221877f232e248a03dc32111260c6c03d82de86430c84ac08e268643172c2e48c85099a19e438f83c30c4e53fc14385cd0b921bd43508b3d18fe323c3968c770a92152c6468505172230b419080b9058e09cca87830e8e5b1cbc64680b92ce11c7e03c85cd0b921a9c35586f5002a0ff43de863d18fd1c5e2858d708d47142c2fa45818c3620140b086a30f3a1e9c2a14375916a256a1b7c5c918ed0bde17b905b06de1aa41ba94f1264a02b495090b686eb02b42e585c91b490bde17b836f9e26389a17bc2f720b617242629325015a0dd43a842f791fa416c2e785c900f231bc99282f70ea10a1e1438f192b023aca143c2871d6502260448580850f0a1c6bf8e430162119cb0e8f0c850f063c76f836f1e1a116c143436fa0163aca143c0b11c85097e37986bd0e3e20bc3f387bf02ba0a1c38b850704be0dbc08585528e3f1a8434f86bd002a07bc31e89fd0aa11c5e9dc86a10de61fb43f3871713be54cc2ca80b9062205d47078cca8e2f37740e6471386e6008a250c8df094106d60bd821b027a11c40da848501451096212848908e115de0ad870a889b15dc240844c8e1700d420a47099d723944ac487b08e0700540358069090d077e00a848500ba121a0a9c20f12c6259444a91fd02a6077c0f046f980f20cba378c85b065d1ba64e480b08dcf01e415990b68307095c0c1437f82da0dfa363c6c7056502ee62a8b8518a602ec61143d987b2051a371ca8100d912762ee8ecb015d013e027849c8dbf013c39b4177809e05da369c04f14b9009602780248217013c0854119809e0462334c04f0cd105860278160834f013c0d34581809e1602368c04f1189) (ReplayFast.packedGroup 6 0x6fc08b88590ff24fac0f089350585018e189830b13ea047c0d483ef056a0acc031825306b10c6e164849306de47941df85b9297e0c6c121832115225524159436f90b60ce635f832e8643465405890e6863700fca99829d13b2171c6e982b2859316dc6c093250591057626684c502ba232c6594041877e010217bc5fd201e2c8a11ec3910971010602082ad039a16e456f404184d60ab41df834d00820bdc11e4041855a0efc188834d0642010418d824d20710c861b283210b7254f2190c34d06c60efc1358365055a59cc53c84690ab6384c3df96412852099415a431b808249a49218c3a85ef0bdc02993db003e1a8442d82fd065e0f142ba42fd80f21bb46af42f790b6005417b900f140a566a17bc85b0972362c37d42f58f7e578a16fc01f14a90ab60918ade847f3a8c87f90191e9243cc30c823e850f04ec01a86c4849b49a42698c3a847b216ca998ed6846b441c7d2422d86ca2a6a10ed4f90c36596c023822883971bb441481d70395078e20184ad0fb107860588ca083970b7c37581ca83af19e400a86a1065e01e435e86eb1386112c68e844f25d6004490089b482f7188c19c416b909e2c54109812d068205ac0dd89630bb615fc0bd8b432542051c9858587166e2cec3de80d282f7176c2bf876516fa39b42c28b37028e2cec0bd878683770d0409695cc82d72cc40b5819b912a0c9a0b5cb3103362d0c0eb8b3b0f7a06ec2bf83150efe084c00a890512c6220416c939100f20e7c24c816b101a216c34f86a103de202c380863d0e2a335a0ebcb310376160c59941bb868204b4a558fa9029e0e7c4b180f90375066e3b2834104262df4abc8b37028e048c0cd8b3b0b0a52ac7d4839f12c606ee47289a90779066e1a09579028e084c3b28b7d166e05ec2da81bb0af237bc0cd84cf16722bd47d441bb868204b442787c91be62cba0cdd579028e16d40bd85791bde133c59c87a528c21f6c485894c831f2cb458a877f00f22f5424c819b166205ac0c7832f028e216c5a181bb0b3602c20ddc34129563ea4303839f12c62cbc8f488e50715066e3b28b15068257dc5a1819b10c62d720cdc49907d61be410e8b3f028e1b742cf8a56831f12641a08079166255e45a186f102d72cfc85b91e502d6273a0a0c5430d55041e22d80b12036532c80e40a38c3a11ec30540819866323c5a18c95172e11d469b407f8292139203dc02d002a01ec01a81392842077c262407b80ba2c72011c02300934ecc016c07f01021b4a013c88703c1008e0119491005a009c75080491126389c0118623004e3a8401680b108ba3a3433c871e804f008c0138ead0c461ffc03d8b4719be40f433b805080f7224c0138ead0dea1bb4011862300f620bc2ba408f8de602e4722407b91261bb4011843300a31ffc28e84df1a8d009e016807b1b8213dc0288689262622ac434889300461e6474382351bd609a4b158ea7004e14740bb84c4804f224c011864f0a3a13140f684812816009c2ee407b912600b4028802305fa09847308deb04de3a9c713824d05fe28a47064051887a107a027c467016101267568467083d00b66b294910047013c9ea8023005a013c38b8023005a01ec6ab82870b9601241c68d5a8093484c027402d809e012402793790a16402c03d8051050e172c2e4802d1b5e368c6d3840f0fae023c49d80a31b3500b6016804f26f2142c909900b00a20a1c2e585c91b9a375c6e7840f0fae023c49d8dc90147255471c81890b5900b602793790a16402c028828701463bec0168ef2814700cc2e583c32a5a10e2016c02d009e4de428593110be2402c9868051050e023c26c83951da101ee90a804e807b00f4aab404f809e008c02882871aca3ab4750807b011e063c746408f88b6371203dc04f1d42008c6b282870a0616546ca404f809e00d408c815b0d8901de24084c4809f008c6b2404989f64de2022c0410a221002016c893050e008c3cf8041242a00b420085cb262218b43e8838d0d45008e011828700a21e5402285f5009221e44498077005a145c02787d10c5a357203bc50300ee1b843eb84670b9216c44ab898723ee204c047868512b2267c0cb802f0c2a489c08385eb10aa1a6caa98884809f119c027802d0a06065c51189aa809f01141ba85f48093008c14380510f2a01243e88893008a17d4156804f0dc10126011828700a21e5402285f50a1252fc449404591260114b0e8878808b119c6c140238146353c051807b00460c6c14380451da2103c4a0893b116a25541908ed51bc6484c6cd89ab1b910116051807b00460c6c14385cb0b9a17246649213033605049ea804519fa119c0248ef31b9e0e34b4740498b9a17242da81ba808b131402293d5242601242078941127622d44aa83210a36148c6e789ab1b4d01262a585491d7608d46fa822f00923bdc30f864119521304332851b1c7e15e2024c5cf0b9a18d420c80492aa105062e585cd0b92349466481408337484c4898911116a21c44ab840f06420bdc77989ab1bc6368a0a0c70d2426172c2e48d011a3632ec23385491a5e152c5d8819b0282244c48888b510e24c4c2078dcc8337146c75f41418682075c0f1823514f9028e03d8023050e0c6c30a85cb0b923a340a080a31d360fcc383840f127221c448784c508fa3a1c11a8deb0336550457b8e0d0cde17b431a82631d4d))))) (q (q (q (ReplayFast.packedGroup 6 0x197c32781af036601ac0f489fb0ea2028c00380a1016107d62409206800f005437480070afe0b945568f3c814728a405141e984d20bfa0e9c04d04e209bc3318e5f061e0c4c1be828b01ea0e7c3218a0d0a9644020d9c4990ab2194417f8150835f53cc0b1805d1502156c0d9815081e701e400a948103222c2c6c883bb20a215640f381e90ca2148430591df0d0249cc0388bf32281028600f826f04d24974044804d04e2198c03c865f002a193ca608f1b2c4230ac262879909321bdc0f784810ec2028482880f319f218048ef81508143005403580692902056c24389fb0ea20f64a914041a98209bc058804101625304134826f003e1b347a390ef202e02847c1866d213e2d648724137a98209c405890cd003e06bc13881cf1466198c09b41cf90c60b720d7c0b121ce02c400f90fd04de406432f8659002a1b3498681cf26463d247d384fb01424c4c2f586670cda19bc455860b21e6428449b95410aba139c26e90f6826f058ca0781430b7d029e60982531851028e72680b0809b09c40538b0b003e196402685250a3a09a4a4880150f421ca43278049039a01bc1ec80790dd202c404487d5148627344fd86f70146195c3b0878d0ea1029e3d0826904e2029c328855905da4b8a053c04d0eb618743d0804d0a1a149409b80a70cb209c40d781d3032224d20e9c61d009a19643d0850d0a4a007c09b81af014e0e7c32780150e521d244e1893510c60ffc37f849917aa051c38d80810eba22f440c8c05188506be292850d0a3a0054035806902ce056ca40811f19e2070c3a482ed079e270c07b84f90da2282c5594137802a00d401693c513220d6c01582ed026d029e00f804d0a3a09c4a4880779e3602c4866404d8cb209bc13880150f4218742a8855b009a04f4035816300ee34fc11d867d1c9e209c3ac8bed273652e40d784f90ce501de0268077106e074a026c0a7087e074c176804c814f09bc13487a10ab6058ca40806900d6154409e82710cb2187469f8e4f2a7601343ac8bed209e059c00a80a719e20a2417083ce83a7196400a87a10c3a216c2a282e70e3235d43ac404d84de09a43d0855b02c65204034806b0aa204f41388651003e52443b08827106e14ec33e8309014e07d402681d283eb19f4394864f185207d422c9457147908ee13894c10f4201e430e94cf1a7e09a46ba90cd218a43a483b88d921c5029e01680a6809b00543a3885b003e01dc026843e80ef007c4018076809b1e8430e8617060a0efca4880ad1e361f3413786cd03ea01344e341d384de40cc0e983051f8d074e8af87a10c3a074c0fa8d3f299e44248ae84ff0ab6052449e41f58022051a0e9d15f0312065c0568f5a80ef147413787f50fd20cbc262807702ed072e3d0863b11ce344c299407783a607940fa8cb3101a187424d836300ee058c184806900d607f416a802b0e96177203bc1d310b607d40f79027101a32cc307877b06c6058c18481670a4e03b403b81ca83eb079450241cb90b6074c00882a5196620340f7875b0aa214ec0f2806900d638c42de41c787c230547ee41c19dd629e43814023804622620dfc02328d106a6011948682eb008c43a415d804625ca090c02312dd00fe3fb87eb03dd0046008875b007d018e2528c50807f00443a7803f0ab5010680b80331f4900fe1df8175022e01240088803007b28e400cd0bd0e05004601f8011008216e400c81c1022e00f43fc84d1002216e46ee8018807f004402085b90032070408b803d0fda186c00f84110452058201ec23b0ab5006600c8041077e00f4121868d00c64a8400c90b7002216e4020803d297e0efc18882e32c1a09042bf803f10b21fe4090801110b2209c020803d048216e41df8015028622e42ad813b04f9048609084cd113e555c5614121974a32c45cc403f877e010401f823b0082004400c803f077e0c441f783a5099a018c95090b70b7200f4a5f82e32c1a090c12086892ba255241268679277242f44ea869d174a086c372403f807e010401e8243077e006400885b9024220243dd89ed08921552090d4f9024e154201fc0632542006485b80110b72010401e94bf077e0c44171960d048200fcae8824d0cf213345ae89d5196244f201fc0632542006485b80110b72010401e94bf077e0c44171960d05ea202429383932a662abc0fa90cc803300442dc804110b60efc01e8019007e06fc197403f808200f400885b904de52fc1df801910b60bf200ccdd3095208f2008c0410022006401ec3bf06250066b3983bf00220064031803d08d2073401f8311049a216ca998526807b4ee41db94290399006600883bf11be3bac9bd4011ace60efc23481a902ba00f40e3801100323764090940e807b1254247803d23d5071e00a805d1af905760ae84cc8353048c0ae840700c64a8485b84c923ca439a0aec041002a216c0ae81a9065e1bec02981bd060206fe12f84c4837b543c13941a9831201e4699846903961bb435e8301037a2d6c11f415d803e403a08fc21b038e36dc0f9870280c7018c00a83bf2ce611a408f8243053a0b5c8f582570566268c405885b2a91047e0208063077e11a40ba8015062627d415a8255202235f2031c063077e0572031c3bf05920104249836f00c6374c33a95d10626562c03c95b71369018e164849306de47941df8041002a4a8418d831300c6) (ReplayFast.packedGroup 6 0x596b0e8fc308ce05760588fa0824f1a3c058412199da02c2050d1950161024654e80b080e70bec0a340278ca2096c0934017802e0cec0c88007002205940bc867f1eba080c01389fb2b9223fc1a183cb18ae30d442287b300e61bf434493931bfe311c25a8e01086e1e243c1895f21760a4c0904073802e15640b2833b002e001c0c880a102f219fc01389fb09323d74ae480731bfe52144af894f11e258ac1a18c3511fe02dc2ad833b24920b4c163865104b600441a18c570f66048c6f78c4f2b2205c4936858526a2024c1c1839f086209d418990bd01220ed2039c49900220cec0c88017000e05940bc867f004e27ec7ae95c90686315c61a87b3108a292c47f80b70796080c0c486891bfe311c2ef8e051c0256444b1839f0f121cbc0498895129222a479d8b4b00e610240148c4c804f0cec0c880171eba080c0038165002205e433f816f0d1206dc47f83cb016e07ec24c81b1170a315c61a8027108a1ecc4678209035230e435b82a302ba09143b18d9c83530044003833b0322005c0b78689036e059405081790cfe23fc7ae8203016e07ec24c81b1186a2e140138209073e1bd43768ae90ab2048c0d48312841326fc62b88450fca372c6ff41b1868606c2101c215041e2e120fdc007036e05bc344833b0322005c7ae801102f207ec62b8c350f6637fc62384b51c021e2487d41fb80220cec0c8817902de06dc344834317062e5c6cb87b316524e320dbc33b0322005c7ae801102f2325462a8dab1bfe12dc63241b19b2e2e14ad78dfe82df004419d8191002e05e40038165014205ba013c499004e3d720b7c6fd09323d7433f816f172a325462a8c1d1b56083c42581b107bd05be19d940b028658ac37e867f03f653ccaa88ccb2022096c1308285061e18bc1698be7036e37fc67c816f21d61f5c87841fba20a1e24881417982ca001c0bc962b136d05e60bc816501420cec1d989b7158e3bd433b825b0b15059619d8191002e24d2050c0170676064449a80a102460cec179801714ed0286050848b002e1562050c0070676028427281cd002e5412050c01709aa156200bc017002a0cec00385f30c0217ec5534017802e07ec00894e8802f001c0fd80150676005c37684e30f361dc4101885f0022028431388e10cf2059426240a186264144050420382460cec008800703f6012442f8191002a080c714967114ea287c3b687710ed61a5c90a81bd0c4e0c045528abd041250b433c95112a36482460980b1075e305c2c491e122dd08264fa8a1284070cec00383070aae09ca0fdc007002a0cec67441f790ae339a0f4d2130755075600386fc83a7280c11441cf89fa14aa0dac16300ae016435a41b3905220dc2a195b6835f322cad78c5280ef50d402c80768353189c003826b11c253a433c812702cb059409b8ccb0347015c24b4137800e0822092c16b165903ce0e6812480430b1401089ba814716d42d48d3d044215b40e140a1861e0ecc293404180660102040cf271e6a3e244d588b1133a3e1c3eb92270bd6092a020c9ab1166223c455893711c6206c2c9923e804326ac458899d1166223c45589370c32038438388e309b648fc44b80b4800f007c0038a3304d209c433180210ca23b1c2ac4021809209c4020804d04de0c4c010866304e20104585801f126a001c9019621026d0106010801f000e28cc331804129e606d493e404180420e7c003804d04d209c41378663003e196432780810142073c02091fe8143001ca6090e6810328cc03c86f910c647fc2ac804102a20ac49ff922904620a6a020c041010218fc25d8c50810312ec6464041897630b2010c163009a09c413783132982058c003826f04e201340ad8167290201a4035801f146609a43318015082a01044e08ac3232a58840fb827b00f21be404487d5147a411417b884300561abc4fd946702de0b541f482950f06257c0d48c34800f0124003815b02c601a4035801f009a09bc37786f704d209c432f8659002a09ec18983ef014607542ee80a101ea02042a5802100220b84063882f098a1204a8d40c78a8e121414d40818cb2007c32f86f70dde001c0358069009a09bc0b1827b04e209a41f780a3062607542ee80a101b253040a480150c165204331808119ae062432b87090081028e0ad816700d201ac00a8ec706fa04fc167882f0a6200ac0448be68103005432c865f0c16198c1018cd70a8a0f02010c6ef0dee001c026826f02c609ec1f7827106265204034806b04d2197c00f8659002a152c32881d50bba0f640a380a101ea41b4502900f0afe00841f885bc8043001c026826f02c609ec32c801f0cbe1bdc377806b00d209a4138865106260fbc0ea85dd014203d401094c10a96520424c86630c9e4fa406382b103a62b1451e904518520fb42ec8f2312c6025c04a8917010210b2050c01507de182c015852703f61d2a040c0d901ea412450d908a80ef015c32e400784d209c4050865120a21bbc37b94c1093201341378663003e1b343278049000e064458583ff07760e7c293830f17aa0204529814701f249cc04c807703461c6a003c04904d209c405086512982198c49a8007219902863318558800f007c13894c10dee0134134826f0cc601e432f8659000e520482885590ca20ffc293830f29e649cc02e80f30dd1001e00f827129821264134866300f2)) (q (ReplayFast.packedGroup 6 0x1c742c68692844b45b468f8934841f2734a6284548413132c8f280a883af133405441b38d0a02820b5c16b216d00c682380311ed9023647d802b011a24720b8ccf51e6200bc7c941538cf21aac35387fb03ad023604681c2824b273405840cf89322d747608b5a817312ec0a99466809f080c003801500f202e4092804f0c9a095c20d8208809f013c5ca8c8d16820cec0678c94824b013c5ca8c8d04060cec0038079164632545a080cf869a1c8461840b9819e013c6468203000e0cec03c8c8301721f04591930718aa1ed49c88dab1b52258c8f488e5058e0d349fb8c308173013c5ca8c83025e32345a08203067601e405c832f1086410a067c04f073e323419d835d0f6a3152027c33b06ba0d34027839f024a033c5c887b51709049661687b51845033e4a8820f18a1013e101804f04ca48a2027c20300f2001c18e885b104a0d741a6833b018a033c0d9804f0249033e0f982450c0a0e6c5d180cf02e230b418f8c5082e3475c6118c210746539a067cd85191d013e1018079000e0c7442d834d0366013c6199451172d013e10181b3018207e40f580b300f2001c18e885b104a0d74153834d009e05c4a42945112ca308c8fe83a70746033c0a38c21012614f20b8c8251b8e365c29e817123d1013e10181b3069a0d74010820f170a013c05c916a841f5144a738c2283670d3461681b31721082610184c506dd080e1ae816b82d60d946a5416b9a620cec1b1834d04d607ec0d1816b04060e7c4a8920518a5080e53f8297048a4ffc8f241a383462cb20fdd4d517250246264809083d32fe418941b58e9e12bc11641b386ba01e4003831d10b61d4491481eb03f206cc3858a908367379c62841a398460afc617406181f215fc0cb806081e73cfc36081868103554402d921304e5008602481a32c3a5224314860d242656049ea921509f60f240e6806f028e142c05880f30daa3cbc01980211ec602040208f688043146445788d500661b54233809922fe00848bc41a3ac3a5304a448629230656048c0880f22f61f5c0d18049079245ec7b281cd08ae2b8a0d1d4c12b0246048bd82cd1eca119c05890de81c7038c4d5400991ae22dc18b8bfd001209420aec05d034502a6873803b2d0a00ec7a081b302ba3e9c1359019292243fc4d588b1133a22cc44788ab126e09c487d8613006643dc054829f0a3643e20d9d0e72982439ca4890ff0366406430c815d1f4e433c01d90fb2d1a1e24458899d016a3d0487b41b3a426439a0aed21521cd02ae28f81b4813302640a34027900a1ffc05580270c36189c0fd402782ba09dc05588050ff21ffc0d986750cf619e4752802702c24f7c85b85f903ca07a48089051194e07ec120826106aa131cae141fba0220794139825904cd06ce0ae80ab100a07943fc87ed160a06ccae893c283672b5c0a189e10c16096c665415d8156004440281e50ff21fb43ff86a10d3e014c58289c313da4f0c220824102b902ae0b788050ffe06cc055816504e60964a79832a82cb186c0b240ab8ff21ffc0558ea50c3611220d9c7ff036602ac1318ca28367189c0fd81b30ff2201426692130c4e00440b7836d03ca150460080270eea19ec33c83a1015a4f7c85b89d5094507ee33a8448836704ec40281e5057506a63fc87ed036607ec30d81a883f707ec3fc87ed2b2e2dec2b8939b040607ec104862516ba44f2104c4d329f220140f284110d4e150433c8c9d0741080e0fd81b3100a07943fc87ed0d421a7c68a8db10d7a18f42a8851b16f6174420e8ca683f7133437686a1100a079434f8541195206cc0e9c0530aa106ce0d9880503ca1ffc75889ff03f6146c0e941fba6ae074e2668db916f506ce40281e50fda06cc37581d2836706cc11441db8e9a12820e8c147032e002a0dbc079045106c62fc85f102c9062e0e881d903b6033c0c5814c835713d432894c683530fe40b2417991fe30720b8c035148102a687b90ff203201047d3402d805a02a20b2c0070cc9057699584f50621041e30a85e50e721f5c38391c680ef184c694404f800e1bf424c83c70cfe01dc05887a3009d01de58a821507aa0f5c1cf8007260e1bf41e38b9511a619fc6e38d9717022e448f482c709321a444b188e50646091417f404f8bfe2e42022c04f29220112027d61d0e5201dcac080450016484c9ea850b020e05740a489bb205e3cb480a804f2065057690994c1027300ec23c8272820f43447ab915d009e456a03bc00b0272587403b9213261a13940a4937909f64c442fb860d00765604285802d02b6508401584c50356004432e80d909021134a4d902f2056041c8194045808a04e69098312808b56048b2961d22c2484c01d90d3008a453ca6093d5291202c42f885f71ade4a0493d84e5010a4cec03b843b090205fc09c821b01da4fea022c45b0161002e0bc8fb9001652cc0d6400b82f23ee466381711f8e05e40ae8fbf1f723f140b28f1f008a002a0b2c1651f7105e67d081791e3e3f0c0b8804f1f8d05e67dc815d1f7e4c347e2937928f23c4c0d6850b001505767dc815d0c4a06a20aec1791e3e3ee47e3815d08c2402c7e141a982f23c7c9888fb882f305c47d08fc708ca02c2005cfc10c9e3f1ca4492130be23e3c112807b1f7618d4016900b28423f0c0058fbd250212048f885dd09c905c6ac08fb882df00542f785f90a69) (q (ReplayFast.packedGroup 6 0x1dfc19f8c2f021e19fc66093df23560594a60820109962a7403840cd80462e4c1b4947326ca217464980c994e629bc778959480471584011839f0192314c066819b1635033601180c918a632441ae839f14e629bc1f183e52cf6079c413882519263bc46208a5f073230bc1638e6881930f5c07c40238096008c0978c810a92008c0968c2f03b229cc5378c9120e2123406694e718a60d7479c80fd19263bc46204023829206245398a6f004632448c7896312d62254484812318a60d7479c8c931de2310407e81b48047083403c819b16ba17644b1896112ca25ac44a889b23fa062c0a681a1019206fc01183cb185e0a6460d404b98f2327c09a819b00962c6c6879655073e2cfc5c982db028d012e09a8c530476012c59f90b7185e51ac4b189490a9a32049b08c6b18e108ee62980f918f2327c09a819b00f22e4c19e8c2f03531dc49f090b683370cec1b580e518a504d663c8c9f026a0cec07286ca826b31e464881350326314c0d4947326ca2cfc1cf885d042e324c0cd92b083532cfc63c8c91193e2e4c10985db12c622540d481b59ad230ba0d4cc791922327c5c982130bb604d40c98c5314e629bc78a80fd1e72051c620939d1925064e1ea90b6826b31e46488c9f167e085c2ed8961131612ec09a8c53136630bca288b9328e64d941cf885d1926064c0cdc7b32b2904d664880f9067e30bc660855081f3039407c8561028d03e60088b89192503961ea8ea91f5252ac4b1839f0476225411e80e5185e2b1c12990b681cb3aa4a558fa912c622544d4823d04760dc44728949073e08641ea819b17262cfc15c81b5192212cc39480e5190203e42a58c79200a324c3df81a881cb4fdc39880e5026906d61cf83330f021efc0da419b9f52066c4b1423d86c60d345c98327185d08ee1ea9613188200441d18c9283e3004464940f987aa219464881f117263ea4a558963073e004444a88e51352051c65e95bb185e045407c83bc83e320a41ea8b5d0f6a0e7c0088cbd04764b1c0be81f084770b540f8cc8b167e314c00a870f216e274c035813683874fdc47485da835306a440441b586ce2a0c42c874f035306a4405418598a6584c3c0839f07ae314c0a381b503ce07c40c28b93265e0cf4648892d185d06d66299299185e0cf419f8b3f16ba2e4c648854f036a1334056935704223db20c2cc5310ae2d7459f8217002a07c40c28c8716da25948fe81fd01aa02cc0e1423995ce314a094c4fb1926171480f8b932caa32440948ae7185d084604c8c62841321241c3942283b70d3c4ba41b3a88e4b7c2ed41a796ba02a20b7c00912f2195209bc02b04aa246a049c78920cd01860498060808319ec0d9401b89fa0102009c0130035048e10882d8804b07cc012410f86ae05ba079c0211d5645ba038c0b10945010e31c824e804b079c1c7400f82c6003c01281a7281d00960b18025006e043a012c50f001e0bac1828301047e005402194f300b609cc003861b004a1e7432d87ef06c21c9c1244043801e0c0411f94f300b609cc00385d2801f003c104823a801f058ca078071060e09bc12181630246010c11f805d0156003c8b386a903b60c1c13782432a1e005411e8aa080e3543c021812300e208fc00a803702c609cca79810f0c360094253852511be19a493e404382c6155c11f8b0b000e048c03880152cfa00dc0b1827304860c1c177804313ca53cc8089051021e04dc02995c30dea08841ad80f3105e0e5c14090cb21b6435c86188d920e9048e0b1940f0246004411f805b04960c1c13980070471092e0918011047e058c2ad950b0a0e1aa211fd67d04e2165400e4209847e509435f82a927fe01e4104423f82c6404211dc163047653ca11ec82702c6156c287927d29e508ee8088a81284908c61e08389061d01463ff8b470cd60142116c0150c4653a435586cf2a75074e00a89ff0112550c35e810b03a508a625d8be4844b02645a040d38f7a16cc06941e584da2cca089cd2d0bb903aea4084cc814b02c46b9404380f209ac18380430d12165411281e5216e1b9c99290ab1522044c07583f70f2202940d494bf0b4d02960a380a505021694899958b226d079611482250b2a01e4177826b008602c454b823b03ca0acc8558a9102260a04203913283cb09ac2ca8225045202c411d82ef152e1a2451f81e516862cbc59887b3074608447a7913508ba34820f2c26b0b2a089411480b104760bbc54b81e5045a251ca5f80210a522d2c140422d947e09ac2ca80b10476001c1778307008603e424c86f5045a08c43a8422d845a1d4211dc1a900a6101c74e423184d60cd490996711d3a51142bf8a36845b28fc07c847528dd08a611280790c4e09ac183804303ca19e411486ab0cf200440d4805310b6237c2b9868a845319e403c90b70dce35243529325215607cc05e82570352268c22980eb0af1089603c862705de09ac18381e5044a19e411490b71a921a949ef82570af624d2114c67900f2189c0f280071a3e24d439e8cb50d5508962ca862705de09ac183804303ca08a400b8007044a1a7c90c8281016208b433f8f61114227ec7ae809914b108b605880170b2a0ebc04c92131ebd08a62ca807904d60c1c02181e503f642dc3738d49264a09549ef90ab152207cc05e826304ae068c49a811301d60fdc0a3833d14ea312c2be8423189e) (ReplayFast.packedGroup 6 0x9945bd95c300ae010412982570062005480889350516088c72f40fb80923db201ac0d12b8600d413940d180ae012413082d72b863a5c05840578062015c13080d080af015c0b1816916f60f84024817102920a3c018801923ca3a54858828d115622c445f88ed137203ec3bf854d08d60d1cae186e7057e02cc59a8711167103ee00c93df147a0354255892b12be49bc82240d5984e47746394057a0a203545bd80fb00ae2dec01893df126903ee01c8261055d0356018826501a33524ae14057a0a20cec02b811527be034202bc01529e600dc02d8057056e1b1c3018a5081a30f8414795c30062008ca3d91e5075e22ac85880d1117e26e4255892b12be49bc698403181f6343c07d81291ada414402495c3006253cc00780d4806303ec09495c300f23ce458d877f16f6048c1ea8049027601641f08031046e22c4476919d068a033418a919f00a221843d5876b23bd03ee096812916f6048c1ea80492b8603ec0a48c97023a00341f0828d006211ac329919c81f70124ae18129026a04bc4138b7b02464144808855b0ab213ec0a595052ae203ec206814513d60f848ef919d0e0a289a0a5c12f10ba04b409dd5c300921aa4092413582c6003c9398124825f04a49b283eb03d640441f295c3025a048c03c83b1233a03348cf812126360aca096c8630df2570a094c36b0039048e5ae87cf271d007600e95c280b3570c02c811d82ce056c1358b7b04c20c0c206811d0d1217a409082e905f235b4a4083310d5e2c644fd405984d62dec130803900da016403c8a8105d20cc408e8689024235b414189348243003485b8f391a320ec48bb814704564a3429b8c10823b1bf436c800c822b3f747ec84291fc503f6516947b1fc503e614681c681cb2c5c2d18aed0d8500d61b2801d80f205a4808905101ca50ac00a8265026e0ac401a8041024203940b49011002a414409b8035003903960b4807916aa414400a82830dfa0d3400e803522562d6c0a840d581560492069c55b0aca028c29640d1857e3122021c075005e010a066c6d5004503265ae81d681730ec42984073839a01ca038c613293500360068b3f00322e4c1038c63004612c406891fd12ca3784645400d828e003464880712caa314a038c14718c6004464980710b36322a038c019028e01c40088c93002a0034648833b17260cf461780b918820e8c01192d9191502e61d98ac7059e26dc12d91e90f8e091a038c023191608a41d6400d828e322c0f8884f00322e4c109800d1902318c0978023086e166c4b589091102314c1dc8071185e0d040e1814f069606ca038c0191726318c21b802312d62424440823880333de4038814703e201c40a380230032314c0d783a30666310200cc071028e0ee403881471916045c00c8c791cde04a40e04071803231e459f800d1902008c0c48c630422322c03880b9192604a477182090556321c1cf8a2f188102e600c8c791cde01c60068c81191606240118c53035e061464c40198032087c1af8b3f191639bc64983e3077203240a34019991600640118c53268a241c4b38b3f02462d74a5e401980e2314c1cf811d19162cfc0068c810046153c6488563030a0cfc61781c102760a1c00c4071873e325a006cc8b004601c40668c790172051c2cc80d501f2314c072833b001a324406992f3185e29b4620400d801a15345c940f980e200347378b9281ab1664038800d17261dec3b78c2f1922034c7378c5281a70cfc07240b9802201c664980b900e20cec05c8147109200345c98b3f042e008c5ae85df12d624247418c53043e03241f14071828e324c0068b9301a6314c0668c7906be21240068b93167e085c5ae85df12be15344788c91200a01c461740cd801a152c5c940b9801a2e4c59f8217027a008c2a58c79215e2d744b291fd01aa02cc381404ba7f250ea006c00d00963c54629404b9916012c648802316ba0e02025cc8b001a008cb2a8c5310ae2cfc05c93d307d20cec6178cc1183500360a3800d19260334629804b185e0cf464580d38b3e0392025c0d3192215240698c91001a324c0a38023019a314c7418903131624044788907113a31e4723804a81a700346498147004603346298e83120e259c1a98c8a819b0d740068c931916051c0668c790a9232441a9895f11e2258c44a81b500e301c492440cd828e0034649859f040e052c07f896312c2225444d83dd1882051c07f820701fa4964617400d828e003406695ff18a5033664580cd0a9231e2066c02320424bdc19d833d188256ec617400d991632440a3802320e200342cc80ff0e46258c4b0896b112a226c484888118a6033461780fd18822cfc0b6819d18c503361a08114801b081c297802318f203e4617812d112a03344b2896b23fa24244408c5301fa034c6208c87167e00345ae837b01aa0654999412d804624144b188810922314c0698c8681f306ec4b180cd84525212011c0231915012e0a38c930b4a314c4258781041631041e087b307ba3adc1a587e28047012c01181471e2a314c07c812d19220334617833d0a9e2e4a066c12d1922008c0a38f15019a01e40d4412d8046051c78a8c5301f2033403c834303260cfc5c98c2f04a60dda066c33b01f21b2a011c023167d01c616382cf1d6e3102011c1890096008c5c980cd00e2048e2a78c9080e342dc1018c5301f2)))) (q (q (ReplayFast.packedGroup 6 0x1bd40558677011d0236003809b011a09ca057d05102fa1772055c1ef0a7e02aa046c08d1a8201cca74408d811a00e402e80150c4e53cc03991fb02e602ba046c039000e026c02e8ccb02b61af400a8167011a0fec90994f300e603b424480f101ea1af4003810905e224fc14182e905aa01240e28281226603346148d2b0a5903f637a814080e701cc35e86a1002a026c02e800700a617444ff8d8902161542039c3d310b6005404d93e900ba01244ff94f30bc2014c2e18dbb2ad22c2c3f687e70a72410403940e98136089c7b18b0b18f9038e2a793d481af186407140cd882e0f22060c62f17cd027605a9503102d021e1878e5f17d20e12033c067235d01f605486d5293d014690a800f810e098402880c1019a003c8cf40518152035c0a380c1019a467404380791fba01f4028809d021207ec07f801d26a61524b19409d9fba467c04d913d045e24d4129825b147e03fc79d89fb013644f45d583430eb6188c286851d0e92315c305919b2d16164c627405180a20304066919f01363644593405180fa03048ce80cd233e026c89e90471fba5a3445888ed010e02a402d80d7028e01e407483d5271e02741a28315163a41447b681972336134c02891de813b02a403c80c1019a467c04d919d00fa03a49c7800d01ae051c3bf8bab013a2b24a7e89b30a3a45dc946859f2335027606080a9019a467c04d807d01d201e49c781eb01ae051c04381292bee095c1598b4714222d4c72f809c81d3035c110407d82ce0304054919d208e3f74b4688b111da021c03e80e928b242dc2a6801d066e109a074c0a9001a0304066919f013644f48ce80df8ca605246a583d5069101f606080a9019a467c04d8149208e3f7406b808700f21c04a83885b01be01f48cc8565003901f64dd80e12342041431184fb00f9037e0a4919d208e3f74b4688ab126e1c1406f9199137603848d0810509f633dc2a8919b0a5e2f4c43740df8e323dba06bc0c1019a467c04d913d010e062406b80170292045c7ee8261208e0a340749111182a466406f8725222503a605480c1019a467c04d913d01ae005c08b821b00d23f740a480792a0e3c540088189010e08bc823828d00d603f48888c15140e22cc8cc80d9111e12f408184fb1a8e4b0c5a98471017a27ea06bc01101820334354919e818309a4043c0a900f204dc137813b05620ad40f581f90182021c13893ff051e00548239089227a4fa48c38325117622dc46e88ab28f63f7401b80e901ae444c2059198827702a409b8007001a42dc09d928d1a3257dc0a391771d02258c48b842e827702a409b800716a904de0549089026e42c41488079056203348cf809b227a191c03c938f19de541c0bc935b0d5d04de05480cd233e026c139824100f2338433d82d703920ffc49f950719a607745a989fa819b1a24054919d0dfa033209ace31088e1312097c23518b5047e08b811e80ef3c6c74e812f08c6133478d84631d3a1bcc366847d2272450c31a8f1b001e002c7a8802f22823a7433c808908a204d4030811f002205ec2d086ab0a5a189c6f290290efe01da09ac00f03a104be0449542825b03dc7fa40e981d208cc36882ae8253003494691a7031e12fc15e901316fd048e1bc82b0823b085410c8b3c810b0214b49411581ea020a026c04d00b1044627d81ab135903ee19681b881f30a047ef8c7c81ef418c8ea91c90036473a06ec0c30bc602fc088409b80920374ac0809a81bb0d740b580c881b719ec14440d180363df2065c6f5015102ae02e86c8807b045c01e406580ca109204ed4271886325429b8c8c8107059c36884bc80eb001c02c405f8c36104410e405980922d7402c84cd298209a4054805f00ea46540418b591a91020ea6089cd232a343c8088c2b036d01d602f8661099a09c402c94c101062c6c2c080748107017c33084cd16ba02a413495491a91017e26680592982017c0b0927508a901d6107845502a659ea02fc4cd04e209a41378059002a53044e6962100be00d40e585591a26414432891df1269017e02c84cd2982465404481b102920164a60826f099a3b4c4e6919516ba0054710816303963f7404189c080b32d7405881d680830b4407b4035815653ca018c5f10c0219e4770401d803a50ac01880571d821af424a80350082016433c8f6b2b8604243a889fb0162141417284ad28a1016600e942b0dfa015a020c035003a50ac0188a3f2b8500d600e942b00ae1af4380885b1d821bf401881092b8627ec00a81690162298c5ef86991bfa2d4a00ec0310092005401a86cd00820a3c1b783390d7e59d44138a812b861bf400e813516f64e0c5ad85e9147a2e3c49a80fb051a0f840358a7b07ae269467885dd0b8e036407c847301610106ae180350062012437e800f022a01e40848041003a27ec5bd80590312005c5ad87510292056c0b3806b00d2047c38180fb216220842bf80b300ea047479e83e101f2257c04e80db01ba032c748817480b300d403c870110b6012437e8041001e0454344803116b603ec0a383d90ea206540cb90b1134a01d41e0837100b20f8474a88ab117e017c13c95cb1685010602095e1284a022c369405fa6b214dc338827e806b00d402bc031216e570a01ac04900ae00d4ae180410c8a017c00a80d102b6059c03585dd0da2517c09b40d181a2012401a805b29e6) (q (ReplayFast.packedGroup 6 0x56c00a8055099e1ff403b81470102152c2848319013e023c67881810bba020c0ff80b309d2210c58982a115da0292047c16302b60c440478b70813f058c0ad839f05020c44047c1fd07360b5404140819852348c75e800a80ef101408f839f0a12348a02ac017007201a4024816302b6005402a84050e060ba48fd806480ab015400b806900020024b15807704c200e400a80650b824ffc09a817f1c6207d42ee4077800241ca02ac01704c20004a05935b00121264a40962b003e0234024811f24c2015463e8d2280ab005c00f8163008214b200fc08d0092005c0b1826100720054000830305e218ac5f783e725c61ac4034803d093258ac545801f028e0a0472783c900aa348c28e82fb146a4114601916e80ab13ec2e280f280534ffc0324017800e01540248001000e502c00b8039202209844f990511e0a002424c807700523f84040884710c6054203bc001000e005c01c826120a23c147f0886303c9005e04f800702721394000940b2c56156c05380291fc201dc8068843002e051c0478dff15da3d72053c09f000e002424c81e0813f001c0008b72811b00540008ce880530004003940b2c5601cc7f0885b10c600a400b808d011f0e7c49a8a5f050100a600380011fc2218c42d8119001207b4040807300ca1264a059011002a156472690cd0f3212040149505277a00d4ab8954502a21ab4665910f04ae00e422280d2811b001c0008fe110c6216c42180732816005c072814300da503c01c950517c1021e3ac84ed0aa101ce003805480cb13140014041a42a000c0f684c5291217bc1e9803b2426015400a806502ba125c408955103e607e405f88fb00760054020406580061314a4485f124260054044848108a204e40ad816708ee12f202ac0011fc9014e043831280a331545a08c8d07d23072023c85f19fd00c60188f6d008e484c79940479f0a01447928f6d27aa3db428d850b01a23dfa018d4911ed900be00086a8803f06940ee4013800e4c1a004c0010df9000e0ea8001802a0154000849916b600c40018c6d0155000e000849900aa2d6c35e80cf013e026c42d80cb003e074a000c055002a026c05386bd019a1bcc37a80010d421a7c4ff800300a601cc2a88695021604f431e859720f21ef45cf92d320960c42001c0cd00021bcc00a809b13fe014c2ad4001814e033437a86f30d7a015404d80ed1022125c061800129d2000c4178ccb04ba175457d40038012015405380ed0d7a125c0f581f9019a53a400180010dea026c1f580c3017e1bcc00a81ef01fa138c31386230ab655c406e823104cd002605386bd00aa03b424b80c329e5000e00080a70d7a0154076849701862c72000c0a70d7a01540768497017e030c04d8015023601ac00983510a9a153c024877f097a03640a480cd2b021bd40f583eb03f22044379846f0d9a1a245ef94e901b608b412e928314ea023c333804723f60c44278839f030215740c4806503ca0004866913b227242b4441908280030024001875105ca03a43088001062e4242001c0090ea203a40178003011a06b2074d0b52312464c441908c805f03a432a400392f225fc4c0890d111e21dc0808349000600bc08e83db088611b2074c6350c6e421a004d0f121da39dc7d28101218a41dc004888a80cb304c5684047819a015405380ed1022026c37986bd092e02fc0618015023601ac009835129d24a0c313854f045a29d412e8049097a56040f980f505aa0ba47bb951b007a163c08880e88027029c35e805501da125c05f80150136030c08d84bd00d60334ac086f503d60fac0fc81f310221bcc5ef94e901b615dc020862704c203f4023813f0efa152c29d951b0ebe47ec00982e900c901069418bb705a201042a8850d0c6503b605386bd019a1bd433c86ab0c46026c04484512b021bcc31381bd002a1204139805b01f22ba42b781ef20a203b4a748bdf01e203ec8ef40f980d6044a078c4810d7a005c0f440ed814e033424086790dea1bcc35e80550d9a026cac086ab29d218343138623037a09cc024805b02e2433481480d301620f54a40807705820a3c12e864919f1034e044845100b6012486680b100ee34d461585dd07ea16d40f440cd800e02aa065c0552856005401886bd0d421ef458281548157015405140a780aa131400380a3ab020072046c7890c223e6c7d8863702dd01ce04d810f1801015602a807314c101964d680f91826435202ac6bd00aa0a0c04695810c9601cc00a804917be01940cf8dfd092611540f240658092001c0468055127e1af4141935304c256043258ff70aca0174a798073002a026c189839f0156032c03581670a9633c405180652a3626b2051c0490d7a0234003805502120a0c0518699014e4402065c09b00e60174a79808d0aca4d4c3258ff72b02001c02a86bd050624fc055810902ee4044069852d134e170400b89468147001c0468055127e1af438082832b02192c7fb85650196275486081e3011255544d3849d014502ae35e80b1219a583462d852d0a96028c00b85c080ab1af437a80ab0f5a02349a9853f0a8612143cc8499000e0984ac0864b1fee159402e94f300e6102400a809b01fa138c2c8830f06260b1c02a839f254e03341e080eb1b22156c102852d0afe051c2158915123223c44b2837f0bb230fa066c6732101023635e8073011a) (ReplayFast.packedGroup 6 0x6c010800b0cfe01e400f85dd00ce009456e830904f600fca9d40238042002c33f807f0c0a0954018806b003e177403380251d1209ec2648ce30039006e010800b00f2017c2a68c6b003500860109481004e343c5ae8413001a469c329928d22ee39b4a988962804342dc01590b7000201e4a3f875100162c8c0fb8009093227eca05962b028e445c4b1895f12d623944648909003e09cc0b1806902b601ac017802105020c2403382d5002a0e6a010c079216e0004a3f800b164658aca0589fb001212643a881f7028e445c4b188e512be23244b58909003e09cc034806b005e0134005806b005a008402080690002502c4ba808918be008a026d0b70016002400f8079000251fc591962b281627ec24c875103ee051c88b896311ca257c464896b121209cc034806b005e0084899816307924a0c51e86af0bde02dc5f695911e3a01848b7402f848a0f640a3839f1a220f0402b82e506e217743b28815016618145258a4f1662303462b9591073a025404b82c705aa0c8c194805d01aa04c409987c527ba2882005c02f001601341348122809b01340178027043e001c00c928d22ee3c5456681471cda257c478816326e63adc163801f061d002e017821f159a00bc10f8079001600dc0ac86d10a620434505400b803e00bc0059365104e09a4763400b809a09ec0178d0f043e001c029800b000e344c36f402f800e01e485b802f04d20ad2018c037022e057c04580e700a2018c0c3402f800e42dc005c0c50986002a013c85d25590046017800101361a24008805509a603245ae84cd05be02b40588079006200340a3906f044a02642ce820d0ca6424c5ee91cf0d662cd401386bb00fa2caa02ac09b00aa01fc00084cd15621dbc9a980a280ab000402a407f803e09ca03ec0011879016600083d080671b6c0408faa80371534071842109920072005c00300b1001600f8005025a020c00d800a800b451400f800500664184833905f20c6184405a80e1133e26644cd809d111e21b44c2855d0abe26bc82b80311bd241943eb807c8067007c00280f70c26007c002914500fe00cc4b488b1133a035c08391cb2b02003a002d145035a3fcc7fa8ff11f2a18440e78997134224dc45a8969000a44840078817093e157c7f540838106418a00dd145003e04b4309807f0f12454400d915280ff007c8e691d116d203840cb949b00fe00c2005c1990015020e049902c810334e4054407b8d323b9a027c363069a013c0a8407781762cc200ac015010501b600a84bc80cf00540fe4063802a069202ec01511f5015e00a8cf080a300540bf40398d7a1f02011d169206e45cc33686d52569007e01c801f00da0174137802324260072011c01f04d6005c266401f803e13340114043947a0144822402384c2008c021958f003e01240d390b71a924ffc2f48090803f09bc0b4801e8087484c1378169003e010c02b802304c20f32021c04900ae008c137815b02ce098400481250086352202bc26f02d2007c06440438da20b5ca124023a902008c5ae80628047059c566936510ba520464b816904c2008c5ae80432572048c8bb81270241010e021958f1e2a051ca408b5d0046325c18182e904864d9442e8829104a210c0b3945904de056c0b4803904c2005403380b9234e4a340908653041a1a2445486870812282402b860b0996354424b850909de23ea033c03904c24ffc54a85e909960282021cf15028e52045ae8c9702ce4d9442e882910865164137815b00720984033804300ee17a49098a950dd101de01180b9234e4a34329820d217e426c8e188831151010e034936510ba3c540b38acd00ce051ca408b5d0046210ca2c826f02d2058c130808501124ae44f5812301b2469c9468653041a3e2c7ff90bf2136010c4544067828e055c058406381d602a202fc00128fd012e1538d9f1ee23844031948512ca47f4025405b8002502a02ac72b00bd01060109170807b35d402a8041000e4d4c01e4055800e0004591404180ca0004020847d03a901060158e17000e01040348055016253cc29c854b025d015600089c900f6000a028c21700a20b94a5e833f12ca29a4606402b8056001c01ec01f04e500ae00b821b022e0124a18815b0056574c130805b0002001c035811f007a1c0c087962b2816556c8fa81db26be022417680c08057012401e839f023e09a4004961d093200540008ce92816056c130821b022e0124a1881490022016c0c8806b0e0647d486380550056036403280a5010e12047288eb900ce13ec0384055817e019200fc24304c2005c000940b26b6002424c94812c56007c046804902c6059c0ad803900d2015427d8551297e01dcb068a0d135a1d6403c88c1151a41142bf8409108617142eb84050e0650c40ef895f05d2031c06a892b0e4e17e40c193690d5d01de02a84fb04c2005c000940b26b6007c0b1815b002a01dc1888115059501de02a80012c56002400f801702ce098403b808101121f540fa80ee8103023400b9481001212641cf801f000258ac02a84fb00ee52fc0248081031202940008e8f151a1712040c4fb0aa214e4000940b02b600e400a8147077e1c0c032808711f501de27d94bf002e01a4a40804902c60984000929f023e49843748b590301015600b803900d20984000940b26b6002424c94812c56007c046804902c6))) (q (ReplayFast.packedGroup 4 0x6a00ec01f0379006e0038124801b02b41568d188003000400640198002009a00bc0010345005600080768027000485b40098002352a003c0010999000e06480018092000c01580070001000e0008003000f09940144003803e000435f8a810036001c012805900b60064009801700fe0524035803d02c6007400a90aa8003008400b80090042005c19d80730006126400380650002012a010c1690042002ca408003093200ac7a3814702c63e940ca8f4b03c90086003805b06c600b40059481000e016c00c800309325244b0e816302d2047c011806f005e34440214009800e002424c807900be0084027402fa42a0112016d4c1008d00560ad80148003000401c4027801607ea012c00111a5008e0009260804300043e04013a7d60004009401b80020f1a00cc0012c55002e1b18021001601fc12a80190002502cb15801b11a6520433f80790292056c035801f29e600f4015801d002a42aa00ec02d028e036400e802306120b54a6382810eb20f2402084fb1e3a01c479740238782015c1768d53015d007683683128033006c010800b0cfe01e40a4801900464c9415980bd02564264036806b003e479c00884c922aa00740198dd519c651ec18788b105aa531c47680df1741008e010800b0cfe01fc12a86050062008c9a9830d0a96) (q (ReplayFast.packedGroup 1 0x632002c075000e01ec006803b19c64f54b0e850b0009003603d8007001d002e001800d002601e400580370dc50036001800d06ba007490180350022) (ReplayFast.packedGroup 0 0xb000a05a4002835d06ca0d3400180010032002400b80150ca6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37851 : (runProg 6 (evenMask 217) (s37851,get4 s37851 0) p37851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h68 h72 h84 h86 h88 h90 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3221,Z7168,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4070,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5183 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),Z6288,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3380,Z7332,(R u65 Z225 65)⟩,⟨Z1063,(R (R Z4312 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2007,(R (R Z5405 u22 22) u86 86),Z2007,Z2007⟩,⟨(R u113 Z2743 113),Z6528,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3614,(R Z7562 u88 88),(R Z480 u26 26)⟩,⟨(R u90 Z1331 90),(R Z4709 u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2146,(R (R Z5807 u102 102) u112 112),Z2146,Z2146⟩,⟨(R Z2910 u88 88),Z6671,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z658 79),Z3800,Z7730,(R u79 Z658 79)⟩,⟨Z1471,(R (R Z4939 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨Z3073,Z7019,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3244 63),Z7223,(R u65 Z28 65)⟩,⟨(R (R Z810 u72 72) u112 112),Z4144,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1813 u100 100),(R (R Z5340 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2571 113),(R Z6356 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3462,(R Z7404 u88 88),(R Z271 u22 22)⟩,⟨Z1153,(R Z4456 u112 112),Z1153,Z1153⟩,⟨(R u36 Z2035 36),(R Z5474 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2790,(R Z6555 u34 34),Z2790,Z2790⟩⟩,⟨⟨Z503,Z3665,Z7608,Z503⟩,⟨Z1356,(R Z4756 u72 72),Z1356,Z1356⟩,⟨(R u108 Z2176 108),(R Z5848 u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2955 113),Z6890,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z695,Z3849,(R Z7753 u34 34),Z695⟩,⟨Z1503,(R Z5008 u112 112),Z1503,Z1503⟩,⟨Z2365,Z6144,Z2365,Z2365⟩,⟨(R u108 Z3111 108),(R Z7083 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3263 127),Z7247,(R u65 Z68 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z4262 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1896,(R (R Z5360 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2624 113),(R Z6398 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3519,(R Z7489 u88 88),(R u79 Z343 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4546,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2054,Z5658,Z2054,Z2054⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3706,(R Z7648 u34 34),(R u79 Z551 79)⟩,⟨Z1404,(R (R (R Z4797 u22 22) u72 72) u86 86),Z1404,Z1404⟩,⟨(R u108 Z2224 108),Z5891,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2994,Z6930,Z2994,Z2994⟩⟩,⟨⟨Z716,Z3879,Z7805,Z716⟩,⟨(R Z1550 u86 86),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6195 u34 34),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3162 127),Z7112,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3297 127),Z7274,(R u65 Z127 65)⟩,⟨(R u84 (R u68 Z999 68) 84),(R (R Z4288 u22 22) u86 86),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1938,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z1938,Z1938⟩,⟨(R u84 Z2688 84),(R Z6455 u34 34),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z415 1),Z3561,(R Z7521 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1315 90),Z4640,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2110,(R Z5743 u112 112),Z2110,Z2110⟩,⟨Z2881,Z6631,Z2881,Z2881⟩⟩,⟨⟨(R u68 Z605 68),Z3759,Z7684,(R u68 Z605 68)⟩,⟨(R u90 Z1433 90),(R (R Z4879 u72 72) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2313,Z6058,Z2313,Z2313⟩,⟨Z3018,Z6985,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4016 u72 72) u102 102),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1631,(R Z5139 u102 102),Z1631,Z1631⟩,⟨(R u49 Z2509 49),Z6244,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3199,(R Z7133 u34 34),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3225,Z7172,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4080,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R (R Z5314 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2538 113),(R Z6296 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3399,(R Z7355 u34 34),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),Z4340,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2016,(R (R Z5411 u22 22) u86 86),Z2016,Z2016⟩,⟨Z2753,(R Z6536 u34 34),Z2753,Z2753⟩⟩,⟨⟨(R Z485 u26 26),Z3619,Z7576,(R Z485 u26 26)⟩,⟨(R u90 Z1335 90),(R Z4716 u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2163 108),(R (R Z5811 u102 102) u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u49 Z2921 49),Z6695,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z671,Z3817,(R Z7738 u34 34),Z671⟩,⟨Z1480,(R (R Z4944 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2353,(R Z6116 u88 88),Z2353,Z2353⟩,⟨Z3086,Z7026,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3250 127),(R Z7228 u34 34),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4168,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1824 36),(R (R Z5345 u22 22) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2575 113),(R (R Z6364 u34 34) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3467,Z7422,(R (R Z295 u72 72) u102 102)⟩,⟨Z1168,Z4484,Z1168,Z1168⟩,⟨Z2039,Z5593,Z2039,Z2039⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6560 u34 34),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z513 15),Z3675,Z7619,(R u15 Z513 15)⟩,⟨Z1367,(R Z4767 u72 72),Z1367,Z1367⟩,⟨Z2180,(R Z5858 u112 112),Z2180,Z2180⟩,⟨Z2965,Z6899,Z2965,Z2965⟩⟩,⟨⟨Z704,Z3860,(R Z7763 u34 34),Z704⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5027 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2369,Z6156,Z2369,Z2369⟩,⟨(R u108 Z3117 108),(R Z7091 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3267 63),(R Z7251 u34 34),Z88⟩,⟨Z935,(R (R Z4268 u22 22) u86 86),Z935,Z935⟩,⟨Z1913,(R (R Z5365 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u113 Z2635 113),(R Z6411 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z356,Z3536,(R Z7500 u88 88),Z356⟩,⟨(R Z1256 u26 26),(R Z4596 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5689 u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2852 127),Z6599,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z565,Z3719,Z7653,Z565⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4836 u72 72),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u108 Z2271 108),Z5911,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u90 Z3001 90),(R Z6952 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z720,Z3883,Z7820,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5083 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6203,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7118 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3318,Z7287,(R u84 (R u68 Z175 68) 84)⟩,⟨(R u84 (R u68 Z1006 68) 84),(R (R Z4296 u22 22) u86 86),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R Z1945 u34 34),(R (R Z5390 u22 22) u86 86),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2701 49),Z6479,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3579,(R (R Z7525 u34 34) u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1319 90),(R Z4660 u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2116,(R Z5791 u102 102),Z2116,Z2116⟩,⟨Z2885,Z6640,Z2885,Z2885⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3763,(R Z7689 u34 34),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u84 Z1437 84),(R (R Z4898 u72 72) u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2327,Z6068,Z2327,Z2327⟩,⟨(R u63 Z3037 63),Z6991,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4034 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),(R Z5158 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2515 49),(R Z6254 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3209,Z7144,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3229,Z7190,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4108 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1773 36),(R (R Z5319 u22 22) u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2543 49),Z6316,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z244,Z3420,(R Z7361 u34 34),Z244⟩,⟨Z1130,Z4424,Z1130,Z1130⟩,⟨Z2025,(R (R Z5415 u22 22) u86 86),Z2025,Z2025⟩,⟨Z2770,(R Z6541 u34 34),Z2770,Z2770⟩⟩,⟨⟨Z492,Z3647,(R Z7589 u34 34),Z492⟩,⟨(R u90 Z1339 90),Z4732,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2167,(R Z5816 u102 102),Z2167,Z2167⟩,⟨(R u49 Z2930 49),Z6703,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z683,Z3830,(R Z7744 u34 34),Z683⟩,⟨Z1491,(R (R (R Z4948 u22 22) u86 86) u112 112),Z1491,Z1491⟩,⟨Z2357,Z6128,Z2357,Z2357⟩,⟨(R Z3094 u44 44),Z7042,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3254 127),Z7235,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4180,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z5350 u22 22) u86 86),Z1871,Z1871⟩,⟨Z2594,(R Z6375 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3493,(R Z7446 u34 34),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z4500 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2043 36),(R Z5618 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z2814 63),(R Z6566 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3686,Z7632,(R u15 Z524 15)⟩,⟨Z1388,(R (R (R Z4788 u22 22) u72 72) u86 86),Z1388,Z1388⟩,⟨Z2203,(R Z5865 u112 112),Z2203,Z2203⟩,⟨Z2979,(R Z6907 u34 34),Z2979,Z2979⟩⟩,⟨⟨Z708,Z3864,(R Z7767 u34 34),Z708⟩,⟨(R u90 Z1527 90),(R Z5047 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2374,Z6164,Z2374,Z2374⟩,⟨(R u63 Z3127 63),(R Z7097 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3271 63),(R Z7256 u34 34),(R u1 Z103 1)⟩,⟨(R Z941 u20 20),(R (R Z4272 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1922 u102 102),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u36 Z2653 36),Z6436,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R Z376 u4 4),Z3543,(R Z7506 u88 88),(R Z376 u4 4)⟩,⟨(R u90 Z1264 90),(R Z4610 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2084,(R Z5704 u112 112),Z2084,Z2084⟩,⟨Z2866,Z6607,Z2866,Z2866⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3735,Z7667,(R (R Z589 u4 4) u44 44)⟩,⟨(R u90 Z1424 90),(R Z4857 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z5938,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3005,(R Z6972 u34 34),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z3910 u22 22) u86 86),Z7829,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5087 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6220,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3186,Z7122,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3324,Z7292,(R u1 Z195 1)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R (R Z4302 u22 22) u86 86),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨Z1978,(R (R Z5394 u22 22) u86 86),Z1978,Z1978⟩,⟨(R u49 Z2718 49),(R Z6494 u34 34),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3589,(R (R Z7530 u34 34) u88 88),(R u65 Z449 65)⟩,⟨(R u90 Z1323 90),Z4684,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2130,(R Z5797 u102 102),Z2130,Z2130⟩,⟨Z2896,Z6648,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z634 15),Z3769,(R Z7694 u34 34),(R u15 Z634 15)⟩,⟨Z1447,Z4908,Z1447,Z1447⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨(R u127 Z3051 127),(R Z6997 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4044 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5162 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6262,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3213,Z7152,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3237 63),(R Z7208 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R (R Z4126 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1791,Z1791⟩,⟨(R u49 Z2550 49),Z6339,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z262,Z3446,Z7381,Z262⟩,⟨Z1142,Z4440,Z1142,Z1142⟩,⟨Z2030,Z5447,Z2030,Z2030⟩,⟨(R Z2777 u22 22),(R Z6546 u34 34),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z498,Z3656,(R Z7594 u34 34),Z498⟩,⟨Z1344,(R Z4740 u72 72),Z1344,Z1344⟩,⟨Z2172,(R Z5839 u112 112),Z2172,Z2172⟩,⟨(R u113 Z2946 113),Z6711,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z690,Z3843,(R Z7748 u34 34),Z690⟩,⟨Z1496,(R Z4982 u102 102),Z1496,Z1496⟩,⟨Z2361,Z6136,Z2361,Z2361⟩,⟨Z3099,Z7052,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u127 Z3258 127),Z7241,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4254 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1880,(R (R Z5355 u22 22) u86 86),Z1880,Z1880⟩,⟨(R u49 Z2610 49),(R Z6388 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3500,Z7470,(R u15 Z309 15)⟩,⟨Z1190,Z4522,Z1190,Z1190⟩,⟨(R u36 Z2047 36),(R Z5639 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2834 127),Z6576,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3699,(R Z7643 u34 34),(R u79 Z543 79)⟩,⟨Z1393,(R (R (R Z4793 u22 22) u72 72) u86 86),Z1393,Z1393⟩,⟨(R u108 Z2217 108),(R Z5871 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2989 u26 26),Z6915,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z712,Z3874,Z7779,Z712⟩,⟨(R u90 Z1538 90),(R (R Z5073 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2393,Z6170,Z2393,Z2393⟩,⟨(R u127 Z3151 127),(R Z7108 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u127 Z3291 127),Z7269,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u84 Z951 84),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1928,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1928,Z1928⟩,⟨(R u84 Z2680 84),Z6446,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z406,Z3555,(R Z7515 u88 88),Z406⟩,⟨(R u90 Z1271 90),Z4628,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2105,(R Z5723 u102 102),Z2105,Z2105⟩,⟨Z2875,Z6619,Z2875,Z2875⟩⟩,⟨⟨(R u108 Z595 108),Z3747,Z7672,(R u108 Z595 108)⟩,⟨(R u84 Z1429 84),(R (R Z4871 u72 72) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6032,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u90 Z3009 90),Z6978,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z3986 u22 22) u72 72) u86 86),Z7837,(R u15 Z731 15)⟩,⟨Z1623,(R Z5123 u112 112),Z1623,Z1623⟩,⟨(R Z2476 u44 44),Z6231,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3195,(R Z7128 u34 34),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3345,(R Z7313 u88 88),(R u1 Z206 1)⟩,⟨(R Z1044 u22 22),(R (R Z4306 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2001,(R (R Z5400 u22 22) u86 86),Z2001,Z2001⟩,⟨(R u113 Z2732 113),Z6504,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z459,Z3598,(R Z7548 u88 88),Z459⟩,⟨(R u90 Z1327 90),(R Z4694 u112 112),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2135,(R Z5801 u102 102),Z2135,Z2135⟩,⟨Z2906,Z6664,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z647 79),Z3793,Z7719,(R u79 Z647 79)⟩,⟨Z1464,(R Z4917 u112 112),Z1464,Z1464⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨(R u127 Z3062 127),Z7002,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4058 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5174 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6278,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3217,Z7157,Z3217,Z3217⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3222,Z7169,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4072,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5186,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),Z6290,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3394,(R Z7333 u34 34),(R u65 Z226 65)⟩,⟨Z1064,Z4320,Z1064,Z1064⟩,⟨Z2009,(R (R Z5406 u22 22) u86 86),Z2009,Z2009⟩,⟨(R u113 Z2744 113),Z6532,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3615,(R Z7564 u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1332 90),(R Z4710 u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2155,(R Z5808 u102 102),Z2155,Z2155⟩,⟨(R Z2911 u88 88),Z6672,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z659 79),Z3810,Z7731,(R u79 Z659 79)⟩,⟨Z1473,(R (R Z4940 u22 22) u86 86),Z1473,Z1473⟩,⟨Z2350,Z6108,Z2350,Z2350⟩,⟨Z3075,Z7020,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3247 63),Z7224,(R u65 Z29 65)⟩,⟨Z811,(R Z4154 u102 102),Z811,Z811⟩,⟨(R Z1814 u100 100),(R (R Z5341 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2572 113),(R Z6358 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3463,Z7412,(R Z272 u22 22)⟩,⟨Z1154,Z4460,Z1154,Z1154⟩,⟨(R u36 Z2036 36),(R Z5499 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2800 u102 102),(R Z6556 u34 34),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u90 Z504 90),Z3666,Z7611,(R u90 Z504 90)⟩,⟨Z1363,(R Z4757 u72 72),Z1363,Z1363⟩,⟨(R u108 Z2177 108),(R Z5849 u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2956 113),(R Z6891 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z697,Z3854,(R Z7755 u34 34),Z697⟩,⟨Z1504,(R Z5021 u102 102),Z1504,Z1504⟩,⟨Z2366,Z6147,Z2366,Z2366⟩,⟨Z3112,(R Z7084 u88 88),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3264,(R Z7248 u34 34),(R u65 Z69 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4263 u22 22) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1897,(R (R Z5361 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2632 113),(R Z6399 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3521,(R Z7490 u88 88),(R u79 Z344 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4548,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5659 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z2847 127),Z6592,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3710,(R Z7649 u34 34),(R u79 Z555 79)⟩,⟨Z1413,(R (R (R Z4798 u22 22) u72 72) u86 86),Z1413,Z1413⟩,⟨(R u108 Z2225 108),Z5895,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u90 Z2995 90),Z6944,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z717,Z3880,Z7812,Z717⟩,⟨Z1553,(R (R Z5080 u22 22) u86 86),Z1553,Z1553⟩,⟨(R Z2399 u102 102),(R Z6196 u34 34),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3163 127),Z7114,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3299 127),Z7275,(R u65 Z128 65)⟩,⟨(R u84 Z1000 84),(R (R Z4290 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1939,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1939,Z1939⟩,⟨(R u84 Z2691 84),(R Z6456 u34 34),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z423 1),Z3572,(R (R Z7522 u34 34) u88 88),(R u1 Z423 1)⟩,⟨(R u90 Z1316 90),Z4644,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2112,(R Z5748 u112 112),Z2112,Z2112⟩,⟨Z2882,Z6632,Z2882,Z2882⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3760,Z7685,(R u108 (R u68 Z606 68) 108)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z4885 u72 72) u112 112),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2318,(R Z6062 u34 34),Z2318,Z2318⟩,⟨(R u63 Z3024 63),Z6988,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4018 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),(R Z5144 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2510 49),Z6246,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,(R Z7134 u34 34),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3226,Z7176,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4086 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1770 36),(R (R Z5315 u22 22) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2540 113),(R Z6310 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3412,(R Z7356 u34 34),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),Z4348,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2019,(R (R (R Z5412 u22 22) u86 86) u112 112),Z2019,Z2019⟩,⟨Z2761,(R Z6538 u34 34),Z2761,Z2761⟩⟩,⟨⟨Z486,Z3620,Z7577,Z486⟩,⟨(R u90 Z1336 90),(R Z4718 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u108 Z2164 108),(R (R Z5812 u102 102) u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2926 49),Z6696,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z676,Z3823,(R Z7740 u34 34),Z676⟩,⟨Z1481,(R (R Z4945 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2354,Z6120,Z2354,Z2354⟩,⟨Z3089,Z7031,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3251 127),Z7230,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4172,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u36 (R (R Z1840 u4 4) u34 34) 36) u44 44),(R (R Z5346 u22 22) u86 86),(R (R u36 (R (R Z1840 u4 4) u34 34) 36) u44 44),(R (R u36 (R (R Z1840 u4 4) u34 34) 36) u44 44)⟩,⟨(R u113 Z2576 113),(R Z6368 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3488,Z7423,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1171,Z4492,Z1171,Z1171⟩,⟨Z2040,(R Z5599 u102 102),Z2040,Z2040⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6562 u34 34),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z517 15),Z3680,Z7627,(R u15 Z517 15)⟩,⟨Z1369,(R (R (R Z4784 u22 22) u72 72) u86 86),Z1369,Z1369⟩,⟨Z2182,(R Z5859 u112 112),Z2182,Z2182⟩,⟨Z2966,Z6900,Z2966,Z2966⟩⟩,⟨⟨Z705,Z3861,(R Z7764 u34 34),Z705⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5028 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2370,Z6159,Z2370,Z2370⟩,⟨Z3119,(R Z7092 u88 88),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3268 63),(R Z7253 u34 34),(R u1 Z100 1)⟩,⟨(R Z938 u20 20),(R (R Z4269 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1918 u102 102),(R (R Z5366 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6412 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z367,Z3538,(R Z7501 u88 88),Z367⟩,⟨(R Z1259 u26 26),(R Z4604 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z5694 u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z2855,Z6600,Z2855,Z2855⟩⟩,⟨⟨Z568,Z3721,Z7660,Z568⟩,⟨(R u90 Z1421 90),(R Z4838 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2272 108),(R Z5915 u34 34),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3002,(R Z6955 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z721,Z3884,Z7821,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6207,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,Z7119,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3319,Z7288,(R u84 (R u68 Z181 68) 84)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R Z1946 u34 34),(R (R Z5391 u22 22) u86 86),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2705 49),Z6480,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3582,(R (R Z7527 u34 34) u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),Z4672,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2121,(R (R Z5792 u102 102) u112 112),Z2121,Z2121⟩,⟨Z2886,Z6641,Z2886,Z2886⟩⟩,⟨⟨Z618,Z3764,(R Z7690 u34 34),Z618⟩,⟨(R u84 Z1438 84),(R (R Z4899 u72 72) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2329,Z6072,Z2329,Z2329⟩,⟨(R u127 Z3045 127),(R Z6993 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4036 u72 72) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),(R Z5159 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2518 49),(R Z6255 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3210,Z7145,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3233 63),Z7200,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4112,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1774 36),(R (R Z5320 u22 22) u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2545 49),Z6323,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z247,Z3432,Z7363,Z247⟩,⟨Z1133,Z4426,Z1133,Z1133⟩,⟨Z2027,(R (R Z5416 u22 22) u86 86),Z2027,Z2027⟩,⟨Z2774,(R Z6542 u34 34),Z2774,Z2774⟩⟩,⟨⟨(R u90 Z495 90),Z3651,(R Z7590 u34 34),(R u90 Z495 90)⟩,⟨(R u90 Z1340 90),(R Z4733 u72 72),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2168,(R Z5828 u112 112),Z2168,Z2168⟩,⟨(R u49 Z2932 49),Z6704,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z684,Z3831,(R Z7745 u34 34),Z684⟩,⟨Z1492,(R (R Z4949 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2358,(R Z6130 u34 34),Z2358,Z2358⟩,⟨(R Z3095 u44 44),(R Z7043 u34 34),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z7236,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4184,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R (R Z5351 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u49 Z2595 49),(R Z6378 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z300,Z3495,(R Z7449 u34 34),Z300⟩,⟨(R Z1179 u88 88),Z4502,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2044,(R Z5623 u102 102),Z2044,Z2044⟩,⟨(R u63 Z2815 63),(R Z6567 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z529 15),Z3690,(R Z7633 u34 34),(R u15 Z529 15)⟩,⟨Z1389,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),Z1389,Z1389⟩,⟨Z2204,Z5867,Z2204,Z2204⟩,⟨Z2986,Z6910,Z2986,Z2986⟩⟩,⟨⟨Z709,Z3866,(R Z7768 u34 34),Z709⟩,⟨(R u90 Z1532 90),Z5050,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2380,Z6166,Z2380,Z2380⟩,⟨(R u63 Z3128 63),Z7103,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3272 63),Z7262,(R u1 Z104 1)⟩,⟨(R u84 Z948 84),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R (R Z5370 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u36 Z2664 36),Z6439,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z377,Z3546,(R Z7511 u88 88),Z377⟩,⟨(R u90 Z1265 90),(R Z4616 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2095,Z5707,Z2095,Z2095⟩,⟨Z2871,Z6608,Z2871,Z2871⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3742,Z7669,(R (R Z590 u4 4) u44 44)⟩,⟨(R u84 Z1425 84),(R Z4858 u72 72),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z5939,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u90 Z3006 90),Z6974,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z3911 u22 22) u86 86),Z7830,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5090,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6221,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3189,Z7124,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3325,(R Z7308 u88 88),(R u1 Z199 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R Z4303 u22 22) u86 86),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1983,(R (R Z5395 u22 22) u86 86),Z1983,Z1983⟩,⟨(R u49 Z2719 49),(R Z6495 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3591,(R Z7539 u88 88),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),Z4688,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2131,(R (R Z5798 u102 102) u112 112),Z2131,Z2131⟩,⟨Z2897,Z6659,Z2897,Z2897⟩⟩,⟨⟨Z643,Z3771,(R Z7695 u34 34),Z643⟩,⟨Z1452,Z4910,Z1452,Z1452⟩,⟨Z2341,Z6087,Z2341,Z2341⟩,⟨(R u127 Z3056 127),(R Z6998 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4048 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),Z6270,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,Z7154,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3239 63),(R Z7209 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R (R Z4128 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1808,(R (R Z5324 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2568 113),(R Z6350 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z265,Z3452,Z7392,Z265⟩,⟨Z1145,Z4448,Z1145,Z1145⟩,⟨(R u36 Z2031 36),Z5457,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2778 u22 22),(R Z6547 u34 34),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u90 Z499 90),Z3658,(R Z7596 u34 34),(R u90 Z499 90)⟩,⟨Z1345,(R (R Z4747 u72 72) u112 112),Z1345,Z1345⟩,⟨(R u108 Z2173 108),(R Z5843 u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2947 113),Z6712,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z691,Z3845,(R Z7750 u34 34),Z691⟩,⟨Z1497,(R Z4987 u112 112),Z1497,Z1497⟩,⟨Z2362,Z6139,Z2362,Z2362⟩,⟨(R u108 Z3100 108),(R Z7058 u34 34),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u127 Z3259 127),Z7244,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4255 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1892,(R (R Z5356 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u113 Z2621 113),(R Z6390 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3503,Z7471,(R u15 Z320 15)⟩,⟨Z1191,Z4527,Z1191,Z1191⟩,⟨(R u36 Z2048 36),(R Z5643 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2837 127),Z6579,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3701,(R Z7644 u34 34),(R u79 Z544 79)⟩,⟨Z1394,(R (R (R Z4794 u22 22) u72 72) u86 86),Z1394,Z1394⟩,⟨(R u108 Z2218 108),Z5872,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2990 u26 26),Z6916,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z713,Z3875,Z7780,Z713⟩,⟨(R u90 Z1539 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6172,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3152 127),Z7109,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u127 Z3292 127),Z7270,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u84 Z952 84),(R (R Z4282 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1932,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1932,Z1932⟩,⟨(R u84 Z2682 84),Z6447,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3557,(R Z7516 u88 88),(R u1 Z408 1)⟩,⟨Z1274,(R Z4634 u112 112),Z1274,Z1274⟩,⟨Z2107,(R Z5724 u102 102),Z2107,Z2107⟩,⟨Z2877,Z6620,Z2877,Z2877⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3749,Z7674,(R u108 (R u68 Z600 68) 108)⟩,⟨Z1430,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1430,Z1430⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6035,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u90 Z3010 90),Z6980,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z3988 u22 22) u72 72) u86 86),Z7850,(R u15 Z732 15)⟩,⟨Z1624,Z5125,Z1624,Z1624⟩,⟨(R Z2477 u44 44),Z6234,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3196,(R Z7129 u34 34),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3375,Z7321,(R u1 Z211 1)⟩,⟨(R Z1045 u22 22),(R (R Z4307 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2002,(R (R Z5401 u22 22) u86 86),Z2002,Z2002⟩,⟨(R u113 Z2733 113),Z6507,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z460,Z3602,(R Z7549 u88 88),Z460⟩,⟨(R u90 Z1328 90),(R Z4696 u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2136,(R Z5802 u102 102),Z2136,Z2136⟩,⟨(R Z2907 u88 88),Z6667,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z648 79),Z3794,Z7727,(R u79 Z648 79)⟩,⟨Z1465,Z4919,Z1465,Z1465⟩,⟨Z2345,Z6095,Z2345,Z2345⟩,⟨(R u127 Z3063 127),Z7013,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4059 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5177,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6282,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3218,Z7159,Z3218,Z3218⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3223,Z7170,(R u1 Z5 1)⟩,⟨Z758,Z4076,Z758,Z758⟩,⟨(R Z1762 u100 100),(R Z5188 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2536 113),Z6292,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3395,Z7336,(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),Z4324,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2010,(R (R (R Z5408 u22 22) u86 86) u112 112),Z2010,Z2010⟩,⟨(R u113 Z2745 113),(R Z6534 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3616,(R Z7566 u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1333 90),(R Z4712 u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5809 u102 102),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z2912,Z6691,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z660 79),Z3813,(R Z7733 u34 34),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z4941 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2351,Z6112,Z2351,Z2351⟩,⟨Z3080,Z7021,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3248 127),Z7226,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4156 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2573 113),(R (R Z6362 u34 34) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3464,(R Z7413 u34 34),(R Z273 u22 22)⟩,⟨Z1155,Z4464,Z1155,Z1155⟩,⟨(R u36 Z2037 36),Z5587,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2801 u86 86),(R Z6558 u34 34),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z507,Z3670,Z7614,Z507⟩,⟨Z1364,(R (R Z4759 u72 72) u102 102),Z1364,Z1364⟩,⟨(R u108 Z2178 108),(R Z5853 u112 112),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2958 113),Z6894,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z702,Z3858,(R Z7756 u34 34),Z702⟩,⟨Z1510,(R Z5022 u102 102),Z1510,Z1510⟩,⟨Z2367,Z6148,Z2367,Z2367⟩,⟨(R u108 Z3113 108),(R (R Z7085 u34 34) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3265 63),(R Z7249 u34 34),(R u65 Z70 65)⟩,⟨Z917,(R (R Z4264 u22 22) u86 86),Z917,Z917⟩,⟨Z1911,(R (R Z5362 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2633 113),(R Z6400 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3524,(R (R Z7491 u34 34) u88 88),(R u79 Z346 79)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z4590 u102 102),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),Z5660,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u127 Z2849 127),Z6595,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3716,(R Z7650 u34 34),(R u79 Z556 79)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4827 u72 72),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2229,Z5903,Z2229,Z2229⟩,⟨Z2997,(R Z6948 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z718,Z3881,Z7816,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5081 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6199,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3164 127),Z7115,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3316 u112 112),Z7276,(R u65 Z129 65)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R (R Z4292 u22 22) u86 86),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z1940,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1940,Z1940⟩,⟨(R Z2694 u100 100),Z6460,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3575,(R (R Z7523 u34 34) u88 88),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),Z4648,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2113,(R Z5749 u112 112),Z2113,Z2113⟩,⟨Z2883,Z6638,Z2883,Z2883⟩⟩,⟨⟨(R u108 Z607 108),Z3761,Z7687,(R u108 Z607 108)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z4890 u72 72) u112 112),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2319,(R Z6063 u34 34),Z2319,Z2319⟩,⟨(R u63 Z3025 63),Z6989,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4020 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),Z5146,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2511 49),Z6248,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R Z7135 u34 34),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3227,Z7185,(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R Z4088 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1771 36),(R (R Z5316 u22 22) u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2541,(R Z6311 u34 34),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3417,(R Z7359 u34 34),(R u65 Z238 65)⟩,⟨Z1075,Z4364,Z1075,Z1075⟩,⟨Z2022,(R (R (R Z5413 u22 22) u86 86) u112 112),Z2022,Z2022⟩,⟨Z2764,(R Z6539 u34 34),Z2764,Z2764⟩⟩,⟨⟨(R u90 Z488 90),Z3642,Z7587,(R u90 Z488 90)⟩,⟨(R u90 Z1337 90),(R Z4720 u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 Z2165 108),(R (R Z5813 u102 102) u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2927 49),Z6699,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z677,Z3828,(R Z7741 u34 34),Z677⟩,⟨Z1482,(R (R Z4946 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2355,Z6124,Z2355,Z2355⟩,⟨(R Z3092 u44 44),Z7032,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3252 127),Z7231,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4174 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R (R Z5348 u22 22) u86 86) u112 112),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u113 Z2577 113),(R Z6370 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3489,(R Z7424 u34 34),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1174,Z4496,Z1174,Z1174⟩,⟨(R u36 Z2041 36),Z5601,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6563 u34 34),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z518 15),Z3683,Z7629,(R u15 Z518 15)⟩,⟨Z1382,(R (R (R Z4786 u22 22) u72 72) u86 86),Z1382,Z1382⟩,⟨Z2187,(R Z5863 u112 112),Z2187,Z2187⟩,⟨Z2976,Z6905,Z2976,Z2976⟩⟩,⟨⟨Z706,Z3862,(R Z7765 u34 34),Z706⟩,⟨(R (R Z1525 u22 22) u26 26),Z5040,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2371,Z6160,Z2371,Z2371⟩,⟨Z3124,(R Z7093 u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3269 63),(R Z7254 u34 34),(R u1 Z101 1)⟩,⟨(R Z939 u20 20),(R (R Z4270 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1919 u102 102),(R (R Z5367 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2645,Z6416,Z2645,Z2645⟩⟩,⟨⟨Z369,Z3540,(R (R Z7502 u34 34) u88 88),Z369⟩,⟨(R Z1260 u26 26),(R (R Z4606 u102 102) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z5698 u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2859,Z6603,Z2859,Z2859⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3724,Z7665,(R (R Z587 u4 4) u44 44)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z4848 u72 72),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u108 Z2278 108),Z5918,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3003,Z6970,Z3003,Z3003⟩⟩,⟨⟨Z722,Z3885,Z7822,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5085 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6211,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,Z7120,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3320,Z7290,(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R u84 Z1011 84),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1948,(R (R Z5392 u22 22) u86 86),Z1948,Z1948⟩,⟨(R u49 Z2706 49),Z6483,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3585,(R (R Z7528 u34 34) u88 88),(R u65 Z446 65)⟩,⟨(R u90 Z1321 90),Z4676,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2122,(R Z5793 u102 102),Z2122,Z2122⟩,⟨Z2888,Z6644,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z621 15),Z3765,(R Z7691 u34 34),(R u15 Z621 15)⟩,⟨Z1439,(R (R Z4900 u72 72) u112 112),Z1439,Z1439⟩,⟨Z2330,Z6075,Z2330,Z2330⟩,⟨(R u127 Z3049 127),(R Z6994 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4038 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R Z5160 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z6256 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,Z7149,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3234 63),(R Z7203 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4116,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,(R (R Z5321 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2546 49),Z6324,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z249,Z3434,Z7379,Z249⟩,⟨Z1136,Z4428,Z1136,Z1136⟩,⟨Z2028,(R (R Z5417 u22 22) u86 86),Z2028,Z2028⟩,⟨(R Z2775 u22 22),(R Z6543 u34 34),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z496,Z3652,(R Z7591 u34 34),Z496⟩,⟨Z1341,(R (R (R Z4735 u22 22) u72 72) u86 86),Z1341,Z1341⟩,⟨Z2169,(R Z5832 u112 112),Z2169,Z2169⟩,⟨(R u113 Z2940 113),Z6707,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z688,Z3832,(R Z7746 u34 34),Z688⟩,⟨Z1494,(R (R Z4950 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2359,(R Z6131 u34 34),Z2359,Z2359⟩,⟨(R Z3096 u44 44),Z7046,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u127 Z3256 127),Z7237,(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,Z4188,Z864,Z864⟩,⟨Z1874,(R (R Z5352 u22 22) u86 86),Z1874,Z1874⟩,⟨(R u49 Z2597 49),(R Z6380 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3496,(R Z7450 u34 34),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),Z4508,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2045,(R Z5634 u112 112),Z2045,Z2045⟩,⟨(R u63 Z2824 63),(R Z6568 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3694,Z7635,(R u15 Z531 15)⟩,⟨Z1390,(R (R (R Z4791 u22 22) u72 72) u86 86),Z1390,Z1390⟩,⟨(R Z2212 u44 44),Z5868,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2987 u26 26),Z6911,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z710,Z3868,Z7769,Z710⟩,⟨(R u90 Z1533 90),(R Z5052 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2381,Z6167,Z2381,Z2381⟩,⟨(R u63 Z3136 63),Z7106,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R u63 Z3273 63),Z7263,(R Z113 u4 4)⟩,⟨(R u84 Z949 84),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1926,(R (R Z5371 u22 22) u86 86),Z1926,Z1926⟩,⟨(R Z2669 u20 20),Z6444,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z378 u4 4),Z3547,(R (R Z7512 u34 34) u88 88),(R Z378 u4 4)⟩,⟨(R u90 Z1267 90),(R Z4617 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2096,(R Z5718 u102 102),Z2096,Z2096⟩,⟨Z2872,Z6615,Z2872,Z2872⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3745,Z7670,(R (R Z591 u4 4) u44 44)⟩,⟨Z1426,(R (R Z4868 u72 72) u102 102),Z1426,Z1426⟩,⟨(R (R u108 Z2291 108) u112 112),Z5943,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u90 Z3007 90),Z6975,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z728 15),Z3922,Z7831,(R u15 Z728 15)⟩,⟨Z1606,Z5116,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6223,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3192,Z7125,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3327,(R Z7309 u88 88),(R u1 Z200 1)⟩,⟨Z1023,(R (R Z4304 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1989,(R (R Z5396 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u113 Z2727 113),(R Z6496 u34 34),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3595,(R Z7542 u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1325 90),Z4692,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2133,(R Z5799 u102 102),Z2133,Z2133⟩,⟨Z2899,Z6660,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z645 79),Z3773,(R Z7696 u34 34),(R u79 Z645 79)⟩,⟨Z1454,(R Z4912 u102 102),Z1454,Z1454⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨(R u127 Z3057 127),(R Z6999 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4052,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),Z6271,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,Z7155,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3241 63),(R Z7214 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4132,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,(R (R Z5325 u22 22) u86 86),Z1810,Z1810⟩,⟨(R u113 Z2569 113),(R Z6354 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3456,(R Z7400 u88 88),(R Z268 u22 22)⟩,⟨Z1150,Z4452,Z1150,Z1150⟩,⟨Z2032,Z5462,Z2032,Z2032⟩,⟨(R Z2779 u22 22),(R Z6548 u34 34),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u90 Z501 90),Z3661,Z7601,(R u90 Z501 90)⟩,⟨Z1349,(R Z4749 u72 72),Z1349,Z1349⟩,⟨(R u108 Z2174 108),Z5845,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2952 113),(R Z6887 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z693,Z3847,(R Z7751 u34 34),Z693⟩,⟨Z1499,Z4991,Z1499,Z1499⟩,⟨Z2363,Z6140,Z2363,Z2363⟩,⟨(R u108 Z3105 108),Z7067,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3260 127),Z7245,(R u65 Z66 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4256 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1893,(R (R Z5358 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2622 113),(R Z6394 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3505,Z7472,(R u79 Z340 79)⟩,⟨Z1192,Z4530,Z1192,Z1192⟩,⟨(R u36 Z2049 36),(R Z5648 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3703,(R Z7645 u34 34),(R u79 Z545 79)⟩,⟨Z1400,(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112),Z1400,Z1400⟩,⟨(R u108 Z2219 108),Z5879,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2991 u26 26),(R Z6922 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z714,Z3876,Z7791,Z714⟩,⟨Z1542,(R (R Z5076 u22 22) u86 86),Z1542,Z1542⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6178 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3153 127),Z7110,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u127 Z3294 127),Z7271,(R u68 (R u65 Z118 65) 68)⟩,⟨Z969,(R (R Z4284 u22 22) u86 86),Z969,Z969⟩,⟨Z1933,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1933,Z1933⟩,⟨Z2684,Z6450,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z411 1),Z3559,(R Z7518 u88 88),(R u1 Z411 1)⟩,⟨Z1280,(R Z4636 u112 112),Z1280,Z1280⟩,⟨Z2108,Z5736,Z2108,Z2108⟩,⟨Z2878,Z6624,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z602 68),Z3756,Z7676,(R u68 Z602 68)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z4873 u72 72) u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R u90 Z3011 90),Z6981,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4000 u72 72),Z7851,(R u15 Z734 15)⟩,⟨Z1629,(R Z5134 u112 112),Z1629,Z1629⟩,⟨Z2478,(R Z6238 u88 88),Z2478,Z2478⟩,⟨Z3197,(R Z7130 u34 34),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3376,(R Z7322 u34 34),(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),(R (R Z4308 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2004,(R (R Z5402 u22 22) u86 86),Z2004,Z2004⟩,⟨(R u113 Z2738 113),Z6512,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z470,Z3603,(R Z7550 u88 88),Z470⟩,⟨(R u90 Z1329 90),Z4704,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2142,(R (R Z5803 u102 102) u112 112),Z2142,Z2142⟩,⟨(R Z2908 u88 88),Z6668,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z656 79),Z3797,Z7728,(R u79 Z656 79)⟩,⟨Z1469,Z4920,Z1469,Z1469⟩,⟨Z2347,Z6096,Z2347,Z2347⟩,⟨Z3068,Z7016,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4060 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1758,Z5178,Z1758,Z1758⟩,⟨(R u113 Z2532 113),Z6283,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3219,Z7162,Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3224,Z7171,(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4078,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1763 u102 102),(R Z5189 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2537 113),(R Z6294 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3397,(R Z7353 u34 34),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R Z4336 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2015,(R (R Z5409 u22 22) u86 86),Z2015,Z2015⟩,⟨Z2750,(R Z6535 u34 34),Z2750,Z2750⟩⟩,⟨⟨(R Z484 u26 26),Z3618,(R Z7568 u34 34),(R Z484 u26 26)⟩,⟨(R u90 Z1334 90),(R Z4714 u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5810 u102 102),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u49 Z2920 49),Z6692,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z669,Z3814,(R Z7734 u34 34),Z669⟩,⟨Z1479,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1479,Z1479⟩,⟨Z2352,(R Z6114 u88 88),Z2352,Z2352⟩,⟨Z3082,Z7025,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3249 127),Z7227,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4160,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5344 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2574 113),(R (R Z6363 u34 34) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3465,Z7419,(R (R Z294 u72 72) u86 86)⟩,⟨Z1167,Z4468,Z1167,Z1167⟩,⟨Z2038,Z5591,Z2038,Z2038⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6559 u34 34),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z512,Z3672,Z7617,Z512⟩,⟨Z1366,(R (R Z4764 u72 72) u112 112),Z1366,Z1366⟩,⟨Z2179,(R Z5857 u112 112),Z2179,Z2179⟩,⟨Z2961,Z6895,Z2961,Z2961⟩⟩,⟨⟨Z703,Z3859,(R Z7758 u34 34),Z703⟩,⟨Z1516,(R Z5024 u102 102),Z1516,Z1516⟩,⟨Z2368,Z6155,Z2368,Z2368⟩,⟨(R u108 Z3114 108),(R Z7088 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3266 63),(R Z7250 u34 34),(R u65 Z71 65)⟩,⟨Z934,(R (R Z4266 u22 22) u86 86),Z934,Z934⟩,⟨Z1912,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1912,Z1912⟩,⟨(R u113 Z2634 113),(R Z6410 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3525,(R Z7494 u88 88),(R Z349 u72 72)⟩,⟨Z1235,(R Z4592 u102 102),Z1235,Z1235⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5683 u112 112),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z6596,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3718,(R Z7651 u34 34),(R u79 Z557 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4834 u72 72) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2241,Z5907,Z2241,Z2241⟩,⟨(R u90 Z2998 90),(R (R Z6949 u34 34) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z719,Z3882,Z7819,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5082 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨(R u127 Z3165 127),Z7116,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,Z7277,(R u65 Z130 65)⟩,⟨(R u84 Z1005 84),(R (R Z4294 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1944,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1944,Z1944⟩,⟨Z2700,Z6466,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z437 65),Z3578,(R (R Z7524 u34 34) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1318 90),(R Z4658 u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2115,Z5752,Z2115,Z2115⟩,⟨Z2884,Z6639,Z2884,Z2884⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3762,(R Z7688 u34 34),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u90 Z1436 90),(R (R Z4894 u72 72) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2326,(R Z6064 u34 34),Z2326,Z2326⟩,⟨(R u63 Z3036 63),Z6990,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4028 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1655,(R Z5157 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2514 49),Z6250,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3208,(R Z7136 u34 34),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3228,Z7186,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4104,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1772 36),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2542 49),(R Z6312 u34 34),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3418,(R Z7360 u34 34),(R u65 Z239 65)⟩,⟨Z1129,Z4368,Z1129,Z1129⟩,⟨Z2024,(R (R (R Z5414 u22 22) u86 86) u112 112),Z2024,Z2024⟩,⟨Z2767,(R Z6540 u34 34),Z2767,Z2767⟩⟩,⟨⟨(R u90 Z491 90),Z3644,(R Z7588 u34 34),(R u90 Z491 90)⟩,⟨(R u90 Z1338 90),Z4724,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2166 108),(R Z5815 u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2929 49),Z6700,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z682,Z3829,(R Z7742 u34 34),Z682⟩,⟨Z1490,(R (R Z4947 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2356,Z6125,Z2356,Z2356⟩,⟨Z3093,Z7041,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3253 127),Z7234,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4176 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u36 (R (R Z1844 u4 4) u34 34) 36) u44 44),(R (R Z5349 u22 22) u86 86),(R (R u36 (R (R Z1844 u4 4) u34 34) 36) u44 44),(R (R u36 (R (R Z1844 u4 4) u34 34) 36) u44 44)⟩,⟨Z2593,(R Z6374 u88 88),Z2593,Z2593⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3491,Z7427,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R Z4498 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2042 36),(R Z5604 u112 112),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2806,(R Z6564 u34 34),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z519 15),Z3684,Z7631,(R u15 Z519 15)⟩,⟨Z1383,(R (R (R Z4787 u22 22) u72 72) u86 86),Z1383,Z1383⟩,⟨Z2189,(R Z5864 u112 112),Z2189,Z2189⟩,⟨Z2977,Z6906,Z2977,Z2977⟩⟩,⟨⟨Z707,Z3863,(R Z7766 u34 34),Z707⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5043 u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2372,Z6163,Z2372,Z2372⟩,⟨(R u63 Z3126 63),(R Z7094 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3270 63),(R Z7255 u34 34),(R u1 Z102 1)⟩,⟨(R Z940 u20 20),(R (R Z4271 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u102 102),(R (R Z5368 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2647,Z6423,Z2647,Z2647⟩⟩,⟨⟨(R Z375 u4 4),Z3542,(R Z7505 u88 88),(R Z375 u4 4)⟩,⟨(R u90 Z1262 90),(R (R Z4608 u102 102) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨Z2863,Z6604,Z2863,Z2863⟩⟩,⟨⟨(R Z588 u44 44),Z3733,Z7666,(R Z588 u44 44)⟩,⟨(R u90 Z1423 90),(R (R Z4855 u72 72) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2284 108),Z5931,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u90 Z3004 90),Z6971,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z723,Z3886,Z7827,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5086 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6219,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,Z7121,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z194,Z3323,Z7291,Z194⟩,⟨(R u84 (R u68 Z1012 68) 84),(R (R Z4301 u22 22) u86 86),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z1977,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1977,Z1977⟩,⟨(R u49 Z2707 49),Z6488,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3587,(R (R Z7529 u34 34) u88 88),(R u65 Z447 65)⟩,⟨(R u90 Z1322 90),(R Z4680 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2128,(R Z5795 u102 102),Z2128,Z2128⟩,⟨Z2891,Z6647,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z622 15),Z3767,(R Z7693 u34 34),(R u15 Z622 15)⟩,⟨(R u84 Z1440 84),(R (R Z4905 u22 22) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2338,Z6076,Z2338,Z2338⟩,⟨(R u127 Z3050 127),(R Z6995 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4040 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5161 u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6260,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3212,Z7151,Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3235 63),(R (R Z7205 u34 34) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4120,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1785,(R (R Z5322 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u49 Z2548 49),Z6336,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z258,Z3437,Z7380,Z258⟩,⟨Z1141,(R Z4436 u102 102),Z1141,Z1141⟩,⟨Z2029,Z5441,Z2029,Z2029⟩,⟨(R Z2776 u22 22),(R Z6544 u34 34),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u90 Z497 90),Z3654,(R Z7593 u34 34),(R u90 Z497 90)⟩,⟨Z1343,(R Z4738 u72 72),Z1343,Z1343⟩,⟨Z2171,Z5837,Z2171,Z2171⟩,⟨(R u113 Z2943 113),Z6708,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z689,Z3842,(R Z7747 u34 34),Z689⟩,⟨Z1495,(R (R Z4951 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2360,(R Z6132 u34 34),Z2360,Z2360⟩,⟨(R Z3097 u44 44),Z7051,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u127 Z3257 127),(R Z7238 u34 34),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4253 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1879,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1879,Z1879⟩,⟨(R u49 Z2598 49),(R Z6386 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3498,Z7454,(R u15 Z308 15)⟩,⟨Z1181,Z4512,Z1181,Z1181⟩,⟨Z2046,Z5636,Z2046,Z2046⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z539 79),Z3697,Z7639,(R u79 Z539 79)⟩,⟨Z1392,(R (R (R Z4792 u22 22) u72 72) u86 86),Z1392,Z1392⟩,⟨(R Z2214 u44 44),(R Z5870 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2988 u26 26),Z6914,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z711,Z3873,Z7778,Z711⟩,⟨Z1536,(R Z5053 u112 112),Z1536,Z1536⟩,⟨Z2384,Z6168,Z2384,Z2384⟩,⟨(R u63 Z3140 63),Z7107,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u63 Z3274 63),Z7265,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u84 Z950 84),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1927,(R (R Z5372 u22 22) u86 86),Z1927,Z1927⟩,⟨Z2678,Z6445,Z2678,Z2678⟩⟩,⟨⟨(R Z379 u4 4),Z3553,(R Z7513 u88 88),(R Z379 u4 4)⟩,⟨(R u90 Z1268 90),(R Z4620 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2104,(R Z5720 u102 102),Z2104,Z2104⟩,⟨Z2874,Z6616,Z2874,Z2874⟩⟩,⟨⟨(R u68 Z593 68),Z3746,Z7671,(R u68 Z593 68)⟩,⟨(R u84 Z1428 84),(R (R Z4869 u72 72) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6031,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3008,Z6976,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z730 15),(R Z3976 u72 72),Z7832,(R u15 Z730 15)⟩,⟨Z1617,(R Z5118 u102 102),Z1617,Z1617⟩,⟨(R Z2475 u44 44),Z6227,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3328,(R (R Z7310 u34 34) u88 88),(R u1 Z201 1)⟩,⟨Z1038,(R (R Z4305 u22 22) u86 86),Z1038,Z1038⟩,⟨Z1990,(R (R (R Z5399 u22 22) u86 86) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2731 113),Z6500,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z455,Z3596,(R Z7546 u88 88),Z455⟩,⟨(R u90 Z1326 90),(R Z4693 u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2134,(R Z5800 u102 102),Z2134,Z2134⟩,⟨Z2902,Z6663,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z646 79),Z3774,Z7714,(R u79 Z646 79)⟩,⟨Z1456,Z4916,Z1456,Z1456⟩,⟨Z2343,Z6091,Z2343,Z2343⟩,⟨(R u127 Z3061 127),(R Z7000 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4057 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5167,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),Z6272,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3216,Z7156,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3242 63),(R Z7217 u34 34),(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z4140,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1812 u100 100),(R (R Z5326 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),(R Z6355 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3460,(R (R Z7401 u34 34) u88 88),(R Z270 u22 22)⟩,⟨Z1151,(R Z4454 u112 112),Z1151,Z1151⟩,⟨Z2034,Z5463,Z2034,Z2034⟩,⟨Z2781,(R Z6554 u34 34),Z2781,Z2781⟩⟩,⟨⟨(R u90 Z502 90),Z3663,Z7604,(R u90 Z502 90)⟩,⟨Z1355,(R (R (R Z4752 u22 22) u72 72) u86 86),Z1355,Z1355⟩,⟨(R u108 Z2175 108),(R Z5847 u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2953 113),Z6889,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z694,Z3848,(R Z7752 u34 34),Z694⟩,⟨Z1500,(R Z5003 u102 102),Z1500,Z1500⟩,⟨Z2364,Z6143,Z2364,Z2364⟩,⟨(R u108 Z3109 108),Z7081,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3261 127),Z7246,(R u65 Z67 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4261 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1894,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1894,Z1894⟩,⟨(R u113 Z2623 113),(R Z6395 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3517,Z7483,(R u79 Z341 79)⟩,⟨Z1202,(R Z4538 u112 112),Z1202,Z1202⟩,⟨Z2050,(R Z5649 u112 112),Z2050,Z2050⟩,⟨(R u127 Z2841 127),Z6587,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3704,(R Z7646 u34 34),(R u79 Z550 79)⟩,⟨Z1401,(R (R (R Z4796 u22 22) u72 72) u86 86),Z1401,Z1401⟩,⟨(R u108 Z2223 108),Z5890,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2992,Z6925,Z2992,Z2992⟩⟩,⟨⟨Z715,Z3878,Z7801,Z715⟩,⟨(R u90 Z1545 90),(R (R Z5077 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2397 u112 112),(R Z6194 u34 34),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3154 127),Z7111,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3295 127),Z7272,(R u65 Z126 65)⟩,⟨(R u84 Z998 84),(R (R Z4286 u22 22) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1934,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1934,Z1934⟩,⟨(R u84 Z2686 84),(R Z6454 u34 34),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3560,(R Z7519 u88 88),(R u1 Z414 1)⟩,⟨Z1287,Z4638,Z1287,Z1287⟩,⟨Z2109,(R Z5739 u112 112),Z2109,Z2109⟩,⟨Z2880,Z6627,Z2880,Z2880⟩⟩,⟨⟨(R u108 Z604 108),Z3758,Z7683,(R u108 Z604 108)⟩,⟨(R u90 Z1432 90),(R (R Z4875 u72 72) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2300,Z6040,Z2300,Z2300⟩,⟨Z3012,(R Z6982 u34 34),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4014 u72 72) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1630,Z5137,Z1630,Z1630⟩,⟨(R Z2479 u44 44),Z6242,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3198,(R Z7131 u34 34),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3378,Z7331,(R u65 Z221 65)⟩,⟨(R Z1048 u22 22),(R (R Z4310 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2006,(R (R (R Z5404 u22 22) u86 86) u112 112),Z2006,Z2006⟩,⟨(R u113 Z2739 113),Z6520,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z472,Z3613,(R Z7551 u88 88),Z472⟩,⟨(R u90 Z1330 90),Z4708,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2143,(R Z5806 u102 102),Z2143,Z2143⟩,⟨(R Z2909 u88 88),Z6670,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z657 79),Z3799,Z7729,(R u79 Z657 79)⟩,⟨Z1470,(R (R Z4937 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2348,Z6099,Z2348,Z2348⟩,⟨Z3071,Z7018,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z754 79),Z4064,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5179 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),Z6286,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3220,Z7167,Z3220,Z3220⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37851 ok37851)
