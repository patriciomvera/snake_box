import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 828739301813977100) (lf 90117)) (node (lf 11074289796) (lf 1117005968225271886) (lf 9002956961756329164850) (lf 11074289796)) (node (lf 8781650092016033906830) (lf 1080969471201902636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 1099000915631702052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624270987) (lf 13086654480) (lf 801722104512135188) (lf 13624270987)) (node (lf 16107700398) (lf 113254932578320) (lf 134155183489092) (lf 16107700398)) (node (lf 120410684874907) (lf 1116998268757737524) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 14967046212) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371454885892) (lf 119859854393384) (lf 990889785562644516) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 7084369465202851627036) (lf 16711622839) (lf 16711622839)) (node (lf 15906676901) (lf 1117004865827766348) (lf 15906676901) (lf 15906676901)) (node (lf 8658034753) (lf 6272523563778688778248) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 119859854393396) (lf 91266444984358) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 102261024309288) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1080994218402152652) (lf 860278797688422412) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424565) (lf 120955406417928) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3309933) (lf 891789699013197836) (lf 1335443)) (node (lf 31338833174565) (lf 119857706958938) (lf 101162049634360) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 117654187327532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 91266445205542) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479093899) (lf 136352529055760) (lf 81370840334356) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 963882476215304208) (lf 8707809069770579001418) (lf 8929061901273685835922)) (node (lf 138553297830044) (lf 131948912312372) (lf 138553297830044) (lf 138553297830044)) (node (lf 139105067245805) (lf 120959567388742) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10134659209) (lf 107214866432044) (lf 118758262210596) (lf 10134659209)) (node (lf 9224227823600260169882) (lf 963856087936303132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584161895) (lf 1117024657037197396) (lf 7584161895) (lf 7584161895)) (node (lf 3318163) (lf 666607518621007880) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 107214598307894) (lf 1098969576328986662) (lf 8117288054694580748428)) (node (lf 50033081278475) (lf 1117004865827602472) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 122604942589964) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 118756383457288) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1098999264753647628) (lf 11074084997)) (node (lf 102816082649227) (lf 85765396856848) (lf 9002956965054864048184) (lf 102816082649227)) (node (lf 1531287650685304852) (lf 95663954493486) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 66528440295481) (lf 97862910771250) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892968591) (lf 918820090991108124) (lf 1062968269248233492) (lf 13892968591)) (node (lf 65424633258023) (lf 819740897712603164) (lf 1098993765584797778) (lf 65424633258023)) (node (lf 942181) (lf 1135007169977679926) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 1098989367538212938) (lf 1056891) (lf 1056891))) (node (node (lf 828750302433935496) (lf 138549404860460) (lf 9002956954059747770404) (lf 828750302433935496)) (node (lf 1564859) (lf 113254932512808) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 1004384089891045384) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 747672309497905160) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 918839888039215168) (lf 891806191687614506) (lf 1269911)) (node (lf 8634058123378647646346) (lf 1117024657037197352) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17248952557) (lf 945837291984273428) (lf 17248952557) (lf 17248952557)) (node (lf 3490121) (lf 9002677717688710758412) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 6789149498030877360148) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 3490021392) (lf 1062958370958917700) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 918834384642424884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 118760075100216) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 3489988643) (lf 747687705076613156) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 981870486713892892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 1080969471202066496) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 129757339123820) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 107214061436974) (lf 972875387187380262) (lf 14698127515)) (node (lf 680003) (lf 112155286732840) (lf 680003) (lf 680003)) (node (lf 68726792429645) (lf 1004413776705437704) (lf 68726792429645) (lf 68726792429645)) (node (lf 3326247) (lf 972875385174114312) (lf 3326247) (lf 3326247))) (node (node (lf 12953329821) (lf 927853678659469347) (lf 8707691962986127622194) (lf 12953329821)) (node (lf 15906611405) (lf 136347495333932) (lf 15906611405) (lf 15906611405)) (node (lf 16577880243) (lf 90166329376804) (lf 16577880243) (lf 16577880243)) (node (lf 3195219) (lf 747674508521160716) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 990893082486964236) (lf 1106053)) (node (lf 1368103) (lf 117653516222531) (lf 1098997068280528946) (lf 1368103)) (node (lf 16107815116) (lf 981896874993221676) (lf 16107815116) (lf 16107815116)) (node (lf 112434676557187076642734132) (lf 860288695038050342) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7453250302387237781643) (lf 107214866432016) (lf 7305739396888977145876) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 6442876944) (lf 972892981521170502) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 1117004865827602484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 6980100164) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 131954482479144) (lf 828752495953510436) (lf 85771907383428)) (node (lf 32439015923739) (lf 837755298235498524) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 1135020364117213262) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 7453115184498247565320) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230797) (lf 13087014964) (lf 891803992664358950) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 927847081589604392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 828739303625916428) (lf 1957999) (lf 1957999)) (node (lf 3211577) (lf 972886380290555912) (lf 3211577) (lf 3211577)))) (node (node (node (lf 872488965) (lf 3408241) (lf 972888579582279692) (lf 872488965)) (node (lf 57728185999399) (lf 1135026963804553306) (lf 972886383511781432) (lf 57728185999399)) (node (lf 133605361344659) (lf 1080983764853276716) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 1099000915765919782) (lf 16712130791) (lf 16712130791))) (node (node (lf 112159649513604) (lf 107212853018652) (lf 8707754996888236507156) (lf 112159649513604)) (node (lf 29140480991253) (lf 6443139088) (lf 1098997069891141706) (lf 29140480991253)) (node (lf 778327) (lf 1135039055815114804) (lf 778327) (lf 778327)) (node (lf 16980599005) (lf 1062958370959122502) (lf 16980599005) (lf 16980599005))) (node (node (lf 14563860617) (lf 113260637044780) (lf 1098968476817063972) (lf 14563860617)) (node (lf 16980123805) (lf 963856088607408156) (lf 16980123805) (lf 16980123805)) (node (lf 8121032805) (lf 1135024762163822678) (lf 8121032805) (lf 8121032805)) (node (lf 3244301) (lf 6567779555349635563528) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 878307492936286266) (lf 9002812842170206535722) (lf 778273)) (node (lf 99740291233316286277107722) (lf 117653516222504) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 738671709124853780) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 1062924286098735112) (lf 3195205) (lf 3195205)))) (node (node (node (lf 738671712145571973) (lf 3187075) (lf 6125057704176870785044) (lf 738671712145571973)) (node (lf 1053937981793255562) (lf 85768349646864) (lf 1098997068683182136) (lf 1053937981793255562)) (node (lf 12618104422856248573974) (lf 864786791604420654) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 122610043469874) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784716) (lf 85768349704220) (lf 1098999265290518548) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 85768349745180) (lf 134155184308340) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 102261024522298) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 120960372695122) (lf 1007735) (lf 1007735))) (node (node (lf 972878685320429704) (lf 819750800632234030) (lf 1098997067341004836) (lf 972878685320429704)) (node (lf 1441187619047669792) (lf 6442811432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16846250187) (lf 1004393985495842824) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 747672311913824264) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 107215269298240) (lf 120960775962666) (lf 1237135)) (node (lf 42336231399437) (lf 918829986595848236) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 122610311659540) (lf 1990771) (lf 1990771)) (node (lf 3260747) (lf 6789140486433576091660) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1140924423) (lf 10939293740) (lf 747678908983590932) (lf 1140924423)) (node (lf 16040452267) (lf 112155286667280) (lf 120959835652164) (lf 16040452267)) (node (lf 16644776150) (lf 864793387331960884) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315055288) (lf 122607895380024) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161436819) (lf 107214597963816) (lf 6789167521225479897124) (lf 14161436819)) (node (lf 66524279136309) (lf 1134992876326191132) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 1135012667535917120) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 14967079016) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 1135014320159031342) (lf 7305739406784581795878) (lf 14698111115)) (node (lf 5704884293) (lf 119852807651368) (lf 5704884293) (lf 5704884293)) (node (lf 110016824881924623630630956) (lf 122610043125768) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309867) (lf 828737102790721544) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 112156629106723) (lf 945853783786160178) (lf 352291)) (node (lf 1062970472097464460) (lf 100061195714604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 909817291058266148) (lf 2007157) (lf 2007157)) (node (lf 3342675) (lf 8707610877302113878028) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 891789696731480076) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 131954482479188) (lf 1062947375842918450) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 113255335444524) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 122606687125542) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42332338626565) (lf 113260637044752) (lf 990893083023835156) (lf 42332338626565)) (node (lf 92487031319405306755432466) (lf 864791188308672528) (lf 1062968272603676742) (lf 92487031319405306755432466)) (node (lf 139103053766861) (lf 1135020364117164084) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072701) (lf 134148203995204) (lf 2072701) (lf 2072701))) (node (node (lf 1237127) (lf 95668450738220) (lf 972878685588095012) (lf 1237127)) (node (lf 12550824107) (lf 7896071240443822080028) (lf 12550824107) (lf 12550824107)) (node (lf 6912794663) (lf 1135020364117311566) (lf 6912794663) (lf 6912794663)) (node (lf 17249018049) (lf 6051198663690790535176) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682645) (lf 878307492667850806) (lf 945847188192903206) (lf 121506840682645)) (node (lf 7046995977) (lf 105559559241768) (lf 7046995977) (lf 7046995977)) (node (lf 7584210991) (lf 891789698409218060) (lf 7584210991) (lf 7584210991)) (node (lf 3473723) (lf 9002902895471056437256) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 990907376138338316) (lf 1409392645)) (node (lf 57727112224777) (lf 136352529055840) (lf 972888582535069752) (lf 57727112224777)) (node (lf 1089990970752647314) (lf 138546787385388) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 118758665084970) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 89620667072540) (lf 8707773011286746021908) (lf 1171471)) (node (lf 64325255864357) (lf 119853210615824) (lf 1062960569982451786) (lf 64325255864357)) (node (lf 1827023) (lf 8043645207327418089526) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 945866978798223434) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563942549) (lf 117658683621420) (lf 8707755005684329529380) (lf 14563942549)) (node (lf 138551351525532) (lf 9150666010240467468316) (lf 138551351525532) (lf 138551351525532)) (node (lf 8121032745) (lf 1117024657037197408) (lf 8121032745) (lf 8121032745)) (node (lf 3408145) (lf 7748371176069194350600) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 102265520816186) (lf 972878685990748202) (lf 188431)) (node (lf 113813212455051) (lf 136347495596072) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 1004396185324437524) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 6272559594774731063308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 738671707312914452) (lf 4764852231)) (node (lf 59926403964965) (lf 105557411561488) (lf 1062950674377801784) (lf 59926403964965)) (node (lf 135804250415303) (lf 963865983540953134) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710125199416) (lf 1099000916571226162) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 6272640672762163413028) (lf 3422724115)) (node (lf 100617327796375) (lf 85765396987932) (lf 129757136912488) (lf 100617327796375)) (node (lf 1876163) (lf 918839882737614912) (lf 1876163) (lf 1876163)) (node (lf 974943) (lf 1062964968028889170) (lf 974943) (lf 974943))) (node (node (lf 3959660571) (lf 864786796906020910) (lf 1062939679261524004) (lf 3959660571)) (node (lf 1581241) (lf 95661001654312) (lf 1581241) (lf 1581241)) (node (lf 1941613) (lf 1004403881100640264) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 765686708007419912) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 105564055797824) (lf 1062942977796407338) (lf 8191210140627507527822)) (node (lf 1495254455082893324) (lf 105557411659820) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8255332435) (lf 1062972117538930708) (lf 8255332435) (lf 8255332435)) (node (lf 3391821) (lf 972867688861040652) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2885787659) (lf 89620666875920) (lf 8707628896098669903892) (lf 2885787659)) (node (lf 96218744414351) (lf 136347495268368) (lf 120960372588612) (lf 96218744414351)) (node (lf 12765696389844703002650) (lf 1135009369000722484) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615723) (lf 108864469516356) (lf 8389615723) (lf 8389615723))) (node (node (lf 46731190509587) (lf 107215269134376) (lf 990885387516067876) (lf 46731190509587)) (node (lf 35737953542185) (lf 864776894657495068) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258149) (lf 981896874993287244) (lf 7047258149) (lf 7047258149)) (node (lf 1958079) (lf 129749620686943) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 107214866432052) (lf 828753597881057318) (lf 15944730714125)) (node (lf 97926681115943859833552900) (lf 138546787024936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824881924623227781164) (lf 74773770788872) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506477) (lf 972878683709046792) (lf 3506477) (lf 3506477))) (node (node (lf 1400995) (lf 1117004870861127756) (lf 1098976173398458418) (lf 1400995)) (node (lf 12322920488879339913230) (lf 1135007169977434156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867109) (lf 118758262431780) (lf 68727597867109) (lf 68727597867109)) (node (lf 3408215) (lf 7748398199865981878284) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 76972793823244) (lf 1597575)) (node (lf 1035927981531652258) (lf 117660831187030) (lf 909828284765208632) (lf 1035927981531652258)) (node (lf 63228026200147) (lf 6443139116) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105316) (lf 122610043371558) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 42334217805837) (lf 119857706909712) (lf 891794094777991188) (lf 42334217805837)) (node (lf 837769598262853778) (lf 105558753935376) (lf 1062958370959196230) (lf 837769598262853778)) (node (lf 138553297944780) (lf 117654187327540) (lf 138553297944780) (lf 138553297944780)) (node (lf 1711438235534573684) (lf 945864779774967878) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 14429642899) (lf 4496719916) (lf 9002839860469435924516) (lf 14429642899)) (node (lf 16845856939) (lf 918820091528314908) (lf 16845856939) (lf 16845856939)) (node (lf 16577781927) (lf 119853210615892) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 666607516205088776) (lf 3219847) (lf 3219847))) (node (node (lf 10537312397) (lf 107214598209590) (lf 1098997067475222566) (lf 10537312397)) (node (lf 180326886834184) (lf 112155823800360) (lf 180326886834184) (lf 180326886834184)) (node (lf 16175194347) (lf 118756651819020) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 990907375869902856) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 1062968268711362572) (lf 4630683653)) (node (lf 1400875) (lf 1135039060579942512) (lf 972892980581646392) (lf 1400875)) (node (lf 64327135158293) (lf 819750793317351470) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 93465468461098) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 837759151358033948) (lf 945837292588253204) (lf 11745222795)) (node (lf 1499191) (lf 1117024657037197328) (lf 1098997070428012626) (lf 1499191)) (node (lf 1585337444088922144) (lf 9150503894947532996662) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980549869) (lf 120959835824202) (lf 16980549869) (lf 16980549869))) (node (node (lf 12416458889) (lf 10939531308) (lf 8707773020082839044132) (lf 12416458889)) (node (lf 516155) (lf 100059182366760) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 14966128703) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 8707601867903835865096) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 1080971125435793466) (lf 9002839863767970807850) (lf 1319063)) (node (lf 120410416439435) (lf 1117012562409111592) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200706664) (lf 122605479165972) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293511) (lf 7748299120674179547148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 990882087907393556) (lf 11208302727)) (node (lf 1351139264859291660) (lf 131948911853584) (lf 945864778902454340) (lf 1351139264859291660)) (node (lf 118211661586583) (lf 1135002771931168814) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 891813887665029176) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 4496654376) (lf 7305658340891777351716) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 918820090991181852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 9298077853035035983936) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 14967079128) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 107214061338670) (lf 7453250308979743342630) (lf 6107389979)) (node (lf 1597507) (lf 1135002771930857512) (lf 1597507) (lf 1597507)) (node (lf 68727060930661) (lf 891817738707189768) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309861) (lf 6789203534629336137736) (lf 3309861) (lf 3309861))) (node (node (lf 4362346513) (lf 1116998271643877440) (lf 7748461271151486107698) (lf 4362346513)) (node (lf 13758980237) (lf 117653515960364) (lf 13758980237) (lf 13758980237)) (node (lf 16846332147) (lf 1004393987374891044) (lf 16846332147) (lf 16846332147)) (node (lf 3440975) (lf 9002749775282748817420) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10403029131) (lf 13086588944) (lf 7305712375291212873748) (lf 10403029131)) (node (lf 16174817455) (lf 100059182432272) (lf 129756868476996) (lf 16174817455)) (node (lf 121510733439131) (lf 963875879145439284) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255266875) (lf 122609103093828) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182836931262867980292) (lf 113262784528424) (lf 801730898189238308) (lf 10182836931262867980292)) (node (lf 11511308765289750364200) (lf 85768349843484) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852564549) (lf 1135019264605585484) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 1099008059235991647) (lf 8658067553) (lf 8658067553))) (node (node (lf 1279039888305635348) (lf 113260637044788) (lf 909818389160558630) (lf 1279039888305635348)) (node (lf 5839052807) (lf 100062001020968) (lf 5839052807) (lf 5839052807)) (node (lf 139104396091597) (lf 1099000913752653832) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162419) (lf 9002839845076273135624) (lf 3162419) (lf 3162419))) (node (node (lf 88255274414894044227608610) (lf 963883583041880142) (lf 9002920932959310135346) (lf 88255274414894044227608610)) (node (lf 16040714439) (lf 927847081589604396) (lf 16040714439) (lf 16040714439)) (node (lf 66528305913909) (lf 122606553202724) (lf 66528305913909) (lf 66528305913909)) (node (lf 3359067) (lf 9002776796880513089548) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7305739392490930634764) (lf 155653)) (node (lf 15302172834) (lf 1117005970372755534) (lf 120960776028210) (lf 15302172834)) (node (lf 16174932173) (lf 1116998268757737516) (lf 16174932173) (lf 16174932173)) (node (lf 112434676557187077582258228) (lf 860280998456541222) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11476885643) (lf 100066497314832) (lf 8707664924895688933396) (lf 11476885643)) (node (lf 16107700398) (lf 5637570576) (lf 129749620686916) (lf 16107700398)) (node (lf 138003407855771) (lf 1135012667535654964) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 14764728388) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645553156100) (lf 10939531304) (lf 801730900605157412) (lf 10182981059645553156100)) (node (lf 16711688377) (lf 819740899725983772) (lf 16711688377) (lf 16711688377)) (node (lf 16443547813) (lf 1135019264605683788) (lf 16443547813) (lf 16443547813)) (node (lf 8657969249) (lf 6789032397843495747592) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361557) (lf 6442876963) (lf 1062940778772856870) (lf 10537361557)) (node (lf 963883583311200390) (lf 1080966172666970152) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1135039063399416012) (lf 747674510333100044) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359031) (lf 74773770567688) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3342701) (lf 8707754992490189996044) (lf 1597587)) (node (lf 22542605918217) (lf 119859854442586) (lf 1062950674377506872) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 1080981565829988396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 1062954526560845862) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479093893) (lf 138549404860432) (lf 1062930883168206868) (lf 112710479093893)) (node (lf 31339638579237) (lf 112156629106704) (lf 9002956974950468698186) (lf 31339638579237)) (node (lf 1826911) (lf 136347495694388) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 122610312069190) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416376981) (lf 105564055535660) (lf 120957285466148) (lf 12416376981)) (node (lf 12953542813) (lf 85768350105628) (lf 12953542813) (lf 12953542813)) (node (lf 8121032807) (lf 1135039055815114836) (lf 8121032807) (lf 8121032807)) (node (lf 3326211) (lf 9002677715489687502856) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 1080971125167358006) (lf 6789203553321033809962) (lf 270363)) (node (lf 99740291233317385855918146) (lf 1135019264605519912) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 1062926485121916940) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 1062968268442927112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 1062926485121990668) (lf 10000375941)) (node (lf 129205167055019) (lf 864776894657298448) (lf 120960776077368) (lf 129205167055019)) (node (lf 1531287650685190164) (lf 1116988373152989230) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 70926621122617) (lf 122607492431922) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 927837190347636870) (lf 927848736091652124) (lf 1098997066267262996) (lf 927837190347636870)) (node (lf 93696104730989123407855638) (lf 864776894657396764) (lf 9003074072938827055186) (lf 93696104730989123407855638)) (node (lf 876647) (lf 1080963973644025910) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 1099000918181838922) (lf 1056887) (lf 1056887))) (node (node (lf 972865490509791368) (lf 138551552344108) (lf 120960775913508) (lf 972865490509791368)) (node (lf 1564855) (lf 5637505064) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 738665112055087112) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 7305658325498614562824) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 918841539252813888) (lf 8707755008982864412714) (lf 1269903)) (node (lf 8634058124478159274122) (lf 1135039055815114792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 118757188689940) (lf 17248952557) (lf 17248952557)) (node (lf 3162443) (lf 6125057699778824273932) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 747678906567671828) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 100059182366736) (lf 1098987168514752580) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 100061195714612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284664) (lf 118759604609080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 4496719912) (lf 8707610890496253411364) (lf 14161207443)) (node (lf 1515577) (lf 85768349777948) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 8043744292016778559552) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 134154915053663) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1080971124630487086) (lf 990889785696862246) (lf 12550627475)) (node (lf 1630403) (lf 113254932578344) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 945830694914506760) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424553) (lf 990889783683596296) (lf 3424553) (lf 3424553))) (node (node (lf 1581217) (lf 112155823800355) (lf 9002839868166017318962) (lf 1581217)) (node (lf 14832738445) (lf 138546787024940) (lf 14832738445) (lf 14832738445)) (node (lf 16846315731) (lf 122606552907812) (lf 16846315731) (lf 16846315731)) (node (lf 3227987) (lf 7305658327697637818380) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 828739304229896204) (lf 1138821)) (node (lf 30239724216359) (lf 117660831105108) (lf 120958225285170) (lf 30239724216359)) (node (lf 16107815116) (lf 112156629106732) (lf 16107815116) (lf 16107815116)) (node (lf 139104933028083) (lf 1004403883113906214) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 105564055535632) (lf 7453313349478921994260) (lf 1155085)) (node (lf 32439150206995) (lf 131948911951888) (lf 9002956972751445442630) (lf 32439150206995)) (node (lf 9224371956933029675162) (lf 113256140750900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 14966128708) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 136350381572136) (lf 7305739405685070168100) (lf 1237015)) (node (lf 11585104751532957909034) (lf 7527136358968959959068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7047274535) (lf 963883576398102606) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 972854494452875272) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345243) (lf 138551552344116) (lf 8707755006783841157158) (lf 14832345243)) (node (lf 7047012421) (lf 105558753935400) (lf 7047012421) (lf 7047012421)) (node (lf 7584211051) (lf 1004403881369075724) (lf 7584211051) (lf 7584211051)) (node (lf 3326265) (lf 990900778800037896) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 990902978091761676) (lf 1409359877)) (node (lf 57727112241161) (lf 1135026965952036954) (lf 891813888269008952) (lf 57727112241161)) (node (lf 1089990970954113218) (lf 1117012562409111596) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1004403883382341674) (lf 16712130775) (lf 16712130775))) (node (node (lf 112160656171146) (lf 107212853051420) (lf 9002902902068126203924) (lf 112160656171146)) (node (lf 64324987412517) (lf 131948912214032) (lf 120959835897930) (lf 64324987412517)) (node (lf 778319) (lf 1135043453861691444) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 1062972120894373958) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14564139159) (lf 5637505059) (lf 972886382169604132) (lf 14564139159)) (node (lf 12886425756) (lf 981870487116922908) (lf 12886425756) (lf 12886425756)) (node (lf 8121098345) (lf 1080983764853325914) (lf 8121098345) (lf 8121098345)) (node (lf 3293453) (lf 6789140484234552836104) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 918841538850160698) (lf 828755794488393770) (lf 221207)) (node (lf 99740291233317385788735498) (lf 119852807913512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1004392886789505044) (lf 1974385) (lf 1974385)) (node (lf 3227973) (lf 1098953083654569992) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3219847) (lf 6272631656766815633428) (lf 1105927)) (node (lf 1053944578863022218) (lf 2953117712) (lf 120958627938360) (lf 1053944578863022218)) (node (lf 119311441748167) (lf 8043645202929371578414) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515448) (lf 120958225211442) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971784712) (lf 89620667432988) (lf 1062930883168501780) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 1080949679992406044) (lf 129756868477032) (lf 135802102669491)) (node (lf 1892581) (lf 1080966172667183162) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 122610312167506) (lf 1007727) (lf 1007727))) (node (node (lf 972878685320413320) (lf 878301994572759086) (lf 120957285761060) (lf 972878685320413320)) (node (lf 1441222253865320504) (lf 131948911886376) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16846250155) (lf 765686709819359240) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 8707610875103090622472) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 963877535526600768) (lf 1062968270724628522) (lf 1564823)) (node (lf 59928551710733) (lf 95663149137964) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 81370840555540) (lf 7852679251) (lf 7852679251)) (node (lf 3293515) (lf 738667309266403340) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1140924421) (lf 117660831105059) (lf 8707610881700160389140) (lf 1140924421)) (node (lf 11745419407) (lf 5637505040) (lf 111057654333508) (lf 11745419407)) (node (lf 1794139) (lf 102261024309300) (lf 1794139) (lf 1794139)) (node (lf 1153058410180837560) (lf 1062972119954849848) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7748434236364146507923) (lf 102265520603176) (lf 765702101170208804) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 7527055294175667142684) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 8043708269816829296716) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 129757136912479) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 100066497314868) (lf 7453313359374526644262) (lf 14698373275)) (node (lf 6778691653) (lf 6442876968) (lf 6778691653) (lf 6778691653)) (node (lf 110016382146554406048989228) (lf 120955406639112) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326251) (lf 7305739390291907379208) (lf 3326251) (lf 3326251))) (node (node (lf 417827) (lf 112161125564492) (lf 118759201734706) (lf 417827)) (node (lf 1695823) (lf 100062001020972) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 1004413778584485924) (lf 68727597867123) (lf 68727597867123)) (node (lf 3391829) (lf 6789167508031340363788) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 945832893065232396) (lf 1138823)) (node (lf 100617059360903) (lf 136352529055828) (lf 1098976173398753330) (lf 100617059360903)) (node (lf 50033618231379) (lf 113256140750892) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105330) (lf 1004411579695415334) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 24740957921293) (lf 113262784528400) (lf 828743702276407316) (lf 24740957921293)) (node (lf 102816619585683) (lf 100061195714576) (lf 1098997069622706246) (lf 102816619585683)) (node (lf 121510733389981) (lf 6443139124) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727732084845) (lf 134155384815684) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1499287) (lf 107214061027372) (lf 990893084097576996) (lf 1499287)) (node (lf 12550824091) (lf 8043645193033766928412) (lf 12550824091) (lf 12550824091)) (node (lf 16040911047) (lf 981902372551442516) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 6124985639985762959368) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813389) (lf 918841538581725238) (lf 9002956955159259398182) (lf 10805813389)) (node (lf 180326886850628) (lf 1080969471201902632) (lf 180326886850628) (lf 180326886850628)) (node (lf 7449960495) (lf 1004411577950584844) (lf 7449960495) (lf 7449960495)) (node (lf 3506491) (lf 909801898499457032) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 9002956940865608237068) (lf 2483134469)) (node (lf 57728185999369) (lf 138549404860512) (lf 990902981044551736) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 1117024657037197356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 122610043404330) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 107212853116956) (lf 9002920916466635718676) (lf 3154255887)) (node (lf 64325255864341) (lf 131948912312336) (lf 9003074068540780544074) (lf 64325255864341)) (node (lf 193522637217886) (lf 864791190456238134) (lf 193522637217886) (lf 193522637217886)) (node (lf 17249050861) (lf 1004418179181199434) (lf 17249050861) (lf 17249050861))) (node (node (lf 12416360585) (lf 117660831105068) (lf 9002902910864219226148) (lf 12416360585)) (node (lf 16912957596) (lf 9298275991627431346204) (lf 16912957596) (lf 16912957596)) (node (lf 108807751488355205487820840) (lf 1135039055815114848) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 972867688592605192) (lf 3457297) (lf 3457297))) (node (node (lf 778255) (lf 107214866645050) (lf 990893084500230186) (lf 778255)) (node (lf 129207314784459) (lf 138546787287080) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662171752) (lf 1004400583371014164) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162439) (lf 6789068428839538032652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 7305649324896429572116) (lf 4765048839)) (node (lf 59926403964941) (lf 112155286634512) (lf 1098979471933636664) (lf 59926403964941)) (node (lf 119311441649815) (lf 95663954755630) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 101159633674296) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 6567788577942053109796) (lf 5570207763)) (node (lf 135801968418983) (lf 819740897712635932) (lf 1099008066215379052) (lf 135801968418983)) (node (lf 1876131) (lf 8043699256020504772672) (lf 1876131) (lf 1876131)) (node (lf 909407) (lf 1062972121699680338) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 878307492130979886) (lf 1098968476817358884) (lf 6107144219)) (node (lf 1581217) (lf 918829986595848232) (lf 1581217) (lf 1581217)) (node (lf 68727060930667) (lf 105012487815176) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 7305676339897124077576) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 107215269396544) (lf 9003074050948594499626) (lf 2214830097)) (node (lf 1495254455082844172) (lf 112155286732844) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8255332403) (lf 1098983322371915796) (lf 8255332403) (lf 8255332403)) (node (lf 3457357) (lf 990882087370522636) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033271307) (lf 10939072528) (lf 9002776801278559600660) (lf 5033271307)) (node (lf 131403384971407) (lf 138546786959376) (lf 115455700910148) (lf 131403384971407)) (node (lf 12765696389844702937114) (lf 918839882200645684) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615707) (lf 108858027065412) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004465157) (lf 112161125400616) (lf 765702103586127908) (lf 29139004465157)) (node (lf 66524816023605) (lf 927827290380206108) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852630117) (lf 112156629172300) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 129757338239080) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 105564055535668) (lf 8707691956389057855526) (lf 18143888187405)) (node (lf 1630279) (lf 864791188308672552) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 1062924286098661384) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 990893082218528776) (lf 3359023) (lf 3359023))) (node (node (lf 1466531) (lf 1135019269370642508) (lf 990900781618610226) (lf 1466531)) (node (lf 13893198023) (lf 102260219002924) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867093) (lf 122610043355172) (lf 68727597867093) (lf 68727597867093)) (node (lf 3424599) (lf 972870987395973132) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1062926485121695756) (lf 1204363)) (node (lf 1035923583015338118) (lf 1080981571400237142) (lf 945857082321043512) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 131948912214060) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 120957419905062) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 119859854393360) (lf 909808493555908628) (lf 81000833945388945089052676)) (node (lf 1089973376620322978) (lf 105559559241744) (lf 1098987168515031110) (lf 1089973376620322978)) (node (lf 121510666272924) (lf 119853210615860) (lf 121510666272924) (lf 121510666272924)) (node (lf 1711438235534573676) (lf 1004418178912763974) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 12282159239) (lf 13086654508) (lf 891802890871013412) (lf 12282159239)) (node (lf 16845856923) (lf 918820092333621276) (lf 16845856923) (lf 16845856923)) (node (lf 15503777959) (lf 1080983764853276756) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 7305577260705321746440) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 981884785264377910) (lf 120957419978790) (lf 121506572181645)) (node (lf 1663051) (lf 963882476215304232) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 122610043158540) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 945830695518486536) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 1098997065730392076) (lf 4630814725)) (node (lf 32438747504683) (lf 1135043458626453624) (lf 990907379091128376) (lf 32438747504683)) (node (lf 64327135043605) (lf 864786790262145070) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 122606955855914) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 878304192388087836) (lf 8707809040083765051412) (lf 13892706443)) (node (lf 31339772796967) (lf 1135043453861691408) (lf 120960372768850) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 927841585239539766) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980549853) (lf 111057654505546) (lf 16980549853) (lf 16980549853))) (node (node (lf 14563942537) (lf 13087014956) (lf 972892979239469092) (lf 14563942537)) (node (lf 516151) (lf 102258474057768) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 630578720997998600) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 9002749773083725561864) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 1116999922454822970) (lf 891806189405896746) (lf 1319055)) (node (lf 8634058124478226456770) (lf 131948912312360) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194349) (lf 891794096455729172) (lf 16175194349) (lf 16175194349)) (node (lf 3342663) (lf 990873291277369356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 738671709728833556) (lf 13355786375)) (node (lf 1351139264859242508) (lf 136347495235600) (lf 118760543928388) (lf 1351139264859242508)) (node (lf 135804116066455) (lf 963865984212058158) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 1004411580903374904) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 13086588968) (lf 7748380198661611896868) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 927827290380140572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 8043708263219759530048) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 14496366687) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 765703203097755686) (lf 10537361555)) (node (lf 565315) (lf 100059182432296) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 891787499385962504) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326245) (lf 801715505026449416) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 1116999922857476160) (lf 972878686527619122) (lf 6509830161)) (node (lf 130306960629963) (lf 119852807651372) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443662547) (lf 1004396186398179364) (lf 16443662547) (lf 16443662547)) (node (lf 3457359) (lf 6272640659568023879692) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476770955) (lf 107214061027344) (lf 7748434233061047418900) (lf 11476770955)) (node (lf 1573038) (lf 102258474123280) (lf 134154915053636) (lf 1573038)) (node (lf 138003542139083) (lf 981890277923356724) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 115455096930372) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 10939433000) (lf 7305712384087305895972) (lf 10182981046450943836164)) (node (lf 11511308769138242388008) (lf 1080949679992504348) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 7852564517) (lf 8043744298613848326220) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 1099008066416705644) (lf 8658067521) (lf 8658067521))) (node (node (lf 1279039888305635340) (lf 113262784528436) (lf 945847186716393510) (lf 1279039888305635340)) (node (lf 98531217821735768159698950) (lf 1116992771199516712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590605) (lf 666609717040283660) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277107) (lf 909801896486141960) (lf 3277107) (lf 3277107))) (node (node (lf 88255274378863047984037892) (lf 981897981551394894) (lf 972892980178993202) (lf 88255274378863047984037892)) (node (lf 13893165199) (lf 105558753935404) (lf 13893165199) (lf 13893165199)) (node (lf 68727329300565) (lf 1062939679261450276) (lf 68727329300565) (lf 68727329300565)) (node (lf 3391835) (lf 6789203536828359393292) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 7453313345080875483148) (lf 155659)) (node (lf 125355399856260) (lf 1135020366734786638) (lf 118759202029618) (lf 125355399856260)) (node (lf 16107815116) (lf 1135012667535654956) (lf 16107815116) (lf 16107815116)) (node (lf 112434528969722038816768052) (lf 860285396503117862) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624369291) (lf 107214597963792) (lf 9002812830075578630164) (lf 13624369291)) (node (lf 1966272) (lf 117653515960336) (lf 134148204068932) (lf 1966272)) (node (lf 138003407790235) (lf 112156629106740) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 14967078980) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312403) (lf 13087014952) (lf 8707664933691781955620) (lf 10537312403)) (node (lf 136352328261814) (lf 819740900531290140) (lf 136352328261814) (lf 136352328261814)) (node (lf 134156258156708) (lf 963883575726997582) (lf 134156258156708) (lf 134156258156708)) (node (lf 8657969217) (lf 630578719186059272) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230805) (lf 10939531316) (lf 1098969576328691750) (lf 121506572230805)) (node (lf 1035941177349128326) (lf 1116994970222805032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135037413930598604) (lf 1004393985764278284) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3424567) (lf 1062924286098440200) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9002902897670079692812) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1080983770423492698) (lf 1098979471933341752) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 1117010363385823276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 1098983323579875366) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 138551552344080) (lf 1098959680724041748) (lf 85771370446980)) (node (lf 31339638579221) (lf 113256140750864) (lf 120960776224842) (lf 31339638579221)) (node (lf 794719) (lf 138546787385396) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 108864469794886) (lf 16980599029) (lf 16980599029))) (node (node (lf 14563860629) (lf 107215269134380) (lf 90166933356580) (lf 14563860629)) (node (lf 16980123835) (lf 1080949679992766492) (lf 16980123835) (lf 16980123835)) (node (lf 7047274537) (lf 981902372954128470) (lf 7047274537) (lf 7047274537)) (node (lf 3350935) (lf 6125057697579801018376) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 1135014320695902262) (lf 801734196724121642) (lf 270359)) (node (lf 99739700883462732043010058) (lf 113256140750888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 1098955282677751820) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 1098997065461956616) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 1098955282677825548) (lf 11074117765)) (node (lf 837765199679471754) (lf 918820090991050768) (lf 118759604682808) (lf 837765199679471754)) (node (lf 1761367) (lf 819750795330633774) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 1004411580500721714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035172900632860393480) (lf 107212853379100) (lf 120956212019220) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 918820090991149084) (lf 14765719656) (lf 93696104730989123407757334)) (node (lf 942183) (lf 1116992771199860790) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 118761349439570) (lf 1056879) (lf 1056879))) (node (node (lf 972878685320429716) (lf 95668450787374) (lf 118758262505508) (lf 972878685320429716)) (node (lf 1564847) (lf 117653515894824) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 1004392885984198664) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 972868788104249352) (lf 3473693) (lf 3473693))) (node (node (lf 1564827) (lf 927847087293972544) (lf 990907378151604266) (lf 1564827)) (node (lf 1679437) (lf 1135043453861691432) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 122610043224084) (lf 1974509) (lf 1974509)) (node (lf 3195211) (lf 6272631652368769122316) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 10939293712) (lf 7748380189865518874644) (lf 13356032135)) (node (lf 11745452199) (lf 102258474057744) (lf 945866977925742660) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 963870381587218484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 122610043519032) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013756563) (lf 13086654504) (lf 9002758795676143108132) (lf 12013756563)) (node (lf 35737953558581) (lf 1080949679992438812) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 981890278326222912) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 134155385634932) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 1116999921649516590) (lf 801732000116785190) (lf 14698111123)) (node (lf 1663171) (lf 5637570600) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 1004418174752014344) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457321) (lf 801715507442368520) (lf 3457321) (lf 3457321))) (node (node (lf 303139) (lf 112163272949836) (lf 891810587452407858) (lf 303139)) (node (lf 15906480269) (lf 864791188308672556) (lf 15906480269) (lf 15906480269)) (node (lf 16846315699) (lf 891802892548751396) (lf 16846315699) (lf 16846315699)) (node (lf 3277139) (lf 7453232280287582666764) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 8707691942095406694412) (lf 1204357)) (node (lf 56628540153895) (lf 119859854393428) (lf 1062970470284754994) (lf 56628540153895)) (node (lf 1966286) (lf 1117004865827602476) (lf 1966286) (lf 1966286)) (node (lf 139104933028069) (lf 105014501081126) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42332338626571) (lf 107215269134352) (lf 7748461254658811691028) (lf 42332338626571)) (node (lf 63225878454323) (lf 136347495333904) (lf 120960776192070) (lf 63225878454323)) (node (lf 9224371956933029609626) (lf 1080977167783411764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 129749620613188) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 138549404860456) (lf 7453313358275015016484) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 7600923335263932383260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7986798663) (lf 981897974907617358) (lf 7986798663) (lf 7986798663)) (node (lf 17249050817) (lf 630578721601978376) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 837769597188259894) (lf 8707773021182350671910) (lf 88521223348365)) (node (lf 4765294601) (lf 963875879145439272) (lf 4765294601) (lf 4765294601)) (node (lf 7584211047) (lf 76972189843468) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 891787499989942280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 909804097522712588) (lf 2483101701)) (node (lf 31338833158153) (lf 131952334995552) (lf 8707755016679445807160) (lf 31338833158153)) (node (lf 981902380672499858) (lf 131948912312364) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 93464864260138) (lf 16712130743) (lf 16712130743))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 7748542319452104507412) (lf 918820095354028164)) (node (lf 64324987412501) (lf 138546787287056) (lf 1062970471895367754) (lf 64324987412501)) (node (lf 1827035) (lf 7527136373262611120182) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 1098987168514957382) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805747849) (lf 5637693484) (lf 990900780679086116) (lf 10805747849)) (node (lf 16913006778) (lf 1080949679992864796) (lf 16913006778) (lf 16913006778)) (node (lf 66528037642281) (lf 1117012562409160794) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 738665110243147784) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 927843788759089210) (lf 7305739408983605051434) (lf 221199)) (node (lf 120410416455883) (lf 6443139112) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 860278798225293332) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260741) (lf 6051198665889813790732) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 6567779561946705330196) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 3489988624) (lf 1062970470687408184) (lf 8633913991695749628042)) (node (lf 135804250415315) (lf 918829987132964910) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872496543863466164280) (lf 122607492726834) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224996691971768328) (lf 107212853477404) (lf 1098959680724336660) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 1116978477548240924) (lf 134154915053672) (lf 101717107859607)) (node (lf 1925349) (lf 1135009369000935482) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 115455701016658) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 837765199141748782) (lf 1062970469345230884) (lf 1269787)) (node (lf 11806492703664705568800) (lf 136347495268392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 1004396184519131144) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 9002758780282980319240) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 981890282822516800) (lf 1062970469747884074) (lf 1826967)) (node (lf 59928551661581) (lf 100059182432300) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 122605479460884) (lf 7852679219) (lf 7852679219)) (node (lf 3342667) (lf 7305649320498383061004) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751602697) (lf 119859854393379) (lf 9002758786880050085908) (lf 2751602697)) (node (lf 16040452263) (lf 6442811408) (lf 1098989367538040900) (lf 16040452263)) (node (lf 67626072694859) (lf 1080966172666970164) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 1098979471933562936) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 107214866432040) (lf 7305676355290286866468) (lf 1220629)) (node (lf 66524816023607) (lf 783712102706954268) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 927853679867445324) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 134155183489119) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 107214597963828) (lf 972878685722312742) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 131948911951912) (lf 55531042086981) (lf 55531042086981)) (node (lf 110016824881924623630434348) (lf 122610311561224) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3391789) (lf 7453313342881852227592) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 112163273048140) (lf 120958224990258) (lf 1351843)) (node (lf 61028197556295) (lf 1080963973643681836) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306159701) (lf 945846088077295652) (lf 66528306159701) (lf 66528306159701)) (node (lf 3424597) (lf 765688907030675468) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 118756651597836) (lf 1204359)) (node (lf 127005875364007) (lf 138551552344148) (lf 9003074055346641010738) (lf 127005875364007)) (node (lf 63227757764691) (lf 1117005965339246636) (lf 63227757764691) (lf 63227757764691)) (node (lf 136355885498596) (lf 1004418176765280294) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 42333143965709) (lf 13086916624) (lf 8707691946493453205524) (lf 42333143965709)) (node (lf 133603213631667) (lf 102260219002896) (lf 120959567462470) (lf 133603213631667)) (node (lf 139103053766813) (lf 131948912214068) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619436) (lf 909835982755938374) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1761431) (lf 3490021411) (lf 828752498369429540) (lf 1761431)) (node (lf 16845856947) (lf 864776896805077020) (lf 16845856947) (lf 16845856947)) (node (lf 16040911015) (lf 117654187327572) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 6567707497755597504520) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 927841589735833654) (lf 120960775929894) (lf 121506840682637)) (node (lf 180324605132808) (lf 1116998268757737512) (lf 180324605132808) (lf 180324605132808)) (node (lf 7449927727) (lf 909804096918732812) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 8707773004689676255240) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 120960775716876) (lf 4630618117)) (node (lf 10920940888539839889416) (lf 138551552344160) (lf 909828286778523704) (lf 10920940888539839889416)) (node (lf 64327135158341) (lf 1135039055815114796) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 120957688340522) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 819744752848519196) (lf 972892978165727252) (lf 5301739535)) (node (lf 64324987297813) (lf 136347495694352) (lf 120960776290386) (lf 64324987297813)) (node (lf 193520556818464) (lf 9150449851752004452406) (lf 193520556818464) (lf 193520556818464)) (node (lf 17249050845) (lf 118760812568650) (lf 17249050845) (lf 17249050845))) (node (node (lf 14563844233) (lf 119857706909740) (lf 972888581192892452) (lf 14563844233)) (node (lf 16913006748) (lf 95660598984744) (lf 16913006748) (lf 16913006748)) (node (lf 1925227) (lf 1135043453861691488) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 990882087102087176) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 102265520914490) (lf 828755796904312874) (lf 86441664369572614215221262)) (node (lf 120410282221707) (lf 117654187327528) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723052) (lf 1004403881905946644) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211591) (lf 666609715228344332) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 7748371182666264117268) (lf 9597689991)) (node (lf 59926403915789) (lf 5637472272) (lf 9003074058645175894072) (lf 59926403915789)) (node (lf 135804250415255) (lf 1080959575597416494) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554745) (lf 101161445654584) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570256915) (lf 2953117731) (lf 6789149506826970382372) (lf 5570256915)) (node (lf 135801968418967) (lf 837755296490553372) (lf 1099008059235991656) (lf 135801968418967)) (node (lf 1925351) (lf 918839883542921280) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 1099000918718709842) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 918841538044854318) (lf 9003074047650059616292) (lf 3959644171)) (node (lf 2105537) (lf 95663149137960) (lf 2105537) (lf 2105537)) (node (lf 68726792478797) (lf 74773166587912) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227941) (lf 765686710423339016) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 1080969474624847936) (lf 828760192534904882) (lf 4362346525)) (node (lf 14832738507) (lf 113254932578348) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 1099000914557960212) (lf 7718199347) (lf 7718199347)) (node (lf 3490125) (lf 738667311682322444) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5033517067) (lf 13086556176) (lf 6789203541226405904404) (lf 5033517067)) (node (lf 131403384938639) (lf 95661001654288) (lf 14765719620) (lf 131403384938639)) (node (lf 121510733439179) (lf 927847081589604404) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 122608834625604) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190509573) (lf 112163272884264) (lf 9002776810074652622884) (lf 46731190509573)) (node (lf 66524279119913) (lf 85767544537116) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315693637) (lf 1080976068271833164) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 134148204068959) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 107215269134388) (lf 9002839861568947552294) (lf 10477894764999764770828)) (node (lf 5839118407) (lf 918834384642424872) (lf 5839118407) (lf 5839118407)) (node (lf 139104127639757) (lf 1062972116733624328) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408175) (lf 828737105206640648) (lf 3408175) (lf 3408175))) (node (node (lf 1351717) (lf 113262784577614) (lf 891810589734125618) (lf 1351717)) (node (lf 16040714443) (lf 1080966172666970156) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867061) (lf 120957285687332) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473751) (lf 990885385905455116) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1098955282677530636) (lf 1335435)) (node (lf 1035927981061849222) (lf 1135024766928781398) (lf 118759604387896) (lf 1035927981061849222)) (node (lf 102158438020456222141603906) (lf 136347495596076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147495) (lf 122610311807014) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 10939531280) (lf 118757188468756) (lf 81000834017446539126980612)) (node (lf 1089971177395601554) (lf 1116998268757737488) (lf 9003074066341757288518) (lf 1089971177395601554)) (node (lf 138553297944732) (lf 1080983764853276724) (lf 138553297944732) (lf 138553297944732)) (node (lf 1711436586065756268) (lf 118760544133190) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14429642887) (lf 100066497314860) (lf 909817289648930852) (lf 14429642887)) (node (lf 102816351084699) (lf 9298077833243826683932) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108016365720617126) (lf 131948912312404) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 7748299118475156291592) (lf 3285391) (lf 3285391))) (node (node (lf 14832345237) (lf 981891933365026870) (lf 1098999266498478118) (lf 14832345237)) (node (lf 50033081294923) (lf 981896874993221672) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 120955675074572) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 9002956938666584981512) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 120955675148300) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 85764591550480) (lf 945857083797553208) (lf 90068884478223274941366282)) (node (lf 1531287650685304900) (lf 918829986595897390) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 66528440393833) (lf 1062972119015325738) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 120960775782420) (lf 11745222791)) (node (lf 31339772796951) (lf 85764860084252) (lf 1098999269451268178) (lf 31339772796951)) (node (lf 843877) (lf 100062001266742) (lf 843877) (lf 843877)) (node (lf 16980484317) (lf 122609103339594) (lf 16980484317) (lf 16980484317))) (node (node (lf 14564139169) (lf 136350381572140) (lf 990907377748951076) (lf 14564139169)) (node (lf 516143) (lf 105557411594280) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 1004379691844468744) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 6272640657369000624136) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 1135009371618508858) (lf 93465468239914) (lf 1564833)) (node (lf 8043708269824413548682) (lf 136347495694376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194349) (lf 1004411578487455764) (lf 16175194349) (lf 16175194349)) (node (lf 3424585) (lf 666609717644263436) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 8707601874500905631764) (lf 11208351879)) (node (lf 1433647) (lf 138546786926608) (lf 120959567183940) (lf 1433647)) (node (lf 9076798002144061571270) (lf 837769590141796404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 1004413779926663224) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 95668450738216) (lf 972868789983297572) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 85767544471580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 963875879145603136) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 14967046248) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 981891932828155950) (lf 6789203551122010554406) (lf 10537361547)) (node (lf 581699) (lf 102258474123304) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 1004411577682149384) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 7305712368694143107080) (lf 3162407) (lf 3162407))) (node (node (lf 6510092321) (lf 1135012670153392192) (lf 990893085037101106) (lf 6510092321)) (node (lf 121509793849485) (lf 6442876972) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662515) (lf 1004400584444756004) (lf 16443662515) (lf 16443662515)) (node (lf 3490127) (lf 6567788564747913576460) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624254603) (lf 10939170832) (lf 972875385979420692) (lf 13624254603)) (node (lf 16107700398) (lf 105557411659792) (lf 14764802116) (lf 16107700398)) (node (lf 121510733373595) (lf 105559559241780) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 122609640030276) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981059645553156114) (lf 13086916648) (lf 7748434241857140441124) (lf 10182981059645553156114)) (node (lf 12953526455) (lf 1116978477548339228) (lf 12953526455) (lf 12953526455)) (node (lf 6778560549) (lf 963882476886474828) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 6051162634893771505672) (lf 8658034801) (lf 8658034801))) (node (node (lf 1279038238836817932) (lf 13086916660) (lf 118758396428326) (lf 1279038238836817932)) (node (lf 127008023109831) (lf 918836583665713192) (lf 127008023109831) (lf 127008023109831)) (node (lf 9298240007368016167116) (lf 738667311078342668) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309875) (lf 945830694041976840) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414891845003001860) (lf 113260637192270) (lf 990907378688475186) (lf 88255274414891845003001860)) (node (lf 16040714383) (lf 981890277923356716) (lf 16040714383) (lf 16040714383)) (node (lf 68727329300533) (lf 1062972118612672548) (lf 68727329300533) (lf 68727329300533)) (node (lf 3490139) (lf 801717706465624076) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 972878683977482252) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1135020368882270286) (lf 1062968271261499442) (lf 125355399856260)) (node (lf 1687756) (lf 112155823800364) (lf 1687756) (lf 1687756)) (node (lf 112434676543674628493180980) (lf 1004400584578973734) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624500363) (lf 102265520603152) (lf 828743699860488212) (lf 13624500363)) (node (lf 1466419) (lf 119852807651344) (lf 1099008059235991620) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1080976068271767604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 12818645060) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 131952334995496) (lf 9002812838871671652388) (lf 10537312389)) (node (lf 1531963) (lf 7527109337371195686940) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 113256140800078) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 7305541231908302716936) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361549) (lf 6442999860) (lf 972886382303821862) (lf 10537361549)) (node (lf 1035945575395639430) (lf 918839882200645672) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399366860) (lf 1004400582834143244) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506487) (lf 1098953083654275080) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3375473) (lf 7748542315054057996300) (lf 1089541)) (node (lf 31338833174537) (lf 1117012567442522202) (lf 7748524324844804292664) (lf 31338833174537)) (node (lf 120410953375891) (lf 119853210615852) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 1098969576328912934) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095354028164) (lf 89620666974236) (lf 891794097059708948) (lf 918820095354028164)) (node (lf 64325255864371) (lf 117653516222480) (lf 1062968272872112202) (lf 64325255864371)) (node (lf 778331) (lf 1117024657037197364) (lf 778331) (lf 778331)) (node (lf 16980599021) (lf 108858631249990) (lf 16980599021) (lf 16980599021))) (node (node (lf 12416376969) (lf 112163272884268) (lf 1062939679261229092) (lf 12416376969)) (node (lf 16980074653) (lf 1134992876326518812) (lf 16980074653) (lf 16980074653)) (node (lf 66528037642341) (lf 1080981565830070358) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 6272631650169745866760) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 864793393975787578) (lf 990889785965297706) (lf 270351)) (node (lf 99740291179273090748661770) (lf 1117005965339246632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 1099000914021089292) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 120955406712840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 9003074034455920082956) (lf 11074183301)) (node (lf 1053944579064422562) (lf 85767544340496) (lf 1062968271664152632) (lf 1053944579064422562)) (node (lf 12618104422856248672278) (lf 837765193840148526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 909824987639660594) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 1062970468271489044) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 85767544438812) (lf 129757137797228) (lf 101717107957927)) (node (lf 942187) (lf 1135007169977778230) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 122610043732050) (lf 1056863) (lf 1056863))) (node (node (lf 972878684649324680) (lf 107214061076526) (lf 1062968270321975332) (lf 972878684649324680)) (node (lf 1581121) (lf 119852807585832) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 860278797419986952) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 990883186613731336) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 927848738507571264) (lf 9002956957358282653738) (lf 1826971)) (node (lf 59928551710789) (lf 95661001654316) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 120956211945492) (lf 2105585) (lf 2105585)) (node (lf 3244363) (lf 6567779557548658819084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 13086556195) (lf 972868788909555732) (lf 1122313)) (node (lf 11745452175) (lf 105557411594256) (lf 118760812396612) (lf 11745452175)) (node (lf 16711885015) (lf 100062001020980) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 120958627864632) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 100066497314856) (lf 6567806592340562624548) (lf 14161240211)) (node (lf 31339772813353) (lf 1116978477548273692) (lf 31339772813353) (lf 31339772813353)) (node (lf 8929278100447367282850) (lf 1116998268757999680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056383) (lf 14764802143) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 1135002774548742190) (lf 828753595465138214) (lf 12550627467)) (node (lf 1728707) (lf 117653515960360) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630988) (lf 118756383383560) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162411) (lf 9002812823478508863496) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 981896882039767116) (lf 909824986230325298) (lf 319523)) (node (lf 130306960629901) (lf 918834384642424876) (lf 130306960629901) (lf 130306960629901)) (node (lf 16309182643) (lf 1004411579561197604) (lf 16309182643) (lf 16309182643)) (node (lf 3293523) (lf 747674510937079820) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 9002839847275296391180) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 13087014996) (lf 1098999267303784498) (lf 88859811084653856798556166)) (node (lf 1966284) (lf 1135019264605519916) (lf 1966284) (lf 1966284)) (node (lf 1135043461982863588) (lf 91265841004582) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559941) (lf 112163272884240) (lf 972878684514353172) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 138546787024912) (lf 118760544206918) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 1117005965339246644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 129757338239044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237139) (lf 138551552344104) (lf 7748461263454904713252) (lf 1237139)) (node (lf 11585104751532957843482) (lf 864776895999770652) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7986798631) (lf 1117005965339394126) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 8707493781512778776584) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813397) (lf 878304194132918326) (lf 972892979373686822) (lf 10805813397)) (node (lf 7047012361) (lf 981890277923356712) (lf 7047012361) (lf 7047012361)) (node (lf 7584211023) (lf 122604942295052) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 8707754990291166740488) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 9002920912068589207564) (lf 4630585349)) (node (lf 57728185999397) (lf 131954482479200) (lf 9002902921859335503928) (lf 57728185999397)) (node (lf 1089988771729391762) (lf 136347495694380) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 122606955561002) (lf 16577880279) (lf 16577880279))) (node (node (lf 112160656171140) (lf 878297595318222876) (lf 990902978628632596) (lf 112160656171140)) (node (lf 31339638464533) (lf 117654187327504) (lf 1098999268914397258) (lf 31339638464533)) (node (lf 1827031) (lf 864791189650931766) (lf 1827031) (lf 1827031)) (node (lf 17249050869) (lf 1099000917913403462) (lf 17249050869) (lf 17249050869))) (node (node (lf 12416458901) (lf 13086916652) (lf 891802893152731172) (lf 12416458901)) (node (lf 138551351525532) (lf 1134992876326617116) (lf 138551351525532) (lf 138551351525532)) (node (lf 7584161833) (lf 1135026961187078234) (lf 7584161833) (lf 7584161833)) (node (lf 3375377) (lf 7305649318299359805448) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 927848738104918074) (lf 7453313361573549899818) (lf 778267)) (node (lf 129206509478091) (lf 131948912214056) (lf 129206509478091) (lf 129206509478091)) (node (lf 70926084186217) (lf 1004393986301149204) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293509) (lf 6124985642184786214924) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 6789140490831622602772) (lf 4764803079)) (node (lf 24741897609229) (lf 100059182333968) (lf 1098999267706437688) (lf 24741897609229)) (node (lf 119311441748119) (lf 927837186387722286) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 1062972119552196658) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 9003074038853966594068) (lf 1204243)) (node (lf 135802102669479) (lf 783712100156801052) (lf 1099008065946943596) (lf 135802102669479)) (node (lf 1990885) (lf 963872581281824826) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 122609640210514) (lf 974959) (lf 974959))) (node (node (lf 1946378259) (lf 878304193596047406) (lf 1098999266364260388) (lf 1946378259)) (node (lf 1441222253865320480) (lf 138546786959400) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9224444023324234301610) (lf 1004400582565707784) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 6789167505832317108232) (lf 3522847) (lf 3522847))) (node (node (lf 1564815) (lf 981891934036115520) (lf 1098999266766913578) (lf 1564815)) (node (lf 1495237412451287052) (lf 102258474123308) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986896947) (lf 1062930883168428052) (lf 7986896947) (lf 7986896947)) (node (lf 3375437) (lf 7453223273088327909388) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9195012228) (lf 136352529055779) (lf 6789167512429386874900) (lf 9195012228)) (node (lf 16040452239) (lf 131948911886352) (lf 118761349333060) (lf 16040452239)) (node (lf 50033349713947) (lf 1116994970222805044) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 1099000916973879352) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465171) (lf 105564055535656) (lf 972870989006585892) (lf 29139004465171)) (node (lf 66524279136297) (lf 837755296490618908) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258181) (lf 963882476215369804) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 134155385667700) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 102265520603188) (lf 990893084231794726) (lf 1286173)) (node (lf 46734412128261) (lf 136347495333928) (lf 46734412128261) (lf 46734412128261)) (node (lf 110016824868412175078228012) (lf 105012488110088) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3457325) (lf 7748461248061741924360) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 1117004865827602467) (lf 97863514751026) (lf 1368227)) (node (lf 12322920488879339945998) (lf 1116992771199516716) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 1004418176631062564) (lf 68727329415221) (lf 68727329415221)) (node (lf 3359063) (lf 7305676342096147333132) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 120955674853388) (lf 1335431)) (node (lf 819750800901554310) (lf 981902379597906006) (lf 891813885987291192) (lf 819750800901554310)) (node (lf 47834460741651) (lf 117653516222508) (lf 47834460741651) (lf 47834460741651)) (node (lf 138554908754148) (lf 118760074952742) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 42334217707533) (lf 117660831105040) (lf 9002839851673342902292) (lf 42334217707533)) (node (lf 133602945163411) (lf 918839882200645648) (lf 1098999268645961798) (lf 133602945163411)) (node (lf 139103053652125) (lf 138546787287092) (lf 139103053652125) (lf 139103053652125)) (node (lf 14020102025499227619436) (lf 1004413780866187334) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 10939170860) (lf 8707691955289546227748) (lf 12282159251)) (node (lf 12550758555) (lf 9150449837458353291292) (lf 12550758555) (lf 12550758555)) (node (lf 16577781959) (lf 1080981565829988436) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 6789068426640514777096) (lf 3187075) (lf 3187075))) (node (node (lf 14832378013) (lf 927848737836482614) (lf 118758396723238) (lf 14832378013)) (node (lf 180326886850568) (lf 1135012667535654952) (lf 180326886850568) (lf 180326886850568)) (node (lf 7449731119) (lf 945832893937762316) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 972892977360420872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 118756651892748) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 1117024662070427760) (lf 8707773031077955321912) (lf 10920940896786378440712)) (node (lf 46734814781461) (lf 1135043453861691436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 122610311839786) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 878301993364799516) (lf 990907376675209236) (lf 5301985295)) (node (lf 11363716797751741530148) (lf 138546787385360) (lf 1062968273408983122) (lf 11363716797751741530148)) (node (lf 1585337444088922144) (lf 918834385179476022) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139104664527069) (lf 122610043666506) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14564139157) (lf 119859854393388) (lf 990902979702374436) (lf 14564139157)) (node (lf 532543) (lf 3490021416) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 122607895044152) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 738665112659066888) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 107214866743354) (lf 8707691958588081111082) (lf 1319067)) (node (lf 129207314800843) (lf 119853210615848) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 81370236354580) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227975) (lf 7453151215494289850380) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 972867689397911572) (lf 10134560903)) (node (lf 1351104630041640972) (lf 6442778640) (lf 909835981346619460) (lf 1351104630041640972)) (node (lf 135804116164807) (lf 1116988373153251374) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775325369) (lf 122607895085112) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570453523) (lf 10939105320) (lf 747687702660694052) (lf 5570453523)) (node (lf 135801968320663) (lf 864776894657429532) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 9150503900445091135552) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 14765719647) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 95668451049518) (lf 6789167522324991524902) (lf 6107127819)) (node (lf 17248559289) (lf 1116988373152940072) (lf 17248559289) (lf 17248559289)) (node (lf 68726792478765) (lf 122604673859592) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260709) (lf 8707628889501600137224) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 1080971125838446656) (lf 7453313365971596410930) (lf 6509830173)) (node (lf 15906480331) (lf 5637570604) (lf 15906480331) (lf 15906480331)) (node (lf 16577896691) (lf 860278799299035172) (lf 16577896691) (lf 16577896691)) (node (lf 3359055) (lf 8707601870102859120652) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597722763) (lf 10939105296) (lf 801722102096216084) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 95663149137936) (lf 14496366660) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 105558753935412) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332411) (lf 111057050353732) (lf 8255332411) (lf 8255332411))) (node (node (lf 46732801187861) (lf 113260637044776) (lf 6789203550022498926628) (lf 46732801187861)) (node (lf 66524816023593) (lf 981870486713958428) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693605) (lf 1117004865827668044) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 134155384815720) (lf 8658067569) (lf 8658067569))) (node (node (lf 10477894764999764770828) (lf 112163272884276) (lf 891803990382641190) (lf 10477894764999764770828)) (node (lf 6912925767) (lf 100061195714600) (lf 6912925767) (lf 6912925767)) (node (lf 139104396091621) (lf 1098953083654496264) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 8707691939896383438856) (lf 3506479) (lf 3506479))) (node (node (lf 29140078370853) (lf 963883580894396494) (lf 9002902918560800620594) (lf 29140078370853)) (node (lf 13893197967) (lf 918839882200645676) (lf 13893197967) (lf 13893197967)) (node (lf 66528306045013) (lf 90166933577764) (lf 66528306045013) (lf 66528306045013)) (node (lf 3490135) (lf 765688909446594572) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 972886380558991372) (lf 1597579)) (node (lf 8486322024707295297670) (lf 119853210615843) (lf 120958627643448) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 138546787287084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 105014501376038) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136196747268) (lf 13087014928) (lf 120956211724308) (lf 81000834017453136196747268)) (node (lf 1089973376418857106) (lf 112155823800336) (lf 990907380299087946) (lf 1089973376418857106)) (node (lf 1135028616763637916) (lf 1135026961187029044) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1711438235534524524) (lf 122610043633734) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 14429905047) (lf 102265520603180) (lf 945846087204765732) (lf 14429905047)) (node (lf 138001260109979) (lf 927827291588378652) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642343) (lf 138546787385428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 972858892499451912) (lf 3293443) (lf 3293443))) (node (node (lf 14832345229) (lf 100066497658934) (lf 1062940778773151782) (lf 14832345229)) (node (lf 58829979623499) (lf 112156629106728) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194287) (lf 76972794044428) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 120960775684104) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 1062970467734618124) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 85764859985936) (lf 8707809059874974351416) (lf 90068884532266470469812234)) (node (lf 1531270608053633044) (lf 95663149187118) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 66528440393785) (lf 1004403883919212594) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892706439) (lf 878307490923020316) (lf 118757188763668) (lf 13892706439)) (node (lf 65424767508531) (lf 85765396955164) (lf 1062964968028962898) (lf 65424767508531)) (node (lf 876645) (lf 1080963973643927606) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 1062960569982378058) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14564139145) (lf 136352529055788) (lf 945846088681275428) (lf 14564139145)) (node (lf 1581247) (lf 112155286667304) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 666607518017028104) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 6789149491433807593480) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 1062942977796112426) (lf 1826977)) (node (lf 8634004080183119200394) (lf 138546787385384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974511) (lf 909808494965243924) (lf 1974511) (lf 1974511)) (node (lf 3457353) (lf 8707529812508821061644) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 9002749779680795328532) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 95660598984720) (lf 108858631045188) (lf 11142112669538808283150)) (node (lf 8191327264458147414166) (lf 864791188308672564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 1004418177973239864) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 107214061027368) (lf 990883188492779556) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 963856087935975452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 105559559405632) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 129756868477023) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 95668451147822) (lf 801731997700866086) (lf 12550643867)) (node (lf 614467) (lf 105557411659816) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 909801897895477256) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309863) (lf 7748434226463977652232) (lf 3309863) (lf 3309863))) (node (node (lf 1319069) (lf 1135014321366990912) (lf 828760194950823986) (lf 1319069)) (node (lf 130305886871693) (lf 131948911951916) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 1004403882979688484) (lf 16577880275) (lf 16577880275)) (node (lf 3162451) (lf 6789149493632830849036) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476787339) (lf 4496719888) (lf 990889784488902676) (lf 11476787339)) (node (lf 1966254) (lf 112155286732816) (lf 129757136912452) (lf 1966254)) (node (lf 138003407855819) (lf 1080969471201902644) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 14496292932) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981059645083369476) (lf 117660831105064) (lf 972875387053162532) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 1134992876326256668) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443613413) (lf 981896875395989580) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 6124949611188743929864) (lf 8658034785) (lf 8658034785))) (node (node (lf 1279039888305586188) (lf 117660831105076) (lf 120957419683878) (lf 1279039888305586188)) (node (lf 118211393151111) (lf 102260219002920) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 1004392886252634124) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326259) (lf 118756383162376) (lf 3326259) (lf 3326259))) (node (node (lf 88255274414894044026257412) (lf 113262784675918) (lf 945853785262669874) (lf 88255274414894044026257412)) (node (lf 131405532717255) (lf 105559559241772) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 1098968476817285156) (lf 68727329169461) (lf 68727329169461)) (node (lf 3318163) (lf 9002812825677532119052) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p35319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c2e782c1099208443928816a7671534043824aa7631bd42fa8698840f07b428182068b47169c2d184e6a75f07a4038823ea75b4eb493b838f24b51d9e1298766a75b0e441c6928ea05740ac80b83c7207d4eae1fa83c2a7534c0c39353a78dc21b5c33453a58dee1a629d1c11508c14e861a085d90bba0c8293fc3c924fd4e7e01a9398a73b06dc0e08142a73707a403a823ea73313d41b84767879a13d429c835b03d201c401a823f0ece0dc23d7c7ff0f5d4e5e0db81c102914e5628186108e7b1ffc39e4201808a08029c9c1f30222038410e84d705394e4635d8612a71f1ec439fc7970e7d4e3626a84d70d1d32d628d8cb4a71703dc0bc53898b220cf40598260a70f213c4288828a70b16442ae85b4a707129438184b8a70313dc29c81e900e21c8411e93030ea14dfe1028738a6fb02bc38486f2a6f70d8c25884af07111de603a823c840b21243bc414b83da011c1024147828e06e40a5537981d210ca161c33b05854b5e19b92d6843707bc032826d04354dde1638cb4a6eb01f41de537382c205741de477390ba1dca9b8c4a5097205dc9b7c80326db21443a1536b83c64da608a8148815f19fc33e84e6815702ac00580aea6cf07bc10d536580fa0efa65ac1ef19694d8e0d680c8a6c316442db535f8b22082c131535d80fa0f029adc7a11013202c4045359808a4bca9abc11303c60bf40a453558cf60564186535386821a2c2cc86f2a6a312b41a0868d0de54d3e2f380e905394d262eb84e70c52185238bc4c90e2e15ba9a3c4f103f910862109244a66f00f4053532b81ba4ca602181990211108621087c31ee119ae34186f28ccf19ac36c8666a6371c2c35f5249903e1d523e1c39124391cee11881fa88434ca42104717903a21244074421a68e44443e19249266e1c5c210921c8e430794019825503fd1c7629b856a8e2f134c26882b50556423c8ed803f01ba0092210c721078a1f0c92484d1099a4cac3a887170fbe108401e803f200e423c1e4843b2462490c98d83c088434cac3ab871d0e764d1c888803b266e1f0c92484d309a200940678421211e10ec07f4421819e1d4438b87df06b61f0c92480dd01be476c91c85cd086a10842229348a6571c841e29347222200ec0f2933709d207f40ff932b2362093c803934d807a02a2390d347222200ec1ad81e5266e1f0c92484e9269a00f401f9007211e0ad499187af0e421d6498f81fd049e4cac8d8534da68e444401d81e5266e1f0c92484e909a61344012934d0f5a1ebc38e87210e761d649a891b1265607f415a934ea6a300ec9a880cf049e401c9a1908f014a0ad421d816f02014d460f281ff263e4d3e155908f01ba476a9a6c35b26460dc4847843501be48e29a5c53904a615aa9a4c4d109960e2c1c39228a68f134c0208200a68b077c0a25343833202929a0c0a5030206340e8533f862e074299ec7ab103f20ec40f533b8b5609fa99cc19301494cde02d9229265b0e2c90e4767a65a1d9a730c1df03c60caa3e1d3290a06444490e803b06b6079427f924709d2134c26884cd09960e2c1c88e6124523dc4847805b070a0fac1f99231078e14dc99b87c323624cac0fe82a904960c448ed532b89a6132c112932a8f8714dc03a8251074e07ec3e1852f0e2e20742b55329a652487299bd337211e398690e924509a613442658e611cca0e2c1c892291ee2016c1c2803f07f6009409680d8a66f1d6439087af0ea21c5c3e185032222487401d835b248a13a426884cf09963984732933724620f1c1b8843707160e4491c924324523dc402d8385070e11641f583fb074e0e8c039846b200e10c41f1803d01ce029c0ef81d0a66f487492284d109960e2c1c892291ee20fcc02d8384a66b18dc08f82dca667134c2678311053d4ca6922801300160e4499453318a5e15aa997c7c3265b21243d3532ba2da099410d532980de3dc2993c013001601ba992c12d02420742991c4f9007210ec1b853218bca1a3414f531f89f60ad40ff531d8c6e047c230531b88d611d491c83610b96034c21153198d324c5e065884f10a21cc298ac10126271d5c988c8250e754c3e3e188490e4d4c36340848aa61301ec052457183da07c4793456d86ca4c2225fc571097e15b2985c12f02460742984c54d010e0efa06dc07b04ca092206cc0db01b20742972c4b10b5210023b0c1f325c91c9639287608f731ffc3dc53078daa16dc42d885d104d4c1642487c28f671c5c3d947d3905e1f4a981c8490ecd206e08a81d08f171c943c547e58e3a1f9238cc71910351dee38e877a8f6b1c643da53018f8e20ec3f152ff8ade4bf63e1884910394bee2809282a5f307b410052f781ba04223e5c7210f954bd63b7882f0e891d76424875ca5e707b410352f1819a4bbe4038733905e1cca2c3c119023a00922c1c587099a160a976c11b022e0092975c111021e0092974c68102c2122a973c0b3019532d6032821c8c331e3442e884c869f0cdc1a746138c32133c3094b7b996a0bcc17282f116f532d69738cb505ce2e52973c2e905ea2dca138c1ef04e20912972c0dd0bba0a72971c1df02260522970c15d02c20f0291bd2e1246e0f3490c52e187960f2491152df82be057496f4f8987160e447c441fb83ca07ea96fc0dd004a138c14f52dd80ba01840e852db8086042296cd2c7079a40d296bc1dd0699) (ReplayFast.packedGroup 6 0x50ae4048830a8531f5c397542781961cdc2db542582f6508e06694218e661d12a0fc7e50f5950763398470a8374e1c34d541983920522a0bc4bb282b1a6ca09c82510055006a0793f1a5de032a9f3c7af0e954f263b5874ca787204440052f183b6025c97884baa757015402b81d0a73f1c7c3a55399a6c605ea9c9c0c90b6a1cde39b8832a70b02d4065538180824be29b8c6f909751e563ca880ca68f03a42f3829ea683002400a8108a6731a64279869a84eb0d1413a417783a605da98fc04326814b7e0f493c8a4ff0d949d547f783de1fda431c61f27e10b060f382c090c307bc9e1485f83ae4dc242ec1ef280112de37f84b690b71bdc9c2485183e64b7a427c4a727cd212e1e5927e90930f349cf4263867a098a420c113272520ee1ad9398906f09549c047798a761de2417c037263d202e0f293468fff00f499c47fd807a01ba06dc1f101b5098619e8260847f07a411f423d83d208f21d5c35f07551e960ec92e6858b0cec162421183ce0842107c1e7041d097e19e825e874f0d7c1d3430b86720c2a0fec1e503f907e60f281f883ff07940ff429183d60a421a6c33706990d2e19b834a86930cdc1a4437186b60dc21bdc35d06f510761b0841c884b0d84212441f86c2107a239c4a708e50fbe25583ee8e871e943a147a38f4a1e8a3cac7a50f291cde3d287368e8f202c3a347d590161f523eec80b0fb91f0640587fc8e6b202c39a479790161f02003c797000d1d6e3cb875a8e5b1e5c396477f8f2e1dfa38fc7ff0e3d1cae3ff872a8fcf1ffc3f3482d905e20b23edc82f0fb51efe41787be8edf20bc3b74765905e1d923f6c8410fd91e0642087808fe721043f947bd90821ef2412c851109d1fee42887fa8fd721443f547d190a21f423c7c8510f1d1db6428876c90232174408472390ba1c8a3fcc85d0ff11fbe42e87ee8faf21743eb478d90ba1e323c1c85d0f05205e41288368f8f20ec3e3472990761ca23c4c84b0f111d3e424874e8e2b212438a47df90921f7a36ac8610da9205642f86d49027218c36a481190b61b52264c8130991203e40884c88e9f203c264474d902e13223a5c815099106d63a681b48e871d3c0da47238e9606d2003c723000d1c7e38f80068e371c6c00347158e2a001a25cc1d7094a12e440188510e8605440bc884f0cea1a64400885d0f1a0ab4186541187e60f0a186c33906190c3e19c830e88e3129c23844478952111a224c4a908910fc625583f0874b0d7c1d243a986be0ea21d1c35f0745108e1b084228967129425944b5894a12d2a02c1f1280945ee0ee917aa61b12b498653c183de4f029d1c4af27454f161b393c4a6ef146c9bb420183da0802a07c1db27054b5e38392d6a73714ec9cd537386ca4dca9bac36526e94de62f39378a6bb0d949ae532386b64c8a390c4f70e414c860f99320a6ab0ce49aa536586ca4d92974c49525d1503602392f884ef0d1413b420383da080a200c4b1080109160f88244849307c4124424783e2091a243c4ad090d0f0e1b283c2877b0d941de43bb86ca0eea16dc34305b50b7e1a182de85c30d0c170442b86ce10aa190c341064108760f7821c843307bc10c421f83de087a125c1f1049509c603f8270853307cc14c429d83e60a72219c367086510b61b3842c842f07bc10b438786c60e1a232c4af08c9118e257846288c312bc23042d986860b6216ec34305b90a860f982a0853707cc14d429f83e60a7a126c1f104990e261b18388870b0d8c1c2438186c60e021c1c36307050efe1b283be87830d941e0443186ce10c222ec4af08b9117e257845e891f12b4247448b895a122a244c4ad09111236256848ca5c30d9497053fd86c64ff28bec30122f94efe1b393bea76707c49d9540b8a06052a98ec4af26394d3e0f9934ea66b0d0c99a5409a21210ec88c421b8a36086a833d0672331501e0c181d0a327135c308476390821d8a3fbc1152326050a3c3c78710161fda3c2c8410f0946163d78838a0cb41948c2540584ce01fc12454038e7a20e2a00c05d27f64d9a9ffc5190cc509d6379827503a14ff6032851b07114fee05e80b900494fe600884d125e549be26c801926cd45f61a1862d02260b728bdc4a50e0e12da85ad0b5087210d484e50b5a16a10ec937442f86ce10ba833d17d0876419a832d3f920ca10ec8bd53f9887210d483153f789964bca9fac15102f149c621c9270a7e710ec21c9272a7e31bfc25493e708261fe43fd885d10a220043f884b7034a111a9f7c6ff27db4f5c0eb93eb901a05e43a4c7a50e914fa60ee93cea7cf056433d841308e105de049936302ed4f969da91228977129425d53e3895e11a29f0c59b0b32139a9efc34302260b629eec4a50dfe12dc9edc64727b3201441fc841107d4f5e25281d7096d4f5628092f2a05f0f1c1e6902ea7a74324940843725794f4636c86e10d7d10be2f3842ea32712bc65a93c10c66118a8c2d06d232610dc8c24ed59baa3b5421b8e92885f03a421753cf894a1c1c25b935b069d4f360219308a79706dc0e08140a79314e403884c9047a205c3b5c7970ed54f1e0df81cd02814f1606f8430a7874ef49e0c05904394efe25684af08554ef628c85150de50a3e0f5828ea77710dc7bf53b983be0502612cc25082630aa9dbc36701be10ba9dad059086e44f2287c367085d098e05982628583)) (q (ReplayFast.packedGroup 6 0x38941a1833f1c3e555406283050c8a3822aaac6df0dda5546aa88662aa9f1b7c1a186ed067e552470295531bae553c71282ad054e36b470495510609554eaa48e0506860cfc15182ab1c123894182865d1c2d554609b8660aa9f552470281cb037a0d0c19f940b0a0636b497982a500823824182954d8cba050aaa5c041040d55261a0834305360a64a7784cf0bba00346d692f31c4a0ad46eb554786860d14aa2c059042d550e2c885b4aa830ce433a881096df07645b7553fa90a07eaa53c5e5294d1a6e33a869aa95302dca54553d822a050aa9dc1ad019553de33987f58df2075ca7447ef83b602d4a7b84ba8fb702d43fa87ef0fb620041f886c52a5554e640284baaa6f05ac346848aaa6b1be4a74543ba8760d32a99c1512a6319d4186552f8c6a0b82a96c7072a5552e60ed94b8aa57076c25d55298c4a0434162552787ca160a40ac78f102954962c785b4aa47075c0a9943ea86314b4a185521823e1192956c673282d40ae30f864a909740ac4259269079a4ab2a8fc0e701c60742953d2a720720f2493c551d8a5e0e5a96cd2d924e9546e1a0815f03a154660b083b30919545e8c28600a9cb0434a72551584762bf2a89c543049151360ee944caa231e3418754838cf6520aa87c5dd0c2954360a9938aa733074c39a87472731542604a9508aa1702d4a84c1d32a0f4dc438dd2ef01910a2e146828b0e361f9421141b5836a0322a3ac1db28e9508e01e80a482eb508c0ba54fba9f6059414c5505809a0842a7dd34f29f60a6aa81c54b049554060eb9370a9ff19cc34d54fd853e4c842f3848aa9f7179424554f98dc24c8416e54f787de53d63ed8806a9e70b64318829ea9e30a249aa54ef81ba0a62a76c11f08c553ae08a8462a9d312eca09d4130d31505e37c9416a9cf0d9c1b28488a9b708ec9c494db061d539631282c2a9c70ed40b4848ca9c317fc07b90c8a9131bdc0e9855d01264e4a3ecd4890fb150a6a1480caa9bf032ca108178a9bb1d240bd54db8f1e1dd2a6cc55d28a5535e02180a4a9ab0274a69c72d0f61534611f804d0e3e1da2647c0ef191d533e01f93ab00495336a0984baa997145c1c3545d8d025172a64c1130289531e26684dd0c2953162818202a9874be4101800b099a0922a60d2ef292d52fe3fd8802a97b0d3c0bd94bb8e8e1e82a5cc0b5019152de3f78801097552d60ad815d004952ce2ed93b6a96314bc03685b30e6e03320dac7330369209e3eb88270b69509e297806d284d528e2c880b31002201c3b98733105a4e24a5180c8a95f1cb4411548f8df6523aa56c62f0de552ae1ce94a98b2e0fbaa53c5e10de552962cb8260a947094c2da54a18e321d4aa4fd2e10801527601a809ea93702cc2c89392a933074c2ca9370a92f02cc0645495900e20b439988010ee602cc2c8936104c608ac065549382a219d4187481b895e206aa48c8250f35523e0ec809716dd1efe3df8806a91b041c0828024a91708ec18754898fe61122a43d42d0b6952163ad87b0a89f1dcc397544783920502a17d2ed05bd3fce05b83f0994f07549e74ca38d1a123a647c14f02f132260eb8093281e4bd440381ad0e660322640c3750c47189408684488b2b19d40a883390df2075c252880110061e349b68825061e0c340bc817b0d361a6499c80710a72173406880950ad6207498182050e9e08f414786230b2a2042637c11305b9310e2c7944697c3010c0534b6f869e50ec0644a8d906616d23a4c74910b103165b78ca7194650bc64480c5065232040ee944d0f421cd46478a8c95fb056433d830e84af3fcc12a91ca818b328c57e81d7279e32045468ca303ae329ca17825716de0c9413c8be118de310c0498151016608ec0bd87410e8a1dcc399825f04460312644d42f1946513c644942f1946329c57e81d7279e3204192827917c231bc5468c4301320544059817b28420322a41c15908e552060dd81c9028551fe08982dea8fb01649b3547b875a1222a3cc06d28ef02d4a3ac0cb28e71ccc40384baa8e31be42b29416a8df50ec1a7546d8df60d3aa35d421018951a62808202a8cf0584246546580da032aa31c51b070d51860a98cab8ce611ca653ccab194e517e1948284994f2bf46538c8103aa4f3c651545d875a1232a2dc4f704aa1c84924856e994f2bf46538cab064a2f84637815119462a3404992f583ae4bd2655cca71956328c5f0855d151a514e37b9453281d51661d685b982d61a3424645b38b721b142d9545783aa5152a27c329289d514e4018807104a20b4a2954558e0a0d3aa29c69b0d9616d2647c06d019602d42018c8ea8a308ec130543b8e6a1e8212bd42f04ae0ca4a1d544fa7d23202a26c707069d512e02092f284af2bf465181d7285e2a349e78c81064a095c5f08c6f194e024c0a892f5a81e4dbc0bd4257864a09e45f08c6f1886024c0a8823b02f64bd412b5449828e044c1825447816a0fbaa22d42d0b6d510e41685b6a88305440bd543f82f64dbc25d543d8d021232419c7a3106550bea17943b99024fa4651543982520742a17d42f19562dbc1918be118de19d465186f9151a01b40ed84bb1002200c403878d104a1ccc34d80cb019a094c0d6830ea86f4eac037543582a619cca19c41308e150c62c785b6a85f2bf46558b6f19461be40eb8a8d00da12ec5f0880701261ccc066542d8976) (q (ReplayFast.packedGroup 6 0x12b43d688172c0e181ab09c2b12c25588677b96211b9a00c4b138ecf2c4a034cb118031095a03ec0b786bd0939589eb1184af095a0d9c9bc842d1c9a033c15680ff2c4b3a2c98887ad2645588e21d8e8aac4338ec75e83c91d15587e1a88334ac3b135c14e548586e25214ad3560d895e12b425883bd0776006c26e84329c7712bc2568e3b1d9e12c4b0683c3003610b2ad6d5ad0f61583671d8ecf09ba4efa71dc4ad096238ec6d0937587b24dd271dcee92c1a3734b088ef32c3638ec129853906c212b40ce961d0d221aec77b84f309360f142b78e8b104210d43d78848ac3b12b424e561b895a12c4b0cc0870a9a0f0ab0bc0dd2c2b177414f5613829637e2b06d60d1de658461eb95e8ac1b5834745960f8062034c1b08437271e2122b06cee902de12b424d83d51dd1582e348849cac13004c05256078d2257aab02d5f51d9d106e25784ad0836173476793791c99580e36284baac03140c9ac553f86220cb2a52c4af095a57ba68bc4af095a12c41c0838309aa004c1e14d1386220caa682c03b2a7e0dc2677c5dd0c2d337605b94a481373ba4745809b2bfe3734afa8ecf086a3bdc553c4ad033a1aec24e4a09833a126a04dccdd1dd23a2c04d8ebd07aa12bcb008cee813712b42578d131a2a12c46828a09073a0e846778aa71a2e163c1f083e31de6368442480350f621cb4afe8703013651160eb9444954f16ac25784b11a0a12b4689839d19de0f841f18aa71de6368401a95e104aa024c6fc8b21033a4e049e34cdd895e3a2cb01835119ba4fa468a56039dba57fc6e64edd826e3b729c7d38f01f5580625684b126ea57a46d083cd1de557fe21d84371dee57cc76755fd8e06503cafdd42b0b6d205633d881529e157e61a88284abef1c141a55491a9221a62afac4af095a57c2af9c5db277d57c606f842cabdf0d9c9bc55ed8d7a57ae0ce849ca7ab01049ea4d859b264ff46c2414b8a02052aaf4c4ad096215041dd55e7895a1af424c55e580b60e0aaf1c6f90d3d578629b958589ea5612a31c06528c5577e25285f3096e57769ec864aabb71c3c334466b8e1619aa9bfc0d10b9a0ab407f937f05215766a8f850eabaf014c10755d584aa20ba7abc24f1ead574eae982ab055a3c42ae9cf15056a3ca22e8c5d10baa0c32ae8c29f2b9f137412555cd86224ecaae5c681090d572612484d526cd571e2a683c0ab6f56dc29955678a6e0f2cab355c587d60e9aae1c07307960272ae0c13d02560742adfc49902c21282adec499094256ee0b0848eaac71a44ab15567874e559c2b555b98d2215a4adbc5ab081d56d6188829eab67126424d8327053d0e9e0398537074d4ebe29c8253275d56c6163821caa0b142ca8243a787960e9aad7c2c7053956b639f80feaa4318dca9055ab899a132c1f983852b53004c1df55a7807607fa97fc0730a6e0f2c97f83a6ab4b00cc0168f04ab47176c23a93c4ab43006c054559f8cba4e42a5ec1d52979566606b9598ab3b067cacdc6bb094156662ea8422ab2f1adcacac4ff0c2d564e32e8612908f1e8c423555587ba55523bfc2910efe1d32ac8c4cd1d0d563e1f98406ab1b1d74107558b8a7215aaac4c0130151561e006801b014d56161b8933d0ad5560e26784dd0b0956063228604aaff09540fd557d83f255ee924856aaaf320843958d58aaef1da43958e04aaeb176c287556180124bca6a9c2472ac2091215ecd53057955ce2838218aae31c64299556f89fe183c26e857caadb13fc35b860eaac705bc25054a18cc63a9632280c49d0f13743084e718d72185a6b7d4a10a65354eab18d531d0e3a94aa3838d1add3566038809c9aa739c46ac95471aa53566ab1838b2a8e3562738d563071e0e44738556b8a721d3aab4c4d5077d559e1f595658b561022ab1c343068a146c032821eaac31354009821eaabb004c05354bba97605e2aacc0730eb21cac04f555787e615b2aaac47526b9554e225954f80b60e1aaa6c073013d55262ed860ea9df03a42f382a0a8070f8c0534dd786820d146eb4e2585d62af2711c345067e09ea3bec5cd01a21df41778e1781fe500c3024e0d8bba0a6a704d4af013d3816038809e8e531ca43aa4e0383364b6a6ebc07b048936b601b8d8181fe4c4c0fe4c5d87c602aa61cc44b276d1e1e30288170ead0af63c38dd72aa60d0c1a282bd18720d0462e87871bae2f3411d8e03048e09142a1807b1c4609546c04787a98a53bc7028e0d057a38947048dad0f0e00e421d8e170b9a1df6147877d0e7a03faa77c341068652de14d82991c3f133c00692f29c2f55241568e049c1338941a08343067e53bcaab8e05054e3824aaa83049a8f1734302478786820d0c06780d10532381215ece17057a0b8caa68dd72ab2553c09f84671c3e351c118838f16ce189408695290f0e112215fcb6505d631da15ece092a9a375c15e822f1c3d0af6704834306825574a778e05057e0af4a5b8e16aabf176c9e254b7867e553c5af9559026a119c70f8d4716ce2dac0ee8707071e52dc224555daa9e3824aa68dd7039606f40a08e1f045e2dac19f8b5f0e0e0d145a88067149a1e94977952aaa9b55640e581bd2aba502c28192f3008205040e581bd2a99557670695590dbe1bb4aae8e1f0cc204fc1c88d46aabb5564aadc6df0dda198aaacd54f06860cfc06283051c120bb41778b5eaaaf) (ReplayFast.packedGroup 6 0x38cc151932b1c893ace11881fc81ff3b3c284850b1c3203fc1c8813f1a9139c609b8ef69cd3584c7194e159c26381e02c95b081ff142428580ff1c3136be0cd849a8a4b39149fe8e0681ff03fc29280ed278d1d5e25784b11c2a4ff474d45258a16142471e8e68897b08bc0fe40ff9cd252942848edd1d3604d46d78eb31ce2034c2858e0b097a03fc988873d0eae20e47618e290a4a07f4aa58e329d8712f426295809d6710dc7674e7180723b3a734ce69039a1bac16e85090a16141c9e38edd2782384a734c50b0a1204d46a48e4f87223b3a6a4c4af096235749fe8d489c7b3bdc06e85d126523612705c4af0962396c9fe8e0a9b0b12bc2588d8487cf0f9c35e849e9c6f08941188d489c6712bc25894d29c3b171413f4deb89fe39c26e8c2c7053536c625883e3080d345e1c58e80984b14dc3a7482383d213acab54787853a0c822e8c7872c22026c41185d10f0e026c6128de31a2e37ca612c09b184a1e1c6d895f51ba237ac70e8d171d8d38762e5940b1a2e3b926f5d5f51cfa172c5538e929ba357d4275961b095a12c46e88e2f1d9e39f40f482530a720d84727881d07aa126434895650ad13746b0d8dd11a2e38ca6e8c35b2bea13ac0f485391a2e3b1ca058ee5086a21243d3874f0a16142470c4db1ac3638dc04d95f51b62502c7774db18a7207a42758e8506b6387476584350b964f9c4244d1787160e4468b81351ab9309604d8c250f0d17463c3809b1bd61744612cdd11a2e3aac1c78d75026a3b822e8c09b0ba2208e6dc873b9dd20e2c6de45d19b6214e43c3961b1bd638f4019809b09e212b425885d12c1a0ef41dd801309aa4dec6128e692afe1cec117822510464cc2734c53909621d5440f95650ad530961e6803309e2079473a8ecf1cfa0d7472787512afe1cec1178c249c9f14e4981874f275e17542e583071c86585c749482380e22074981823d04ba4d9c6a481331c1517461e28db10a721e1cb0d8deb1c7a00cc04d84f10ba23814396872b10461d64727856a8ba31e1c6f58db1078a14e4b0d8e3d013613c425885d11cca15aa727c52f2afd174629c8071006613c40f2881d1042208c981872b0eb64ebc11e8d592afe1cec0a880b303a608bc61280cb06b61cbc1c585250f1a57d468b8e9b0ba21d3a6d8c7872c3636c4b0d8e4f1c6e0f54256849a9ccb16ac2064e4fac36067471b4e3d84aa093c71e4debac221e1a6e4c1d329bd1e1e7348dc91dee57a47278efb2c261e1c1e5853700e60d7cb02809b09d637ac759957f045e0894761813502663992761c73b03ca13acafa84af095a12c46b28d791a92172c9fe8d5d033a142424e86910e2d3ace77b96131d663514b0995ff1bc53ace09a8df29cd337245538ef69bd712b43ac87550e56581a612cd570266395a3c3d6051df637ac553809b1cd257d4759809b09d604cc76185cb01361b7425786eb095a3974331822f0c8a0ac40fd8c250f0d584ea068ef6ac0f207c04f856f02de582aaffc3910135083e285804d0456083a39dc4f10e753bee77d8d7501360e4474755a7878a101aa8bc4f103f53bee01f8eb7002a3b4e0ce81089d6f00fc0374e4fabd2372477b95172bea58140ce8aa71da63bec2e5809b1d1e569ca068dfd049e38f475b84350f5a205c77d95ff06a2587c19586910622181c1558e4eabff39ac04d86dd0dd63bec331864505620312a8bcef71b92026cb0284eb04aa5034afa809b095a378c6f7819d093a1a4435d8e011d6e57fc21a85cb2a2d58160198035004e4be46f155e99dee57a46e455ff8c8a37ccaf6c1371bbd57a625695ecab4f13c427784ed1bc6502c74955518a86092a75bc6dd0dd6554475b54d38a1614246eccdd927fa379a75bd3e31d6d39a67348e78a8eb0774383834d26b645ea75bce811d6e3b9476384352c453bde77b8db926eb0e2c04d4df9895a1af46fc4ef79b7a36e404d8ee99dba0e446a04daf895e12c428585091b5e4ff46de4ed9816a51d2767c4af0962142c2848ebd9c224ff473a4e19895e12c470c93fd1d3d38a625784b11c524ff47574e1d895e12c428585091c3a4ff47514dc9813637247428ed9026a0e446b64e8b8a8615fa734c3911ac13936132821e9c77037414f4dcd89fa569a1edc3db2bd1368670294d3107534e625684b126e91f8e3a1880d09691f1e25784ad085a4efc00a84d726f5106e9ec864e8137026c7744001878e14dc3f187e50f8e1eb41d480011075052e266824a81f7016c9bd409b9d1612b404d849d01f657fc0ce8dcc81f712b404d849d02de3a2cb0383e31b4200d471d8ebd02960f1c257883b0f621cfc0ce8dcd2c1e03ec76780cf0859026e745960707c6368401a8e3b1d7a01cc0a584f5078e14dc04d8d3909461a4435d8ef72c0a20ec3d387ad0f564c1440b881f07520e9c2b385ab0b1e57e4734841b1d9e172c23686010c3e190c983441b9d1658140a584f5013612bc256836726f257d420d8e4d1b9a0ab43035605887610d4b028dccac0f12b424d849902963a2c71d8ebd078e06741948dcd2bfe579e67993e919a13bce32e93e29dbb12bc25895e48297052c6d08ef31dd20f9caf3414b9de6052c77486b7095a37e61f0849882973bcc77b8ee92c42052cb098edd1cd1052eafa8ecf1d1610d471d8ebd029637e427d80332c0e588e1e48370ac0f13ecafa8ecf0b96)))) (q (q (ReplayFast.packedGroup 6 0x18410e564ba2123cac1c89114a27349447bb83912445414e8999053055a43ea7ebc0792c9533e68938fd7079244e267accf50aba33e2b35c6ff083559a624886beaccf05ac1905123a2464532b32c06526cd0b3603082ccacc7183419a5661aba63ceab2fc34d108e193ab2ecc7f28ea3282b2dc5f52bba12eab2cc6212bbd3e267d08f891efd3e467c88fab07163e1ab2bc16b02c20ccab2ac06308a60e1ab29c313053d594637a85f50c95593e32e8504ac130024b04563fac7e2fbc1728c02ac9b4124869c2ad21a5592e0c380a4ac934cf441d42cd859a0872b23cf3b071a44cab22cf3322420e3489547bf8f7e12eab21c02b1e59590618b824aac7f0ba41798be4ac7b067c055563b871e0e4493056398c8a4b3ab1bc67b278558d65eb8c1f0bea3072b19c01b014958c6a8f84328837106c25d51378c42193a891d123078e44daad5c3d52b554f669ec84baa23b20fc4154fcf9f9e44741e58fca9f9f0f341e38fceac5f01ec054562d8bfe17e461b562ba50e4acc1e49046ac53038414e562787ea4d92b12c05b070957860098248aafb13dcabe55d9abe657623bec2b30ef94b7e12992dea4ff151493f4e4580723912aefc6f52bbd551e1e395e090c3551c430532b81ca4caa774c1db1dd13b1e27e8ec69d6713c4759557f806655fa71ec0371c79381e27f8e06ac4700d4b11466b868219aaaeac1e52ba952ae05b94aaac43076c9e744b7894a12da9afc33d26bd58161299604aa0b08aca8255a580765692a8cc4932a3158460ea946ca8bb1244a2e484986b621223bcc1e90ef120be0f2882eac1b03b4b0952e9895a4ba2b03c32d066a057c190560580e214e411e55f588ea0f02af4c0471da5569e06c8108897b13bc01d84bca9db18dca7642c38c420b0aac0c4bb29ea0fc2ab5c3e3003600340ca80a6aacb058424554df855e0acc79d54d380c60e0aa52c1c103720682a42c54507854ff62498430a7cf144c1c253cd80be07429dfd3bf05560aa485553bfa0f20ad48fb5379a6f2484c15a9080a6f30aac15490cca3130e441c69188a6634ef496e821ca657071c0e29329a94e0a7a98ac1ef06c6146c0574efb882642da777c5a109cd3ba6059871b281d3b862ae86f70b693b5605a858f07e13b3e1ea8ecb810a11f41e04ec780765212761c07b04953aae36d86e30d7d385638486609bb3163cafe4d81a5d605026a4c1530ef534e642794bf09691ee60eb81788eff076c9b8477b83ae05ea372c6ff205503ee15a82ad1bb9013e0278d1701f50a3e37281c71d7a0c8206dc2fd0289013e6ec804f1d1e57a46ec804f1d1e13fc6a48de309e257cc73e8eab051e034c35c80db0ef60abc1548e571c8619742ee86108ef700dc98a81fc81b712b40b7849d1d09013e6ec8d491bc613c40f295f31cfa3aac70a80fb06ba03fc3dc828f01a600dc06d81fb0ea21dfc717877b1b1e34e473c8075009d1dee6ec80ff01f60d7470a8eab1a92378c27887b9051e1dfc71780372be639f406d81fb0ea2034c0f28071009f1c540278d570ef636023bfc0372be639f406d81fb0ea20794b0d8e790a6e1d3c2e485d51c860c4414d82c71cae0abc59b40db81a6079412a82511b1e38bc03d826501b6091429a83070622390c2ea82a90efd1ee677b81350f713af60cc93cc9a9337646a480fa9d5753146ec8eab1bc6395c118813f1aad3aae1178de29cd317544114e4f89fe150c7034e3d855e07f2719c6ff2a45387e01e8e1980b201ba70ac0fb0716384215fc2bf18c5384e18883329b0b0d44182477b855e3a0409f8e56851f03ec6c2828f0ef60abc7098e570f7204fc7404e13abe610dc7638ecb2b3e397a3bdc0fb0ef6382e1c587b88ef703ec1c58d85006e13c4740813f1cae08bc0fe877b0c764f8a3bdc7530e3213c407f84b11cca14ca147cd8509e2079407d835d01fe12bc25684b11bb2384474982b5087239f41b39379085a4efc72180cf0036005426b85c909ba0f0c73c838f1aae4f0415c9367051e1dec26482650a7638ba6ecc38b01f536166c28dd91c16378c21d8e009c1703b425784ad1c2610ec7058ed49c2712bc2568e7d1c1710b470f93be9bb3361407d95f3071639f26c2c0fb086e10e46f18e931a93552c3dcc38f1aad1d5e3dc87588a4b12bc2588dd881f7149407d83911a91149625784b11d7903ee76e85251bce384c02c80fb09ae135425784ad0962103420385ab078a17140378eab00160034013803d007e0f0c2198d851dee39d474b875704aa10dcaf04e078d7215fa39dc19929ad149607d84cb289503ee07d8e330a4a529470a87571c161cec6f396132a9638a415986451cea172c06984ef007210dc70b473b9c66149407d8e130e76381c71e473b81f639d471985251c2a382c11784f1007607f43ac87af007613c425895a71c661494a52875706e210dc39d81351c31391621b96229c6703ec7098059039a1bac1438e3305ba0872719c13f1c3103fe283850b0a12393c6a480fb01fe3bdc71985251cd204cc7054e338a0e142c2848e4f1a9203ec07f8e151c8a382a70ac0fb1c2903fe28585091c9e352407f85071c26381c719944b2a96133c71482b3055a382c76185249c0f0aa415785251c0e382a734c0ff05460a947344ec39c260b1c14e80152b61149625784b10a49391607f85090a161744b098ef71b0a) (ReplayFast.packedGroup 6 0xbac17b8cc49e8f3d1cbb082310446466a9e4c51504311de629d93c90ef146be29b8539235d451e87482531f9143be78090ef228e5ceab9ccf5504523cf277fcf0d04523bfa8dbcba1170e0bb45ba4f4ba36e3ea41148f4aa36f08cc113919e9e735ce488b91b71e715ce6b9c91b704423d2ab9ccf77044645ca8dbc22d044e438a806d117201a093c8db50ef84aa43ba7a2cfa11e8a0894799514784a65d8a780d1471e0143be111973884af095c87782531fa1472e5c39475173d451e12982551e4d40e68e59039049e451abaed75d233e45441118fa8aebb5d7479c82251e955d76118975caed70f842c0483390665152673cf0307224002659cce705de32cabb4cb9116f20bb45de4f079e0e0e2c786529b87220e3494d572197f651d460c483390665c82bb3cb3d28ea2d227a3cf471e6a08947d3539f80a64e7abb2ceff044a3c32bb1cfd504563f0abb0d14b0456437aba2d06504465d12bafd0f50876412abaed0e304564542badd087212e10d4846575985ee0bbc5f24f25aeb23cfc79b8f2504523caa79fcf3f045e08847a44f3f9e7e3dd2bacd7590466089c11690e0aeb35d5c86a822b22295d5e118822322e15d5627a84ef22a15d4e27884f709fa4a0aba8c51526cd5d3e28a826d26cd3cfe1128f3ea4835d3c21d843724815d3e912843924355d3602981e700ea4e7a7bed17304a2455a78ecf7d1e323c7421a8f229efb3df421d84371f393df67c384391ef95d2e21b9140ae933d541128f3cae8f172c3035745a0ca08ac8a993f320b5447e88f9051087244a2ba1c1d70ef55d06234973f822a1192b9ed3e916795ceeb9d822b04624342b9dd0f30446456a780cf0104a23bf2b9cc2511fb5474612791d09eaf3c3c7ab8f3884af094412b5737a5d60522b85c5e72e155cd601b8f18ae673d3c1288f2aae6346ac1289108ae5f0bb4a3a55fb8e0657eab96c23b1fd95cae0a08147022a11a2423d25104aa44521a6c701108e0d32b94d51f08595c9e11d8cdcae4b4e0c29595faae4714ac2db50b7a16e10d484f47b982a61ee2b90c7050b6950aea1585b2a0430e3481054878e06521ab8fd35b28991ca61278728ae3b093c8a14795aa021e54a49565b8dfe596a9ecc6ff27b21b92b8dc38d20295c660e081c901124baa186c54507ea0eea161c2c303560c32b8ac1db2e295c5e2f99534ae2b0254a1f4847908e1932b89d3472a4108460298210ae231bd425d570f8ab61a6ab86c1dd09751a564128694ae1703a421857099ef20e349125707add21192349c8110d26191ab7bc62105da5bdab43c0532d0d5c1637c9580ad4f076cb35555d80125572996c6e30dd25a9a829c38b20a548a6914932d24895c0e928900b079a4882b80c70506991efe3df8396adff185435f56fd8792428ab7dcc7918d231ec4278c76adf3177414e56f78e02597ab39d67322895bd600d829eade7144c1c051878a16461ab78c5f32501319630f8c64addf15141df53958a563e9c94ad295071a49f299fc5dd27291bc603c807703a11bbe37886ef2dbe5aac99f56ed8012002c06156eb81ca0c4c14c56e980be0e12b73c54704915b9614494e4adc7020c0e849cd83e207cc4e69667134d5b860098384ac6f1294b1b93d6adbf151c12356dd808a4c22a94c20b2a5153d61928bf49fe70dd425d94f51fe55b6e00b8384adb30bcca3a56d785ba0b6c08d9366adab05449c556d38a7a15fab68c1ef03e60b6ab67c53d0b013bbe2d28eeead9b1bd42f9864a815b004400f80acad97182c35f48158e0a2052b64c5f901ee02547e056c7a48e48741e69006927f12741f4411d88c2117408e8384927b24f449f84e6927724e449d84e6ad8b0ab487f512f8cf6056423846c3a25e0e3489246518a5614c45a5464d8ca21b0c32656c382c210c2b60c6f909655afe08a846708c55af61779136ad7705840d056b98cea17cc34c56b781860742b5ac1d71485577637f85f92bb95ace248848c888317fc07b8440ad63188489b8289083620f40d2878305855abe2fc85f517651dee3bd84b4ad5b075c9f5569188c65a4422e56ab80fe0922b54c50f091d5a9e24781c108c91f6605b810d0fb11d2634c874902f15a962ff80c4ad4717fc867430b8cea0c2aa66d4cd0d351f661ba86250fb15a868c49180abbb5774259569f8a064a1a1e9c36907a55a7624a9466ad3750840be53eba7d612d2b4cc01b002a030ab4bc11f05c1578ea6695e2ad2b4de4829838f02fd5a2e9b7968aacc304342234815867620529dfc2ff0cc54de69bc93bf2d2a454a3bdd36f0ef505fe0bf9660ad2b0ab415a9102ad270c9414f47d98fb20fc2b48c11908615a3e1b49014ad1b0da480b568b83ae51029dfd37920b5414e9df90529f134eb47c4511b87220e3c88d568980760dc2802d237201a40041e390049b03134c2688d80ad0f14441bd5685878e20eab41c16b02c610c2b13c3d92c4d5a0608f82deacff00ec0fe558dab1a1d42b3ed04320360e2c81152999f524a0c1c69298acf700ec7c155d78a22575ab3cc783058959de958904307924a0ab3ac809096559ce85f82a92409594e0729652aba7547c21847298066356439481faa523054ca6e94fe9f473e8c93c838d252105fe0fa95d31e460aa47b3417d82fa068c0bf567181ee4fba763c2b508763b1a25cc6f9097159be1888330acdb)) (q (ReplayFast.packedGroup 6 0x99403790f9234a00fcabf872125be08bc93c85c923aa1aec09c93c122fa044c30884cd308b3b3c0e85843879a610ca3e8f5b079a0f2c8f3983d23ca0e3cc1d5843879a097413296052349610612e9604b07f152423d83c0b07b0fccbe6583b879a47bac1cc3c5081d60debe18430b06b02041fb83bc9b5b11ec6d6583388fa061424d5831879a47aac17c3f3070960b62ed982b88ea10c2bd7c62d2f5d51be0ec809328dd5c4eb899334b053133426e8616b04f033c2185825807256b2a56c4af2959608ea5382a0b0430264a5e4e178b96034c70b57df84d64d9ab58c45b0711501e06c8109024a501a0d3c3130541033601f97de818f031c0d380cca8531c0cb5847eb8976110c3f588029dab02d4a148ed4b03f12eca5f8472ae1f1bdcb87581d8996135c30b55e18432085c26a95e0a85750aca07581b8b8a160aae9c0c12f86574ab71c24500fe5b8ac0cc2f725ad605e17f862d0cd15e462c895fca9471c0ca51940eaeb711dc2155679a12a10dc9115651a4825d6aaf1d70b2a4127064e189c1004908de2968236a56f1ba4ba582dea5131b84232527983ea46ec8f882a92149496e27e84f1244148e627a84ef09f24b52847d21d247210dc84751bf8abe15946915137a512496a2bec4df09a215f2860c1f12f21406e316947e9fdb3fb48df9127049e406a41ec4f72af655fa3ecd0c124f210dc95b441b8b2e1f620d2c6ff0a620bbc1059137083620f40d29678a73f14e42b74e85a95e38126b6cd6d1d094dd60f480710e293a8e0f3939e9adb3a8caff8d6c9d473b749ba8ea2a30b10d4b1191852e8d563637c95e2a5134a4c21a9288a403034c21c84238b96108a83dd201210a10d483d5201887610dc9004783ab1a07ea161c2e90512188433a82c3107a5942161c7830f1a0b0ac0ad66501825f32c09d40f26b65c023fdc62b08b91fc63fd87f0b0230d142d386f2b01f075ca1f580d8922538abfec1692ff95f9601e97e4b0170454c04c1df02855376a6e8698b00f13fc2be5805907e5b32c01c52b0c8d600676884371d194c0625384a91cee39ec6c680d7084a4c041d257ff86060a0abfec16500495fee73f84351d8a11d476b57f983921192bfbc1c3091d5fd6340848e994705ac65157f3894e129468c46858d0a1a2427357f18eb655fabf7c4ab094a341abf6c2652cc916f62258e94875716f437940758956129c03a853b07555fae387862b0cc15fa612e827eafcf4bfc2ff8720874b12ac25383a4883b129c25485cb08395f9603e8024a83f129c25484350b9620eca0f841cafc712ac253853707455f861178e3c874b01cc1d2441f894e12a4069841eafbf037c01257dd8a6e0ea2bedc58f28895e76233979c8ef307a43bc57d980823862bebc60b0c1a3bbabeac3430c5a1bcabe9c1f70aba445aae3c0872b8d5f3603297ccafa318ac33155a1801a5682be4c00f003a02a296ed2dd043d46eebe482b5055641da7a8d1bb237a0e3c7a8511ba02a407c1c590369e6f025404b8ad08d873cdc88d86c2af9f04fcb4ac1372d295f3628d83849e6f3cdc796838b1e5d5f2e3198462aa070c64a8157c9a0a20ab487c57c7a94e0a6abe2c06d02fd262ebe28a15147617e44c557c5ad4a284c2fa897cad4b17ccb5257c38bc6177c37946198c320c3abe0c6190d315efe2ec85d70de55ef60e9809302f55eee2818616af731a0c19057b783b25192bdac6f90bfe19d4a09d41309655ece2cb820b04c51e6e9b6879b06915ec6314862709cd50ee0ec943aaf5f0c04a3f57adab864c3c1d3543ba876032abd5c7090d7d5ea60a2803f29515e9e37e952b100a201c41f882d0c8e5e9636785b6af47182c70a57a183ee096abcfc45900c60e1abcec62b08c536861e68da0af3716440599426af330e04b7997958a2e1bcab7fc4cd09ba5bfab84d6af2f294e769ce81a0a45f5c249175797820e04141a293fb03a20574a4656ff8cfe5bfabcac0c5176217fc5e257938a562db2bc8c1ef04ed5e3e007801700dd5e369d9827690670764419578b80be0e0abc4c5912e455e1e0ec834eaf0b14ac9b057238dfa5c8a88ec52b22395e0e0898140af03518c13b5313a62603e21a6c1d906993a1e27f8e870afd5dfe2ed842aaefb451c94256db89b65b6aa37d46f01995c9626584d50afd447688e85b6a953016c037529183a6024c9484dad8a920eea546c6fd2e491f7666e94a90fba1dda027c04f0135040e3828a8d069503f627e843701a636b2001c103000603f2a22c70328895dee21b9030aef30fd42b6577186c65dc2bbbc52f0b65447688e8646aeab13f4baa569f8a025a7a759c02d1d6555fe27b957ead3b1a04b4e56818c6e5a02b32c51b2cc9589e2a29626aa331a24a8c428b86c20a2a8dbd00b20060e2c8004cb9a36e32e4bbb8cd699730bac17b8cb8aeef0bbc65655fbabf64e0abbad245222208948b653e787f24f9abb9d773045e08a486e5773a28a08848cb57718a26139abb7c25521d14a9693a903507924a9286fc229045e437abb6d175044a44628b7d16f2496089488950eb97d2082c5e54fed9fda095412990ea9fdb3fb41288fcaaec7094c12a90f2a3a345448e89042aec3016c9f3574b80b25d42960c085090205b2809c4392025451e9608437219940e681c974b20bd40e621a843b20a9095e12b9038998b451c8064cb39966) (q (ReplayFast.packedGroup 6 0xb064e986f9111a076c25d88070e6620043c6877307a2254c059941529d213cc25287cf30e20cf41ac89d70b22156c2ae85531dd252549c480cb1022098c014804d05824d543dd588b93861a4420184989387270ca0a54e993a61be4c38888d03b653a23e9c9d3111a076c1e889530df21294c38833d06ce623c40884030fa6271c4ed8ff33115270e2a889d30df20f444a998890116624444647e38fc6270ac49d67510255056a0a89d2b12302ccc46c1db0e371c6c25d54158df261c4a0a84b28f9f1f3c4e9587186ca0d9c33a98708f9f1f3cc47988d13b61bd43e983d112a60cf41b28367094a075c25d88011012204caa09870b11f0f444a985910b2e275c20189c6b11b274c0eb86f906ca0d9c4e4988d194626a40a8867530f225d2c46c9c913a60d9c4e794bf311711844e554bf83ae1be4a1a94bf09751f3e34887cf0afb17142be47cf93a6075c37c89c302de1a4400f801106ca0d9c44680a7109612ec24f880319464db43e789a8b1130d941f4884b1385621e167821cb10b09ac0e85883b1060ca4467588389c6008c19488b72d2645f2a10c36506ce054c0a88937194624826a4d4211a9162064d09521143161fe30d8810ad47042430b80f72d451a6e2ae869a912f2214a908896b0ef1bfc25943d187a209e4c3b587d905a5c8ac3bd86f081959f6b3e8a310e0628dab3ec6fd0dfe28bab01c8b72a42231a79bd14f22020a9c8894e3386ca0d9cae5498192ee22cc4c48981018a3cdc71943d187a2167cc3b43d187a2274aa7fc11508bd1f3e04a944087a32234a7f89c303b61f3c4ef86f90976200c412836706ca0f444e78ca313521a6c3f1c56512491f4e1b183670c42187c4c8952113951f3e1b3836507a2273c65189a9067212b444681db30de271ca7f89c330ee02d425583450e164ba434088bf0de605441f789db0dfe613c49243efafaa18ac4c889cb021a1f8a1e8c88d03b661bc4e394ff138602d41ce967d0aa20fbc1e8809712490fbe3e787d30fae201cb0183eeacfb53fc4e1801f00220d9449280a911e24fe467c81f712e953fec3b89d306ca59f4446986f138e53fc1f4808b30f7076c25a9765900e1ccca5c54ff83b615442bc892513be1be49b88803104a5d9445f94e729fe273ab3ec3e12cf95d960ed86f90976200c9b6836506ce5ef49489849029a273c336848eacfb61bc4e3888d13a6076c05a967d092e277c9b888070e66032c446806d11e159f645f888d003e004449280a501262494446801900220d8c478806f27f259f4361806d1e020994bb2587981ee17fc3a4587791e2223403689d730de271c05a8c8113a561d600c801100dd61ce24994e6b0df16a4c375871935219cca00cca3139d32060ed94008fb70dd43ed8c80b0df0d8c1b280c1080161ae1b3986aa5774aec21b90c4b0db0d8c1b2859d080161ae95a9275086a4b229add52d26b65e1aa73c16129cd49761c7925cb0d352e4a278cdca5cb03049725867933254845055865ac2a4d1c072930cae9f0bfc316834305ba0b6c0e6811b2e9e1bcac31c15103ae1bfc9eb88051002200c41f878d26da4d540bc82a5055a40aaa64c301299161868028b3e9f9f077ca8d4cf99f9e33e2b5dc1df2d75617e27f8580b0bb44a491282af2149616e379847f306d61668499221086e48f2c2bd65706364e32c2ac2df30a7145c31b954eb0a30bf49ef41a58c420692c27c1510132603ac26d3250341612e381852b0f7d43ae8758b42b093075ca0b5847810a0f0abb0c5170c56553aa70cb9917462d84a708ac4872b0da41ca51bb8b3a5d827add1bb1eb5611629e853f0de55ade37896b6b08713fc2ed8616b077430c82b82ab20f960c63848668b057448489d843720ad609e3848616b02f176c218575580fe02042a757538dd21b6c3345127aea65d5489384eb22495ca6305860d09cd5bee8a28645229158e6b1c92caad2f1c44c0b557783be5e5c0a2551d8d765eeaa6ac849006a535204ec073013950e652882ed149d118608a862b08ce1182a14c7f92df547b61778c5ea3cf4e0c40287bd2a3912de0ed84b6a34b18dcb4b4f5ba4f244a2407c4752e151eeeabb93ae8f6f078cbc146118a5650a22b4d51f08ea5ca4c15844f09ba6112202c3cd080a47aa23ec3f329a510161e683cb23ce101404080851c46390c23e94391eb511f61e6983b0c220f341e591e7078a563a202d83b079a388c72191ed0796479c1e2983f08fa3d6cc188569080a18461c791e4880b60fc1f984512dde10142e386f28ad3388c721838f23ca0fccbcc85c7080911f61e28407079a0f2c8f391ed307618448af9847234a14e403882530a16079c1e2983f09d6388c72183eb07ea0fcc8f2835d00a61eec8f4984308fa1edc1bd844523d6103c2d585c70de656e48f885cb101e207c2b486910316127aadcc65308d11ede1e583cd23ce47b4c1d9847234a14e412984eb078a1edc40f95b92b7d1eee1ae84752bea13749e29077006261243dd9827000d61261bd84450855610e1e683cb23ce0fdc7118e433085611e1e28e231c8615342b695571d9e0fdc8f2838f1eb6610e8f59439827650e2308c3cd0796479c1e291ed307e388c7218611277a171c20750f9871e3d6a308d83b079a0f2c8f3983d23ca14241ae84eb1c46390c8f6984326061d441c78f5b00b251f4bec825d04d6) (ReplayFast.packedGroup 6 0x190446293e90ef5190644a83292c420a0a28fc57909c613441b183670a3e125c4eb97410c2a4f4228fc59510c61bfc201867b094e0ce41b183670a3e580c46188c72a4222dcb9783d1115e165cc49451f8a3e149e9f483d08a3f075c2ca988910064db4b6a88630806251c2ca86ff0672147c4cb859712fe58da28fc6ff06721884b1b859712f511c62ca836306ce59f42388a11145e28944318a1b2a42268c2598805100e20fc416972f07a2258c9b0890888e3103c1e2967d0d220ce42ca835908e221b451188a1094a19044fd986f12ba226c2c881db281e528cbc88801290e147c29388110cee19e438b46418c821dcc2c7895307a2257405b9451126d1906400940f113511c619c867b08e2129cb3e94e90b2a5fd436a45b588265982238d67d08e216d230ec61f0c42619a2dac67b094e0ce42ca889510c6225c31085b510222004c3b45b58b1e1644449986f10f511c60ac867b094e0ce42ca81db281e2004238861f1a7216d2238d40f1002129c2ca836306ce11c45059521133218842dac8110b1e1644a5e89f488e3503c40087f903b6129c1e28691303e11c420c88cf10d616d431088110b1e16444fc986f12b516d6a078807105a20040ed8359132220442da95fd0c3a14dc29386410e2e604ca5183d11295233ea07880d1002076c1b18367119e2644408861b08ca042c3a180b3016a25924c8c58f0b2225964cb986f1295233ea07880103b618844088591119e0f441769812919f18840ed852b27ba17e44a346d5b0fa1b52450c36306ce187c310971e8b2b22844678a310b2a27c40ed84b5100e1ccc04b949712ca61bca5c8a02919f138c26884df09b224f2437c36506ce123cadf84868b2b28c42528a1310021654b3e8a3713223e2c46788110c360d8c1b3886e919f28c4a5d88cf144e19ec4dd8673064a28ea7c5c337067a0f444b24a1394621654b3e84b2919f284cc3988ce942728c41f78a3b06ce0d9465189bb0cea0ce42ca8a37132259f4252836327ae2004408861b10df5d044eb45959462284c437835906ca0d9c2d58f8b19460fbc4dd8a3b0cea1be49ad8493119e075c9eb815110025334c3c943f0f1a524c129859511414d6e7c583ef1426138c268860f06ce0d941b18487311661aa7c5c40314064d6c1e889650b2e0cf451393eb147619cc51886f91f16284c27184d10c1e61ac252836306ce12ccba0987f10014d6e9f58a3b14624d6c45053eb9f1628c42018a0306ca15e41f4808b30f622827c5ca271f16125c46781531462075c50980c501ee4faac45c6e12e813e2e5138a3b0ce628c445081db2a6a5a945094f819f023e2c1c58fa6ad4f14c417796a685830d8c1b283670dc21b8c16058898dfe4f5a3e7c36306ce187c3e754a383b6528ac40c2f325ad56ce1b283671022550433995b292ff0d8c1b3861f0c4225fab5ec019003e004405496b7080609fa9adc6f926b53fce2cb8ff2a6c314c49b096bd134561d617b9474b0e3054c95c57f586c60d9c30f862131015dae25484a7142d265e1b18367132e54844fc489786c60d9c44b5259871e4962372c6ff06c60d9c32586e50f9f18843e7494b86c60d9c4a5952112b55d961b1836711fe5484474560386c60d9c30f86212c055c7e50b952113391a5634a8802aa530b9ca94570d83820512b3fc337067a0f444b055b39446328c4db54e98b1e16444ff986f12c14a86381858f102620249eb5027a04e0f342e292a0a97b61bc4ac54bba7d20a0aa55c15327d95256201889f012a27b2a0ad4bb2f0d500e17e834707a249bc9ef540189fa588a9aac35105054ae604994bc838f071c379497f92da54844bf52a984aa401a953c5c50509499e27e967e85b718b416d50b587a22562814d765281d4056895838b22893ba60cf94029c6712a425384249a0b05f40e9946a93bf01bc4e449db89fa34124ebd875139126a61b289a924f5273e95389cf24ce0f2c80a49cf878e273a4e9c6f9287d273e1e69028939714dc1e3856a93930d8c7c449c78046004476949c189fa07ea4d4d03b07924aa24c8c5910b1e280cc37896492eb12844254953ae3e5c32108c511042124961a3828491e3134426f976a917f0d9c446d0b524f6430c21b92b88fc7025c06347cf934a548450e477b87a2006400f83f1818605bc1f78283067e008c00c801f00220d8c0378f8908d2078c40d832502d90fbe2488e3285835fe4200428387a20a0c1e88953111a02cc16089df067a008c00c801f00220d8c1b3870b0f9e2704c47877b092e124445f89cf13a6074c0a984a70806271c25a88010fae1c8c1f8810b06ea272c257952108ca264437086e907de276c0d288f08ef70b044ef80190022008c00f87cf138215e44468e333112273c04589d30806076c4e387e3117e054c3bd47e38116223416089df07a2254c492832730d208ec4d447cf8582277c3e787e3138e61b40e189c312ea27224e1c36506ce5fd24bac2c113be0f141b486bb0936138c01184d100220674ad9897525e63d6a3f1c9d3111a076c1e8895306ca0d9c4928097292e61a4397823b0fae26a4a5594008f9f1f3c2e298888f9f0f1400f801101510b063e788bf282a270c16084930fc51f4e05981db01910b064e789d30df20f444a980230032007c008888d03b612ec40087d70582275c4e394ab0fa627024ebc9cf3116))))) (q (q (q (ReplayFast.packedGroup 6 0xc8424d829d07da4a92238d86f049a1654444894f0daa24821f6d52108d10e761e2824d08e20e744d789fb07da165437f82c109c613442be860f140e17cc3398619250115f612689af05821654271802309a200441b3861512f617e4193861c873b0e742be43ed87da126a2bec5950dfe12cc4038733113624dc04b94b888e3288c1ce89fe87db0c9c24c436d8b2a59c448d42c1925e16541b68701058228541b38365049a26cc6518a0d07da0c9c46243ed82a660821b6c2c1142a09344d9832505050b0612689b30d220d9c1b28ca3078a126427184d10d22183c4c5836c849b11c427184d10c1e19dc16085950dea0fb4126898b141e23141e2836d0d2a1f042be92868f830d942a8819f10c51a561e2867506ca186434a819f205d1a561b2857d256518661e386952d810db61e284d109be0d943e0424d87da0b0427184d108e2183c18385950046006400f84df06b213641b1836506ce17cc30c82a110d60f44126821f10da0db2435c86b2fea1bd443596b91342214c176980490db0fb41e2847109420b042ca85f309c6134430783c506ca067c2be8863ac5640bc93683cb20390dbe1e2986b10c612821b6d2af257a4a0494b920f239e46742ea80d706da0dbc288853b2e99186630c836306ce54841f682c10b2a17cc1e286f508e2008c4378893050621acb5c8a1910a620fc33c902a90c726a40cd88be8c330fb416085950be60f1427184d108e2183c26f83650c321f069579281078e1614969461987da0f14238849887db0fb433b85950582233446285f30dea19d43e097170d32068c30c47c18cee165416088cd118a21ac1e888af047622aa1f6c7c129ce0fb443189ec87db1f04a7382c10b2a220443683ed13320b0c4be486d8b2a21b416048818582138c26884710c1e0c1c2ca801f09be27942f9886b07a209344aa91cf0476249a3e0c36506ce11c43e084992b76165416089e513da21ac14180231102224e08982fd29f122063e085950582264c16189768f83165416086f50cea0ce424983ed1102147c5078999094a1f02440c4930b2a0b04431886d8cea17cc37a941290d719d40ee971690c70b042ca83ed13420b0c4c447f18b6a1fc442747c18ef627d4b3a87a11026165c440895887db165416086f50cea0ce41b183672a425dac1f6851f141e1dec4fa96751026165c29389588ef761bc2018959112a2844a07859127850fb61b183672a425dac2ca82c10dea19d427184d108e2183c19c83650be61dec50c97f51446213c20987c125464a2c40983ed29d227fc2018a2e8ef70b042ca85f306c60d9ca9082b90dea19d43bd8a1702b224ccb8b869903ba21341e8878d2916252a3bdc2c10b2a218c33a971703b6226a160c47106c60d9c4369521143a165450a82c11456218c51a42c188e219dc469836306ce21b4a908a1d095221ac2ca87cf06720b0451a8a070dfe12cc400880d10221e8c2cb89690ef60f42436c471134a19dc469886b0b2a1f3c19c886d146a129437f82c1140e12cc400880d10221e8c2cb888112d10b06238867711a60d941b395bb058211a44eb486d88e228d42388a2b02b2269433b88d310d61654c3b8801101a1e34187886d0f4622061e882ed25ad21b64b4823b128521ae1b283670cda19ecadd8a2a8cef138c26884710c1e165400c84d906ce054433b8a15146a1bfc0eb84bb10064db443583d112d221b44d2821f02f203b4832820b121d21b633b84710b2a285451a81d70dfe12ec401936d06c60d9ca90815109c61344307817901da11a445f486b8b2a11c433b8a3503ae1bfc25d880d0f461dee96b82f7121d19de2ca86f50cea11c418384e3004619dc28f898b053e25f434c82c310a6266441f864b05e6500c141467789c61344238860f0cea165437a85f30d3221343c6953310a620fc0b783070cee0cbc1a383d10ef60d9cb28828724de4f7c832864105760bd4474477b868e0f4445f84d100220d9c171813f0c9640ac78e92f324de1884ba297648cf30bdc482467782de008c00881088c3b04249e9447188e20d9c97485950c3a233446296031166577417a88a88c3b11c41f785950c3a19dc4f686ff03ae4f5c401936d2daa25da33bc61d08e20d9c97483070b2a138c01184d1003e137c26c80110cee1bfc38083d1049a258449d92f3120a08ec30a8109053e26247ad81f72ebd19de30e801f08e20fbc008836725d2029c4e1814d0b2a138c01184d10c2a042433b889f2ce2220233bd6c91312613c48d4641928e25b410588e48c3b11c44e1814d07de165450789e5112a1bfcb8a451f8b2a0d8c1b3861c88e31654238851f144624dc37f864113ce100c4fd889b2a56200440687730f465e1c1e8972712b9190637f889b03b61b5425d895d101a19e41e8451f8c82165428f86ff27d20f4414186770b2a138c01184d100220d9c194849b0c2a04249e985f91302220236ac1db096e025ca604677803e0c1c26f824d002227944ac892f0476225405488fd27f249bc97880971f8a088c7ed46418a3e190433b46798f465e1a33bca0f07a2258400f830709be09344f684e309a21364008889f06d224ec05480972e59147e23883070046006400f84030a3e0f4414180c3067e0ca44eb816d08d2078c40d451f8a3e190644f859506c60d9c0ec89d708d254844d096f70a62241228fc4030a3e) (ReplayFast.packedGroup 6 0x244c43c85910166076ca1388da87e30e3c90b43599eb6414c9bc433ba0160b161c59002841b0dbc1b1922f086a0fc206ac3030509006606a801908e20044037820d0c324d549f489a0841b004400c806f13920b1406a847109b208740538363067619747c88359041a3e347a1822527f23cba1accf831e8208949fc8f2c841b0354162801908e2136410e836707163d247cd81e7041a10d41ac8fa90b8a28421acc3671f3610d42e583651f2613e40118359078e14dc3a787a72646588c7908f0d1c063e9a19dc0d5002200640378618858b035400c801100de029c48293e905060c0c30c40d588e2029c1b384610c8e242447488ff11fa2414086862509520cec433836f06b20d941b388750fb601ac03481db11f261bcc3688df0162070c25a88051002200c3f987850e46209422484470b6a0b1406a8511082a2404651848f138623b4336890f02aa1be4aa0871f2672164c3a54647803211c426c821d0cee19e432380671392029c268801106ce197409b92f32e8919e603688948c8f0dbc0368647113e082c43d947507a119de03688848c8f0dbc1b19169071a459a30ed6a123120e3c8bb461986de0d8c7b485959ed60e2c7ba457d871a0e449154527ae663dda238c0a700320044bd7852708e2277c00c801100de15f405397af24de167c387862d060245f41a184e300464f1c3798315053d15f601180110212029c180813507e204c4bd7926f0b3e18b48be81130a4e08241b1834306de138c01180190022214414f857d245e165421a8e57310916561b79475141d15f627184d1009e19ac30b452787a249ba238d3e9145d0fc61b7836306ce489c90d838d1edd0e7631285b486df0e741b7890505e226221ced3e906dd0dd6200840c86df0f4413f83d100320044037926f06ea21d49fc836e86eb00440538283003201bc1e8926f067e007c26f836708c2078cbd793f904920dbc47f890511fa23a446d87db11f212c4c36840303860724b5e88f50b8a0da47f6436f85c63c921b6cf011ead0cde3c4875285830e448e0424d8e221c3c140417ba5de1e92056c62d05bd029e053817b049a1654193832912e226dcb6c8282814f029c0bd88cd049a22ec19294ba814f02b41268595003e00441b28367058226ac4f289ed06de223c0538ca30dfe054c24d83370126405cbbd885e866f0dbc0a980ad13da0db44f242c180320044160846913bd0b0600f84df06c60d941b39521022a119437486e1066e1034c3784010582070c12484e300461e1a19bc17b08060fbc00c801f066e0f441f8433789c6134426f84d9066e24bc49d942106d90cde2ca870127d2227cc388a22858309342ca89b7137222241ce894e82f70cdc51a817b0b2a17cc37a8337058212ac126836506ce26dcb3f97f51946288c339869910a6213441f95b32d9a165c4b0867907a10cde293859502f60dd4c3b8803104a201441f83370dfe11c42be96cc88e30d9c238859502f60dd4c3b8803104a201441f83370dfe138c268860f0afa191c93788e5046608a47a69199026a41922bec6c90d3111c62ca817b06ea61dc40687a3100a20fc19b824d06ca0d9cc40828308e2147c4c78ca3133a53dc19188b68a3f188417496cc88e31654c3b880d0f46620414184e300460d941b3847119460a7ca0144718b2a05ec1ba987710062094402883f066e1bfc34c86c90ce65b3417a890086eb0cdc2ca836730ee201441f86e506c611c44d2952106e911c6177890e866f16540bd85f306ce0d8c45283752a420cdc4d24375858205ec27184d10c1e0d8c1b38a1d08d20dd489b43378f9e5a9c48742c182f6165416085f3140e11c451a42c1815a09342ca836506ce0b0419b89ed136e59fcbfa8a350806328c37a8a2f144653a429584a70ce64c1a19bc2c1066e11c6c3780ad0b2a27cc4b48403114a28e41cec52b2f210cde2ca86ff058261bc1b2836730ee2014403883f105a0cdc1b78403073a328c450980314490e76126859513725e144a7436f815a09341b283671356328c4f343378b2a61dc40188250dfe19cc34c42c182f609342ca836506ce281c4d789ff194661dc4fd880510021fcc41f87f90582265c30f8413088e06aca0e42c18c425b3417788f882f702b4126859506ca0d9c4f2851f1366285465186f5141a129c339817b058227d43bd8a0e858305ec50a836706ca09344d98ca3141a19cc25385950dea147c5079877100220343d188110b2e25641e8988112f905ee19b833d216902b60bd82c109c613441b283670c2a0dbc056926524da10e44e3909a815b0b04c1c817b09a2138c30a836f078a0d941b3839d254610ec85680ad204d0e761e28365086a10dc85980ad0b8a218a1b7c36506ce49a494f8435255d02b60cd80ac82f709341b28367073a328c4db836f06ce0d94651824d25d222ec0eb89c3029a165437f84b310064db41b38365194622ec490809902f50dbe2ca824d06ce0d941ce8ca305820f1427184d106c6183c43789bf0dc217ccba0836e873b60e41ce82c1078a093423889b706d215f430c8327093518661e2801f00220c9c46680a7292a5a322bec2c1078a165427184d10c1e1264b788a3488e30e741e2847109320f14268801f09be00441b285850152212a238d83930da070c1b1986f078a138c011801f09be00441b2836708e21a0c12480a9064e)) (q (ReplayFast.packedGroup 6 0x1bc2b847918042220c059801d001e040c191899b014a22d43c881d30126054c033946b2f7922b601081ed03de082c17390d4914b3f0c45290e291570d44454c02104ba09ea453c02104ba387244dc021041607b40f781f121aa434417388148ae307b40f781f10ae243423c8c1ed03de3ce445081f10f22226c1138fc3114b094c868457183da07c487482270ae122860f681ef03e23ce412888a1044608b47be48a183de07c47a782211e79227eb9d97491e4d226e0f681f11989225e7ef82252015071e0e281c6912b075c4e94893807a3ba2447c6212d4d222e388974e91130774c09486d816a5eda377c86d1e7d19de13486ee82c7058c33b488580762702440c5172d61178e2f1975a834f03940d3487b8d025aca3dbc2fd0f6d21e627897e090eb189cbd1487380f6540a145c01104ba00849fd41eb83d60a2a377c5470ddd21be2ed95d890db08b4bab486783aa5432428d3e912452056010896f0476245a3e7d3e91115157e04b855f27251dbe3d0834885ff00d470242db83e607bc17f82da8dcb07cc0f79850836b097499d402180421dbc3e789fd102a274444e80b51272240c25581f303de0d444288329064a232c4c289b5012605440e983390dca06d44cf810b05b121463e7881513a20d44010876f13fa227405a8939120609e4516858f03e607bc519948911960c8c9ef89b5130a1b944cf481580421dbc3e789fd002e07b40f7800f113a240c05a81d9102a022c064873300de1e7c79282e30691205642887cf03de240c40a801703da07c4007806f21dd21463e781ef124a240c2e2801703da003c037975c902b24e43e7c7cf10e6076c40a93cf11dd1f3e43387cf03e607b40f7978f1e4a0b8ca3a89731116214409b865d2f8921463e781ed03de5e3c79282e328ea222c0ed80210ede271442889d50e06503c2c79477100e1864a21486baee65dd2433c7cf03e607bc43388ef121651d417182ed27be239a433c7cf00421dbc0f681ef2f1e3c941719475111627144ec885b83b61bfca3c484d8a5a16da40ac8d7004209e44398907109a2052429c1152f3921460f781f10042167c13b81c90376248c2e288ef03da0074007978f2eba050c9a190ee8f9f1f3c010484d86523224453481591ae536448647cf84f21f3a3f8d05d054a44123e7c76f08191f06bdc832a8f4b45cc9288225222d1e668b6822524891e460f681f106d91e260ec97008ef7072413b476f818216a486047238c4a1fc2010c95f0e4600849e789508e4700844a881dd12bd00860f981ef004261444a4402186a22374010894d12222514372c28903e607b417381f721ed1a76233869c8d371bdc34d4021864a259c4a28323115a139401084d3001e255c30b810901ee17fc1a881f3210a07bc83693df12920aec84b410382d6040a34fc70128751a7631594eb022a078c18197a926d51a5634f86c10d3919e60eb971082f705eca96467785260c8212cc1590cf60c3c12c876f0f21191e22594628c8300e427c877c8c3308ac11890dc84fb099413e45b58ca6196437945938336138e03e8be089bf16ec2e097be89b3614ca3f44d1886e48ea259c59f256d11c637486db0cc11126314851c86971beca48834a87df1c1ca1d43d190e201b4453436f8a223a8a1b3c90d00da228a1b2c68d065d0d8e060830304f50a0e20184a0841b075c0ea81d31535040e0f981f10d1a0c82053c48f09121a0425040238022072405d80bf029203340a24019975a51d45c54011803200444c44019802200641b780a727d20f44141926f06065ebc47286410a5e45c200fd111248e09448d8401193ae0fbc1e88103100e20b4224801906c6004450a885b12b1004627184d106c6185c26f80190b5611242bf83ef003e0f44124836500224bcc1b7802306ce594409a8109033208347f643ef820620343d1801906de57da1b2c103101a1e8c00c836f014e0c0cafb828286c7040c40687a309a2004422492f3003216ac1b780a70046007c26f836706ca05bca2b810907a20a0c124830306c603dcb28904f211a41bc70382512cf10d8e05384e300460064081880d0f460d94a2b82832d2645f419288050f0a0d9c230836f141626ccb7289988207029c1b38461003216ac01184d109be0044081816f09660d8c2c0857f07de28645118109141e03dc4788efa86c7275c053836708c2040c2598a1908e205bc268801108924bcc00c80230212136450780f706c6157c4f683ef14463bec20983e320aa09547dc436386de029c1b18367212a42a485d90a30cba0e2c21a9146896712cc00c44d9803228d4259c70327ad11c6081816f089200642d584e30046134426f80110d221574a80857f2d46283a081c44908e200642ae84d109be16ac1b2857f06de12cc26c94e902051366268801108924bcc00c836f014e0a0c18197d3120912ce00c84710dee12ca238c365003228d4a0788a486cb0dbc2388365115e0f44a3a88cc86cb11c41b783652d3a0ca41419475064e029c2718023053e45f41b384612ed60064a7489611432288c4db89a107a2189440a4471889200641b7836508e20a0c382947506961e643c688cd2d3a0c9c5119515136d11c6224801f09be0974124836f014e18ec27180230606620c19483252d2622ec11d82892345112627184d109be136449d80190b561034c3780190e06) (q (ReplayFast.packedGroup 6 0xeec1e688491cba278c2b1cc250f4d143604d8525095a12bc07d8e3f2bde397c6b6850d2c2614047358e570ac605bc0cf960f1b15158e07f8525095a12bc07d8e3f2bde397c1478e6f0b960d846b6849f078a4c8c3d388231c2638aa286c525051e39bc6b684ad1bbe0ad4af58db4851f149407d8e3f1ada073425786eb0962177404d804f04120b7c14e80150d7633bc26583890eea395a07dc28f01f6026c29282ad1cde0aa46ef8503289614946a884e58722395a07dc28f01da0a1c6b6850d01f6567c272450da7020a3ca6282ad1af2026c15683911d250a3e77b8d6d154e1494b06828f0a1a39ba147c5d11ada2a9c1438563051e170a1f3cd6d095a0f9a147cd6d033a0d44147832a8ac758342b185258a4a584c159809b10ca3a4c9c083911af121962929613054a140c04d885125e6010472183911a9d21466b685dd2a391496432887710d221f442881350a49214643b885090fb21dc4348865056238a442881351af20e347494877809e219617186eb039a082416f88651ada21a435d95f3095a127477b816f033e0abc1528d7f1bde377401885dd2b2a0a6c6fe83111bc6376c21b887184a63682434c8691c020acc6d54869855e0ac46ea486585c61bac36e88650cc64f8c4288865954e35b2428cee5056237ca015c02b007200bc6a0402b9b7200ac6ab482784a24e7a40ac38b1aad14962928d45071a378a3e7d61703411e4673c961b1c5d1e3ec1293228eeb0e2c72d46e59dba3a7a308c58f0e06209c62145fd816a163c2ae93928b87369c1558d868ac737ccaf68daa8aaf00f4ac4806e8a1b0aac6ef44e59c920aa46f940fb81f637546d582ab1b6503ee07d8e5105523802270c4dd099e1602219c4331cf9134e004958888bb16a425883452ba50f4631296608757170c1d543a1a08e093c8e943678aea15ec466430b83264c2208cc45d0232117a16dd34f1945097e13086cb291507b6049950683d7044c17041ab9f92403c1558ffa83470ad483a41558d0259a205bd0e704a6441200bc25322a9003e05b800f11ae005c0f681f10b8a100c47997c91fda0da447d410385d21842079c7030b6d03be0598c80816f5fa40104017816e055400b80ef020603cc9f488bc81e7076c01080f30346024ca4b8733100e1e7ca80944d13ba269c34189cc81e703cc428410382060082077c0b702aa005c01080ef020724e44da88cb0126040c0e9949714421cc40a9936d2f7903be00b8021016e02cc0aa81db01de22e419288d10efe201c39983d1019503be0ed802101de068c04994970e621ccc9b688072a0206ac4d69869102a22840be41ab82060c9451441a3923e040c49a40ef83b6129401080b3067a054c079891f125221a419285971282245ca8086f9255a19ccb8294f7100218bc9f68537102217f407740f383b600840498d49292d02de0aa801700420cf4438889110ca227444381d7095602dc2cb81031132054c43b87cf064a228c43e95010df24ab4339970529ee200431793ed0ac6155c40880ef8bde1e441d080f301de1434751415582aa005c01088711122227443b81d702a208ec66e87770eea20243c7948b0d8212ea0aac017004205544fe8939119608ec0e9809319ba513ca4b4155802e23dc0aa800f11ad05560ed8021047661a466e80930eee1cd41e89384802f008445483230652005c4518941137a2814519823b03b633743bb873506ce4e1200bc8a9064600840d1801713fa24e44da8985047633743ba878f06160a24372899e802f0c8c00b800f11d5005e37c81db004202cc00b84db0cea0b6c494897904760e1426989f709765ed44028801100e1fcc3b9878d0e66098412f830f0616032406586cf035605640aa8029009a07ac22344d383e607bc8d289950586214c50042db8cea1be42528021067a07cc0f78597120a1ddc4098cdd04760b6c49891a5123a5ecc46b42db89ca134c27084db0c3e189449e82db1239241637c8903901254aa0d1c0211122227443b88870df219d411d8cdd0eee1dd4404878f2916068c25d48f7801e23da480c063279923fe04a939891fb024c5b748f99166068247ac8cf034123c6043854d049123be201828491db0f94b1740bf817e0092474c1db2e2d18be0a981d7303d117622e94ed0c5e0a72473c31b065d20863f3882091cb5c4cbe696808db71ba436d866291bf144cbca4011802255da46ec0112e51033600880cc91b70044bf2468580221a12469c0112ff9233e00894b4919b0044bd848c780225e5a462c011285d230e00897d6917f0044b9b48bb80225c6245bc0111ddd22d6008948c8b4700442d148b38022533a42ec01110b922c600893e0915f00449be48ad80224d22057c011015d22ae00892ec914f004497545878022161a012c0110049139e00884e6914303dc4d8479183e607b40f782b521a515c61e583cd22f1003e010825d04f615c4007891705ce1e4427281f309a607bc1a888ad22ba0a24155891f22ea0c9430b489b8bfe1a62441d093044a413a3c8c021041615c600781f303de247445593de803b0d4413d400f804209740f981ed003a07bc0f8800f114e22ac9ef827b0ae2082c3c888830646029444d887d1162024c7e18fdb04a23fa244dc1f71159220e4b781f711351e4600b800f060e226c03788a08ae3008400b800f12d607dc3c8898d0476) (ReplayFast.packedGroup 6 0x1baa492c139024e0742491c12902760742490c8cf03a1247e0a9867329b9247605786be9237229c9a24917ac7e2f345e882ed01891fbe2cb87ee8dbf2ce45a08b4508362cd204ec0330139199637686df0cc90476315811c9227021404085628e4f35649ba87269223139414e490f890a2432479c8f3121e408c12791c2921f094412a8fee921b15241e144838906071a468c8d114c1242e5b38b6316b62dac3ed8a4c92131a1424649078d0205b2482cbd117ba61d459b490186061c4433248fbb0760ad4154920891f30cac286833491ef0aa415791da91e73f34898825321d923ae8788fd304a6453246fd1dd01a24242262c4c50bd614ca22dc45b2995235e31d96a5259123465ee888f1799232e0dd9446918f0d0c08981d091830edc34497f7080122f61889346917313f4b4448b3851609da457c26511e10186030805d03a122a607485e72b5d228e0c081d0914342dc864489d8106074244cc62d277d1fd633a87f48baf02d42c79426877b0efc1de854909150eae27f95953052175c2ec83ab0afd224e63e832518d507e627b81f891232dec5ad80c505da2d7a015c02b1201221e01588de90fb00ac47c43ab80560eaa26fc02b09bd16d601585b490ef00acbe3486980565ada433c02b30992196015984490c300acc2d4851805660da40ac02b1f9d004601580108f8f00aca03479b805657023c8c02b2dc51dd601598228ad300ac2b4475f80566042379c02b26511bc601588c68dd700ac37846e580565f0a36ec02b2f7d1af601597988cd700ac96e463d805650da2e8c02b2fa9170e01595a68ac700ac992452580564cc2286c02b0cd5139601594a6896300aca8d44af8056547a256c02b1165128e01593aa84eb00ac13a446d80564c7a219c02b27790f9e015886087b700ac45743bb80564d4a1c4c02b2615036601580d8852300ac37941d1805607420eac1d50f36219a13ec1df294a0512108c02b2f8658c20a1c6bd037d03ee01589010709026e0198031209d013e03d8892805709f410884b1095e00acaf2804f01f61b743758ef7013600e41c583890286364c74b93e3027e198caf98e9b086e034cad683ba84fb084409a802a842312c4257802b2bca3a7c68b809a83cf1774ada41bf87c2160a0a1cd6d096203fe1ea8406809f00ac740804f1d2604fc72b80fb0dba1baca50809a809f013c1c48d8e809f3a0407f85d10062013a07fc07300e21e42027d5f31cfa034c0158edd1cea013c029813f1cae026c11481e706c21c5438f87510ebe21e41088de305762144721402b81fe00ac17193c701da17441c48d3c81ff03fc07681bf0522050a0dfcd6d07c603fc0768143abfe17446c740ff80560b8c9e3402b805603fc6f1802b01fe57fc6a240ff84fa57fc0a180ff1ce20e2413e81bf07b6363c74783c5005a03ec39082550eb21cf439583e702de027c00280f887cf0f146b684ad2c1603ec3908755103e13dc413945b1c5e14dcb0d8e7887b735b4256849909360ca41ed8d8f04aa3a3a1edc0fb06df2f44a3a8bdc84fb355c1f383891a7a03fc07d836f07b61ec43ad872124ce37346ba824f1a9a0d4404d8e370b8a09f21f3c14301fe04dc6a043db9ada50044248d6107b635d21c4cdb11ad90dbe21d84371af257cc6b242919ada12b46d741439ad2026c1c88e808203175414840ff9aa2139404d402bac1a4f1cb0681bf0202050c01580ff1d1d050e779814281ff026c2758201020203fcb0984af095a12c46c78e9304064be426584cd099e0024005800d078639e40398537086612c425783891cea0d8406985cb06de38449b3825d04ca4b7c71741018402584c04d95ff1a7a04041f38d60820313bc01c80fb1ada12b423680d3086e0eec3d8873f020205bc24e86910d7646146bc446d9aca1f1c1c58d5c87cf4be46b684ad0962002c1ea83bc839b51d463b41bf9bf235b20a1d60d039a06fc0a1428f89ae185207dc0fb04060a3c07d84cb26f6002497c428f81f64e0404d828f1c160e4473a428f902a357207dc28f01f604dc1f3846d01360e2c6f1446d87ce03ec147809b027e0e3c25143e78a1a0f9c76e809b09460e44236450d9bce3b7404d8d450722378a1f3c3e71b7a0ad475744a387ce35e415a8d4088db0f9c74982b51b7103ee07d8d6d1c9211b46e280dd1c0617446cd446d87ce3b9415a8df287cf0a3c6b6959f01360f9c74083911ad10f9e04d828f1ada567c68b86e4877713bc722428f8a4a0eec14782031bbd0a3e2368525051e39bc04d84ed01fe12b425780fb1c7e57bc72f85cb06c235b40f282b51b6a17440ce8d8b1cae127c1f38435078a0f7473596890ac63972236c525051e39bc07d8e3f1ada11b46ef82b51b6a174406e8e031b1511b629284ad095e03ec71f95ef1cbe0a3c7378e57086a35b435e8e6b0776026c07f85cb06c24d646c588490f4e208c715831125e6002c00695d087770a3c37586dd0cc6149473780fb1c7e35b428686bd07761412211c0dd1da50eee6b686bd1cd61a44266809b09da03fc25684af2bde397c2e583612c2610e472b85c307760f1499187a7104638ac18893330036092a1ddc43901a613b407f85cb06c234dc25184ad09620eec72e8537078e4c8c3d387ab0fbe1d3c40f842313c223044f789e90ace11b431e92a08b8735b435e8e6b095a12c40cf84971b16)))) (q (q (ReplayFast.packedGroup 6 0x1e0a71fc6e10dae198271bc965052138be267857e9c574b1493a838b251938a69c684329c2f25bc46244c589da13126dcc6f91135008e0dd80228de3077c37849e9839627a22c3d6db0b0d209e27b88268c8310ec3204871806a21c2460c5e51b71164e2d088c087bb0f742c9488180c62202708c311099e1334b7a824a9c1715dc2b9800f09cd10ce10484329c0714641484e0183a650526fec4391c2d37e637e94308f77094c3dd483d84aa20f23bcc35f0ef137ce0ef939c9bdf302ca3a8bf6971b418c154915e940b003c5024b89801a18f25b9ca5116e62e343ed8b888f0f1e1c5cf4de79bce37bc1798db1174137be5c382f519ad379e5b08db118e524c62f39683268d2316b6888c48ccb24c446e86649bc70f1c91949ad81ca07423c3c9ad1745059e00d81670f0d377e3878662962f2c5c1778b009bbb3da41e68f7697032de45df8b6b177a0b0c5c04a05916228126edcddb1e120f1c7874ddb879a0f247ca48a1a7a6268493888a090a312bc4284dd58c5660c26e2c8b10521266e4cd82909b7b0bd46d88c029b730c5414d4db580c24d9a6d9c477093136c617882f7018936be34082909b5751d461746199e8a18648cb82232289369eabc934a920b24140624da19aea14326cdc5d1137a364e2728e3a9b1f2cf49f48b489b17231cb2993de8f831f0419a4d87aeb2300c1758bee9aff5994c2a4d79a22249141188f709aeb18dc2344d6f84120864219c2bd086535b626a84dd0c720eea6b4c88713a1359623d84989ac3302c9f48bf69abb459c1158f688113070404488aa8c1f13fc3074d5789fe35126a8c4312a41353e7b9924b0462444a405cd6f101535369f48cf29a93198c09f8e149a8b1b743074d4180723eb2319c6330a3934f68e4971d206934e68b39109044a488269bc229045e435a68bc2212341225e44b8fc8885310a49864ce78b3e5d2a5bdc34103a122465bd889099bb119cb794ac18086170a176cacd15820bb45614cc584a209547fb4c258996464a5f0c08312452e5e11d8b7c96df229c01280d90289152e2a58246954f488c800825323552a6e642947518e528ee2a5829094733c0c79582551eed28de12a9222944b1c3c33086ed144928d612a914494672d9c5ad8b5108362d8a518c233045a4744517cfd504a643ca494cbbf27d22e5a015c02b12520742516c9372fa21af2512c70f0cc25fac5124a2b87020e0c26595609453269c1608253129d289e63993e91909289637086bc94475f348d24a21a28a08cc79948919122031417b91ec943b403450e82532edd28767e482511fd5286e92392a92221286608a8638942b278450a8341110e285418b80fa942f1b0c4a78255134d2856123824509aa5b82509c6a70a7e1612508c96f18dd267e52a899f1499283e04196408f1f10ec3c74a0da766123a505c6ff27b654aa503c457052128162a784e6940706f40e581408d17020c1254163938a058a327c6fd0c9d1a1e19086870d1528069b7817c93ff3c2cb8d901e93f701f42a749f98aba4ab24fbc341052226761dd899c93eb1a1c19049ed8dc227b24abc9570f2127ce466866093e31ae427f89ef90ca15fa10fd3ff0cc618b410f49e18a9627824f6c54f12dd27a6070891093cf1a34b3349e5a7960c824f1d33528c5278618c824693bf1b9428749dd827a04dc0d049d988a21af24ebd0370c8a40ea4eac09315f52266388889893a71c449ff49d180560e1a4e6c01b0185272636e8615099618e24e3c061042d2716370831505c1270e219866a93830ef442546b58d521ad24dfc96f052126f6370831505b926ee02e821c9373446487b82ad209d269e4d38f07072240820a5c32525f2080c005814a936f135c28749b58ffe26ce01e863c92cf445c4b3909493630e1c7c449af8e1217424a1d2f9040600244a143458b3e097401083450e1e233414849ad958a1e545be49ab886608724d4c1d703a6295a4d3d01120320e3c7824119a69e04624d2c43b239d268e21d914e9343228421d93d2933f3d6c9f288a1055241ea4cec68709cd266ea56863309cd2666174965a91f760ec47d96c52291265e0ed88e90d92577a4cac0452c5d264e46e86da8d171a2c273499183c6170a4c7c24b12cb13544b2498d88a211a24c5c437087640ca4c4c6e5130b12bc28746b58d6a0a424c0d7cd1f1125feb7e90b092fb3ed47df83c71f6d25ee0ef81a092f3487c21d924e92ef10ec93a4973910e0e124b8c97121423c841c690a692e325c41c8838b1e3525c678c838f213125be31a863109cd25b612e8021068a090418b88a703a125ae12584dd054125a62a4829092cf0aa48f0496589ba18e24b1c6550cb60a424b0d109222a0e2c885486783be219a4afd14522420e2c895495d9e6645141c8912092b73d6c0bf839126f1256618b832a92af0c5c0e849558d4e1acc148465f8cae197c148495388a20a4222dc06308b525461f993728b0f161ca69494fa53258ec7c2838b1f1d0b067a8894f05823d4a4a7c38b071a3d524a6c8cd0cc5252e092813103a12526673900a928f1474057494580f20292280c5011d15250e265821c92831464c43493d81262c2a49dc0a7093524e610e88cf1156074249bc6e10dae198a0cac1950312074249ac50d26a21262499c1df103524c646683da925f229c40a492988a60e0a493c139024e) (ReplayFast.packedGroup 6 0x235c4d8870d0d4e0c944d5827f0b86002caa88f4c9363235c4ccc04d03c60524088936b2e4a26c246bc5c50099072e5bc8bbd05d22daa026c04d050a072c1948147281a3e2c0de804d144206640ce832311ae199cba993a71b7a09fc13b93b310960fa45be8b61173e2e8cbda8b9891af184c7d488d7169919965bc8b9105ca2daa236cb7717160b945b241cb809a0a1413f846d2ea63e2c0de939726ae4e9c38881e30a4a09dc0a3866726d6502c0268a2103c635a40e5446d809a0a140268a2126ae4dac2368b49169a2d2c55e8b39168a292ca0788050f0a19945a78325166e2cec17496e48ccb18840eb8999166d11b62368147281a095c0a381bd03c63e2c560451f8b525e04972446d83c60524085936b26ae28840a3939708da2d245a68b39168a188437f8abd01da292c25b94ab100a2d1c3f9883f088e104428f83250d02283228fcb4f1686147c59b446d88da4dac9ab804d037a288433281469e8b1574a43466586aa09fc1348665177a2b345e08a019912296a332d40d0cca275e30986a513920a42332ca1b13ae58e2236cf8b08da051a026c1bd1f1628840a39397001e3d14332859d1402077c4998107117e50340ce804d2bb618a420189d10802021c7e2404d828e2804a0692e31e8a2884026825716922d3459c8b371686188417495dc940319942ce8f451442051c9cb8fb91402199c9d3870f281617443b0840306420ccc35d8fc584ae4b6459f4a019f72051ca0686651e8a28840a380ed04ae100c5a48b4d14962af459f84b7012a28027dcc665001e3ee413d8fc50cce576c314832b066a090c46e4fc58cca3ee413d82651442344c9ef8fc50cca3ee413d8265028e344c9ef940d1e8a3f327dcc59d037a3e2c0f182791f1a05244788e3788b61002332cf451442051c71b86672ea64e9c38795db281617443158fb9028e3d14007866503be041c45f8087080e06741f446659c6e576c31497530cce003c7e7827b2cc619927e7c667037a3e2c0a382791322002c1248245064a60a271bcf45037a3e2c5108147272e3f3c9718933281a013412b8b49169a292c5a18b39168a2cdc0ed82e90bf24f62026c147281a28847c581bd272e24cc9718f451e7a38dc13d889104ba286c7b89245222245b492384eb005a142c02687829c6f09e4389832313c2091cb6f8e369f9f051ca0688811f9e3d1451082571b1d3f3e0a3940d110209ec1328f451442344c9ef8fc51f9b224450d4fc596922d3459e972f167122067a28a21028e4d5c9b5940d11023ee612b8fa09f6f4d44199488183c609e42df81490e2606f44f0829111023e227d4d2c72286095481a4f45828e3d140cc840301553d160a38199028e3e2c23680ab0b7e3ea413d8f4504ed3ed608a94ed2f9608727d4c1e326d605247d1d4d31f1127fe5a78b3b16922d0cbda8b3683974d5c07681cb16922d2c7d08abd0e061004a55840f075a2d1a0e5c46d2c8a27fc12a8fa2837b06f40e581489f432d2459c8b4514961f6c5a04f958dc2189c5024f938a7220f2236c1f1008601ec6eb88a708d93e3e5a68b3905d22cda7c6c35513c20a427c5c1bb2831235e5a788d716853df61748ba09d1f50e452d4dbda72e4b8c0ef81490a4a3a3cb364a21828e50345104db19b6236f45e84f6b97d20bac5fd466586560cd412186649eb72fa41738bd697df0bd41738bee91b316a497280c12f19235646a8b4911b2292c55e8b4f29322cea7abc0b327e13576b818d531aba37741e6822b22e5214642881d09eab06640554f53833e31727a8d6810702534c28b82de947b026404b8a3c9e9b09dc2d4840c93af5bec12a89d69e9316a477f4f0f8c560e1a3e1cf710f8649126bcd6090156100c1c24a219af228841178f0e9e8b100c4c04eff818209da6a9cd531dfe08cc1138fe6946328c450e4f4384ee09ea7a0cd5d24413cfe1ec80a89e7b0994af046398522221c31c4f39802605b403040179fb2005c87a4f3389de13d49284f2f805e00e478b4f27a36a3d3c11591569aa7402c781822b1fbd18261f280aa84e30d541a989e11aa65b7c138829105ae255a301c0e10541130630484c10c053c6e2ae86f725213c6606e96929e2709e4b324f0f845a3e82786c2692dcd3c2e43b820b05124572518ca3106d93c261108f129e0f060c0304f018c56576a77bc55d0b653bce3888ee49ddf2dac774d3e916bd3b9638782849dbb038414f4ed3a13a448415491ea946b40dc51a92ca9c5f13747174e9f9d3e0e1a4a3c6f91db11d9681c911e8c9f3aac4a34237846e14b43b288430c9d3abe38186f71a3d3a8e72281fe9d3f4e344434e9b832e062c0e84e9791a6123a4f6c193030e07424d6c6e913d9038607089ac9d27166c28e4e8f8996135cc134e8b99f20abc4be497fa126445415491de92fb25f44bf83cb079a426a740c4ff10ca1a842bf4e7d96be51d45b54851890621425bdd6f90bba039607280e116f60a6a73cc0c50a625e4a73ac545078139c638486629b5f237424e49698e1a36ba2a2c54512d139be48694850ba107360e68c929cd715142a4865e9cbf1a9471f4e5d8ba226aa1edc60d07b5396e216888c9c8b00ec72245718ae23f8272bc709129926fe1f995692c490d0e1a189be9ca318d4a3e480fa66a203ca904e49a4ee42fc21d92cc9a8300d46a04e45806600dc7da4e438066)) (q (ReplayFast.packedGroup 6 0x67c2df83f113be11f424488d4931b0694026846701565824201838307e1262e331893d88b60fc2440d3b31d1d06962e281a51102041c082893d030642d44a2c28b04f524f60d28881020e077c2d5833f0e2609e4191804d281a06740cc87c7024a3c943c887dd127a428c7c7493d942a0fec51447dd87e244e4b25900d129228741fd883d166a2d0429c85370fb9235638983231d3d22060d287ef83be5caa3e1c98b202640720d2c5c5009a428c0d242ed88d23e220d2c1a50fde22420d2c7ef05da25241f88881080606943e185bf07e21fbc3858e2306561a0c4ec850c9103101c1f9923711a91fbe0d282ed128a1fbc49e85c51f1e013419f870b005616742018a3d134e0fcc440884b16ea3df45b04881931a1ad23f7c1a5128a0bb41f888810b8a1fbc793958f20091fbe2df85c507e2013413c833f0e16100c3f7802b0d6a11447d049a99fde26a24a2d3df28fe18c478c87b6927b3c940a5940d28d240843db8bee91ab37bc37a9475127922060f1833f1e4a503497c94c528d2080c9e588cb001a2514267881b172d06962e281a48d27296c52782e91499165e27a84eb1f06089c8c0402b805601320d2c59705da1a4c0d2888111aa26a6807897594da025457148d5934e101c1f989748dab40b41e39018834b1a4c2cb88d505da09e436a89051e4a354c7a5940d298a0f343db89a9034a29b24d4c06d012a3e1c7c1864515cd069652f8a71034a298a482ca4b157a2d3c5a490bb16691a4e19a859711aa0bb413c8679147a24142508692920b2e8c5298ac5173e2d4c4d4902291032b646058ca717ed1bd6551809316351b5658c8b3f0f6e503479246939fd62f1452e8b590daa2efa33ccf25141a40822cbc9050b8e100c19a82ed04f222040158b4d14962af45a78b3516922d0437a81d30cf20cf405984a51fe6165c76c880510025c145a2883f06e60e3cb40894f0d26188459c402b83c609e419f8a15141a503451493cb119600aa50aca91153a28547f6836d07225d8c8e84a9d929e09543614a91934e28547f6836d07223f547fb8251208507b60ed81ec920b235479282ed08062a745488d8727be06f499f940d12e218747c882b312092a466a9902106620c449ef8a9119652a767ef8f2495234fa458b809315220bbc54e4fdf83c65034b9548d5866a0bb413c90d1281a3c9446a900d12921fbc51e8b3e8fdf0fa4201839b11e240ac3f748d5894243440269391281a3c940f182790e260bb42d583c5129216fc1ea8403093a11a41f89139142a11448d7902b26a220f45a688d52d5e4462793cb3f147a25224a2c5ab1e4a354c5068fdf1e4d0bb62e282ed0086535c4a28077216b013480fce2312950bb646590d11d1e434417680ab21a61a4450183c50b565b74893901f0d8625c41f8894f1c7a1d5440f85670a6a3b0c18890b4a03f02ac201870b2c1235e44b984d50d063b0a176d0d111960bb4747c27b0b7e09da176d0d121a602ac2018a032c12022c2e3901f1252435c176966f27bd0bb61768e8f2ed208340f68895835a225286bc3f110e625ca869c2011e4943460f1972aa183010c4a294d7009a01dc4a543bd83a2277c04083bca17f0f5425040fb87f603ea85dc0b32a11181e2b2860685e72cf45a682f3166d12feb2484bea16f53bcba050b5a7be2242858c8a72771227603f889c83f312fc92481f8a15b0034b194f8f9f1e2fbe5f780c505de2f327add0651eb542a67ad8b42a14f028c05088a6a1475a04234509d824a426e37594d6a133279c4788ca2a11b0e1c4e8801302d916561c0838309aa56a22becc59047633321f8c3f10afa1652430c44d10c14196b288f1d044e4192391cb3916762d0c5a38723168940867a58d5304a6408283ac94f058209443614f0f8c523c3a836d35d1bc5418e2cc850ca0ab0fdc0e84b978a1e59424c9c6a50b69166e36e97ba8b33003c2cc859b132524f649e8a968c3b089c30e478796a62e5c3c344e387b2138a829cc0528ea30c2823c6291f2928f651e8ac50126294a81dc5391ea140ce1e69032a0730aec5e650379e3e10ec7d24dd794a251d452b497992f2424251dcdd714763b0a6eecddd1e0540d6533947514d90fc691083f11ed140ce01a95849e4f35747d48f411e4e00d4817c5392b0940ae4a48aa7204e094c4cc5027a36a0e447a75023816607b2044c1c901114086b9c8233044e456a80fcb4914962d0455e950b169d403e9f489f6a01b487c80483cd24993fbe04b809914924fa45214feb8aca40fa3f7cb4d166a2d2452587ef16813fa6341832a9fc3494c8ba822b1ef13f7e7d48f2704a6354a4fbcad7012a299a28ec51d13ed378e9268de3243d26564ca804511653f6eb3c923e9f9f00bc01d8f2a8fdf1bfc3f74fcdae62488a7e2c07d01513ee6009983e9f533ddc8b9822b24a13d4627b957b03fd3d367bc82b51e2d3ce6372842a9e533ce415882a71e513ce67b382a31e7536f600a849b13be029a0dfc6b7037d2df600a8f388ca319445a6852f18652dde1588b369633303459f82ef17cd0cde0cd8c5c85f70bec19b81fc95832b0404c8097148d2b0658c8093153d28862e28142941b09e4a6149b1886636d2423c8472015266692883911eed235e51e89a6837b5f347a8404d809a235c142404d91ae01341948998809b078c0a4811126ae01340de8f8b028e) (q (ReplayFast.packedGroup 6 0xcfc4b442738a8e09ca487c085121d24e60f7893893931b644e449c1878a27025f0c07f17c135263848d4893230cfc4c84d5d8126031a260c8170981351e0388e05275208f2682c09315f132ce78682908113022416e488995ae2b8c5728889147d329e04a8a6a98cb025459f45678ace1d941188f1c931716a4060898a97df024c5e94b89812e2902139c2732d552dde137828096eb135c31896d68c031b643004b7383b629f25acd65100312c5e0ed96b4953b3de47b484351edd22ee45d81489523038414c4a5f91fe1e8249eccb525ca24f252ec8c12dd6270a527d653034128ce85e92c908724ad2516d6eb17120a6250ac18f0306128a428c44f089a2142508c0951a09283616583150521281e1a082989407016c9f349ff801a00fc72d49d9801e561c46d46218c4231924e6c38b1eb90b6e16d829a885710ac446464b8dfe192a4d4d3410b86273408448d78dca235a4cac02f00723c424c6c209042e0af4783934085930b24165898b863e071c0e849499f56088c8d0493dacca085c9e4805d080124a60299374817f02ec05f477581c21dd20f5c1eb0609241e1be8632920b3b2c82a4191832206140e848d7a78a11dc503883891ab142c3c1431f83a20c7c76e488188963ce241cc6e5276d1f76230931d060916ce29685b28e7b0584244437587ae0dd233cc0e72581199679d91530456439230ec095018d180637086e90dda266a072c0e50539165e7e89121079244d22bbcf49196a4b922b9c3c9079a4ac2179cdb105e5116e2a4936487630864219868307610ee626584d509ae38ec50843b184120af410c8217138e10cc0098015120d06961168233229500ae00781a50e1e0ee401585770ae61ae44a6402b834a013423383b107721c3c015827b1c46116c33193d10c520cac0c5819d03be125c4e888cb080e2204972445b834a0ee42cc8e23132601321d8c1a50772166438783b1067e078c026899308ce198c49b93d10cf23d4c22d8a0d281a4f2c6b484c7145225c41598b3688b700ac0d283b90b321c3c026833f132619e433193d11ea6078c13c83b10a0a116c26389a70d862a745bb445b8e1e198c314873d08b61e447ca43b98b8a16fc2cb81df034a0134233802b07621c3cbd783b92ab624dc19682790cf2166c6b484c7129e180415982b112e25034361460194662cdc5b884030aca2d822cdc18327950ee60d2870f0b2e077c02684670056194cc1483b91e4a388c36e85b50c2e1a3c265816113a20cb413c8f8d20ea27fa2cbc02b06650ee62cd940b14050c6e2018380805717140d2802b0b321434026834113264f447a98325064e119c1d8827b0772101c24d8eff018205ac1218241216a18044b892e5098e269c15995f513520c6c5b043b9834a1c3c2cc804d1326119c1d897af02aa100c79c8a2d134e199418dc1a50b3201344c984c708ce0ec438797af0c763c9430e940d25f23c744b8800d056624441dc402b80560694387804d08ce0d041d8863b001e0c6c0b781df0646057c203859d04f63bfc06083110632090c25890b50b6a35a44a6810f0a0a277c4ca84c712e20acc2cb431b80560694387804d08ce0d0419a80ab03c609e42df831b0cc624dc33c862910724d041c389a7147a1f7241cc4a101564f2ca708d6911ae241218dc0ab066a0d0432994c50dba16d47c68f250c2e0c6c26589d114521f764828b3e8efb0acc2634567aefa4fcc85c8435214100ae0d2870f00560c8c201815f03be0134233834107625ebc2df877d0cc628b431384c70fba11b449485670bfe2daa3eec4c71e4a0804a0692f9034225c400693fd0566419415f477d8682531436e85b51e4a185c18c8fa109960e0483a402b834a1c3c026846706820ec4bd7833503c609e420185bf0efa28b433c8fa1146600ac26382b3218225c233cc1a50e1e198c31381e3009a119c1d897af1e4a0804a068679119626147ad477d866a0d0432994c50dba16d47c68f250c2e0c6c7d084cb13a241d2332c5670cc91cf6aad83f31459180638786630c52556c516838708060fcc6de4597934e253c4b884c7006213cc6fe859700064c4439e87ad107221246a391e88b2f3c749f9843b24b1159e9f48b72898f3e4494d9263071e4a1223ecb2301262aa21dccf4b0b2e3dac560840302aa28ac79c89710c3a00c47c88dfd0efa3d7a1d8c5c5034a013423383b90e1e388ca0694c5279624dc1d881df1ad20fc21d8c3b9034a01341d894c5281a119c23e84c71b1e0fc44a487dd1479131e0d283b108fa18ec2d58f411f5235747f08f331e5e23541b887ad0f560cd440b881f0d221804263856691ab10ec78b839121251f762018a2a877311f479283b12272592c4a482551b1d0ec60d2870f03c60ec4a0694c5131605021d8c1a5009a078c13c833f08fa1c3cbd785ab1e4a16fc1d8832906460ee40928107033a1e443ee87c68773013423381e3067e003c0a08049114e24f43318f8d05221b74c148a1d11761a3c1dc8fa0876311f40d2804d1e4a16fc23382790e1e5ebc1d8934107e244e4b25894907060fcc12a840330c10ec6026846703c60cfc00781410092229c49e86631f1a264c50e88bb120a3e841d88b3e88fb26340cc898d03be069402684671c461c3c9e588cb08fa3a3c1f888731ad111f64c693b90222043c9e581a5009a119c711870f0652) (ReplayFast.packedGroup 6 0x2b7e0de952095bb00ccaac901c84e7540c139829095b73814a57939e95b329840368b3695af072471b4ad39b622b4a56acca7180d2b4e2e284cb009a2b4c2c183d7081a4a9c0f1827f25ca553ca548115007e0512569c5c50af6103a568d00920820ac47e9417583a6024c0ba4acfa2de437c78c4abd9e92103251fc1db25cd1a2e0e1815f0d151bc609086f085930b240724889808252a23ebd34f2a6e53ea1edc153286507be10482bd03de0f6a324c5a90501151e2a38ae28ab70da41cc45479fd628fc0ed855b15d24dc440387330a8e410c572455b8a8e2b9451f81db1fe62af42ad864915ae09e456780b30fae2b9c427c4b7100e1ccca3247d78e16174435288988c93156c55e917b28ea200417b87f9109e2b9a2adcad3157a151c5728a3f15a20b9ca3a8ad70ab6223c573455b83c60cfc55e8ad315a20b9c3858ff3060609e41928acf07623c2c56a45478a8e2b9c51f81db270620343d18abd3032192456b4547947e076c9c1880d0f4620043fc85ab20aa2b4c2a38ad71c4a22222a3ca3f03b64e0c400878d0ff220343d1905515a620143c28ff30ab60c945688ad529e22b842a3862b15be5b941738abc8ab728fc0ed938310021fe440687a320aa2b4c4018825100a1fcc5748db90c562b7c1e884110666156c56c87d7147e2b4456e867315c2328c1cd83ad18862b6a6dccae90e220cfc51f81db2706200c4128ff3052219b45688add9b722b7282ac7031fe6044c180884f20aa1c442e889bd0665415651f978715ad213e8be8ff3135e1a0c3408add15aa2b84b85884f08c22b7a7f9cff30b7e2b927f9cff315ce1624b918831101228fca078ae29fe72b8c51f85891fe62b9482a95fc9fe741ac5748ff30e0e2b5c18185989fe728fc2ce8adb016a167c56781db0b121ba47f9958115be0dccb5f506b947e167456d80b50b3e2b3c0ed85890df25c147f9837310a62b7a832c703285a37e282ac52f1579192655e8ad105ea1bfc51f81db09764154572852d0c9217e456e50558dfe076c25d88070e66410e13c8abd159e02cca32455b8ab6514c51f502b8a82617a7dfc2990536006cae74a37a21228dc8004cb3aa0632ca11fc539047d3ec67d88fbf04a23eb26a0ce451a813ba690e89db222139e600d951296c7076ca9a4b5196d629340338b6316a202cc8154b639dd22dac52681db16b6019c5b6870327063b644028801100e2d8c3f987f90e6639e406392e5081e0eb45b490431cfa22444298b67073a2d92821c39b166e024c55f832329062d7273cc80d0f4620143f987bd16b6019c1b983970c4639e45b3976108ce410c38883030cd1410e5b68b6b149a076ca2a8b5e9dd32dac13c8ee8a07b4bbc063502b83b6032c39988070969408e257982ca0430a441658876a03b00cc0fd5013874e40461f5840ca01f0994a614ff9801a00540374ff780aa030a319c44b0c653f867f09187251d270e9728401038606ec0e49289138516962d286848d9f1b3cb35467793c219dc1484cf5a37e33d27f5cae327d22b5a6d5cdab180538563158e149213404492b83cb24c121ee43d97251211113e22789849fc3142428891968c9f1afc9e8864e921b055448686be9f5722d40a24e5191f607326a8c32904f525460918e5082b705840ad92e112a213746a84e5183060742637c2d91ca231ba345c68b04ed3e9e33398310c2d05fe0bf9379046208acb2686649bb7221c1c34c1d9bb630727cad6af0be62dc2657c2b31bf912161fa81c7810a12140e342bf857e0bc41738cae9f235f341f84f8780e65f727c2c90d127d1936295864c9efb41a48c884372301229650e8a2f045208bc4524f7babc64cd27b5d6a52c5a2f8a5d8c6ad0d46071a5d4cb6517522dfc5d88bad158e618c5d54d4fa366444c128924c97272eec9f48b9289a3487c26890908cd7082415e9783279619aa0d2c1a51a9d121624283c086db0db47f68391145d3d76b4097af08d12f9617882e717c91a364508f5c851f132c147431d8d1a0c724b5cc1927d22fea18ed537217e123a041c08301c20c744b54f5d9096579a7adcc7f27d2328254dd0051535362e17e93df28fe17846c544eba47213ac94284f3250513ae27584ed250d36f66de8b368f0f1e1c59f4f418996080a752c2b31d493cd611091809e4f0fc436182b1098d1b5679386d50ae715cc1e5926a9e67518c13b8f492de53cbe81e92d1079a49f2793d2fb0ae6410a740c6e10dae3a0220dcbd517b22f3420d8bc69e333c648b74f1d945e0db41c788f2998b33148a884f322a5331627884ed09d64552517d1d1145e33148e84f19a29608848cd4e75a29a431c154920c8c932014403883f105a5e94324496582ba4b844b28e749e0f09447fc4f0584ce25b277fca971d3f51d4551477b89aa0854a97824b0ef5396e83583cd1f5d380e1e390ae983b3e147bd83cb1e090466a768118940f025cc4640eb801e009407580a49223281c48849ef9c4627ba161cbe9183a307c5eb82c317e52cce0498b328ebf23ec73e46358c6a1d7a6decb3b169e2ce41618b4c9b631714afc4d358bf234d2685c4a5095212ac6854d878b3e5d425b9c8dd119a1d7a4eccb7318f925a610c93c9271a380a0d2c1a51f4e08bc79a48cfaade601c32c865310c903ae46780ea8bfb1bdc2fe4907aaba2762214c165085116962d289068a8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6e05c83771c7e059c0ef94c902be0c8479e82da86ef02e40b381df2992602408796f9064e0b6cc0e82cc85b7035418180b902ce520413d859f04ee3d9c171875f0e1e0d0432a8cb2849b1c740398e0882cf059c083810502462054145801c82cf041c08280b902be0d040ef800f043e004c1bb86f102ce18b4126866882cf0d040af81df01720414083821f05b6059a1bbc0b90099059e33393a72742059a16dc1df0682057c05c8105020e087c0ce807b00fe219c026421f801e12b445f40b98172003c10f810502be0d044a58107017e101a10fc0b902be0d04203821f06c61e6a10fc1df0682057c23380b9081e101c1bb870f064616741cf8923018202ec1fb934d034224d431486270c5a0d0419389350dc256f44ef842f2b72057c00782db0d0e39e410f42db899a133c124832709320b6c4f3439f8172103c01593b9022202e420781df2f060874387862927fe418cc0e4377a8c60fec491879b005503ae5bd8320817302e420180bd86460a1205cc15f06820c8c05c8105020e25144a540b9881a1c3c1e2815f0682077c075849307c20f8c24b80b90962248c463879b022200ac10e981d27fd02e6206870f0646119c1a0837711960b8cacf8657003a02f405c838304e628a4263972106de17fc829437782be077c2068323068205bc2518377264e3fda1bbc70f08ce0d04183859f1e72167c09f84672bca1c3c135938100de099c7fc97af004e24441bb88a51fa60e7c7be985904422f9481c9102873f0e4c1c5839520063f6c3dd91ac872b08a411790d8872734dc69c43779b1e0d1651782c991e60e2c7f640eb881a0b240af834103be003c0d085b90146028485383e5102a3c2c38784670682232c32b865d04020eec282801d0b3e02f41a28f39062a03aa164c15f0682077c00783d907aa27740d08135020a041c4a5828b017e0204061840d00ba00aa10fc311033a067c0af81df0682126420382c9213223c44ef8985002a02c44658ff306b22a6c10f837706f32f449f48bdc843f087c641437786ee29f463e8c730df2281a1bbd3e91512523c64242c981820994491802a843f4fa466382e51949071618197af22fa1edc02c821f0bba055e7fc829e812307040e28956811b3de41558f5880d7139416440698d7639c2003cb6b16c229340ed84b51006209440287ed0fe61ef40ef8b6506d201a4062806b082211845b38413082a2da49748b710122023400385e90c460e542218b5b00ce03b41809782812317ec2b0869480d701a40628b6116ca0da452681db096a20143f687f303be10f421f85e901da01ac0488b670c560454233814512020b8c73e4091888a0f44217917d16b501ae5b08b6506d229340ed84b5100a1fb421e85e900d203143f9846116ce0f44035408d80d2031452681db096a20143f9841108c22d9c003862300d72d6c180862d1bbe103a003cb6500d20314208846116ce105c5b08369149a076c25a88030fa220143de88e311c20de41bb8157011a001c048871507322064adb4007949a2d840468b65082211845b3841716e2076c47188e100d6001c3a686710aaa505a0abcb7116c22d941e98565166d01a61c98b6500d219147ca83291cf901a631d8b6116ca0da452681db096a20143f681df087a1044711806916d20584974861324f64a042348407022a206c1fb83fb251256f2034cb61149a076c25a88050fda2d941b4843d0dfe1fac06981df02de238c470841900d24bc459b406981da14a4291863b03b612d440087f9100a20fc033806900d65cac07c82e30e72192c3a787150d920e7c0ab8472872718ec5b08b6506d229345b581db096a20043fc88050fda1ef4842855b07260dcc24a93ad08d25d04a90861b2cd6282c44883291f2912565b28411087a3e5424a8b69225e0c9c5ae508596c22d941b4927c8e2f1b6416589108bef19d437c97c115f917b62f685f70e2d41ee38082f72cbd3ffe9d397531cb93fae0cd906a9fa729ac5f48c19182e1f6c6084fa5837607240a24f678036002c12088b289834c8c15984c10f5913ee147838483fb13ec01682b1045a07f278cc2211c7910168f884051fd63d9a202d08523f23c643ac87af1f4a441c8f88405078a22e47e992150ea24c14909838b241247dc09a907b0896483caf283e307d60e9c7ff5085880a0f549074405a3e210148fb838b2425101678c8751260a42147ff8fa5220e1d5440f8fd3242a095427b956723f21014aab83f3235210242d5934aa10b58f49074fd38b8a3f4a78cd21323e23e94883839124123d9c78c813f10f2478a476c03d11d941ae098909ca0ab18b47385043820a42b27f9c04100dd3fae1c892129fa7050c9074fa5a4264e047b3839123e13c6609a9084898755fc41e8753098655c2042c085124503ee0c980fb13d93c2e01e8fd7264e1ffc31e473b807a3f5c39d80770ac53b0e0cc812f0246426a71bcfa524f60e449664e259336376a702c3d9015522b614885b5298e22b2701d6812cca5c4a634cc69290631ea6dcd04f221210dc887446da116475c154910c857f0afc236442bad2210aa6b4c00f001a0054ad088f499f7293cad0829e994f11446b44c4389aa1334a63891c95cb3b0c5724ae9a18e380c84f4ae78952129c67d490da98e2432572ca0f0341254e9728f490b52254ca314ae3817e252a570c9370d7d) (ReplayFast.packedGroup 6 0x51f43db93412ea107160f1871102265ebc8be85e5063e09ac0e2459b9c46078c38897af06021744219826d28fa166c4d842bd9c460a540f1871102265ebc8be8301062626f40e884330ebd0a5651e81132f5e45f4180862d0b42015c14a89bd066a26bc54d800f0c1a230c15e840c8b43388c08997af22fa0c04196832b0e12125c0ef8ac1038601742d086e314e61bcc7fc97828b43388c384862d001e174421982750d7e1bc42d088690f9d2b0671187091dba0c7cb654a3d9c46044cbd7917d06022a6c2ee96531582196451e81e3118e09ac0e289bd136107168be8e3b038928f68be85dd147a0c043168057066a418c1424ac1860218b4c189697153128f6196832b053e38ec35d8a3c95370c0482a889915330cd4542c057065929ce7118d9a947b077c6b441859c460414083818515c52676370899c8d9f2a3429586ce91ab13c446a4a0ba11e3ba2490ce2303be2482008c113002116561f98594940f20bc20049f59c4604ec31e49f388763c824f3c2512b1524d6711893493c3388c13289e104f60d4c1aa809113612776298907a93972b0456a85469393112c3e886e7126e39c4ade493b81a203e2373c40707f20fec37395b908d2518c4e4865d081e00ac491ce2312451b9e20383fb07f21f44225845308a2272449d8e9b0dce1aecade49c9976256fa4d0c469080e103c2ce85b492ef112caba4883910641823c7c0d1079a1e3a4b7c3e9080658624a5c5e3111925164bb92c8926b249c9a645818a8217141eb8580920f0f5499389be867f5b7c19f49059dc2157437b941a8a9723c43c8854b2dbe1ce41484901a70e5dda47ad85305c1213637e884c91c70f8cace48e1858e5be241ac4f70fd21f7c3ad883503fe1594ba34573878a58f42b983c724f9181e2b983c724fa15cc1e383cb1ea640622b9c607205a15442b9482f8b7e103a303d2ab18ba067c95544db856a13cc2e5843924021fa43ef875b106a181c41742738dd2136a0e7c1cf04e502460e18090917f388c83548a39c463b0a433ce231fd5218627a89ca8a3f030428f481983c6362a18fc6e7063d1c5e37487168fa30f54ac7475f80ba5f7a39cc6e915ad1cde2a19404857b003c10482bd0e1637120c6c043014a063471188a283bb077458b4089ada2022238ac86113bd1bb61ea8904867f0cfc7c644db8dda272218fc5e5063d0ee626d83b88de32374bd546c983ae0264b4593828d2b06b4b8a46798cf20fa2343ca3d0a8e319452546338af602bc4cd45fb83be23d22d2c0cb0e6e03ca2b0cc110aba34222adcf35224914a6542862314f112be12891b8892b148c1d34473818a0bbc6334471aaaa11d426e9835086255ac2574415a14a14a48678415078a0f347e0963d219110562388f23082a4332238c4731f8200f48668471214911ce864849508e642cc1ea840e88e714a4867847320be0954852803b219a125429190128aab0fccb124529892a050c864452389e21f34982875b103a545c297871c89870f3427a8da6892b429424a8f230722433224ac49500b6130a24ac4950987148c85544958986429429490c30aaa46ec2d5849508e6417c41e82550a7214dc4ed907321660fccaab983d2c4a0e0c1ea863313411556866847320be08bc84b813f2185130e85285232156016c8dd84c30a533f04292c03d2951130e00783cd219e17042614523a14a0e2c866419580fa003c01e8907114e0652261c3c51ba60f2486490b32b5615041f98dad1c4912562e290ce88e74294866804108e352a41c590aa887b5fc43e6441987aa4b9220bc03d1f89011602280a888270f94209441587224292209c5c50b06517c30443d3854610121ddd32d2b76100437097f8873f16944cd437789ae003c4b7952f0a1a0a7a1a5c5db089d0d060e482dd13750c86a318f492f163cca16cc07d1e7d046e08d82d885e300ac13f41679d1e0a12087cff9086103ae08c842e817b60749e040b985e20b945bc40578172077c0b394c9068218ec0358145028e5d4c33393a70392015c08a80eb064202f4191870f2bb60c4436e86292a9e08740ef8145028e552c2d5810f022a37acaba9229057e0e7c4af8377000e0d2c1b48ed2873f0afc1e2895f06ee0d2c7774377844208bc7be434ba24e1f64b39982b0986446a190c00f007a429cb1740eb82be03aa035c0b902be01ac093881506ee0d2c71f832104ce00721a5c377017201ac0938815064e057c1a086550cb60e7c139832113ea19b41a086550cb609cc2f493810162019c18182e31bd6095c1a58c31180a0fbc539434b86962ffc5b18a6684e701fc139439f80d6077c0af834113650dde05c8303001e0ddc26e84cf0bba3b944f9437780d602e40ef816729923fe414e42db84ce09ea035c3270172059cc04810f0222520418181df2992057c03596f905b60c84371981d043a3d0a16dc06b0172077c0b394c9301204441818341303a087413d82691ece540c4b1406b86060a1405c8e3f05b601ac0b381df2992057c1a0870f0a4a186216dc06b0172059cc04810f0222602ca40830303be53241a0830725f2080ca6280270996133c14e8985111a0b6c55493e915310b6e44683871c6e25c4036937f1ec101ae05c81673016520418182e303be0d040358203298a133c4c2888d003101ae05c816729020c0c0ef834106ee11c416d8ee500d5)) (q (ReplayFast.packedGroup 6 0xe7c23d868508ee146c4e146098c12350c1198df68c1308bc1168d7087bf17141ef808b0aa21824a9386d3094e06a40d986c7094a5a74695939315610f7e2e283df081d313621d8dc687470e8c77c8c4d07c23bb2626c3a31df22a862e2840e8eaf0f644df43a39dea0e8c6bb83911d210e8e3ab83a3111237fa50cc3a725fa21823abcead1dea0e2c7484495878e5f8a1d1cef51d220e446bb87571dea0f141d18da5006609542558eed07aa125476047579dea35dc1d18da51d220f3412a81b30d8e12a43ab957f1b9a08941178e271cda04cc09f8351082a2864154943b080a2a849bb81188eaf1d4498283a51d820e2c7568ee3010b26fc040808486f7142425584a9044a014c0fd875706f50e8e74883a31d82144601e82d8874700f425584a7095214dc1e383a30f8a1ed4a5487fd1d5a012c02c837b0a22389a624c6e1063e0b724e1d521138528662528cd4867f0b8c19f9381123e067c567433f85c609ec1919381264e4d3412288a517a60b9c17a8be720363032123c247067e1e4426a84dd02262862623d647225131160b081df022a206c37683fb077519ae335802a987f5124c044bcb806e4c4c0ff4b55831618f20c4c03d031218f24c7c98f18c923de847982b054623dc83e4aed801e002400981110322246a53bc1df001e072402a80bb1f55248600783fb00b6248248fcd45072522560e9891e8fc71f8c44a830318920b8ca3a8c52912b314c44a93e91891225653b87e3189a314c2338c510e22078c5e581c504fe31143ed8c4f0b3a2d5453b8323064a2bb462c81ed812622540f64b55988a2d5461f82e7179607dc53b806d188e21dc1448a2d1eb131363f1827b0e222d545e581c5009a09fc65995450cce19a4a6297610ae248a44af82550b8a355a3f1ca770fc6313c05a8c5718a629dc0ed884f16a927760ec89dc8fc7315c53b8c5303b61f8c62a8b550d9e0bd461f47e38806314c53b8c570dfe54ac4038733189a2d5453b806d0fc62f2a69cc06113552de62fa9252940f1a94148428184da0a024dccfe90d7d225e7d8825304aa412a0d1c9b903461054154840483470aac0d146d5913a540a320c2c71181180e35c8b788ab7156c9ea813f14422b3a2b8c079112d0e4e1c98d388ab70f1409f855b008235a42b8900d200a27d476784cd25e515c62b883c50ab635a4020813f1fe627d4a549327026a04ec02a8d8b099a133c28186d50452396c503884b07821204a9b8f5d0c06458c320919c940f101c7658a068dab13341e28f2f1d961b526c5d44b0ab515c61e2855b1ad201044fa812902764bcc1e284cd0ae208a479786d50dda101a2b8d1830ae23b3c8bf4d6980ee4d322adc13f1ad2362c1c9c3930ab5362e6b4813f1a71355e6ab8d8a9ad304fc6a283c50aad355e110822f233d01e66b48221045e3f9a03bc07700f2248a6a2cd571a8a35a41e68d8ba2a208a48714d699faa08a47e14d578f4a0f3444b4d45844208bc7f383cd233d34de7d78fad044a3ef24d0ce23134118ce7118632924f388c493454b9c46152a238ce2308e1249671189248c07388c301434b9c460d2a1cfce23073d087e711821e832b388c0ca43899c460e22489ce2312251cee711873a942b388c50a40fb9c4603ea042ce2301092276711889c93af388c4eb48ad9c4622b2684ce231c49329e7118ca69367388c4d94cc79c463ffa138ce2304e132ce7118f0a92a7388c4a94c659c4632ca33bce230ced29767118a5c980b388c8104be19c46376a5d8ce232045270e71189c292a3388c4a840839c46020a227ce23089d2a467118a90941b388c5064b7d9c4636d24b2ce2312c92de67118d56919f388c467498b9c46262a4b4ce2312d1214671188509073388c41c48819c46220246bce2311ad064671181909353388c4d447759c461dd238ace230e291bb671186ec96df388c6c949939c46264a5b4ce2321190ef671183bc9363388c4d846399c4618e24efce2313bd2d9e7118edc96c3388c5be40e19c4603825aece231d352d6e7118e6a962f388c74049859c4626124f6ce2313d91516711854495c7388c72e49f19c4627c24aace2312a9266e711899a95af388c5f049579c46255a56ace231a892b067118b6e8d6b388c35a49d19c4627424dace23136925ce71189729357388c4d549639c46258a32fce230cbd271e71189c69267388c49940619c46018249cce23127108467118210910f388c443487d9c4621f226fce2309bd16d671185b490ef388c43b48659c4621923e3ce230f8d1e6e711879a8f23388c3c84a9b9c4652b22b4ce230ad11bce71186f28dd7388c37546e59c461b9236ece230db91af671186bc8c7b388c31e45c39c46170a40dce231035158e711856290df388c43744e59c461392256ce230959128e71184a281b3388c06c42919c460a420e8ce2303a129ce13396ec947b09b4ba549899c462622516ce23145a4e0487b48c3875a4b9244cc1d72a024dbca204869854a10123e7c2a3055e420483b838b20f11bc615182af210116861c588f28b370abc83b44298036531c30a842907850eae1588414857b0724b8340d5857a035473842bd81aa388cc188993001e183430585a304fd0a56136827a838b0a5454c82bd03890a560e28295057b1ae454d42959c460eac44c41c5af5e0a5438882bd038a1744219859b04da) (q (ReplayFast.packedGroup 6 0xe8c0c28d3a87470e446cf4185830a04d46bd41859b3a36340c284371b2e36646cf800107220e2c69d8d911406112c2f185b508d10c6e2ed86b7119e55b46d985bb0b6906166c68039063606146c8838b1b3d0c6e1f083d51b4607f46ca41859b1a12ac25281851b4607f418d8d94830b000435b981a800300041d18ab503090e8e0008e8286370fcc683418580023a0c00083a3030a31342768ed6830b0614000831b1dd635ac2648dc7040237d401d81fd1d72066427144c986360004775803903fa144475c4185800206146ce441d80fa01ec2bc40018002067c62e8000832b06541fb8406800313240c28d8d000235ec0c2831b1b4600e41d1843b03fa365425387d11b2228646cb9201283e1f8426d838d0f6a35f469d83fd2fb2360a0fec495265e5a12000c1850636368c0008d7d083a365c6cc84f31b2a12543e6875b03f913ce23a8a08883b00ec0c2831b1b460e8c21a941f083a20d41588d89026e3662000c1850636368c1d184a70872365c21a841d000236542798d3b071a1f446c844f3830a04d46cc44c9830a0c6c1d183c507c60f546d18d8d1b2a12543e687c9260a1d6c3f287a7264635ec26488b9083a35f421c8d96899306141d184351b2e366406f81fd2bd235f20fec185074604dc6c4813503fa34ea21cc0df2bd106161d184f909e6061421c8035079a507c34284c91d623b241ea85ca8993061421c83a309f213cc1e686850952129426485650bbe36fc75a8bb51a29159601a84f3079a0dc43d8875b0f4e1ecc98186851d72159439082ab1c964d1c45e8307275e38d2264c3a309f2061421c803509e60f341b887b10eb61e9c3d986852baa132475c85658aca3b5a264c3a309f2061421c84c9079a172cbf984a509265fbc5918403188a30622e5c4a519e5132601a84f3079a0dc43d8875b2baa1e9c3d984a70992159476b83d508ea33c22b2cc510bbe3a846fa838d07fa35acbec8e1a899313cc1e68685094e129475c8d1919e6124468f4439887206141d184f909e6129c25484a51cee314c73d83610b9610743f487e10fca1dac3da8c55080e0fcc73983fd1c1e1594ae38a1f1a4a38b4a9085392c0a132412e95728acb10e473b84f918a631540c284a50aca4ba46798b23012a2aa22b2c4a519e6347c2b28c1898ab0f547414c539d0610e473b81851433129c25284751a3110e60c284f907961294679818509f23a0c25584a7094a341c68c84030922347468f855d183106462018d1d1552509c5d64185830a3b5c0c284f9074610e40c8499b874e1f343ad84f304aa5f9a21cce7f0da612ac0d481b30d8e00d421d8dc301be266c62983d51d6a0e9cbd68a190f9a509c3ad88850871314e21d8dc301be266c1e6803509e612ac25384a519fe5fec75a83a70f9a1cb497f95632a99266e12a8439abd237c20c8ce7f006a3b141e6941e830b0e8c27c84f3011612ac4cd8c5318aa06140c88e7b0b9610e46db8c5918ae39dc98092ff1c82095406e95e91bc1315e62a83d518ad316627c8c55078a20e462bc3f73066407a0c8c191078a20e423a83f70936065c2b44191895613842ef844b1cee39cc1d392ff0f8a094c12a87b51c5a37841fe900f1c1d06164cd8c5318aa0e8c27c84f3006a0f34a0f843b09c2064462b81851b760e2c6e54c579d3237041c681351ac5064625587d1089611441fd83f908a63ac46e0819125fe09546f680470d6a264419a44e1894e12a42528cfd1a52124469243fd895612a4b4341859336314c09a8c550746315c27083f907fa061262bc4a9094a171c2078c5708ce1c246944c57894a315c2488d351949315e25384a5193617e4696418581be003c0c28109008e04dc25384a5203e11e47938c9a98ab12ac25384a5080e34442488d0c98a7314c1d1499b8746266c629ce83189a04d46b58ab587223b9a4cdc3a3156a266a627cab1176f34aca138bb6988b15740498ab2976b04d42258d5f071a3a5255acbb50be61b4c25581a903661b1c2528467156a343c2018d31284e2ef25dac6d3035206cc36384a9094a342c2018aaf1a4e509c5da499b89f21a4425484a5080e12644cd8475076e311467e85651841311634884a109323114203499b874617cc27c84a9094a20e467e84671a0120e61e583cd1ced13e618d8e8d06363b7c1d184f9063620e4754899b1da2112c6288ebf189e373c9db8eeb2be2135c23c813113a1314622583f31a15266e18d88391d520e8c27c84350d0a3afc3e88eea90730c6c358c38b1de1177e25384a508ea0f5467f45799c5a01d473b431b8b8a0c6a270c6e510724f14226847705210c6e18d81431d050f7e744838f1aa90c6e3588c51074613e41ef8685086a28846268ec909c2266c7508c3908960c6c2ef857901aa11a24cdc38d09db04d46b544e18b8a13847738c3913350f7e1ef86b109da35ec6cf8135072234ea358ced70d6239fc74e838b1db51ac673f83a307be13b46288d9909f20f845698685086a3b146e185c50b065b3c35888d698a3270c628431b9872112c26b8e2f0636560a276c9c309da31465108eb889db0e8c1ef89c318a631442768c4f14423a0a629c5c502863672628cd9f18a6314475d4c5388763a22628ce8909f21a12627c43b0d09270e1eb8aa093370e2c750468587920e949979622810b0e2c1c88ed71d4202146b5439f9336) (ReplayFast.packedGroup 6 0x129c0d481b30d8e12941f483ad189d05e607f84a7094a05e40df81bd2d7633fa0dfc1790002129c25284ff0d721614509854128ce047467f4179800205e435b8499000205e427f814906f60fd40df85c109be16741ad800f073e14fc279435b8d6e13fc2e0859d15aa36c4780417982920dec252817902c20fd41ad8cf307120e8c1fd8932874703fc0c2837b000236ec21b8e9908ea3a9c2b283911bca552c6ad4389829205e4252835b19e616ec76d837b07ea03fc6e584371d9a20bc2078477089a0dfe2e38290838303fc1bd80011b9e60042138edf12ee07021adc37b030a0f241e68ebf07e607063588ea882f30dec25384a519fe0da468c4149880e129425584a71a1a03fc0a483d52d75052625384a5095634340b080012d3a101c249848930860fa207fc37b030a000407f8149078a0f241e6811d1d7e1adc1ad4149871203fc07680010bd21b340d781a90d8e12940a485db276e07041d183b306fe0ed41f4939110a60fe446b871108461a6442b88590e8e1e8c0bc834f1629108e0d786c7094a2cbc55b8e0119d10ed600085cb02910dfe249837e87670704000814901fe0dfc25284ab0712124c1da8b1e874707040008149071203fc248837f8b960fa20e0c0010292176c9db838901fe0dfc0e0943d105e070c25584a519da000420084570d5e120a0e0c4a501da00042f486cd035e06a43638d03074600040a485db094a27ac2558ced01be4edc1c4816103810dfe26d835b833a12820e0c933020e02fa0a4c38901fe03b40c28001095612941d9835b19da108c23f86b70d46123c0e181490dce4cb42004149838212944f584ab19da117c1bf88d3008e052223fc0ed01fe0e241ad84a5084627ac2558ced0766061400095bd0942176434483bb2f761b9c1be84e709fe0522211c4a5000217a436681af03521b1cae5873d1a060e8e3a48b1a86b703fc1c4800106b6572c24383e90bb256521adc389030a0dec01a86d30d9a12ac25283e10922124c1da8b2311922c7c5978403165a0d6c48284c886b70dec1b58001071203fc651961706b63ac475f8e47074617542a987e70e96148475d43b58712124407680010bd21b4c36684ab035e06a40d986c7094a05e43a388570d3234442018ab71a66509c5df43b3800217a436681af03521b1c25484a519fa0ed4270849307650ed625284a9000217a436681af03521b1cae5873d1a520ece3a48b288713129c2528d19095634342548d250002557c1bd85e90da61b4436384611a5a0da467f8403223a34aa0a4c5791be104761bd818507923ae207fc5df081a052425384a50956343468380ff138606f421180010d9a06bc0d486c719160e246888613303a61e4233811d2dd22c7c2408932871360f43858681110e25ccb748555268200ac0b08388829305242ef8609026e04d4015840c829303fc4e181bd0846214c00089c301fe06f42ef84a50956129c6868ced076a052465d8609026e343c09281350262103455283b32e8211fc240901f00c2030c13a870b0c250ece2d584a7094a12ac68681bd19da0ecc4fe8423030a0dec01a80010dc2113430095652a6e140c2ca8b1f07e21b0c04993b305d240ec16046099d3a16ec76d414981fe270c0de842302924cd4304813729d9182607f89c3037a108c2ef81491445177e1f983f70002177caaf8481203e158c7c445df87e603fc4e181bd0846061425294ff0bbe0eb430484650dc2559437a8c0a8c1303fc4e181bd022a108a2efc3f301fe270c0de8423094e129467f84031a565cfc25384a50c5634b409a93948847129c25484a51a1633f41d68d2481ff0f541bd83f50bbe03fc1f980012b46108a2efc3d5306603fc1fb901e88471fec9c843f58952129467e83691a2906f61bd8185079a3baa0a4c14900020decb0b85dd0ec207cc0de8009001600fc211862d0b2a185c3418709135e15141fa9771077e0f5c4a74595800213fc77883911ae5108ea87828f09fe60bc4a741bdac2e4bdc19380570c250526000940b0002108cb0b8761094e12a425281492a6e06f41f995211a4906f625584a7094a34320a4c00106f6108c0c283cd0b2a585c18380dd03e600d4aaf893108fe0eb41da81bd037612b40a4816f0f76079c6a583911c7105260dd80010ec217749db811f095612949a08149187204dc1f88609174905260758149070a25cc32d828e837b00043b085dd276e047c49881d1026204bc0de80ea8b2b0004b0b87610b2a17743b093b7126218dc08f840707ee0fcc0e8813108c5165625584a72a6e2b9c67583f32a41108e3b083d52b46108c005803f307e177c373931d0b29177ea9089a11f11172e2ed8dea8b770e2c1bd45799d6a138c76f45659d52138c74a437b86f63a0a27cc6a512c50dee000837b1d1a0f8435b858306f6171474644f38d6e16d4307437b830a13cc27c83d50af2378401984f704aa15946aa932706f60fd4b77437b87aa4c9cc1f89071ce60004744837b0b8e39fc7078291134218dc1f34579830a13e42b28d552a9600022b2ce89071e1f4473944f9800213e4a628de089f339dc41c84e289e7061420783c507aa39dc2718de109db531400044e389560e9c982881d0f9a1d6c39686d3035206cc36384f704aa55fc04e94270e39136e35d800089930e94987954c830b06146c643a38baa035c71941859b32)))) (q (q (ReplayFast.packedGroup 6 0x13341c486bb07d21774b2986af052a0c4414983a3141a070438a82d505a64c3445983c30102074409d82f0852b1aec35785dd053e619414a43a38b7e103208bc3890d760fa435786a50bba07cc1d181172a1e1744458840c87470e2435d83e90bba1abc35281f3053a1f5c00d927f11590e261c48325050a0e7e1cf85bf03810e7e0619609215a177414e82cb05a61ff401543898bba030c856829e868710cc9b3429580360f0c73784cd0851045e45b83af0685030e2ee8327053e0a6c00a801b0d5e1a9419481171ba20b2c6028c6502ce09bc0618b76822f1774193829b053e045c194838903820a5416f4389864e177414f801b05360e24b29832905a60a144da802a848b099c1224389864e585c2ee86bb053e003400a81f30bf5030e2ce80c286f70fe41c0431b8c2a063e35c860b0c1a0c6c0c7436b801e22c21adcbe11f11063e1b5835b0d761a944b1860d038209f40c78183020a041c10f800f119a5d5409181d086d70ca4042828486b71a94305860d0b6a0c6e6a8802184ba00842d1430b84d25b7a091c12302420494026400180024c1a179c0010e850bae000881283fb000440841c18d5e281a0dfc6bb294906be17981af038a2f9459e82e5167106f613a89b08367018410e41af966e2f4417982eb038a2f320d4c2e32f0622420cacbf705ca2f9a0bcd24f22260aac8ee4149928a42f207fc93715c503ee47e81ad25710216007860b0c1a22c427c86a50b8a1c3c306800f0c1622c42da82910ba218a446680fb1c0a153c03d96092846021207dc70f001e22c414886290ba2171407d8a0507b2105c02640fb8c5203ec0518fd7061626cc02640fb80f6134c9a680859c9a00aa03ac18701f500060a480011ce6052400080751d4d00060008e7f037a3a0a000c001010a0e4476d4085837a3b9c03ac391000305240008075035e052409f8e9c800305240008e631cb206f473340018292000403acd671ab606f46b54001835206fc27784ed010a00046f8822f00ea1f343ad8e3d0e76370a03ac08502923a740d98eb500ea12540bc4001829206bc00081351b7500060df84ed029206a40d78de5010a000443c8751260a1f7c07f8e991d4206541f1831b1d2a125475441bf8292021475385251ae106a627681491cfe35547398de1035204d409f87cd1b6e39543ad88791d1106f6042800107c61b9a0c2c077001e00f40c241b380fa1d5a0d7c525010906a6042800f007a10740d48185914e4cdc490840682f33b7c4768e30829302140a48413036505260c2808502f206bc1c585731d765f8c3e287b507fa05220d7c1af02f305e41ef41b38d623a320d7c511010906561ec8194835302141e283e507b23a34bf18e7683230f642384185810a00044718e8282f30e341c58d708293387c710411d87aa11d4c1a8bb081ff10dc20f408581fe021425384a506f60da467f84ab1a1a2ac40d481b30da61b1c2018bb681ff129c2528d19010b1b4c25581a903661b1c252811d010a06446834085810a04741f083d5078a03fc1bd8185029236fc6e784e31b52372c2dd83911b76222469f4149829205e4042811d0922000425484a501ee184c2308c98829305e4042811d09220f841ea83c5029206141bd8035095612a42528b29163e2c8c59781c108062cb42ae8389099210dc7584179810a047424883e107aa0f140a484ab09521294208817916522c7c5918b2f0382100c596839f06b505e600085db010a047424883d5078a05240c2837b006a17a436986cd035206cc36384a502f25fbc68f8403155211f468e942713b61a6442a882d035e07f434284ef0b6106be000951d1bd105e604280010bb6047424883e107aa0f1407f818502f236fc6e784e32f7636a20bcc185095612940d7837b01ee06141b580850002176c08e849107c20f541e286d30d9a129420181bf02f2024c55b8905156505e60de8178837f5eec00041bd88f203fc1bd81851d4615e43a89305074a3aec2dd83911d2a357c1fd892282f306141bd8035000217a436684ab035206cc3638de91bf65eb497f8df70d320e4498b411d810a0524acd8000810b05241bd84a502f204740de8085163504761bd84a51546021608e80851dcd06f60c2814902f2129404981be82f305e40a48185095612942018b1f035f2a940498c1282f305240008179037a0e8ca2c83ad07d2003c27f8b1710f6538c24381c32aa2176c45b8401076606bc22b8e8713de1c4419841af8d9a06bc25484a5199e2abc693851f29b6316a1d9c4ff0d5615d444384e6874705e40a481850956129458f8093154906f62528179037a06140a486f4837b000408e902b037905e600084a9094a05e41d1840d075a0fa427f8c21162e121c2ed86b90c1e15fc315871110c90e8e0a48185094a06fe4ba8c0a82f305240c286d3095612946098c2d17fe25d45368c0b075a0fa42a88832829300040a48179080606fc1d195191c0d0e8e00081bf02f21ae42a88149080617a436986cd094e1b1c2528d2b1a5e1a5c42a882d1dc2309a0dfc14902f2100c1e2816f06f6129c25484a5037e0f5424984971a4a34ac6978d19071210dc1ad839f1de260041c5844b1d510e7e0c2837b006a15742648ebb1d6216ec2de435b830a0dec01a8edf06b63ad21c4c0ff030a0dec01a8dbf1b9e0d6e2ae84c8837f05240bc84030da6) (ReplayFast.packedGroup 6 0x5812214c38b2111109e1c8838b1e2e222484443e195420f848484423849e0124837441f860e0cca20ec1c11849105e46096eb1a71086610c89c730ae35ba017c035005e00ec77e43ff87fe04c47a643ff9e56537c7884075acaa01d212fc1510476097a1fec27911e10fd620783f5158a0ffc58d8a4503b60ff425d93710d8a2c7413c854715d602cc973872f064a1dcca288b0687fb0ffc52288070e660ff406543ff80da29121fec0b304f22baa1facb0b27d22c6a1f6c1b72e190bbebb6925284b3457411291de842310bcb40934e83e308a4872404985de171413f826904ca104c95385430e6e283c727814306a60d540e881f10b060f5c12c8f6706220c8c2dc8c6508aa08444918f250092170c450899f16862ebc5638bb31e362eaa12cc5c50a864a9c177814303e2283c39b83530826554400583330f8e06820f8c543141e1cdc1a981d1064a5544005812904fe09a49d986a7091a0d544aa845504220ca47278265047215443e388a103e215ec79289cb17562dfc12c8b4283e30ca413f82650a8607c44668f2517510bbe2e292a70a862b4c026857f064a4c9caa842379e3e4eec7cb40e583c60f7c0a281c901b61fdc9e084d7130a145428c84cb04f2019c10480e52896132c26b8fa7051e23ec062862107da28cc6318c9516ca0bbc11b43ed86aa1ad47db849c87bf016475b43b586460ee206dc1e30226036a18dc0470a065eec18d810887132004403878d0e6654ec1874383881e1064206430d801e04549b493a3028a016c99380cc859b04c482c82b3229d0a564c2888c827b30b4042d3e9180101aebae8251113d017e81e84b680bb01ac02e84d300be1ff47c4406b80d6017c02e8407105e0a5432b870f16b6071c1fb879a80d701746b484d30056361c0358085303a01746b4802b09a602960e2821c80d70174269870f0cce03fc6b4802a80bb01ac659805c80d702940428351066a015c03540a59966029402ec05d005502961a8805f07c60f6413d85bf014a11242e2870f001e0804282864f059a04f4823851d00d504f600784e509ce04f41218c04859b1714387800f04021414327827b089201ac1c48243119a147209ec00f0dc2267451d40a5838a1c3c2e282010a0a0f6402f83e30b7e007413290470cc20a4413582790e1e214c09e898907e9017670f85bf0b8e003c02e80a301420664858405d80ba0214b0481c5303a087202ec00f0cc6199c49b80ff0c5a0f9c004801300ba42c405241858cc624dc3168d6e82ff1bfcc4640af84d627b2035c3510659017e02f817f015e01ac38783b30cc2576c042981d070a0fec042981d030a0b344f641859e9200720bfc17f015501ae0bf80ab0e1e4f9c1d98a3b00d6576a057c05f0e1e4f9c1d98291030a02bc38783b327ce0a440bf8351070502be2e2870f001e080428d97ed1e2656c4b2780af071106160bf81850056518c28d864708a60c344f680aa870721cc0b3827b00c70304203405f82fe018c02f89ed2ab905fe38783e308065f341ef82e30a4a0e0c00a83b50cba119cbd7813719ba0c0c4ef89111456228400c817f03990ed61f683b507bd0e0e38783b3070a0e0c330808530390e0e233838287eb0b8c45188c11142256c0e643df88065f3401595e508ce0f7a1f6c40314490ed6201808506a20ed419a43e58b7e0a421efd5db2ec200aa1dac0a30142161cc0e807487671b843158be08757382c35f43a580aa10021d1d05708764522016c02d2e690e26007832d133a581a1adc8210ad50c3623283fb05790c2e1fb8ff682630abc1d5405d824a04c4375800f117e063402e88b485e30f344ed42d5880e164c24d42cb94c22f745e3829383b63d5c25b428186161bcc00d824501c1075603d9422832b236413f4119a67a209a08bc6a50232065435785d1022e177430681f30b465a5c13d419582321aec35286b90bba0a740068e0d040e045c19283110fae1d840c7838900364b6412b81d524fe0fa40ca41d592c60a0208cc1170d761abc35c85dd03e60754706829d0fae0c9c192800d0036081c621838925b20a4c18683e9282249fc08c89d683ab045c35d81d503820b2c16a82d3009a6154715429384ae0c44689940506a62d9a140cff9028d075614081170d5e1a94149832503a90a4e2ee829f002a3fe41ad42818c6e070408b94ed263a4d1c35d85dd01d210c42dc83ff0d4a1abcbe688872dd25a4c45e816684eb0b4c13a4049a03e248c02441d58b7e0a1208bc1170bba594c0ea83252d26078c17e9617001a27d4bc141d5822e071406185dd2ca61abc19581d5050235d40e042818dd216fc140947e83ab28343cd85bf16ed045e2ee829d001a3834103801b064a0c9c35d87d7269e594c35c8389022e0a4c4e082f1032b151c5fb8c0917a6301c0ca81d485e3177435c8389053a00347068207022e0a4c18886a51fda0e8c2da82f0874716fc20542f18d7228bc35786a503820bc42d0430d922e151c5fb8c0917a6075460342f188a218e2149c5dd053a006c706832506221aec3eb838903e61aec35786a50526212c6b082f10b3a1922178c6af0d4a07042da89d71972114450e8295a5ca0072149c3c1061a133445641178712177435d83e9022e13341498e0d053a1f5c192801b11de0f0a149c1170c1a0e2435d83e90bba594c149945d07e65c2c1f64293822e)) (q (ReplayFast.packedGroup 6 0x2fe0828123025e041c0ef818303a20a2c2bf832d076a188400780bf281a18ca31cc105024604bc08381df03060744145857f065a0ed4310800f017e50347c786338d3a18f479286de8c4353cca3f457f8246041408381df065209ec145857e825f0d44082810704f60a2c09743b58306077c4c683b516f9183e08281070246077c0c181d1051638722fbc3f307d115969e8850c80c309ac03089388a8b076c42745138e121592213c3cb084d130e53b8f8a88b318a4334437b806a130a138c6e10bed09161328270838f15140e340e381c611620dbc51306f500ee03f8244805b00ec0164091836e0242041c1c30105113e0e4844e821f1b94087437789960dda304c5750c65180e1298ada863b05ac18e460182c22592261c253098517ee6ab87a4898310ec26045f78db2329a2efc70915c1176611288d4890b151424245cb822631ba2d3c5a70ef517064288988869707241a5412f825e2542041c1b70105113e0dc844e8b0f07c4114843b0725120e2e282851b621702169c91105a6120a254c2a705664132177c4a921ed07c61778587045e07c2114c3e10b9608bc11490488b97416c11090688b8317142e045c3882a101415281a28b8309fc1aa812902764f54207840d07ae01242bb80c11892254a1a7ca5f069d14f6717853d0cb21aac307453d8b8a14f432989f08a7b1714301853d1c0d16f695d927c8b772ecc52a86f925e1116622c89b72f3d16c6aa785a5a8c600aa2b9c351143906ae0d583d30ae63f622d1cf4103c609e4a0693810cd516561d882188b0f345c8a945858f9e257a2c1cbef14fd08ee21084c9013229820bccbbd169a08ec0bc8bc5159a07b452d4179969a05e45e0823b14022b3212fc2e3009905e652d817917422d3411d8acd27d22e5447f87770f2609e45ab80b304be0c945c2417994b608ec5668b4d0126100c5d394b90e661e7c39780b5289a2e541928b8502f2161a11dc23b0b062e5211dc23b17422d341918329170a2f1433a8a5b09ff076ca38423b969a16145e08a5b04f20c8c5ab8b85047613fc045986908062e9a27fc585178216541948323170a03140f0827916ae2d3411d85a314b6076c5e284ff0cea0684a0686132e12505c5688255229d168e5e2849317725c242fb44ff8cea2d340a6948b09fe1e4a2c2c585169a536452d459585c60d44a3a8b948b0f09e45ab458586522f122c1d3e9177916060eb855d1e8a1b2cc244235906e08d22bfc18303a115e671d8cfa87670ecc330421f85660ac482e41818142246c0ef81812086087a127d03f049e47322b9c2a71f8d15ae38486a50acb18345b945558dc226f45b782dc8aa73fe429fc03f00de2854084402f805e569479680291f95009e7fc800f0a4a009c05f85630306042229dc4cb09ae18a47d345259a82149204dc3e1013600dc7e445259c8a3f2c01890508a47294c5cf8b63174505e63b9878d04bd039607281788a43167c2ce96988027004c00487ff1fae128a162c5230a420b1412791b2858b0b142919112858b51a4162452394420b12290c2c50b8a050c80442c58a4240042908a1d0a4614947818889058914961c88523a016148655385230a42094c8134523933214869c08a1c8a3b48b41c5925089ff20249b841ef8e12518c1d981ef2fa113f67b5963489ef1964356954889e7171448f43a580b60e920a3c4ef028e0fb431e44ef8082011c0a344ed838a42b4b7c44e78bba045c30b431b81be176c18d42f184aa0bc2271c0491e91137e089962889a7078c06d8fa516f5132604a80970a8d10861fa8b890a8d0f260ee820d1629063638683250a95039617183d31e6d007e2648f71031a01643fe80e5084213247b8818d2896134c13f8265003e46c412e9247248a487488884fd0076401cb63960526061d4440e95170a5e279a072c18d09923dc421084d3243a512c888803b0b02278420992a704fe48c48d8900704ba093c29d83c91a8e05bc07244d38b8a10842648f71031a512c02c84d30b8e491466384df007a286cb6384e108065f3491444e18a62303226fc18d099238647b844d3a222134c92385ab031a401cb63883d0a7214dc8d888af246106362648f7109be444427092470f32138c90e818d110a16ac3aa881f10c248c491489072485138e26f84e109a6286a0c6c4c91ee2137c13f825d22da491428591110f32138492384f71ff24c9c271803f024201bc145804b031a401c50d8e4289c713247b884df050a078c8888799248a13847d283ed1366206c50d96c70ca2282cba98ef31311138626f80490b8a2af413f44df89923dc4210944a89b74d0475b44d39ea6490a264c067009912ae20688c3081d02360468f2a8953566488744a780762652252c039006e590a24acbc717ba2984bc88bde891f52949dc4487912e3ec482e824f20e1039e07396c289070a4418a86f288ff450412891c688fb094481d43d385620f4a238d0ad261222ca232c9c702c225a2230c1db0b49117e233850e88533a14ac5442789ee095456e4423adf209621f0d08708460f8484a4423a122108c7a98fb28847424c1c890930852109c21144299e2e424c848845f2116241c214445f9e2e424c1e6853707164224444904f08be0e9c1f597cd1106399441e445f879a00d42914455881a04a409d86ed25c9108e827825508464252229d34b036a) (q (ReplayFast.packedGroup 6 0x10dc07684712b2603f40d2897701cd03f67cc93b509a208b49334025809e07cc39f803901f2033c0278005004a177408b845f0c25039e93386c2804b0014009804f00721cfc07c80cf000610dc3ad878b0e4a5be415c802501ce499cacf86ee81cf3cc486d9505227d009615c82c7004a3cc488780e705f218ec9c840e7846644fa012d267004a3dbc25e8f9a804b3acc116923c800b004c02780390e7e03e40678003086e1d6c0768005046e531489d9267045a088c00f88e1231d0016009804f00721cfc07c80cf000a1d6c39680e701fa00940f9c50309cd03f62ee982d2a3a115a073d60112ba499c02688a90c3100967cf914324ce08b4111801f11524652009c04f03e600e439f80f9019e00143ad872d2a9603f4c0b80e7004a450c6e6847f2c2a004c46d85b888ff079c69e4025aa9660b4012845788ae37347e885972939115e2ee81e72b2e095a012d575007a009402c94a91f690096aba803d2a9607cc23f845729d6016c01296f9124e5a0222bc457202911feaa585dd24ce21ac49a93fd0815039e39f804f007203e406780fd302e552c3ad847f24ce3734246847701ce04fc241954b09da17ec390857089db28f4254c5b52721123609f8483159e387c09788af12624c84246447f809e552c01c873f01f2033c07e897708fe44b41c5914a88ff1cfc01c80f9019e013c07e85dd08be4e421bfc40f105e0dfa07ec04f2a9600e439f80f9019e000c21b875b01da03f489e96f9038a4e4207ec0fd08fe120c09f923f097a4afa23fc5dd256a565c3ec40fd9b9a094439081e7238a3fc4073d391033e13b2027c0390e7e03e40028003086e10ec3ad872d01da148430f84a9090603f40738765257a3734390847f009e1f0a073c43b0c3e120c07e85670b861c8421d848301fa0944b8585e70bf211e4073904103aa26922fcc42f089627d401e85f88b8710bc225843b22660e2c8a94567ae16187c21d848301fa37342e189a31fb211e401e89f489531d6c39f80030a42187c21b843b09524504217844b188d12a63ad873f0006148430f843b01da12a493344af895e4952254c4a90acd187e076843b22922234933861f003e392411288a92331187e07684bd1c91148639f8003087603b4290861f1c920e2c44492928c3f10ec71b452180721cfc001893b270214822fcd025071641122e1c3cd2939160e2c189cd1ec9160e1c6839123e915fe7af839123fd148621b843b01da1014254914707223e72254c42f0896131a238c50319dd118605a858f08c1110e2218876888b1114565945f17862e4c5d7844515962eec52c81db06462e0c5b686750bfe54d2222cb6d14b2074c5d78bbb096a201c399880326da03dc0bb8b4a84fb02fc13e444385321484548417f990a29fc61e80b302fd102e493942285b302fcc044181860609fc388800f007a004c7eb82d9295227d49728cc72ea6102c0c0847088830c0c0e2827f0e22199c49b866307ce5d8420688d901823d2418b8922884b0d6c07e44218b9655121adc01704aa3c1a186c7112fa1051e0f1940d028d03f607e915525aa0104037805b253a0c341c5969e861b03f4a25915481fb4b3c9438135027e04ec20a925502620c3407e92c325aa0e2c94e95530896135caf283fb13090c36967813f24aa08bc96a42e99e2210ec79d42d7864209fa0d8c2d71a7104f616297668213037405f8108810b0a1460d80850a8e30b4191832917be2fd4bda8c34810b021461a8a6f03a6306c61684b510064db409e842117bd021653781d3010a308c6169501100a201c40687f30e661e8cb088c01061a30cc17481b1021a032c5f6806708d24d5a186d501100e1ccc401936d100a1fb43f980851846306c53781d3038a2fb45ef862301ee17fc9c58443035a0e3406542e9810a308c60d8c2d297e30a4348816f0c3e17cc22387f508220c745fa42b1a8e61872042cc2d18360d6c2a3808505d2078c1588c3308ce0c32158c2b117be29bc0ed988910064db4210d6d529e90ba630d86370c562fb46199889100a20fc5ef82e90bf2192a1adc2b1065204f2158cc1b186a0ac42a38a6f088a2f7c37c81db0976200c412936d100a1fb444d857f01ee17fc2208c8f2b1a52ac33786710fd6109427a835a861b214c181830c856329bc0ed82b105c651d4600830305fa30cc5f6965918350ac605f8a6f03b604549dc8c1b00ce4dc44038733019602c440a8bf52f6a2f7a11dc4210476160a0d1c1a30b860ac4254463392921992307c8cd0cd113f6aa282d30b9512e65b0834287b72d24b9e83db0a8e2d240eb8a4b097212443438b4309fa5a6c06481ad0166217c59a870304f22d2a25cc3db0a8e2d245a79501100a1fb459b84b916762d0c18e84110881098613194d104c115fe37c86952a110f6e5a4973d0a8e2d0c5a38b490afe151c5a184fd02a6075c59b950d27de1d040bc87f90d3a0f6c5a2457f89fa054c36093ec8acb100c5a044fd81ee2cda258c07b18c90ed61f887cf0d850e7e1cf87c0849f01640b341ab9fba3ff41128fc683072714b0341238656159419a41078b8a411a082c4b1152102fe0828107024602fc40a828b064609ea05bc3d30356005c15380b6817f0674307812303be0414083818303a20a2c3c880bf281a0664097c8eb049e094412a8ff4817f04bc2bf819d0c7202fc30984fd249d) (ReplayFast.packedGroup 6 0x3c453452197ee3034c3a8c0a8a3f29449f48a568a2729a40368b3e891f02fc24744f7817e5aea278c53309db1424285917689cf11ec24f44e19f024a541c8925c885702fc3f743a38522114411b435789e2202a174ca8b13aa0212069c0d3125106ae29b824d1ea234dc15481aa84633f948c6842922b108ae1f185b884470f14055414988d2007a075c0eb074605241188e48829340dc7bf40eb844604fc724906701d64ddc65a88fb060214c406240eb844604fc8338059128228f4075822b0b8e22340a486e5052211dc215422b827e392402c8941027e22340a48a3d045655149e0826b09ae10ac23c892481d7223407588fa845704fc0a4830129da03144a5852d05220d5cb2e422384560ba42708223044a3922111c225044604fc7c144e18412161a174c22b044a088c10485871c9204fc4f98632845713841d1813f05d208ac89283a3027e0ba411582090c660e8c09f82e9045610ec82d44e1a8120f821d1c3a322410ba61748f2c88bf3fe422f42418482319225ec2e328e91296322817885f33ddc7b482f91e051236295852f02f10406303967681af035c080447f833222fa22bc5190ebd000631f86430c8a0002156c2ad0f1d113e1e694d4888360e42e2900c88131fc488b4405855e0a8c841438d825a00fc0998135001e244c1fb8ac086f31a04c06436791fe1dba1a0c4a520a10be64388f4e85df00549a08b96856f35d435a428982ea0a120cbc39b0c21060602482c482eb05340e2830303c605d402b83291d5e06045358c1903b609fc5f98be917ae0a245a190a90a5e175c60880c11522477a0c0c1750652015c0a68181199a3324a6c8a94830305d4194814d038a060465e8cc129b22a4a0c0c175065205340c08bb3175a536452a418182ea0ca40a68181192e2a0ca6c8c9283030c0c05f8057038a078c38881f705ce0a2451682c71196044454890f7081a53144a186631e1e06520bac14d02ea07141818711148e151c5818b230e06076c5638181064a2bd458481f705ce54e414487810f0a0adcb7285e92fa22c820c0cb230a8e5364593417584fe06040ba8c1f155a05346448d1e830305bc18181e30e220c940c08467032e103c20685a91326055406a85df0c520e0c1c3801516d10606181804d001e060443a84410d7637ac2b582cb881e10341d783e882eb05d40a68b430b022eb20bac14d02ea2aa460c81d30aba024ca5842ab93120c720bac27f029a071437b86910606078c38895010b0220144018807125624b45f48a6b0f0a20944168bd705ce14bca22942b1bb20ae42c4858b0b1a15642b093a5018217a42f797d10e96305c4c487e729ca0a1c15582ad07c252aca0682ee829b05d40a682f919c105d61658d22829b05340ba8b24859705345928085155607b468e414d9556053467081d928be348c37d8d1d097620343d1946c829b3474a2f8d230df22aac0ed83411a4232540a682cb00ae07142498ccb097632fc68d88010f1a53c21a0d45f1a461be4555952b10062094a2f8d23029a0b2c2498d1b0ce64ec464a414d8682347417c8ce10596517c69186f9017e0c8c66586751556076c0ef96bb0342346c0a692ad303e15441cd83e886830be46708d1d0596517c69186f91556076c0ef800f0116061c85381d101621c6a17cd3e91a3905d668e8c9503c62aac0428093064a332c0a882f91a420c0c0e28cbf05120214222806d03ee0b9c0ba8a2d01da232c5488f5885f32aac02f806d08890b2e60d8329088a325455581f3012e348c67a97a10ee220243bf8d1c858f02fc9dc42b98d821b2c2db42638dba185a11bc05b17c1082e2339341070d065e384827f032e150c2ba88650a8218ac28f8408832f003c13f8709032e198c1b3840e832f1a8428940a5a8be02fc05285c5031e065c6a881df263638fc2ef813f065219f433f832700ba293c572846706423c74be78378814b17140c781971aa2077c98d867f00ba16fca06820325f206842658009014a1a2a0cbc1970b7e18a435a4197892e101c2df86b50e120c9c370862d0c5635440c581971a72274446c41f39732103c54f806d1a9a334467982790fc628fc39988070e5e1dcc0ed80b3109e33dc0e28cb7041654ac3628262836702fc6f9407f80fe021c20041a584d6231c0d940fd8386527a07cc0c511a22cda073c4e1167d013e0628ad905950096aa7939713a1004e0f188ba800b1c44307400380721cfc3ad8003127603e421d8437019e00142028013004a47ec901981708ee013c073954b21fd039e02c8a3d01ce007c25e920481cf258c4a082910d5a184a027c73f000610ec01c893b000a101401280130eb64584aa590ff24ce0894902402580261cfc001843b007224ec002840501f2033c21b875b01da013c0128483302e25dc073847901fa01044fa40fda24e03f4933813f04b23c6425e916481fb440c1c590fa81cf482c1c591f2809f033c01285db2aea605c227844d2fb2013c880920b097a04fc46f404f88ee11e409d813f124606f41a084cb09ed00968ff80252a9643f2012c4bd027e4762009c73f000600e449d8005086e15fc39f8003007203e4067843b12760014202875b086e004c012804f12ee160a027cf6121fe3acc90240258bb65472009d2031ec647f44bb838d23e5001601c873f01f2033c001875b009e004c0028025022e))))) (q (q (q (ReplayFast.packedGroup 6 0x303a013d38100f2008c20180d310a605fc0138cb301d202ec2e28a2f010601fc11882af0b7e0244094813b0daa0bec2da827902f502460138cb30b8a28d2041c0271966171451780790046100c05f803f024204b40d382fb048609e4195407f804e416c65980790a4a1714517870f0c7605fc99395031e1a3194313807f0106117c2da913f22a64de46628dfc80ff01e401180d312bd01e60bf8027196603a405d85c5012204a409d8135270228bc04181ab00f24544870905b05760a9403f827911e20bec303840318c101fe0bf807e80f317146598027017603a40bf8091026a4e0411882af00f209542fd8b5080f301e45a841aba2063ff412a9210812302440bfd381035502460138ff9264e32cc00785c500fe09e40f18147145e02442568fa5047501fe44880ba804f4e0407481cb02fe0a0c993802700fe02ec0d5824885073fe499385c5017e00fc09694a90c7a024418b816d04f2236414142499f4a0fb4448823b8e2609e40f182470492206c6b6417f80fe02ec0748cb3004e08ec32285c502f205fc452423b804e072c65980e90b8a10940bfd40d028e3e940b34027839632cc2e2802702fe4e04212417f8b8a32cc09a8027047605fc9c0848684774e047f6417f817601fc15986450b8a03a465981cb004e13ac2d5843b02fe4c8c26087ad0f52205c38c8605098a4e04452417f8ab605e2013c135027601fc0e58cb30176171414989230c7a099c01d804114e623c413d83110646100c0d18027018a08ec0bf429380fe02ec0488a0f04f21334a2581ab1121069e44e82fb280a25b4125407f834e4e0403f41a78396199c09a813b0252377c31380230806034c0e280e901760bec1338923034e283c266944b03460a4c5a842fb913a3fdc4ab41cbaa96072c03f93272a06552c0d58ff90aa6072cb7c80230806034c42980e901760a4c48587cf12be3c342da429387260e2c1ca41cba64e552c0d580bb112209e40f181cb048e092419295908397552c0d580bb112209e465980e90b8a019c45281cb02f21a4c1a2805f00b613ec149809708062d4a164c0a5150901fe659802301a601fa141c331080e1c2c0aa42319f7a09548654083825204ec0418311007607420d5c0e928fe1b649ef81ab0b8a03a46598f5d04ad06ae1888e61031b0c44140417b9216161c15f411da64e508a074c0590ffa03a402c8265264e5722074c5c52fb228bc7f680e92cca1682074c5c52fb2171c2df8fed145e09ac1c5825711e604a409d83a3189232d205dccb3270202ec2e28847146e46dc4b0838b04aa48b205dc0bb0b8a222450e40d3aec2100caed84672bc902ee8dd801f025204ec36a85c70745029e491922880ff17141648a2e804f04044be8ea510c5008e203807f01a604a409d80270936008c1db86ec80471c3c41780d300fe009c24d84a10d0216d42e282910c4e0e8c09d8467026a008c20383a508024b947f981c30a0a5aa4053904701d206340d18a26804f034c09d807f0e1e101c2e280a500ae56fc49184a307ee03047f980270cc614142a59046804f1c3c02e840701a604ec03f80a52b7e128c7f980271246030405d83f7026a015c01181f308ce20bc32985b518ca19b42f185e91ff2585421085230b8a449c0b785ab114a0cfc2fd8db930b206ac112823081a701fc011870f105e101caed86670c5a5d840698fa50802156402b8aed03be4ecc3ba94c5198e04747a485c503e6423c47b833f000d034e3338f01017e52cc141407f8aa6008c387805d00fe09f41fa95db2ec2189c31693a70cce3c0441784070b8a16ac1f68fa508024c9c7fc83e703e6143c3ec90bd091603dcae383c12a9604bc8a18535159e55f203fc02303e6119c09a870f00ba20bc20385c50c763fe44ef85330b7a2284329807f074a3fcc893802727ca08bc06981c30802553c4c9981c81a707cc09a8067124612240608a5317362e7c5a98b9d02f60bec1578efa80ff0fdc2428922804720bc203802303c61a741c6807f07ee034c09483571245034e203882f00461a7403f83f3071a09e40e2954503c601740a3802701a501fe1d28eb700fd034e02e86670b8a101c31d83fd07ee2ec42ac819d04ae034a1c6c5c5004609e40e295451ff21a7402e882f080e4b6402e85c510960fcc22483f70e1e019c09a855b1246277c24286e10ca6189c45083ab175a16ec5a140238e1e017441784070b8a18ec01181350252119c09d807f07ee248c1ab85c1090a1104370865309d622844b5838d1fde3eec80b9041206200e4657438d838a1c3c02b93b307ce059a1abc40707ee0fcc2b486ed05aa0294adf407f80ba18ec2e285ab074a04048028ff3004e33e4745822f06ae141c28585090b624b94a3e84ed23160f347f14023905e101c00795db2ec20e3403f85610ace4b9420082490986008c16a4567a766015c2ac456180ba11662e292d8871b4e9c38784590cce3c0402e882f080e17141c692d92bb65d84387882f080e3e94200855915da331c0b34559893611d4141c70f08b2199c007849b0b262374141438d801e02fc01f94b3071a0e94425854f1d2e36ba1c6c38d07ee093a164c5c5059114ce4bc957509a113c601f89a881a7257c88d85c5224e16ac48f81fb0ea21d4c38c80d3079a3f8429992ca81a713c492f918124e646f4850835d01a5150e157847c8a83) (ReplayFast.packedGroup 6 0xb6253802d0681018eafc893506a202ac0c3819900ba003c3cd8c3e801f018c00e4005801e0012009c00f002507ae007892e8023003c00841cb801e18220d8c00f1a1106a60078e56834f003c8534193801e385a0c4c00f135905fe007894c819b003c066417b801e23320b4c00f116d055e00784ac8277003c45541218242089c116904882433c24788411d895e446208cd109056a4892082c967080a1022073c0df0a7d02be31589c88133132404c8a48808301042d2406b80d6531413c806b06a2045c05785cb04f201ac08b8351015e2dd419286a511160d4c194870b005612e44d8834302d2002430a93411b0102be03580af0dd20d44194870b04f20d4c1d880e713263c040268105004e21ac36f41058806008a073c06b0b8a0d44194870b04f20d4c1d886bb003200ac0828403004e3e3c925900d01cd0416057806b04e60d4419482790e1604541a983b1005604142788144820b0d44194870b04f20d4c1d8806b015e00ac2e280190d7609cc08b86910b56113409a8027009e101c2928f8f12ce0f1488984d1097e43ac5c640af8e1601ac35283e480d709e4192870b06a2078c2d1806b015e166449b81850d3a17440158023088604d401384030346106a057c3510b46078c13c85c5064a006412380af0ae628bc08288a502f2191400bc01706b60e82082c3510b46078c13c85c5064a091c00c80af145e15cc194870b0b2a044c0618141090e3a9421240af80d60d4419485a303c609e4192870b015e1654701846881874d041dc9366815f1c2c7ae844301f2068c09a802a80d70d44194804d09b60d443338325009a168c0f1870b01b6110c0d1802701f100660358c5d003101ae0cf8019803202ac00c80af126a0804171870b0b8a0c9c02e8d510332064c0c383292b42167c6c286f3118e044c06082db04d60b848d293d12aea0ef4035912315d23d1cbb38e7d1cea0aa412891a680d735848e595e700d64f92057c019015e001c05540af80321c2c2e28f5501560804ad0832700ba35440c981870652167c01586f304d627b4061931b034602bc22d8a270352378a061c6a503620702057c0190b8a4c6c282867f0d024c549ae92e480331a442e283c5015e4c6c4398403040232cc00c802b2f9a17142d583f11e4e1b0c4a782c120ea07e423e822d045e59ea00cc70b0b8a003c057931b0402141448e8cb300ba100c43986831d564f440aa83c505c60074451835101863a4c0b38321037654f444088a11e8e0062061c5c50b565f3410a84c71f121b0c4a782c112e241d476390b7005a49e423e40af815e4c9c0619422815f1a9408280c3015e1c2c015960906850416057801c81873544057c05d04f2041445180af018632cc61f40c3815e04142cf827900ba100c20590ad2c121c2c18281131f125f344b98d790cfe0dda057c1050b3e017420180af2c1242b406197cd1282047408c40c3815e041413c80c302ce25643cd40c384f2070c16d8279073d02be082827900ba030c05783051aea07aa057c0a3001e028445380ae820b167c02e8403020a00acbe6826b02420284051854113d90486082804d0056582485681190dc2047634098172e81046638582911aea26aa082c007023903a62c191ef21f24792069c113000e0b1a05dc29d034502b62e28374814f12747a3409baa1e02b4b7c40919aca16d203bc0772845020e1ea81f280ff0f8c0f94079823220ea020c0d30045001e0ef85c500820f1403c800702be128c20387fd200a563c1fb80a6800f001c9c0832904f21c4c02083c5004e3fe401184070aae167437985cb084213cc6de400780fe01041e284070b3a008c7fc932700f202fc2e386f327be020c3fe8ff3088213cc00393910345020e03c80bf0b3a01041e281df001e002402d83a50946246c07e84850c02156c2668549089a22b45ac407f80820f1420380790b8a387c80283f7264e1104c1f85c707ce044c5ae407980820f140118079004e024203cc07900fe1084a3e84d702ad01fe13c8027035d01e603f8d5100f101fe13c807f112101e602083c50b8a019c19f807900ff044c7fc862080f305e45c086930dfe4bc47c7404180f2009c7fc8041012201fa020c041004e01e4041805722fa4e040d782790d3a108465984f7159e1c8a041c027013601e2020c02700f20104041809b9f1e06bc13c85ca810701e4013808301230c8c0d740839ff201fe013807905320a7c08984b309ca1c4c0d740419ff21c3c02b80412c2a02ea020d3810046100c0698853008245f44859327014a015c03f8ff700ae062c03f8923084221aa020c02309263fe40ef80d310a610b43878403014a015c9938027017e0104aa5961522fa062c03f8ff7124623dc7e9407f84f20cb203cc1df017e05bc2e285ab00f2009c7fc801f00fe020c24b84930312100c048870f00ae034c1ea80412a96585404d912712ce11b412691b680833fe402080bb8db61bca048c1291ff2077c05f861302920104b858adf053a041426b85e1057901060d1804116a9020e03c807f003e3fe499393811966100c05f81df001e171443e84f707d2057c487927f0786137414f81a30b6a531a03fc067004e29845ee947517a20ca42018be3128e2f5203cc07904f2009c59f80230a4101e601380671792302c53480b314d2076c06583ef0e662fdc403832926e2)) (q (ReplayFast.packedGroup 6 0x2e440a9806d284a024c5ff40d5814a050c04c82e306921e8439a828527d203540838ac900da05ec2a3410786921e8439a874706ce4e64049976727d201b443680cb035a4e2c6458403190903569f483490f421cd45d68b2310da0d9c683840303e502e604c865701aa02e404c40fb9b62082205cc6571b62119c09f87090172083435486b50b3a1af205cc5bf0d6a138204cc0210e1205f423380ad019205dc82a85df013201049f480fb01720fc207dc6630db6008c9c0813507aa0d6428288770622041a04cc02102fa1c24331862720aa05dc064809908ce029414480f701f60b941f082ef026a3c3c1f840fb813205dc9f48cc30e0a03ec5f5420d814a08260108709137105f6010866682ef032404c817719be03dc5ff809302fa1d1439980c700da2e420bbc177013202940a184b5100e1ccc5c5896b00da35720bbc099014a050c06480ad00421c2407b84b51006201c9b6873302fa1ee40bb80951ac205545fe418f80421c240aa81f28133029404c8546821b201c4168733100a1ef4036852f2eee031c1cc82b909ea0f3401a8603071102660528143019202b401087090656063c58a8467038a2c8c5948b050c4a043417283490f3a1e843f987d5088e0e742088b2b194605541cd83f506d202641e7418f8e1202b401080a502864fa425a88050fe6063c7f783f502aa2c3c5898467038a2c441ce8b00831f02940a193e9148612d44038733018e01b456140c9814a063c064820915e24fa457c42098e120084052814304123d6c00c820d151231f404993990f420d2417180272fa201044d3420d896a4fa44038a7d0e66024c9b19742841308249f48c8914f908265448c7d0e0a03ea064c06b064a063c05280ad01922be45448c6b16d6074c04981d982a201b4a1240c9814a008438480c91516290453d8a4d0e0614bc0eb8151309e12ecafd8a7f1002201c36581550f1a20b41878a872eee094ca9140c9814a076c0648aef157e2bec03693830a5e201cafe8733105a1b2c063977704a60e22064c1db012612d44038733018e032403681ad25ea11120c7c0a517ba29842a38ad9166e075c9f48bd100d60c940428bcf27061c0c29791e708c205444028801100e5e6c24a95fd06e62f543b1878d0e6620b436588d9061e031cbbb8209046905ee0a180c7270a3fbc04986f508062c7a0b4c09303b100860108169009a0d44142817b0c1618341b580211cbe258c026417b8c1618341b58992804300840b4c9930c1a182c0b4836b081900860bd975302f6182c306836b00425ffa0bdc4f90d760834305860d031e3e9c6ea853b0c5a045c9e0817b00d6136caa58ff92aea14cc47b97731ddd05ee306860b1f4e4e9c13982490c1a05ec0c7803d28464c244fd42738c1a182c7d3817b04921aec165420d8d4a1c24139820d0ba20afc352827312c616d400f42738c1618341b58288841b01ac0ba41ef822618820c5c6d703150206040830a837306e41a541eb8b8a38ba0e6c51b03dd072e38780fe8383384c0d141b384a610a20d0c2d104e9062e3718554811b3ca404641838b8a25ba07ec285001f04ac007815d01fa062c05f835103be060c6c28c3f118e101c6c284690c6e0fdc1fd837f08ee0eea0c1c0fd0256101c2ce84990d6a003c0ae80bf06a236146ba8c3e82c714c41a6412b8806003c05f812b05b2602c7d1412b86a203f40ae84970b8e16fc0c5812b0f3611a46c2863705220cb400e826b1389003e0ef80fd031618f44928127027e05740cf80bf06a20b8c6c2800f092e124c0b1863708c64c74c0a970b11e9058e3099381015a27fc0e6972111f654fc12b415d86a20b220adc5c707c903f60b180bf06a202b40ef81830592006438581a109ee05740e584070b3a4cac6a883050b4e056c0d9845d2dfe1f74aa780fc82b7060c00c835105921c2c0e584070b3a0c146a884f7017e077c0d080ad08d2117431b815b03821a320e5c0bf03be060c00c81a102ba0d44164870b080613dc05681cb07d10776056836f018a39f42988a34839702b4486984682c702fc1a881df00ae057c0d080630142028c0d381eb060a09ec16d826b02c60a2a0c1c0bf06a2077c196815f0342018c0d389ed06a20b24182832d0b8e16fc13d82db141a09ac0c141a983ae074c53640ad83522a840d88049254e1c340e585c5015a09fa0e5c37d07f2072a0d4c0491b622a8435c82490af615d40d4846883b3054cba14143841a07740ec83c880b7518cb2a845113164cd2024c2490b8a14f46d881b128d2387427185c51b6201240d88e1d015a518c18682848093016c2e2814309c201242e282d70b8a09fc124845104e509de1aa824c84e706c41fd83f9009209dc2e2827304925c94b2a901f0362606c1eb85c51c5e36c449e965305b909ce139805b1b625cac0f18334809317146d88501009109ce02d85c50286549c6d8848e84a310bc3b2424d84da0b4a124cdb100b601320d8c5c50819016e2e2805b09062a846d8840d07ae2b4c95396d306a60d541d289ef0e723adc0a2405b8b8a103470e86a70d662a842ba857b015a16a402d81b0848f06b4c46423b826261741599050815b17142d480c1015a103a118c7110cd108b60b684790cf1089e19e80b305e508562e285ab244646ac1c991091f26400201dc03b04d622920fcd0e704a63f1a0ecc1d91491) (q (ReplayFast.packedGroup 6 0x14dc1e3810700fe3c0c4248f6f00e61e9c98283a908de0e9c3d8872d006a03b42a88f2b14720274aa680b51b91020e083808d07ba15446ee8082811b047c03fc10701be57a408d808d01fa3db42a88ddd00fe3de47818f2b0186266c0159010811b154408d8ddd00fe3c0c083884903e61e9c3d883d5260a1d6c7b680732fba11acb8584391e560234390407f820e0c6c03f8f2b0186045208fc01f153a041c1f886bb033a4e44c0e820a81fb03f4043854d07aa5de4afa983f153a12a400f41159e063cac0158f252afe1d441f89305022a1032083c107023e53147bc411f820e0f847b4811f1e0603f41568f591c22080a08fc201020f3cac1f08f69023e3c0c08380c31e4a0bc208fcf7302373da403f83c71eda064408f8f6e80ff046c03f411f823e0f14b1e411f80fe10dc08f83e082373dcc0a48f69066e0f8400f843702363dba0a4cf691ef210ec1f08f73023f219c00f411587d60fcc1d38f6c820f3da421d8437003e047c7bc40fd9ed203f47bc8107022a10dc00f811f9ede3dcc08dc3f1089605242f181b70b6904560838f691e063d3c129853901fa3dd403884f50aa2377442490330ece0be422787a70f5616bc0b99303103e58149cf80b30cea4c62083cf691e063d3c1298539006a3dd427a85511bba041cb028d470ed24c0c39587cb103a35649a581d307e20e2c76a8f73074e1f447b641079ed23c0c7a784f50aa23774083881d036a4d2a083c3e101fa3de47ba8f031e9e3da427a85511bba041c1bd852f0e52502c79541079e9e3c0c1298071260608fc1f080fd1ef20c1cb0b8f5906123da401a84f50aa2377405981b51b9206ca07ecf031e9e3da42a88ddd1ee604541f0811b01fa3cac061810700565fa208dc1151e9e3da4781807104a61544424876705f2113c3d38151260658140598dc8822b3c0c7a7853904a615446ee8f6908764c8c81987a70b564c0cbf4960481fb17a421c8a9c81873c0c07e80c2820f581441b876926061ebc40e88b90bfe209a07ecf750a5e10f41f8983d2f9a57147b640c38aa2377478180fd14723da407e8f2b018627847a740c3806a13d4038934b036640bc23e881d02de03dc98183e12c0a08fc9a0825d060e030c10b40fd9ed213d48078f4f26962074981960504ba59941f840d5881e035406d806b0e26101c13c859d03c6044c0e280d302823fe40138d7f015602b42348f7b094218dca9093510e2a170442580b10f0e302c5348545181903ee99a811f0c6e03ec18a85e511ca262c70140fba66a047c31b8291037a086c189971281ab035408f863703160dfa06ac1c508d2078c9ab803f264e01bc31e8e19118a046c2f0965281730a8c0744025804a145c3344097881e2a5c05c809919b2335406a83f52a02201c3998b8700da025c06340d581722a5c02e84070e1e02640ef80bf02ba034c003848f00564f2c24c893d08f634e205cccd5152e335c5c3806d111e017c2078cad012e0fd400780d2812f2a5c0498bf680af02cc0a8814f04c1004602b8c7f012e29f40088af103a602e40088af1012e015c63f8a7d0132031429597db18f902e664186f70bae2d7a04bcc750172025a04ac095048e5c5205cc05718fe29f404c8c8300222bc463e80fb020e540461d880125ca1fe4255839b28c231ea04bcc7514fa004457881d3012e031402b8c7f18fa2a34365801115e203042d4805718fe1bf463e80fb0956100463d839b0c5d025e062805718fe29f461d859100222bc40e98a8d18f9015e05c8c8314fa31f44ec801115e254044038733012e100c63a80572709025e0088af118fa02e46418c732a02201c3998096817300445788c7d14fa026406284b7100e1ccc04b8c73080631d405a854516bd025e53e80570c39004653e801100af01b45af401182a631fc04b80fd18fa02e405f89d914fa12ec6408805100e02c405987f30e6630ec063808b00ae09f41f68aed0022124c4998c5f18f631dc1ce8c7880af054c53e8c7d0172276425d80d518ea31fc64080b3187616a440087f90162025c02b892302be05845af91e706e610041cd8c6880af03f463e80b9017e077c4ec8141022a069c25d87ef091e200402b84932851054e04b840301aa31d204bcc7d0172276453e8c730976201c39980c714fa025c5e840fb98fe2d7c29780fa820f31f453e870313b25e6c5af40fb98fa29f463f83730e0627645af806d0f7d035663e80b91db229f205cca7d0dfe1be40628099190502962a9804d00564d04309828f014a08749b3859f1b41029630980a500d60caa052c019000e0b1c05f81be8133026418080b9014a035407d8b151602041c14280a50042100c70a8b0d0fb62c42083c099017203ec0528db100c60fd408389cf0fa2132488d410780421c249e8866081f71c2406a80a5028602646d8802101f605540838c7d1722337c66a806d01ee025450881ad2849041e01080991b621c240aa8063014a050c05c82e3020e01b425a80210e120554401880726da1ccc30e80cb031e289c0d6938a820f2e2c8e580952d1d03ee06a810701f62e3c0b48b3c81f7041c06a80a50286026418080b9004201b40a98c7b196203ec70a8ce30fb6336c25a8805100e1fcc3c287330c4654a430e8373189610646694153814a050c06a815300da041ca12809317a22fec07b96ac820f0354052814319ca) (ReplayFast.packedGroup 6 0x17149c0820325f2133400583bf07e628a202ec56d2766571c0b583f72aae22bc02e879b00463e2202ec0230055015600c85c5142d00b66b78fb9042d008e00c85c500ce4c9c02a802d004600cc80289bf06760f3428e402380aa008c013805d01aa3e3a02ec02d00aa008c013800700ba2ffc0338c0314ce27dc02f405d80ce001c02a8027004600b4037807305ee0172039c7070286019c2a382b114e101be02a8023000e00b40138c2f02860bdc380851f069e2b22016c055000e00b401f806f07c2019c0198023004e07cc21d807300d6302c6068a69132e303a039c0971dfe51d46808163173d01be02a8023004e2c6406a8de680ab4c9c003802d007e04fc203805500de01e41a8807280f304e43878363124a26fc24288530c4e195414a81f280df101c2ce8351027e001c016800900de01e4387836307665d8414889250042239a03cc35100aa001c039c3f500ce01cc03ac0971a022e7c551870128de1482039c35100aa12f404b406f86a2015404b84070b3a0b8c033840101620d8ca3a8d010d3e2a8a02ac0190b8a015409f89ce80ab101c2ce83f70b8e249402a8481021d0156203813f000e4c9c4df81270272015416a86ec80ab006422c404f80321714484402d80de101c2ce802d0b8e01cc013802300aa09e403581e301aa013c31e405d82f21a1c525805f1691013e9c093271ff2595c02789110782127cac880e480ab01cc013806f080e00b4a54805500ea017449181af245101d60378055049d01ce203806f00aa00b402c892506a2059c02ec01900e64eca016c59d074900666598018800f003c0034019805a0d4400c8335001e00b602e802b0b8e00b400c807504f20c8c0f081992f06119203ac02b005a08042e2827b04ca01e4040807520e90206069891680eb01340158075005901e6026802b005a0fc403ac51b00e900b6055802d08063e44015402d805a09e4b04804d117e00ac3db8216805b02ac1e2804d117e08042e285ab04f6100c015802d2f9a0994160894f12e2150c36140738a9a05ac76781832b8d014e007804b034e123a025c00f058d00f61ec822a806f17142d58037222e551c88640378b8a16ac4ed85fb2a8e020a019c08d006a01cc90c8033200200f40569223013a442492d92210e7652a41f09217006e387c8b3839300a6545c2ec875504ba207c13f85ab000e088c38e403380e6012c01a808d015a488c04e910924b600cc91b808113c246ac03c805904fe09ec00385c700d60d0c18a8332810301cc01a808d015a48dc91192190a6e0274884925b22ce0e4c80e8427149620f43a881d30b561d74982827f074e0974aeb8ed480e7012c01a808d0a2201cc8d5809f0102030c13f827b0b8e085402c954506860b441a9831e8187027c2889001013a0f1422080c30992292c13f827b0726171c035805909ce0d0a061c00704fd027e05692230a7214448008071221200cc04e925b2442079412e823d26061dac3a8957f072609ac03c8441120e485c1ae85090e9a172400f8087aca6248a03cc53900e2097411e9303103a1da4395809f273e4d2c0b786910b560a14199835506a60c5418981a1082d01ceae6804b806a023405692232212475403985112002012c01f83e105521c843a8875d00f246ac45788f122ce0e4c12e95d7242e1f4490f4079a212144480080ad24464754025803f07c20aa439087590ea24c0c068803324b648840f280710a72581412e807922ce142c06580fc80f30974210404b8a2240048ea80ad24460274884925b244201e43a887592606030c0258393115e46acc2084208097037c06593030a22400401981e5010e0f84068804b235601c429c960504ba03f2025c511200200cc45788f122ce09743c1804b00dd032e10283610baa035c4118307276646aa043c2050a224004043825d11e246ac06583611cd1032e073921a810f00cc41b91ab115e4ecc0439167060e1e0c06b804b019a486a061c511200201e43a8922101be475405692232212496c0f282a907c2039c90d83610baa1d3c411853523565014507856280f302b49119109018655fa039d1d5006a023404e910924b64864039900100f246ac0658115006e041a065d0010ea2032c62e921e822b07fc15481078e760f82065d221006a02340569223013a001c04285ad0b5e400401e80df0a6e0d7c884925b03ca394c981874f2736174c2e7828d03fa1cbc0638a6080f3475404e910924b63af40ea83e102de03441548bca80e700d404680ad2446486429b835f23aa0274884925b244207947298033246e01cc08391ab022a1d443ac8755260a1cac40f83a700f2027cae1871d0ade02d433981d3019616bc2d68ed50e5e07f428485cf0e9d0456884957f13c20e4a083c08d2212475401a80ad2446027492d9221020e55fc390839305520f8401f80e70842037c90d825d0baa1de2083c7510eaa4c0c40f845281fb486c90f890708ea485c1ae85090e3e1d3c02985cd22ce4894aa2880f2efd037e28494a9242d030e70c8392813b02742098180813b28dc7e6803d2c5e0f8c90f408da70200d2041d16b221a089491a407f856a0f8201ac0351ed101e61e58f86806b00d40568f76806b3dcc0838551011a020c7b683c7006a08040cd8f2b1f9e22e43d393031d7a3d3c293807927361a4420f4035820e503404680831eda)))) (q (q (ReplayFast.packedGroup 6 0x1db4418825b045e3bda065c34711262f745b58a8906522be40e9809f03b101e6011835100f1030e0618a8880f32a240658c93019a01e400f40cd81a203341f040d180ce00cc02580ed0876007c2338b6b1ff214bc929957530b101e6033803300960314295813507c210ec326884510861e5c41683972f120dcc62080792495033600f8a89026a032e01a80c380da2daa05dc1c90ebe0b7a05cc0210bbd0276298809c816302e43614093a0b60acc8a940378a5a2de2017c02f012600da057ca1d055e121a053c0bf12f502960188a8f194a40a4648409f9a0a2a2204ec48d010d001e00382d68133001c1744097800e05d2046c0070299021e0038444810b001ca2f4083800e0212040c00708a901e6003838280eb001c2554073800e0652037c00719e901ae003865080cb001cafc405f800e103202ec00715f501560038c6c80a7001c646404f800e2a2a025c007194100de0038ab88063001c654402f800e2cc2016c007190d00ae0038c9c804f001c13f4023800e0a1200ecc3716662aea007c40f000f008c003812b06a200b46c2800f059e00742cf88f8803b0074003c00f005a00ac003871300d6078c13c821901f611a2003c00704f50066098821f22a9001e2e38007004e00ac007802d0b8a167c4f0832b066a00c409182b7005e0062018c683014a045c4f24019801e0cd41958683086600b400c85c527220adc2348891043a2a6c50e836f002a4d0405d4027805a012c0ce87ee800f171c0078ff9006200649c0802b000e04d4292802719ce019c1698023078a17142d58547035e0cd401983e106de1a4407b84bf020900c6673871304f213f2015c00f00561c4c03581e304f2013470c8219007e036a015c04d004e06bc00f400f801e00ac0339381004e00c4435802d006e008a018c02d001e00ac013804f000e151c9c08067004604d4018803782f2292c5a486ff1db21592018c023078a00642e285ab0ae217ec114803101ee2b3c9c881f103460acc15a8033006e40bcae690e8809f4e040628b3717ba298407c854528fe4f7c43580b10c62021a015c00f005501065478a8914821e5453d400f86a2003c97c800d0012080c26794c5270200b46c280230b8a04ac19a832b0e160554341840312e610c4a9082ec801f00b41718023001e0d4419a832b0d06100c0ad861b009e363c6d59035008227745ff404f801e0d4419a802d1b0a0cac341815b0c6e013c234802306a20cd43858403005a36141958683003a18d40ad863707020b8c00c85c503ba095c0fb895904ce2494b22404f8046003c1a883350e16100c0168d8506561a0c00e863502b618dc1c082e300321714027825712b2099c492805e809f00b42344041a8ea40d442d8bf8805f00b46c29381128600aa016c02d06a200b413c870f005e01040f181c50b290106387802d04f200bc035832303c20714232402f805600b40119381264e001c01382790d3a07142018ff70dbe55142df869d03c601ac387833305560192016c2c90b7e01540168943066a0cac316850c805b013c017870f005a01542df8265008200642e281cb126e005402c8213122228c4b0381af013240d2017c0530b7e195c47c402d805a0154be680530b7e1c3c01781850cbe1c3c0c2813f0c82017447396950191017638781850f3606ec18089c6805f015402985bf005a1c3c010865d0b6a5f344f0832f062a00bc7fc84fc805f008c1e280190b8a16ac017894f07e21b0c07482c1054611f202ac0552702014c2df870f0b8a00ac32e865f00e6587a02ac05300821c3c2df85c500aa0174792865f00de01ce35489b880df16fc020805500ba014c792865f014e1714387802302aa0d9202ec0530b7e1c3c7fc813f2f5e0cd4064891100b9019624e8ace80ab014c02085bf005a008c00c85c5004219742da8f25264e3e142da802106c9014e020805300aa1864029802d13010156a628053005a28947c4405380821c3c9c08ff9009e199c33082e302661c5c0758e50809f008419a404b8046001c029404180320104025827b009e01940158265027a01540d74065809e012c02082e300bf0154bb3404f809e009c6c7405d82fa00846a481350ca6068a025d3810b7e531497c80090096013e171804f1531012e0e5802a808300b402e95e50082534c02582e3009e0cd202ec4672fd6008454c404f8132375a016c4030047008c1a8801900ba171401689cf1096101c011813f183a04041c78391009e0fec2e3800f0f36587c4ac827b0d52254a02ec02300ba0d4402f800f01320cd202fc02306a2025c1718e9e80bb0174007802280bb008c1a882e300dd008e016802300ba00ac203893d105e035402f807328c64cd401a80190b8a5fb403a836d1bce01940e68471039501d659f81c50a4101ce972827a80bf017c016802300ba00ac203893d01aa07146f3405f8046017401583f100325fb4162851280bb00b400c85c5200a00b400c85c50202006401685c51096008c015805d046601341c78391009e1b9ca318863015e129202ec023005a00642e28c1c805b017c011802b2b1e01cc02e805f0e2609e406a802c80bb017402f80232b1e06bc1f8407380461382037c09707ea51d45cf8aa300da01d202fc40707e6008c00c89a700ba0b8c1a8800f1bde132481a405d80ba008c02f80190b8a0db202fc05d0032) (ReplayFast.packedGroup 6 0x440f083290402000401581a3033e4d1c45083e1007a04ec4f68039009309ac0134039800200ac10081a300220784194819f268e22841f0803d0146028409d89ed00920a7c06783c5023200e40b7804b09d24e3c1b8404b8142028c46281e10022000401581a30502009c06081b107b20622024c4d709ba133c14b885d032500f6046809700020a6c7df8a91058607ac08e8355056a1394874911704de15742be40318efa25c2015c0bf20864b6a008c01100560c8c45f402b840200aa016c0c1004d00ae0088323064a42b4b04800100ca01dc01585e9009200b40188027007a012c83a83110769012e1aa8353064a012c7a4981d0709012e18b8271096100f604380ab0116151c5258b4f0dee225401e8b468063009c0008277076a32d4a318277266900b6008832300ee00ac0328001215a3c94013835306aa09dc13686dd076a146c65a805b2f9900ae0008065004e0c8c19281c1215a0d540d1824d1e9206c412e80ab078a0ffc015802d00623f3408e9323056a1e9c86a875d041e4452018c13104760acc1c89152805b0ffc1f0813104760e44049402b8646151c0008065004e0c9485683550346093401583e1082a04845a785ff168500ae07b8f25168500a6032804c80230194659804c80070f1400740018002000c5eb4001805a000c0008a61281e20343d18029002206bc3c4402980062cdc000802d14c2503c4018825100a1fcc3de80290a8e02141918be3179e19d447493a5018a071434e8bcd15b22f642978399086a0f42014c031018a03240158001005a00a4077803103ae4e0c2c88807105a03cc1c880c50096000c077806703ae4e0c40387330fa6023c41687032a8620043b993890a7201c40f48591100a1fb4406804f01da05c4113810b0083078c1818140805300a40008031018a00ac02581d7005a4e0c401882526da20043c68773100a1fcc0b7800310fe2a3c0208a7b02a254c444c93f52e1e0a1c07880f522fa1a743938a790a522934028935e8053000c5308307000200ac016859103ae4e0c403882d0e6620043b988050fda1c0c001938901661f4c077954301e607a4038853900520e4402780f112320982027d3ed087e0d8402b404b80024fa4008402b809600ac02780110002075c0169383101a1e8cb1080112c222a3a027c02b0062031400081d7005a4e0c40087f9100a1fcc0018be30d3a07145ec8bcd286a188c5ed837300e900ae018802a8097000c5e3403180620f1400081d7005a4e0c403882d0006298448c8915166e14b42d9884d2f4e16342c585f30bd900c6000802d0e06000c530809517a500b604180038002000c0168581006232245474031800200b4381800302de008c05683250096013c0188a7b02a2014c53f83ad28ba0de424895cb02ca08b4045980e80a7008c192803114f600b400186c90001013e0258023064a00040168703000632241aa835306a229ec54381510cf64f5c317880107361e34a458afd14ea08e49728f490aee03eca31404b805a000c000804b0b1e322452694450a5a00aa025cc89150100c60008003191200b6001816f0132013c011800103da5d0c0188151064a0152015c0c90189000e01183530002000c025804f00ba0ca4191803100aa19d427f802d004e0304015816109260eb4a3d81d101c64b92015c0270096013c000802306a20174194803106460154001802b02b21dfc400878d0ff254c457e8cab050e08e41cd8f490aee278c972404b8046014c0258a4106522a3a025c053004601e41948b7100a6008c03c8323065231c4000804b00d101e6011804b00a62bfc1928aef00022afc034c10d2705014e00094d9009600042ae802314820c8c53d8675282d012e011800103b6013c520832906462a3c53d855d149a240434d40038046000c0278a811482163c1948323151e29ec33a8904800700040ed80030096017457987030b1e02d42af83f500a612447a28afe80a7000402e858f03b61c0c05a855f07ea008c1aa80ad00a601a457f83330aba065c2dc406980420552029c05d000203148328abe809700040118329009601e4029808b080e058424980a680a7012c01183290002076c2fe80a4809705840118323065200040ed805500a600c433a9471005a124c37c80b5311a022c05340038002076c011800300d20ca4025805500a600ac018867502b202d437c9371255a2004c4682532a21012e000804b00f35364648404b8b1e012c41880791dc2327a025c04b000101e62c780010e061e4c4188ee12a4a31c457e8253014901a6000802303b6000c1a880ad066601745798af715de1c0c2c7867b06722afc03c883105d637e430d80c500d202e203cc05d00971c0c481400386460c9402e8af713f22bfa000c02317ba012c0658ca50aba1bdc03c8983130e02b406180c5013e05bc1918c6b067219d45b584730a5a16cc4158829017e1ef441287b70d2e019c00085f10bd616342c5874d0732000c865409f81862f741a9804b019632942ae86f700f22a2457c809f03a63c6ca4d85fd19363104645965701822dac0e8811308e5030e5ee804b0196329403c8a89019a31ac191809f16d6030c06340d18c5a08c2066cbdd0096032c65280c316d619d42ae86f70a5e5ddc34e81c5105620a464c8c6719261ef43f9882507320f4421a8696818f031c2ae87310e6a)) (q (ReplayFast.packedGroup 6 0x29b200dc0130056006c17181e32e56000400980430036097c0928355010e0b8c00b80ad00163e3c0c583db14962d24bd385e90bea1afc5a7401b8aa6004c0159381002e004c021800b07b6452c00082af2189005e00980430016008c05f8083004e0c8c014802f14962d2400b846103b6006c9c08ff91682612cbd382e30b520dcc2f4803d00e500be0098023005200e40178351006900be01780bf0016010c9c08ff906a200041918083065225fc6189615006d00e60158012805f006c015c2f50001006e05f8323004e002c04180430d9e076c532801b27023fe404186cf03b62994000810314c60bf40f7827712fd006e04187b7003500a605f83230016020c03387b7002e01b45328a6d0037298c0818000802f02fc005808314962d240ed86cf05c61fba009c0270016020c0058017091a05e40058c2f14e21c0cafd801300da175c3658373190230549728075035a0e6cc0f8c2a802f30bc0ed8a70802b02b400d401380da479a008c613006d002e013802306a2004c014826706a60d54006863b008e0054008804b298a50349e581410f6e206c088801700160c64000803b110e00ba005c00d0c76263c01c800b27ed00461a983550056004403d93cb0f6e206c4c7404b801a005402180ad108e285c0068043015a18ec007805f06a60d541f983e9015a00040c6939103560f4c1539152808f0134659800d008602b40a38a34808718ec04e401595ae04fc9c0800d0c760054021824b017e077c042802306aa00040c695910345010e00a83230045005656b950304d2099c0118ff906aa248c1d1831700ea05b2006c023001a5034023800d00560d4c1a880150e22010c000818d00964e9c334804d00a218ac11b4051815a48a44af911b05460954903404b8ca631940e7800b0f8d010e00a83510e2202b433186290a0a0034186817f004e099c1218039001202fc4c8401b80be17dc007400d8002006c006804306a2005438880ad004e4c9c7fc8cb3038a1a74b7c801d18ca0c841a2401d8ca65d842c292288037010c00a802106a60d443888027009a194c00e8c650482006c44e961500930004c0e9655005d00360218351002a1c440568013270258042818207001a01240f396152df2026c51483152d2e221cb2a4049808600042819381002a00841a88711005e017c1fc8262808f004c02f8f49004d010e1a98351002a1c4405686db126e010c282804f02fe017c00783af031a153a022c2b310d1010e00a83510e22198c314830d007500e60098387007100ee9c0800125f200241c3803180620fc200ac015004500be4b883f1054a03a200ec0130051005e18894b6802b0d440098027002a0ca405f832308564e049938ff900be3d2446c824b09b213741509591009d005601381790026005c01780151e4a017c7a496dd003a354a017c179015a004c9c093270bf6508c2b8801d805e157400e401783c602b4009870d064a005c9c0855319664c9c7fc88a50076540c0f7805f04d2263c40d88d907460fb200bc0171e4900e6039805e8033006488b807f24a900a67a4805e802f017c0a58f48802b02b40098f4b1f51004e011800100262784056802906a20d541a980391286012c24382a50566005400b8a5d04d62dea01cc01300724e043db403986a60d44000801313c202b4014804b090e0a941598015002e177416896530092074200ac0af03f20412002c4cb09aa145428c80050839004e01183510072004c01f804c802700e401189e1001e02b401480150026010c01489e1004602b4a06804b06a2000408480b680874e441f4401386aa0d449d3843301a20d449e080128073010c00a81c50071010e0118353015a00a400a835113c2010c022803f008e0db2022c1090112115c3e3404380460d4c4a180431376087400487c68087008c4f080ad0a2a0a3c0224039927a017a014c2010052008c0088351048a104c02180ab2c7a00e46a74043804e3d4c021802306aa0d4c008802908fe0054136826b0b8201440c383290142028c39e8e2900c10146008960900ee0ccc35287b7135500a670f8028808708040118027005609ac032835506a6010c027c1a30001010e070824c802b013c9c08065009a008c1aa940d298a010c1ea802704da014c07f801500a2025a029c04f270201947ef802280a31c54450403985c600e2027c8af00860f5c1ec83d5025d0116015835106aa012c000805101ba02da021c0450086013c05580850c25013e02194c5008a02b44579391025d01160118ef3008a0d440268059198d011602280231de6010c010802704d609b405688af0ca602440e3835303a206e4097865d004202b4ad080ab00560044b0a800100720414268806e8087010c022c02306a203549c08045015a22bc65a8a28808b01f402240438086008c457804f015a0d541a9802704da09ac06c805180960b8c00082d3016d013e45780ad0096005c24382b30001012e2b98022808701f4ad080a92c4e010c0318023007b0d5400082d3034500e601c82010652078401580110c26025c0cf8001007a4d1c02582a5055e4402025d07f0546416201ec6130ca660740cf800127ca0abc151907f2c2a383405d80e0807300ac0008201033e0b340cf802b0022000410081a3268e22840c3832903c200e4ad0981b0af207cca7e84dd20d900e61aa80a10146) (q (ReplayFast.packedGroup 5 0x4e041a8835506a61a4400a80411196025c2ff800d08e20122006c023012e005436d841513d217040229240800f008c1a88007274e00a4026400780460d4c34e835106aa1a440008015012e00143299829001e0c8c013854701ee0034003801f0039003e00a8333001e017c00b802d0dba0a44437868f0926006a001c00327023e2200ec007003900a634e8711046e000a013c241004d007e04080268007000c4af401d80061b0a00dc00327c900660019114802f16a4013400d80064162002c00304a2013a001c065000601340008015002e00641c8800d000a166c8ea4019800a006a00bc00d000a000c01a82af1e29003615182a907c10016032800d002a0012006c00d0bba000c00884df0082008a006c065000607d400083ff02620f8415a81190722494a002c04d000732cc0088003007e005403280bf025a05f4ba983331c323fe40138f051165000e03280110c7600340fa8525015a00140e2912703f61d643d7802300060064010801d017a005a00ec711000207d4269801d0cd1005e05681f50a4a18ec00681c5000a449c0fd87590f5e008c00180190d3a1c443298017264e3e846328f48802f194c094871103c619dc34e8021303a553c0f1863b001a07d42928005015a449c0fd87590e560714000800f00be005c3e7801e802f38349a78b7b0646005a00cc01913a64f0200fc001000a019c01983e113b60aa407b8ffb05fe468a00dc1f50de225fa00cc00100ce07d402781310032084401996511075001601183511ff200040fb801b044a08bc2a983e1056a0aa400f8005084645d2002c00103ee006c00f8ff9000a58749e0401f838a01aa002ca3d000a04a40fa80010036154c0fb81e303461084135806b038a074401085b530ae4f02002c001003608bc0fa82250aa60f8415482b51ff2078c1f6814506aa007c51e84fd1082069400281a2803f45d4269825880373fe4993800103c6006c0ab83df03862064b75801f044200a200fc0ed003d006e000802b07c20ad415491df1ff2494cb7c8117003500ae7fc800104420a8c157835520d2420451e827709f900a61519164803f007c00a83e0802f02b418e83f7127d0056a068017002a518c2338010802b005c05f847f026a04dc00580151e4a0f6a00dc1c50c25005e09a81370002005c0088135026e00040e287611e4d005e05883f0802724dc5f040118046005c009800b003600440438547169206a436740118052006c00b80130086002c1a883550106009c2a381a90d9e017c2d480011ff24e0400883250aa61bcc4bf40118016020c0088c308053006c00b80130086002c1a88f7500da020c2a381a90d9e) (ReplayFast.packedGroup 2 0x5800700ca0044011871103c61a74000802500050006011869d000200149c092f9298a002400640058046025c00080150d3a0714041800500422d3c5f8852f05ce0062006c023002a1c440098030800f0044011800706a2003433384ef040d003601181c50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35319 : (runProg 6 (evenMask 217) (s35319,get4 s35319 0) p35319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h72 h76 h84 h86 h88 h90 h94 h98 h100 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z6972 u98 98),(R u1 Z4 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4642,Z7622,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2029,(R Z5370 u86 86),Z2029,Z2029⟩,⟨Z2986,Z6232,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3996 u72 72) u90 90),(R Z7104 u116 116),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R (R Z4818 u72 72) u90 90),(R (R Z7765 u46 46) u98 98),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2339,(R Z5540 u90 90),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R (R Z6552 u44 44) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z484,(R Z4236 u84 84),(R Z7223 u46 46),Z484⟩,⟨(R u76 Z1430 76),Z5116,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2574 113),(R Z5812 u112 112),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3271 63),Z6716,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,(R Z4404 u90 90),(R (R Z7359 u98 98) u116 116),Z702⟩,⟨(R Z1812 u100 100),(R (R Z5254 u84 84) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2802 u86 86),Z6038,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3566,(R (R Z6844 u46 46) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R Z7006 u116 116),(R u65 Z31 65)⟩,⟨Z972,(R Z4694 u112 112),(R (R Z7649 u98 98) u116 116),Z972⟩,⟨Z2107,(R (R Z5404 u86 86) u112 112),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R Z6283 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z282,(R Z4044 u72 72),(R (R Z7134 u98 98) u116 116),Z282⟩,⟨Z1287,(R Z4870 u72 72),Z7806,Z1287⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5581 u90 90) u112 112),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3208,(R Z6587 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z593 76),(R Z4268 u86 86),(R (R Z7252 u44 44) u98 98),(R u76 Z593 76)⟩,⟨Z1499,(R Z5172 u106 106),Z1499,Z1499⟩,⟨(R u36 Z2653 36),(R Z5850 u106 106),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3326,(R Z6745 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z719,(R Z4456 u112 112),(R Z7396 u116 116),Z719⟩,⟨Z1886,(R Z5283 u84 84),Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R Z6092 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R (R Z6875 u44 44) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7033 u46 46),(R u65 Z64 65)⟩,⟨Z1063,(R (R Z4754 u72 72) u90 90),Z7677,Z1063⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5427 u90 90) u112 112),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3080,(R Z6411 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z346 79),Z4153,(R Z7165 u44 44),(R u79 Z346 79)⟩,⟨Z1356,(R Z5060 u84 84),(R Z7841 u116 116),Z1356⟩,⟨(R u49 Z2511 49),(R Z5637 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),Z6627,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4310 u86 86),Z7282,(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5200 u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),Z5960,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R Z6769 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),Z4518,(R Z7458 u116 116),(R u79 Z747 79)⟩,⟨Z1922,(R Z5310 u84 84),Z1922,Z1922⟩,⟨(R u104 Z2899 104),Z6147,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3658,Z6900,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z7056,(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z4785 u72 72) u86 86) u90 90),(R Z7739 u98 98),(R Z1153 u24 24)⟩,⟨Z2238,(R Z5512 u90 90),Z2238,Z2238⟩,⟨(R Z3118 u116 116),(R Z6474 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4197 u84 84) u90 90),(R Z7185 u116 116),(R u65 Z446 65)⟩,⟨Z1393,(R Z5083 u86 86),Z1393,Z1393⟩,⟨(R u113 Z2536 113),(R Z5735 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),(R Z6684 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4356 u112 112),(R Z7327 u44 44),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5226 u84 84) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2770,Z6000,Z2770,Z2770⟩,⟨Z3506,(R Z6813 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z787 79),Z4589,Z7576,(R u79 Z787 79)⟩,⟨(R u104 Z1964 104),(R (R Z5338 u86 86) u90 90),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2953 113),(R Z6195 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3699,(R Z6922 u98 98),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z6978 u46 46),(R u65 Z19 65)⟩,⟨Z917,(R Z4651 u106 106),(R Z7626 u44 44),Z917⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),(R Z5385 u86 86),(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨Z2991,Z6246,Z2991,Z2991⟩⟩,⟨⟨Z244,(R Z4004 u72 72),Z7109,Z244⟩,⟨Z1236,(R (R (R Z4822 u72 72) u90 90) u112 112),(R Z7782 u44 44),Z1236⟩,⟨Z2343,(R Z5557 u90 90),Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R Z6559 u98 98) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4244 u84 84),(R Z7228 u98 98),(R (R Z510 u90 90) u106 106)⟩,⟨Z1464,(R Z5131 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R Z5822 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),Z6723,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z706,(R (R Z4408 u90 90) u112 112),(R Z7367 u116 116),Z706⟩,⟨Z1817,(R Z5260 u84 84),Z1817,Z1817⟩,⟨Z2806,Z6055,Z2806,Z2806⟩,⟨Z3582,(R Z6851 u44 44),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R Z7011 u44 44),(R u1 Z36 1)⟩,⟨Z979,Z4706,(R Z7655 u44 44),Z979⟩,⟨Z2128,(R Z5409 u86 86),Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6292,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4124 u84 84),Z7143,(R (R Z296 u72 72) u86 86)⟩,⟨Z1296,(R (R (R Z4885 u72 72) u106 106) u112 112),(R Z7811 u44 44),Z1296⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5585 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3213 94),Z6595,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4282 u86 86),(R Z7256 u98 98),(R u76 Z600 76)⟩,⟨(R u94 Z1542 94),(R Z5179 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u36 Z2661 36),(R Z5859 u112 112),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3375,Z6751,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),Z4472,Z7422,(R u15 Z730 15)⟩,⟨Z1896,(R (R Z5292 u84 84) u106 106),Z1896,Z1896⟩,⟨(R u127 Z2852 127),Z6103,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,(R Z6881 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3866,Z7037,(R Z87 u98 98)⟩,⟨(R Z1072 u86 86),(R (R Z4764 u72 72) u112 112),(R Z7681 u44 44),(R Z1072 u86 86)⟩,⟨(R Z2214 u44 44),(R Z5457 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,(R Z6432 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4173 u112 112),(R Z7169 u46 46),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5069 u84 84) u112 112),(R (R Z7845 u44 44) u46 46),Z1370⟩,⟨(R u49 Z2524 49),(R (R Z5689 u106 106) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),(R Z6659 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4318,(R Z7286 u44 44),(R u76 Z616 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5204 u84 84) u86 86) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2743 113),Z5968,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,(R Z6776 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),(R Z4528 u106 106),(R (R Z7479 u44 44) u46 46),(R u79 Z751 79)⟩,⟨Z1931,(R Z5318 u86 86),Z1931,Z1931⟩,⟨Z2912,(R Z6156 u46 46),Z2912,Z2912⟩,⟨Z3666,Z6905,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z3911 u86 86),(R Z7065 u116 116),(R u36 Z148 36)⟩,⟨(R u88 Z1159 88),(R (R Z4790 u72 72) u86 86),(R (R Z7744 u46 46) u98 98),(R u88 Z1159 88)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5521 u90 90),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3122 u116 116),(R Z6484 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4204 u84 84),Z7190,(R u65 Z452 65)⟩,⟨Z1398,(R Z5087 u86 86),Z1398,Z1398⟩,⟨Z2541,(R Z5749 u112 112),Z2541,Z2541⟩,⟨(R u127 Z3257 127),(R (R Z6692 u46 46) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4368,Z7334,(R u79 Z659 79)⟩,⟨(R u36 Z1723 36),(R (R Z5230 u84 84) u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2775,(R Z6012 u44 44),Z2775,Z2775⟩,⟨Z3524,(R Z6819 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4605 u112 112),(R Z7591 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1975 u98 98),(R (R Z5345 u86 86) u106 106),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2965,Z6203,Z2965,Z2965⟩,⟨Z3706,Z6930,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R Z6992 u98 98),(R u65 Z23 65)⟩,⟨Z941,(R Z4664 u106 106),(R Z7630 u116 116),Z941⟩,⟨Z2083,(R (R Z5390 u86 86) u106 106),Z2083,Z2083⟩,⟨(R Z3013 u90 90),(R Z6256 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z260,(R Z4018 u72 72),(R Z7114 u46 46),Z260⟩,⟨Z1260,(R Z4827 u72 72),(R Z7789 u44 44),Z1260⟩,⟨Z2382,(R Z5565 u90 90),Z2382,Z2382⟩,⟨Z3177,(R Z6567 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4254 u86 86),(R Z7233 u44 44),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1478 94),Z5142,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2610 49),(R Z5834 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3297 127),Z6731,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z710,Z4428,(R Z7385 u116 116),Z710⟩,⟨(R u36 Z1834 36),(R (R Z5264 u84 84) u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2815 63),Z6067,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3594,Z6855,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7023 u46 46),(R u1 Z40 1)⟩,⟨Z986,(R Z4716 u112 112),(R Z7662 u44 44),Z986⟩,⟨(R Z2134 u106 106),(R (R Z5414 u86 86) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6331 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4134 u90 90),Z7150,Z300⟩,⟨Z1303,(R (R Z4894 u72 72) u112 112),(R Z7815 u116 116),Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5603,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3217,Z6607,Z3217,Z3217⟩⟩,⟨⟨(R u76 Z604 76),(R Z4290 u86 86),Z7263,(R u76 Z604 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5190,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u36 Z2667 36),(R Z5869 u112 112),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3393,Z6758,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R Z4486 u106 106),(R Z7429 u44 44),(R u15 Z735 15)⟩,⟨Z1901,(R (R Z5296 u84 84) u106 106),Z1901,Z1901⟩,⟨(R Z2880 u40 40),Z6112,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3641,Z6886,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R Z7043 u98 98),(R u1 Z101 1)⟩,⟨Z1083,(R (R Z4773 u72 72) u84 84),(R Z7685 u116 116),Z1083⟩,⟨Z2223,(R Z5488 u106 106),Z2223,Z2223⟩,⟨(R Z3097 u44 44),Z6448,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4186,Z7173,(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5074 u86 86) u90 90),(R (R Z7849 u46 46) u116 116),Z1381⟩,⟨(R u113 Z2528 113),(R Z5718 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3242 63),Z6667,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4326,(R Z7290 u116 116),(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5208 u84 84) u90 90),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2753,Z5984,Z2753,Z2753⟩,⟨Z3488,(R Z6783 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),(R Z4538 u112 112),(R Z7486 u116 116),(R u79 Z757 79)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5329 u86 86) u90 90),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u49 Z2929 49),Z6164,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3672,(R Z6912 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3978 u72 72),Z7080,(R u1 Z200 1)⟩,⟨Z1167,(R (R Z4797 u72 72) u86 86),(R (R Z7755 u46 46) u98 98),Z1167⟩,⟨(R Z2318 u46 46),(R Z5531 u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3126 63),(R Z6534 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z466,(R Z4212 u84 84),(R Z7198 u46 46),Z466⟩,⟨Z1405,(R Z5104 u90 90),Z1405,Z1405⟩,⟨(R u49 Z2545 49),(R Z5797 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3261 127),(R Z6703 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R Z4376 u90 90),(R Z7340 u116 116),Z676⟩,⟨Z1737,(R (R Z5234 u84 84) u90 90),Z1737,Z1737⟩,⟨Z2779,(R Z6019 u116 116),Z2779,Z2779⟩,⟨Z3533,(R Z6824 u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4616,(R Z7596 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5351 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2976,(R Z6215 u44 44),Z2976,Z2976⟩,⟨Z3718,Z6940,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R (R Z6998 u98 98) u116 116),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z4680 u112 112),(R Z7644 u98 98),(R Z965 u84 84)⟩,⟨Z2089,(R (R (R Z5399 u86 86) u106 106) u112 112),Z2089,Z2089⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6276 u44 44),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z267,(R Z4030 u72 72),(R Z7128 u98 98),Z267⟩,⟨(R Z1282 u90 90),(R (R Z4852 u72 72) u106 106),(R Z7794 u116 116),(R Z1282 u90 90)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z5573 u90 90) u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R (R Z3200 u30 30) u46 46),Z6579,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4259 u86 86) u90 90),Z7237,(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),(R Z5158 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2635 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,(R Z6738 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z714 94),(R Z4444 u106 106),(R Z7391 u44 44),(R u94 Z714 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z5278 u84 84) u106 106),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u127 Z2834 127),(R Z6083 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R Z6870 u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R Z7029 u44 44),(R u1 Z44 1)⟩,⟨Z1023,Z4728,(R Z7673 u44 44),Z1023⟩,⟨Z2146,(R Z5418 u90 90),Z2146,Z2146⟩,⟨Z3068,(R Z6339 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R Z7160 u116 116),(R u79 Z340 79)⟩,⟨Z1341,(R Z4901 u72 72),(R Z7836 u44 44),Z1341⟩,⟨(R (R Z2478 u40 40) u46 46),Z5623,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u94 Z3221 94),(R Z6615 u46 46),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4298 u86 86) u112 112),Z7270,(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5195 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z5942 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3412,Z6762,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),Z4504,Z7433,(R u79 Z743 79)⟩,⟨Z1912,(R Z5305 u84 84),Z1912,Z1912⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6132 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3649,Z6895,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R Z7049 u46 46),(R u65 Z117 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4781 u72 72) u84 84),(R Z7735 u98 98),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2230,(R Z5493 u106 106),Z2230,Z2230⟩,⟨Z3109,Z6459,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4191 u84 84) u86 86),Z7179,(R u65 Z434 65)⟩,⟨Z1388,(R Z5079 u86 86),Z1388,Z1388⟩,⟨(R u113 Z2532 113),Z5724,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R (R Z6676 u44 44) u46 46),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4344 u106 106),Z7299,(R u15 Z634 15)⟩,⟨Z1659,(R Z5221 u84 84),Z1659,Z1659⟩,⟨Z2764,Z5994,Z2764,Z2764⟩,⟨Z3495,Z6806,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z766 15),Z4546,Z7572,(R u15 Z766 15)⟩,⟨(R u104 Z1954 104),(R (R Z5334 u86 86) u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2943 113),Z6172,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3683,Z6916,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3988 u72 72) u86 86),Z7098,(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),(R (R Z4813 u72 72) u90 90),(R (R Z7761 u44 44) u98 98),(R u88 Z1217 88)⟩,⟨Z2328,(R Z5536 u90 90),Z2328,Z2328⟩,⟨(R u63 Z3139 63),(R Z6540 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4224 u84 84),(R Z7217 u98 98),(R Z480 u12 12)⟩,⟨(R Z1418 u12 12),(R (R Z5111 u90 90) u112 112),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2549 49),(R Z5801 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),Z6711,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4390 u90 90),(R Z7354 u98 98),(R (R Z694 u30 30) u46 46)⟩,⟨(R u36 Z1774 36),(R (R Z5243 u84 84) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2793,Z6028,Z2793,Z2793⟩,⟨Z3553,Z6828,Z3553,Z3553⟩⟩,⟨⟨Z886,Z4628,Z7611,Z886⟩,⟨(R u104 Z2009 104),(R Z5365 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2981,(R Z6224 u116 116),Z2981,Z2981⟩,⟨Z3733,Z6945,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z6973,(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4644,(R (R Z7623 u44 44) u46 46),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u104 Z2059 104),(R Z5371 u86 86),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2988,Z6234,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z237 65),(R Z3998 u72 72),Z7105,(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R (R Z4819 u72 72) u90 90) u106 106),(R (R Z7766 u98 98) u116 116),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2340,(R Z5541 u90 90),Z2340,Z2340⟩,⟨(R u127 Z3154 127),(R (R Z6555 u46 46) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4238 u84 84) u112 112),(R Z7224 u116 116),(R Z485 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5120 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2576 113),(R Z5813 u112 112),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3272 63),Z6719,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4405 u90 90) u112 112),(R Z7360 u98 98),(R u94 Z703 94)⟩,⟨(R Z1813 u100 100),(R Z5255 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2803 u86 86),Z6039,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3572,(R (R Z6845 u98 98) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,Z7007,(R u65 Z32 65)⟩,⟨Z973,(R Z4696 u112 112),(R Z7650 u98 98),Z973⟩,⟨Z2108,(R Z5405 u86 86),Z2108,Z2108⟩,⟨(R u63 Z3036 63),Z6286,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z291,(R Z4046 u72 72),(R Z7135 u98 98),Z291⟩,⟨Z1290,(R (R Z4872 u72 72) u112 112),Z7807,Z1290⟩,⟨Z2401,(R (R Z5582 u90 90) u112 112),Z2401,Z2401⟩,⟨Z3209,(R Z6588 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z594 76),(R Z4270 u86 86),(R (R Z7253 u46 46) u98 98),(R u76 Z594 76)⟩,⟨(R u94 Z1529 94),(R (R Z5174 u106 106) u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u36 Z2655 36),(R Z5851 u106 106),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3327,Z6747,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),Z4460,Z7411,(R u15 Z726 15)⟩,⟨Z1892,(R Z5284 u84 84),Z1892,Z1892⟩,⟨(R u127 Z2847 127),Z6095,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R Z6876 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z7034 u116 116),(R u65 Z66 65)⟩,⟨Z1064,(R Z4757 u72 72),(R (R Z7678 u44 44) u46 46),Z1064⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5429 u90 90),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3084,(R Z6412 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R Z349 u72 72),Z4160,(R Z7166 u44 44),(R Z349 u72 72)⟩,⟨Z1364,(R Z5062 u84 84),Z7842,Z1364⟩,⟨(R u49 Z2514 49),(R Z5647 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),Z6628,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4312 u86 86),(R (R Z7283 u44 44) u46 46),(R u76 Z613 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),Z5963,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,Z6770,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),Z4520,Z7459,(R u79 Z748 79)⟩,⟨Z1923,(R Z5311 u84 84),Z1923,Z1923⟩,⟨(R u88 Z2900 88),(R Z6151 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3661,Z6901,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7058 u98 98),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R (R Z4786 u72 72) u86 86),(R Z7740 u98 98),(R Z1154 u24 24)⟩,⟨Z2240,(R (R Z5514 u90 90) u106 106),Z2240,Z2240⟩,⟨(R Z3119 u116 116),(R Z6475 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4199 u84 84) u90 90),Z7186,(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5084 u86 86) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z5738,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),(R Z6687 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4360,(R Z7328 u46 46),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5227 u84 84) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2771,Z6007,Z2771,Z2771⟩,⟨Z3510,(R Z6814 u46 46),Z3510,Z3510⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4593 u106 106),Z7577,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z1965 104),(R (R Z5339 u86 86) u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2955 113),(R Z6196 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3701,Z6923,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z6979 u116 116),(R u65 Z20 65)⟩,⟨Z922,(R Z4652 u106 106),(R (R Z7627 u46 46) u116 116),Z922⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u112 112),(R (R Z5386 u86 86) u112 112),(R (R u104 (R Z2080 u72 72) 104) u112 112),(R (R u104 (R Z2080 u72 72) 104) u112 112)⟩,⟨Z2992,Z6248,Z2992,Z2992⟩⟩,⟨⟨Z247,(R Z4006 u72 72),Z7110,Z247⟩,⟨Z1241,(R (R Z4823 u72 72) u90 90),Z7786,Z1241⟩,⟨Z2344,(R (R Z5562 u90 90) u112 112),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R (R Z6560 u98 98) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4246 u84 84),Z7229,Z512⟩,⟨(R Z1469 u30 30),Z5139,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2598 49),(R Z5824 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),(R Z6726 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4420 u90 90),Z7368,(R u94 Z707 94)⟩,⟨(R u36 Z1821 36),(R (R Z5261 u84 84) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2808 63),Z6056,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3587,(R Z6852 u46 46),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R Z7012 u46 46),(R u1 Z37 1)⟩,⟨Z980,Z4708,(R Z7657 u116 116),Z980⟩,⟨(R Z2130 u106 106),(R Z5410 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6304,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4128 u86 86),Z7144,(R (R Z297 u72 72) u86 86)⟩,⟨Z1297,(R (R Z4886 u72 72) u106 106),(R (R Z7812 u46 46) u116 116),Z1297⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5586 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z6596,Z3214,Z3214⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4285 u86 86) u106 106),(R Z7260 u44 44),(R u76 Z601 76)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5183 u112 112),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u36 Z2664 36),(R Z5863 u112 112),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3378,Z6752,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),Z4480,(R Z7424 u98 98),(R u15 Z731 15)⟩,⟨Z1897,(R (R Z5293 u84 84) u106 106),Z1897,Z1897⟩,⟨Z2859,Z6104,Z2859,Z2859⟩,⟨Z3635,(R Z6882 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7038,Z88⟩,⟨(R Z1074 u86 86),(R (R (R Z4768 u72 72) u84 84) u86 86),(R (R Z7682 u46 46) u116 116),(R Z1074 u86 86)⟩,⟨Z2217,Z5459,Z2217,Z2217⟩,⟨(R Z3094 u44 44),(R Z6435 u46 46),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4174 u112 112),(R Z7170 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R Z5070 u84 84),(R (R Z7846 u44 44) u116 116),Z1371⟩,⟨(R u113 Z2525 113),(R Z5690 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),(R Z6660 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4320,(R (R Z7287 u46 46) u116 116),(R u76 Z617 76)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5205 u84 84) u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2744 113),Z5971,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,Z6777,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),Z4532,(R Z7481 u44 44),(R u79 Z752 79)⟩,⟨Z1934,(R (R Z5320 u86 86) u106 106),Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R Z6159 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3668,(R Z6907 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3950,Z7066,(R u36 Z154 36)⟩,⟨(R u88 Z1161 88),(R (R (R Z4792 u72 72) u86 86) u106 106),(R (R Z7745 u98 98) u116 116),(R u88 Z1161 88)⟩,⟨Z2295,(R (R Z5528 u90 90) u112 112),Z2295,Z2295⟩,⟨(R Z3123 u116 116),Z6488,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z455,(R Z4206 u84 84),(R Z7192 u98 98),Z455⟩,⟨Z1399,Z5093,Z1399,Z1399⟩,⟨(R u49 Z2542 49),Z5791,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),(R Z6695 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4370 u90 90),Z7335,(R u79 Z660 79)⟩,⟨(R u36 Z1726 36),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2776,(R Z6015 u46 46),Z2776,Z2776⟩,⟨Z3525,Z6820,Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4606 u112 112),(R (R Z7592 u44 44) u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z5348 u86 86) u112 112),Z1977,Z1977⟩,⟨Z2966,Z6204,Z2966,Z2966⟩,⟨Z3708,Z6934,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R Z6995 u98 98),(R u65 Z24 65)⟩,⟨Z960,(R Z4668 u106 106),(R Z7631 u116 116),Z960⟩,⟨Z2084,(R (R Z5393 u86 86) u112 112),Z2084,Z2084⟩,⟨(R (R Z3014 u90 90) u106 106),Z6260,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z261,(R Z4020 u72 72),(R Z7115 u116 116),Z261⟩,⟨Z1273,(R (R Z4831 u72 72) u106 106),(R Z7790 u44 44),Z1273⟩,⟨Z2383,(R (R (R Z5568 u90 90) u106 106) u112 112),Z2383,Z2383⟩,⟨Z3182,(R Z6568 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4256 u86 86),(R Z7234 u46 46),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1479 94),Z5143,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2632 113),(R Z5838 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),Z6732,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4436,Z7387,(R u94 Z711 94)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z5265 u84 84),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u63 Z2821 63),Z6068,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3595,(R Z6860 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,Z7026,(R u1 Z41 1)⟩,⟨Z990,(R Z4718 u112 112),(R Z7663 u46 46),Z990⟩,⟨Z2135,(R Z5415 u86 86),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6332 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4136 u90 90),Z7151,(R u15 Z308 15)⟩,⟨Z1304,(R (R Z4898 u72 72) u112 112),Z7817,Z1304⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5604 u112 112),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u94 Z3218 94),Z6608,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4292 u86 86),Z7264,(R u76 Z605 76)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5192,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2669,(R Z5870 u112 112),Z2669,Z2669⟩,⟨Z3395,(R Z6759 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z739 15),(R Z4488 u106 106),(R Z7430 u46 46),(R u15 Z739 15)⟩,⟨Z1905,(R (R Z5297 u84 84) u106 106),Z1905,Z1905⟩,⟨(R (R Z2882 u24 24) u40 40),Z6120,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3642,Z6889,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,Z7044,(R u1 Z104 1)⟩,⟨Z1086,(R (R Z4775 u72 72) u84 84),(R Z7686 u116 116),Z1086⟩,⟨Z2224,(R (R Z5490 u106 106) u112 112),Z2224,Z2224⟩,⟨Z3100,(R Z6453 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z415 1),Z4188,Z7175,(R u1 Z415 1)⟩,⟨Z1382,(R Z5075 u86 86),(R Z7851 u46 46),Z1382⟩,⟨(R u113 Z2529 113),Z5720,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3244 63),Z6668,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4328,(R Z7291 u116 116),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5213 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2755,(R Z5990 u98 98),Z2755,Z2755⟩,⟨Z3489,Z6784,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),(R Z4540 u112 112),Z7488,(R u15 Z760 15)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5331 u86 86) u90 90),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u49 Z2930 49),Z6166,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3675,(R Z6913 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3982 u72 72) u84 84),Z7081,(R u1 Z201 1)⟩,⟨Z1171,(R (R Z4798 u72 72) u86 86),(R (R Z7756 u98 98) u116 116),Z1171⟩,⟨(R Z2319 u46 46),(R Z5533 u90 90),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3127 63),(R Z6535 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z476,(R Z4218 u84 84),(R Z7199 u116 116),Z476⟩,⟨Z1407,(R Z5107 u90 90),Z1407,Z1407⟩,⟨(R u49 Z2546 49),(R (R Z5798 u106 106) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),(R Z6704 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,(R Z4378 u90 90),Z7341,Z682⟩,⟨Z1765,(R Z5236 u84 84),Z1765,Z1765⟩,⟨Z2781,Z6023,Z2781,Z2781⟩,⟨Z3536,(R Z6825 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4620,(R Z7601 u46 46),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5356 u86 86) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2977,(R Z6216 u44 44),Z2977,Z2977⟩,⟨Z3719,(R Z6941 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R Z6999 u98 98),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z4684,(R Z7646 u98 98),(R Z966 u84 84)⟩,⟨Z2095,(R (R Z5400 u86 86) u106 106),Z2095,Z2095⟩,⟨Z3018,(R Z6279 u46 46),Z3018,Z3018⟩⟩,⟨⟨Z269,(R Z4032 u72 72),(R Z7129 u98 98),Z269⟩,⟨(R Z1283 u90 90),(R (R Z4855 u72 72) u112 112),(R Z7795 u116 116),(R Z1283 u90 90)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5577 u90 90) u112 112),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R (R Z3201 u30 30) u46 46),Z6580,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4260 u86 86) u90 90),(R Z7248 u98 98),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),(R Z5161 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2636 113),(R Z5844 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3323,Z6739,Z3323,Z3323⟩⟩,⟨⟨Z715,Z4450,(R (R Z7392 u46 46) u116 116),Z715⟩,⟨Z1871,(R Z5279 u84 84),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z6084 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z6871 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z7030 u44 44),(R u1 Z45 1)⟩,⟨Z1025,Z4732,(R Z7674 u46 46),Z1025⟩,⟨Z2156,(R Z5420 u90 90),Z2156,Z2156⟩,⟨Z3071,(R Z6340 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4144,Z7161,(R u79 Z341 79)⟩,⟨Z1343,(R Z4903 u72 72),(R (R Z7837 u46 46) u116 116),Z1343⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5628 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u94 Z3222 94),(R Z6619 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4300 u86 86) u112 112),(R Z7278 u44 44),(R u76 Z609 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5196 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z5955,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,Z6763,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),Z4508,(R Z7444 u98 98),(R u79 Z744 79)⟩,⟨Z1918,(R (R Z5307 u84 84) u112 112),Z1918,Z1918⟩,⟨(R u104 Z2888 104),Z6135,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3651,(R Z6897 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R Z7050 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4782 u72 72) u84 84),(R (R Z7736 u44 44) u98 98),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2235,(R Z5495 u112 112),Z2235,Z2235⟩,⟨Z3110,Z6460,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4192 u84 84) u86 86),Z7182,(R u65 Z437 65)⟩,⟨Z1389,(R Z5080 u86 86),Z1389,Z1389⟩,⟨(R u113 Z2533 113),Z5727,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R (R Z6679 u44 44) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R Z7304 u116 116),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5222 u84 84) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2767,Z5995,Z2767,Z2767⟩,⟨Z3496,(R Z6808 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),Z4548,(R Z7573 u44 44),(R u15 Z767 15)⟩,⟨Z1958,(R (R Z5335 u86 86) u90 90),Z1958,Z1958⟩,⟨(R u113 Z2946 113),Z6176,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3684,Z6917,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3992 u72 72),Z7101,(R u65 Z226 65)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R (R Z4814 u72 72) u90 90),(R (R Z7762 u44 44) u98 98),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨Z2329,(R Z5537 u90 90),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6547 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4226 u84 84) u106 106),Z7218,(R Z481 u12 12)⟩,⟨(R Z1420 u12 12),(R Z5112 u90 90),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u49 Z2550 49),Z5802,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),Z6712,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4392 u90 90),(R Z7356 u98 98),(R (R Z695 u30 30) u46 46)⟩,⟨Z1791,(R Z5245 u84 84),Z1791,Z1791⟩,⟨Z2796,Z6031,Z2796,Z2796⟩,⟨Z3559,(R Z6840 u98 98),Z3559,Z3559⟩⟩,⟨⟨Z887,Z4632,(R Z7618 u44 44),Z887⟩,⟨(R u104 Z2010 104),(R (R Z5366 u86 86) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2982,Z6227,Z2982,Z2982⟩,⟨Z3735,Z6959,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z6974,(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4646,(R (R Z7624 u44 44) u116 116),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5372 u86 86),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z2989,Z6242,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z238 65),(R Z4000 u72 72),Z7106,(R u65 Z238 65)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R (R Z4820 u72 72) u90 90),(R (R Z7767 u98 98) u116 116),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨Z2341,(R (R Z5555 u90 90) u112 112),Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R (R Z6556 u46 46) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4240 u84 84) u112 112),Z7225,(R u76 Z486 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5123 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5817 u106 106),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨(R u63 Z3273 63),(R Z6721 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z704,(R (R Z4406 u90 90) u112 112),(R Z7361 u98 98),Z704⟩,⟨(R Z1814 u100 100),(R Z5256 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2804 u86 86),Z6040,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3575,(R Z6846 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7008,(R u65 Z34 65)⟩,⟨Z974,Z4700,(R Z7651 u98 98),Z974⟩,⟨Z2109,(R Z5406 u86 86),Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z6290,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4048 u72 72),(R Z7136 u98 98),(R (R Z294 u72 72) u86 86)⟩,⟨Z1291,(R (R Z4879 u72 72) u112 112),(R (R Z7808 u44 44) u46 46),Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5583 u90 90) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3210 94),(R Z6590 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4272 u86 86),(R (R Z7254 u98 98) u116 116),(R u76 Z595 76)⟩,⟨(R u94 Z1530 94),(R Z5175 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u36 Z2657 36),(R Z5853 u112 112),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3328,Z6748,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),Z4468,(R Z7413 u98 98),(R u15 Z727 15)⟩,⟨Z1893,(R (R Z5288 u84 84) u112 112),Z1893,Z1893⟩,⟨(R u127 Z2849 127),Z6099,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R Z6877 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R Z7035 u116 116),(R u65 Z67 65)⟩,⟨(R Z1070 u86 86),(R Z4759 u72 72),(R (R Z7679 u44 44) u116 116),(R Z1070 u86 86)⟩,⟨Z2189,(R Z5436 u106 106),Z2189,Z2189⟩,⟨Z3086,Z6416,Z3086,Z3086⟩⟩,⟨⟨(R Z374 u24 24),(R Z4164 u106 106),(R (R Z7167 u46 46) u116 116),(R Z374 u24 24)⟩,⟨Z1366,(R Z5064 u84 84),(R (R (R Z7843 u44 44) u46 46) u116 116),Z1366⟩,⟨(R u49 Z2515 49),(R Z5648 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z6655 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4314 u90 90),(R (R Z7284 u44 44) u116 116),(R u76 Z614 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5202 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z5964,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R Z6774 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z749 79),Z4522,(R Z7475 u46 46),(R u79 Z749 79)⟩,⟨Z1924,(R Z5312 u84 84),Z1924,Z1924⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6152 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3663,Z6902,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3895 u72 72),Z7062,(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R (R Z4787 u72 72) u86 86),(R Z7742 u98 98),(R u88 Z1156 88)⟩,⟨Z2241,(R Z5515 u90 90),Z2241,Z2241⟩,⟨Z3120,(R Z6476 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4200 u84 84) u90 90),Z7187,(R u65 Z449 65)⟩,⟨Z1395,(R Z5085 u86 86),Z1395,Z1395⟩,⟨(R u113 Z2538 113),(R Z5743 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),(R Z6688 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4364,(R Z7329 u116 116),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2773,Z6008,Z2773,Z2773⟩,⟨Z3512,(R Z6815 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4596 u106 106),(R Z7588 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1966 104),(R Z5341 u86 86),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2956 113),Z6199,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3703,Z6924,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,Z6980,(R u65 Z21 65)⟩,⟨Z926,(R Z4656 u106 106),(R Z7628 u46 46),Z926⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R Z5388 u86 86),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112)⟩,⟨Z3002,(R Z6254 u98 98),Z3002,Z3002⟩⟩,⟨⟨Z251,(R Z4008 u72 72),Z7112,Z251⟩,⟨Z1242,(R (R Z4824 u72 72) u90 90),(R (R Z7787 u44 44) u46 46),Z1242⟩,⟨Z2345,(R Z5563 u90 90),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6563 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4250 u84 84),Z7230,(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),Z5140,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2608 49),(R Z5828 u112 112),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3294 127),(R Z6728 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,Z4422,Z7375,Z708⟩,⟨(R u36 Z1822 36),(R Z5262 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2811 63),(R Z6063 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,(R Z6853 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R Z7013 u116 116),(R u1 Z38 1)⟩,⟨Z984,(R Z4710 u112 112),Z7658,Z984⟩,⟨(R Z2131 u106 106),(R (R Z5412 u86 86) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6311 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4130,Z7146,(R Z298 u86 86)⟩,⟨Z1298,(R (R Z4888 u72 72) u106 106),(R Z7813 u46 46),Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5599,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,Z6599,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4287 u86 86) u106 106),(R Z7261 u46 46),(R u76 Z602 76)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5187 u112 112),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2665,(R Z5864 u112 112),Z2665,Z2665⟩,⟨Z3380,(R Z6754 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4482,Z7425,(R u15 Z732 15)⟩,⟨Z1899,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1899,Z1899⟩,⟨Z2860,Z6106,Z2860,Z2860⟩,⟨Z3637,Z6884,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7040,(R u1 Z91 1)⟩,⟨Z1075,(R (R (R Z4770 u72 72) u84 84) u90 90),(R Z7683 u46 46),Z1075⟩,⟨Z2218,(R Z5474 u106 106),Z2218,Z2218⟩,⟨(R Z3095 u44 44),(R Z6440 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4176 u112 112),(R Z7171 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R Z5071 u84 84),(R (R Z7847 u44 44) u116 116),Z1375⟩,⟨(R u113 Z2526 113),(R Z5692 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),(R Z6663 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,Z4322,(R Z7288 u46 46),Z618⟩,⟨(R Z1629 u30 30),(R (R Z5206 u84 84) u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2745 113),Z5972,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,Z6778,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),Z4534,(R Z7484 u46 46),(R u79 Z753 79)⟩,⟨Z1943,(R (R Z5327 u86 86) u90 90),Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R Z6160 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3670,Z6908,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3954,Z7067,(R u36 Z160 36)⟩,⟨(R u88 Z1162 88),(R (R (R Z4795 u72 72) u86 86) u112 112),(R Z7747 u98 98),(R u88 Z1162 88)⟩,⟨Z2312,(R Z5529 u90 90),Z2312,Z2312⟩,⟨Z3124,Z6491,Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4208 u84 84),Z7193,Z459⟩,⟨Z1401,(R Z5095 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2543 49),(R Z5792 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),(R Z6699 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z4372 u90 90),(R Z7338 u44 44),Z669⟩,⟨Z1729,(R (R Z5232 u84 84) u90 90),Z1729,Z1729⟩,⟨Z2777,(R Z6016 u46 46),Z2777,Z2777⟩,⟨Z3528,Z6821,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4608 u112 112),(R (R Z7593 u46 46) u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1989,(R Z5349 u86 86),Z1989,Z1989⟩,⟨Z2968,Z6211,Z2968,Z2968⟩,⟨Z3710,(R Z6936 u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R (R Z6996 u44 44) u98 98),(R u65 Z25 65)⟩,⟨Z961,(R Z4672 u106 106),Z7632,Z961⟩,⟨Z2086,(R Z5395 u86 86),Z2086,Z2086⟩,⟨(R (R Z3015 u90 90) u106 106),Z6272,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z262,(R (R Z4024 u72 72) u106 106),Z7116,Z262⟩,⟨Z1274,(R (R Z4842 u72 72) u106 106),(R (R Z7791 u46 46) u116 116),Z1274⟩,⟨Z2384,(R (R Z5569 u90 90) u106 106),Z2384,Z2384⟩,⟨(R Z3198 u46 46),Z6571,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4257 u86 86) u90 90),(R Z7235 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1480 94),(R Z5144 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2633 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,Z6735,Z3317,Z3317⟩⟩,⟨⟨Z712,Z4438,(R (R Z7388 u44 44) u46 46),Z712⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5266 u84 84),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u63 Z2824 63),Z6071,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,Z6861,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R (R Z7027 u44 44) u46 46),(R u1 Z42 1)⟩,⟨(R Z993 u24 24),(R Z4720 u112 112),(R Z7664 u116 116),(R Z993 u24 24)⟩,⟨Z2144,(R Z5416 u86 86),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z6335 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4138,(R Z7158 u44 44),(R u15 Z309 15)⟩,⟨Z1308,(R (R Z4899 u72 72) u112 112),(R (R Z7833 u44 44) u46 46),Z1308⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z5606,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u94 Z3219 94),(R Z6611 u44 44),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4294 u86 86),(R Z7267 u44 44),(R u76 Z606 76)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z5193 u84 84) u86 86),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨Z2700,(R Z5871 u112 112),Z2700,Z2700⟩,⟨Z3397,(R Z6760 u46 46),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),(R Z4498 u112 112),(R Z7431 u116 116),(R u15 Z741 15)⟩,⟨Z1906,(R (R Z5299 u84 84) u112 112),Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u40 40),Z6124,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3644,(R Z6891 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,Z7047,(R u65 Z115 65)⟩,⟨Z1095,(R (R (R Z4777 u72 72) u84 84) u106 106),Z7687,Z1095⟩,⟨Z2225,(R Z5491 u106 106),Z2225,Z2225⟩,⟨Z3101,(R Z6455 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4189 u84 84) u86 86),Z7176,(R u1 Z424 1)⟩,⟨Z1383,(R Z5076 u86 86),(R Z7852 u116 116),Z1383⟩,⟨(R u113 Z2530 113),(R Z5721 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),Z6672,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4336,Z7292,(R u15 Z632 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5215 u84 84) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2761,(R Z5991 u98 98),Z2761,Z2761⟩,⟨Z3491,(R Z6790 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z761 15),Z4542,(R Z7568 u98 98),(R u15 Z761 15)⟩,⟨(R u104 Z1952 104),(R (R Z5332 u86 86) u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u49 Z2932 49),Z6168,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3677,(R Z6914 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3984 u72 72) u84 84),Z7095,(R u1 Z213 1)⟩,⟨Z1174,(R (R Z4799 u72 72) u90 90),(R (R (R Z7759 u44 44) u46 46) u98 98),Z1174⟩,⟨Z2326,(R Z5534 u90 90),Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z6536 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z477,(R Z4220 u84 84),Z7201,Z477⟩,⟨Z1409,(R (R Z5108 u90 90) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2547 49),(R Z5799 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R Z6707 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4380 u90 90),Z7342,(R Z692 u30 30)⟩,⟨(R u36 Z1770 36),(R Z5238 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2787,Z6024,Z2787,Z2787⟩,⟨Z3538,(R Z6826 u116 116),Z3538,Z3538⟩⟩,⟨⟨Z864,(R Z4624 u106 106),(R Z7602 u116 116),Z864⟩,⟨(R u104 Z2006 104),(R Z5360 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2978,(R Z6219 u46 46),Z2978,Z2978⟩,⟨Z3721,(R Z6942 u46 46),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7000 u98 98),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z4692,(R (R Z7647 u44 44) u98 98),(R Z967 u84 84)⟩,⟨Z2104,(R (R Z5401 u86 86) u106 106),Z2104,Z2104⟩,⟨(R u63 Z3023 63),(R Z6280 u46 46),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z270,(R (R Z4034 u72 72) u112 112),(R (R Z7132 u44 44) u98 98),Z270⟩,⟨(R Z1285 u90 90),(R Z4857 u72 72),Z7796,(R Z1285 u90 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5578 u90 90),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z6583 u44 44),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4262 u86 86),(R Z7249 u98 98),(R u79 Z556 79)⟩,⟨Z1490,Z5164,Z1490,Z1490⟩,⟨(R Z2645 u116 116),(R (R Z5847 u106 106) u112 112),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3324,Z6742,Z3324,Z3324⟩⟩,⟨⟨(R u94 Z716 94),Z4452,(R Z7394 u46 46),(R u94 Z716 94)⟩,⟨Z1873,(R Z5280 u84 84),Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R Z6087 u46 46),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z6873,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R (R Z7031 u46 46) u116 116),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z4751 u72 72) u84 84),(R Z7675 u116 116),Z1046⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5422 u90 90),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3073,Z6344,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z343 79),Z4146,(R (R Z7163 u44 44) u46 46),(R u79 Z343 79)⟩,⟨Z1344,(R (R Z5057 u84 84) u86 86),(R Z7839 u46 46),Z1344⟩,⟨(R u49 Z2509 49),(R (R Z5634 u106 106) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3223 94),(R Z6620 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4306 u86 86),(R Z7279 u46 46),(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5197 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z5956,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3418,Z6764,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),Z4510,(R (R Z7450 u98 98) u116 116),(R u79 Z745 79)⟩,⟨Z1919,(R (R Z5308 u84 84) u112 112),Z1919,Z1919⟩,⟨(R u88 Z2889 88),Z6136,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3654,(R Z6898 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7051,(R u65 Z126 65)⟩,⟨Z1129,(R (R Z4783 u72 72) u84 84),(R (R Z7737 u46 46) u98 98),Z1129⟩,⟨Z2236,(R Z5509 u90 90),Z2236,Z2236⟩,⟨Z3113,Z6464,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z440 65),(R Z4194 u84 84),(R Z7183 u44 44),(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5081 u86 86) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R Z5732 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R (R Z6680 u44 44) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4352,Z7320,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5223 u84 84) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,Z5996,Z2768,Z2768⟩,⟨Z3498,Z6809,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z768 15),Z4550,(R Z7574 u46 46),(R u15 Z768 15)⟩,⟨Z1959,(R (R (R Z5336 u86 86) u90 90) u112 112),Z1959,Z1959⟩,⟨(R u113 Z2947 113),Z6184,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3686,Z6919,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3994 u72 72) u90 90),(R Z7102 u44 44),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4815 u72 72) u90 90),(R (R (R Z7763 u46 46) u98 98) u116 116),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2330,(R (R Z5538 u90 90) u112 112),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z6548 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4228 u84 84) u106 106),Z7221,(R Z482 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5113 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2551 49),(R Z5803 u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),Z6714,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z4396 u90 90) u106 106),(R (R Z7357 u44 44) u98 98),(R (R Z696 u30 30) u46 46)⟩,⟨Z1808,(R Z5249 u84 84),Z1808,Z1808⟩,⟨Z2800,Z6035,Z2800,Z2800⟩,⟨Z3560,(R Z6842 u98 98),Z3560,Z3560⟩⟩,⟨⟨Z888,(R Z4634 u112 112),(R Z7619 u46 46),Z888⟩,⟨(R u104 Z2013 104),(R Z5368 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2983,Z6228,Z2983,Z2983⟩,⟨Z3739,(R Z6968 u116 116),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z6977 u44 44),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4648,(R Z7625 u44 44),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R Z5383 u86 86) u106 106),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112)⟩,⟨Z2990,Z6244,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z239 65),(R Z4002 u72 72),(R Z7108 u98 98),(R u65 Z239 65)⟩,⟨Z1235,(R (R Z4821 u72 72) u90 90),(R Z7768 u98 98),Z1235⟩,⟨Z2342,(R Z5556 u90 90),Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4242 u84 84),Z7226,(R u76 Z496 76)⟩,⟨Z1447,Z5129,Z1447,Z1447⟩,⟨Z2594,(R (R Z5819 u106 106) u112 112),Z2594,Z2594⟩,⟨(R u63 Z3274 63),Z6722,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4407 u90 90) u112 112),(R Z7365 u44 44),(R u94 Z705 94)⟩,⟨(R Z1815 u100 100),(R Z5259 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2805 u86 86),Z6052,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3578,(R Z6847 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z7010,Z35⟩,⟨Z978,Z4704,Z7654,Z978⟩,⟨Z2122,(R (R Z5408 u86 86) u112 112),Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6291,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4122 u84 84),(R Z7142 u116 116),(R Z295 u72 72)⟩,⟨Z1292,(R (R Z4883 u72 72) u106 106),(R Z7810 u44 44),Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5584 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3212 94),(R Z6591 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4280 u86 86),(R Z7255 u98 98),(R u76 Z599 76)⟩,⟨(R u94 Z1536 94),(R Z5177 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2658,(R Z5857 u112 112),Z2658,Z2658⟩,⟨Z3372,Z6749,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),Z4470,(R Z7419 u46 46),(R u15 Z728 15)⟩,⟨Z1894,(R Z5290 u84 84),Z1894,Z1894⟩,⟨(R u127 Z2850 127),Z6100,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R (R Z6878 u46 46) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7036,(R u65 Z69 65)⟩,⟨(R Z1071 u86 86),(R (R Z4761 u72 72) u106 106),(R Z7680 u44 44),(R Z1071 u86 86)⟩,⟨(R Z2212 u44 44),(R Z5447 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),Z6419,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,(R Z7168 u46 46),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,(R (R Z5066 u84 84) u106 106),(R (R Z7844 u44 44) u46 46),Z1369⟩,⟨(R u49 Z2518 49),(R Z5649 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),(R Z6656 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4316 u90 90),(R Z7285 u44 44),(R u76 Z615 76)⟩,⟨Z1606,(R (R Z5203 u84 84) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z5966,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,(R Z6775 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),Z4524,Z7478,(R u79 Z750 79)⟩,⟨Z1930,(R (R Z5313 u86 86) u90 90),Z1930,Z1930⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6155 u46 46),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3665,Z6904,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z3906 u84 84),(R Z7063 u44 44),Z141⟩,⟨(R u88 Z1158 88),(R (R Z4788 u72 72) u86 86),(R (R Z7743 u44 44) u98 98),(R u88 Z1158 88)⟩,⟨(R u76 Z2278 76),(R (R Z5517 u90 90) u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3121 u116 116),(R Z6479 u46 46),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4202 u84 84),Z7189,(R u65 Z450 65)⟩,⟨Z1396,(R Z5086 u86 86),Z1396,Z1396⟩,⟨(R u113 Z2540 113),(R Z5748 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3256 127),(R (R Z6691 u46 46) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4366,(R Z7333 u98 98),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5229 u84 84) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2774,(R Z6011 u44 44),Z2774,Z2774⟩,⟨Z3517,Z6817,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4604,(R Z7589 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1970,(R Z5343 u86 86),Z1970,Z1970⟩,⟨(R u113 Z2958 113),Z6200,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3704,(R Z6929 u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z6981,(R u65 Z22 65)⟩,⟨Z940,(R (R Z4660 u106 106) u112 112),(R Z7629 u46 46),Z940⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),(R Z5389 u86 86),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112)⟩,⟨(R Z3012 u106 106),(R Z6255 u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z258,(R Z4016 u72 72),(R Z7113 u44 44),Z258⟩,⟨Z1259,(R (R Z4825 u72 72) u90 90),(R (R Z7788 u44 44) u116 116),Z1259⟩,⟨Z2347,(R Z5564 u90 90),Z2347,Z2347⟩,⟨Z3175,(R Z6564 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4252 u84 84),Z7232,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1471 u30 30),(R Z5141 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2609 49),(R Z5833 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),Z6729,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4424,(R Z7383 u44 44),(R u94 Z709 94)⟩,⟨(R u36 Z1828 36),(R Z5263 u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2814 63),(R Z6064 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,Z6854,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7015,(R u1 Z39 1)⟩,⟨Z985,(R Z4712 u112 112),Z7659,Z985⟩,⟨(R Z2133 u106 106),(R (R Z5413 u86 86) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6312 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4132,(R Z7148 u46 46),(R (R Z299 u72 72) u86 86)⟩,⟨Z1302,(R (R Z4890 u72 72) u112 112),(R Z7814 u46 46),Z1302⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3216 94),Z6600,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4288 u86 86) u106 106),(R Z7262 u116 116),(R u76 Z603 76)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5189 u112 112),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u36 Z2666 36),(R Z5865 u112 112),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3392,Z6755,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),Z4484,Z7426,(R u15 Z734 15)⟩,⟨Z1900,(R (R Z5295 u84 84) u106 106),Z1900,Z1900⟩,⟨Z2870,Z6108,Z2870,Z2870⟩,⟨Z3639,Z6885,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z7041,(R u1 Z92 1)⟩,⟨Z1082,(R (R Z4771 u72 72) u84 84),(R Z7684 u46 46),Z1082⟩,⟨Z2219,(R Z5481 u106 106),Z2219,Z2219⟩,⟨(R Z3096 u44 44),Z6444,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,Z4184,Z7172,Z406⟩,⟨Z1376,(R Z5073 u86 86),(R Z7848 u44 44),Z1376⟩,⟨(R u113 Z2527 113),(R Z5694 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),(R Z6664 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4324,(R Z7289 u46 46),(R u15 Z619 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5207 u84 84) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2750,Z5980,Z2750,Z2750⟩,⟨Z3467,Z6781,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z754 79),Z4536,(R Z7485 u46 46),(R u79 Z754 79)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5328 u86 86) u90 90),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u49 Z2927 49),Z6163,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3671,Z6909,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3966,Z7070,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u88 Z1165 88),(R (R Z4796 u72 72) u86 86),(R (R Z7754 u44 44) u98 98),(R u88 Z1165 88)⟩,⟨Z2313,(R Z5530 u90 90),Z2313,Z2313⟩,⟨(R u63 Z3125 63),Z6492,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z465,(R Z4210 u84 84),(R Z7197 u44 44),Z465⟩,⟨Z1403,(R Z5103 u90 90),Z1403,Z1403⟩,⟨(R u49 Z2544 49),(R Z5796 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),(R Z6700 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4374 u90 90),(R Z7339 u46 46),Z671⟩,⟨Z1730,(R (R Z5233 u84 84) u90 90),Z1730,Z1730⟩,⟨Z2778,(R Z6018 u116 116),Z2778,Z2778⟩,⟨Z3531,Z6823,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4613,(R (R Z7594 u98 98) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5350 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,Z6212,Z2972,Z2972⟩,⟨Z3716,Z6937,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R (R Z6997 u46 46) u98 98),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z4676,(R Z7643 u98 98),(R Z964 u84 84)⟩,⟨Z2087,(R (R Z5397 u86 86) u106 106),Z2087,Z2087⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6274 u44 44),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z263,(R Z4028 u72 72),Z7117,Z263⟩,⟨Z1277,(R Z4850 u72 72),(R Z7793 u46 46),Z1277⟩,⟨Z2394,(R (R Z5571 u90 90) u106 106),Z2394,Z2394⟩,⟨(R Z3199 u30 30),Z6572,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4258 u86 86) u90 90),Z7236,(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),Z5146,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2634 113),(R Z5840 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,Z6736,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z713 94),Z4440,(R (R Z7389 u44 44) u116 116),(R u94 Z713 94)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5267 u84 84),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u63 Z2826 63),Z6079,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z6869 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R (R Z7028 u44 44) u116 116),(R u1 Z43 1)⟩,⟨(R Z995 u24 24),Z4724,Z7665,(R Z995 u24 24)⟩,⟨Z2145,(R Z5417 u86 86),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z6336 u46 46),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4140,(R Z7159 u46 46),(R u15 Z320 15)⟩,⟨(R Z1310 u30 30),(R (R Z4900 u72 72) u112 112),(R Z7835 u44 44),(R Z1310 u30 30)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5618 u106 106),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3220,(R Z6612 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u76 Z607 76),(R Z4296 u86 86),(R Z7268 u46 46),(R u76 Z607 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),Z5906,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,(R Z6761 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),(R Z4500 u112 112),Z7432,(R u79 Z742 79)⟩,⟨Z1911,(R (R Z5303 u84 84) u112 112),Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6131 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3645,Z6893,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z7048 u44 44),(R u65 Z116 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z4780 u72 72) u84 84) u112 112),(R Z7733 u98 98),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2229,(R Z5492 u106 106),Z2229,Z2229⟩,⟨Z3107,(R Z6456 u98 98),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4190 u84 84) u86 86),(R Z7178 u98 98),(R u1 Z426 1)⟩,⟨Z1387,(R Z5077 u86 86),Z1387,Z1387⟩,⟨(R u113 Z2531 113),Z5723,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),(R (R Z6675 u44 44) u46 46),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4342 u106 106),Z7295,(R u15 Z633 15)⟩,⟨(R u88 Z1650 88),(R Z5220 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2762,(R Z5992 u98 98),Z2762,Z2762⟩,⟨Z3493,Z6791,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z762 15),Z4544,Z7570,(R u15 Z762 15)⟩,⟨(R u104 Z1953 104),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2940 113),Z6170,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3680,Z6915,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3986 u72 72) u86 86),(R Z7097 u98 98),(R u65 Z221 65)⟩,⟨Z1181,(R (R Z4806 u72 72) u106 106),(R (R (R Z7760 u44 44) u98 98) u116 116),Z1181⟩,⟨Z2327,(R (R Z5535 u90 90) u106 106),Z2327,Z2327⟩,⟨(R u63 Z3137 63),(R Z6539 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z478,(R Z4222 u84 84),Z7215,Z478⟩,⟨Z1412,(R Z5110 u90 90),Z1412,Z1412⟩,⟨(R u49 Z2548 49),(R Z5800 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),(R Z6708 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4388 u90 90),(R Z7353 u98 98),(R Z693 u46 46)⟩,⟨(R u36 Z1773 36),(R (R Z5240 u84 84) u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2790,Z6027,Z2790,Z2790⟩,⟨Z3542,Z6827,Z3542,Z3542⟩⟩,⟨⟨Z875,Z4626,Z7604,Z875⟩,⟨(R u104 Z2007 104),(R Z5364 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2979,(R Z6223 u116 116),Z2979,Z2979⟩,⟨Z3722,(R Z6943 u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R Z7004 u44 44),(R u65 Z30 65)⟩,⟨Z969,(R Z4693 u112 112),(R (R Z7648 u46 46) u98 98),Z969⟩,⟨Z2105,(R (R Z5402 u86 86) u106 106),Z2105,Z2105⟩,⟨(R u63 Z3024 63),(R Z6282 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z272,(R (R Z4036 u72 72) u112 112),(R (R Z7133 u46 46) u98 98),Z272⟩,⟨(R Z1286 u90 90),(R (R Z4869 u72 72) u106 106),(R Z7804 u46 46),(R Z1286 u90 90)⟩,⟨(R Z2398 u112 112),(R Z5580 u90 90),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6584 u44 44),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4266 u86 86),(R Z7251 u98 98),(R u79 Z557 79)⟩,⟨Z1492,(R Z5168 u112 112),Z1492,Z1492⟩,⟨Z2652,(R (R Z5849 u106 106) u112 112),Z2652,Z2652⟩,⟨Z3325,(R Z6743 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z717 94),(R Z4454 u112 112),(R Z7395 u116 116),(R u94 Z717 94)⟩,⟨Z1879,(R (R Z5281 u84 84) u112 112),Z1879,Z1879⟩,⟨(R u127 Z2841 127),(R Z6091 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R (R Z6874 u44 44) u46 46),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R Z7032 u46 46),(R u65 Z63 65)⟩,⟨Z1048,(R (R Z4752 u72 72) u86 86),Z7676,Z1048⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5424 u90 90) u106 106),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3075,Z6404,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z344 79),Z4148,(R (R Z7164 u44 44) u116 116),(R u79 Z344 79)⟩,⟨Z1345,(R (R Z5059 u84 84) u90 90),(R Z7840 u116 116),Z1345⟩,⟨(R u49 Z2510 49),(R Z5635 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z6623,Z3224,Z3224⟩⟩,⟨⟨(R u76 Z611 76),(R Z4308 u86 86),(R Z7280 u116 116),(R u76 Z611 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5199 u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),Z5959,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,Z6767,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),Z4512,(R Z7451 u98 98),(R u79 Z746 79)⟩,⟨Z1920,(R (R Z5309 u84 84) u112 112),Z1920,Z1920⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6139,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3656,Z6899,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7052,(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),(R (R Z4784 u72 72) u86 86),(R (R Z7738 u98 98) u116 116),(R Z1150 u24 24)⟩,⟨Z2237,(R Z5510 u90 90),Z2237,Z2237⟩,⟨Z3116,Z6472,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R Z4196 u84 84),(R Z7184 u46 46),(R u65 Z441 65)⟩,⟨Z1392,(R Z5082 u86 86),Z1392,Z1392⟩,⟨(R u113 Z2535 113),(R (R Z5734 u106 106) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R Z6683 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4354 u112 112),(R Z7322 u98 98),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5224 u84 84) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2769,Z5999,Z2769,Z2769⟩,⟨Z3505,Z6812,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4552,(R Z7575 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1960,(R (R Z5337 u86 86) u90 90),Z1960,Z1960⟩,⟨(R u113 Z2952 113),Z6188,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3697,Z6920,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3995 u72 72) u90 90),(R Z7103 u46 46),(R u65 Z232 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R (R Z4817 u72 72) u90 90),(R (R Z7764 u46 46) u98 98),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2338,(R Z5539 u90 90),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R Z6551 u44 44) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4232 u84 84),(R Z7222 u44 44),(R Z483 u12 12)⟩,⟨Z1427,(R Z5114 u90 90),Z1427,Z1427⟩,⟨(R u113 Z2572 113),(R Z5807 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),Z6715,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4400 u90 90),(R (R Z7358 u46 46) u98 98),(R (R Z697 u30 30) u46 46)⟩,⟨Z1809,(R (R Z5251 u84 84) u106 106),Z1809,Z1809⟩,⟨(R Z2801 u86 86),Z6036,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3561,(R (R Z6843 u44 44) u98 98),Z3561,Z3561⟩⟩,⟨⟨Z889,(R Z4636 u112 112),(R Z7620 u116 116),Z889⟩,⟨Z2015,(R (R Z5369 u86 86) u112 112),Z2015,Z2015⟩,⟨Z2984,Z6231,Z2984,Z2984⟩,⟨Z3756,Z6970,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35319 ok35319)
