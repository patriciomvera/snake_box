import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s31763 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107214597963816) (lf 9003002015344788996178) (lf 90117)) (node (lf 102816619602099) (lf 8855419025868775440412) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 1564856) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 12348325900) (lf 16980599005) (lf 16980599005))) (node (node (lf 7600842263877932630150) (lf 1080966176089964602) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980123835) (lf 1080987063388209192) (lf 16980123835) (lf 16980123835)) (node (lf 1925349) (lf 14497079338) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 1044936278552674324) (lf 3522833) (lf 3522833))) (node (node (lf 10537361547) (lf 1135039058432458864) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 8855301946572114755638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 14093533196) (lf 8255266859) (lf 8255266859)) (node (lf 3293511) (lf 945863679390810148) (lf 3293511) (lf 3293511))) (node (node (lf 15100813469) (lf 8043744265628499492880) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434513) (lf 8043744296414825070664) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662517) (lf 134152364916786) (lf 16443662517) (lf 16443662517)) (node (lf 3219847) (lf 97863783284786) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 123158389325864) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 1008905279020367912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510321693) (lf 14765514844) (lf 6510321693) (lf 6510321693)) (node (lf 2105595) (lf 115454224498700) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1080969474624847936) (lf 14161191059) (lf 14161191059)) (node (lf 1135012671697354908) (lf 8265069182209072152622) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7852597349) (lf 14497079480) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 990873288056635412) (lf 3178789) (lf 3178789))) (node (node (lf 10478164982626875817996) (lf 1080943082922639376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 128107668906181) (lf 9298059835337991585850) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449731119) (lf 14496727060) (lf 7449731119) (lf 7449731119)) (node (lf 3293521) (lf 1044950569250865188) (lf 3293521) (lf 3293521))) (node (node (lf 88255274414891845003001860) (lf 1134992876326158364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1089990970752647314) (lf 1008923977966157910) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 127556503011396) (lf 16577781975) (lf 16577781975)) (node (lf 878297594512916496) (lf 111063023321162) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 13356032135) (lf 1080959579020197934) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503578646) (lf 900825483422728232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9298167940976811278492) (lf 14497079308) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067569) (lf 81369229459476) (lf 8658067569) (lf 8658067569))) (node (node (lf 99516339626117) (lf 1135017070347386952) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526433) (lf 918844287226544180) (lf 12953526433) (lf 12953526433)) (node (lf 7986798663) (lf 990899676537126980) (lf 7986798663) (lf 7986798663)) (node (lf 3359023) (lf 91262283989028) (lf 3359023) (lf 3359023))) (node (node (lf 221199) (lf 9297978747454954586128) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 927853686309896256) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084186193) (lf 15570108452) (lf 70926084186193) (lf 70926084186193)) (node (lf 3539291) (lf 7748515307749944885286) (lf 3539291) (lf 3539291))) (node (node (lf 57727112241189) (lf 7084387479601361141788) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 9298167932724164952142) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 1769552) (lf 17248886969) (lf 17248886969)) (node (lf 963877532305375248) (lf 118760409792580) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1206980094371930116) (lf 1080962874132037667) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12416639157) (lf 117661435084840) (lf 12416639157) (lf 12416639157)) (node (lf 106390194929471084095471648) (lf 1099000914557960212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 101165002211348) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 12282159239) (lf 12282159239)) (node (lf 918844288368394372) (lf 8855364995867386429492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960349040712) (lf 122610312216668) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522875) (lf 882803388063301668) (lf 3522875) (lf 3522875))) (node (node (lf 1826967) (lf 7896107262643771342864) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465358) (lf 8855419045659984740416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 13153894442) (lf 16443662547) (lf 16443662547)) (node (lf 3342697) (lf 1044946171204288554) (lf 3342697) (lf 3342697))) (node (node (lf 1071961176664227982) (lf 9298059818845317169180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709622509769) (lf 120959097626716) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980598971) (lf 134155183489116) (lf 16980598971) (lf 16980598971)) (node (lf 864776894858919964) (lf 990907372917112912) (lf 864776894858919964) (lf 864776894858919964))))) (node (node (node (node (lf 1138821) (lf 105557613084712) (lf 1044956074325377116) (lf 1138821)) (node (lf 102816619585683) (lf 9298239962830412316700) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 13288333382) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549853) (lf 7248052236) (lf 16980549853) (lf 16980549853))) (node (node (lf 1225023080250851340) (lf 112163072270400) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1532061) (lf 7600869301964008489006) (lf 1532061) (lf 1532061)) (node (lf 1925351) (lf 122610043469874) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 7748515297854340235284) (lf 3473689) (lf 3473689))) (node (node (lf 14698111123) (lf 7379400270195359711248) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 9298059833138968330294) (lf 1646665) (lf 1646665)) (node (lf 137454927306954) (lf 884748) (lf 137454927306954) (lf 137454927306954)) (node (lf 3539273) (lf 1044943972181000228) (lf 3539273) (lf 3539273))) (node (node (lf 1335331) (lf 8855446040869469945872) (lf 1335331) (lf 1335331)) (node (lf 62128917192721) (lf 8265123239698251857992) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443547829) (lf 1507408) (lf 16443547829) (lf 16443547829)) (node (lf 3359103) (lf 1098976173398786098) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 138546787147816) (lf 2483134469) (lf 2483134469)) (node (lf 101716973740181) (lf 900819985864507432) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 15570108511) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 1044950569250865164) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 112163609141320) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 7084387492795500675124) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 122610311954524) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8117513229723985657876) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230805) (lf 918829991159250960) (lf 121506572230805) (lf 121506572230805)) (node (lf 127557845983430) (lf 8265069188806141919290) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175194287) (lf 134150351650836) (lf 16175194287) (lf 16175194287)) (node (lf 3424597) (lf 14496399396) (lf 3424597) (lf 3424597))) (node (node (lf 56628003282983) (lf 918829991964557340) (lf 56628003282983) (lf 56628003282983)) (node (lf 6241804309) (lf 1080983771027472474) (lf 6241804309) (lf 6241804309)) (node (lf 16577896665) (lf 115462009143366) (lf 16577896665) (lf 16577896665)) (node (lf 878301992559493136) (lf 127555697705040) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 2885787659) (lf 864790088797028387) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669491) (lf 981890277923356712) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 105015709696020) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 1044916484390027284) (lf 8657969217) (lf 8657969217))) (node (node (lf 98966046916740) (lf 117661435715670) (lf 98966046916740) (lf 98966046916740)) (node (lf 680003) (lf 8265042163909842763828) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1098986074036666436) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 945847186716147748) (lf 3522863) (lf 3522863))) (node (node (lf 86441664369572614215221262) (lf 8264979093723850162192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 1080976073640771648) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132188991568) (lf 97867675353126) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3440993) (lf 990883183661285414) (lf 3440993) (lf 3440993))) (node (node (lf 32438747488267) (lf 7600923335263932383260) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104422856248672278) (lf 9298140915524447191126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153056760913526968) (lf 16375513168) (lf 1153056760913526968) (lf 1153056760913526968)) (node (lf 1008913528579162128) (lf 8117513256112264724548) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 3154255887) (lf 1135006073083625524) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 963883575726948392) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 107764957872164) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 1098959680723828756) (lf 3293443) (lf 3293443))) (node (node (lf 153933775552532) (lf 1008923977362178134) (lf 153933775552532) (lf 153933775552532)) (node (lf 1630279) (lf 9298122882434240004148) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 134155385634932) (lf 16175145191) (lf 16175145191)) (node (lf 3440961) (lf 118759201587236) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 9298059812248247402512) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 9298239982621621616704) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 14093533226) (lf 16846315731) (lf 16846315731)) (node (lf 3260781) (lf 120960775323690) (lf 3260781) (lf 3260781))) (node (node (lf 16174817455) (lf 1008918477186793500) (lf 16174817455) (lf 16174817455)) (node (lf 123159866687688) (lf 1826828) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250171) (lf 747678904554258444) (lf 16846250171) (lf 16846250171)) (node (lf 927848736091652124) (lf 120960775323728) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 1138823) (lf 13691543592) (lf 134154915053676) (lf 1138823)) (node (lf 8929043885775664726162) (lf 819754091852234792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 14966931530) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 97861903990796) (lf 1056879) (lf 1056879))) (node (node (lf 10738606222) (lf 927848738507571264) (lf 10738606222) (lf 10738606222)) (node (lf 12953493661) (lf 918839888777314350) (lf 12953493661) (lf 12953493661)) (node (lf 1990891) (lf 107764488331332) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 7379562422871689527354) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639378441399517284) (lf 9932455956) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 115454224498724) (lf 3293515) (lf 3293515))) (node (node (lf 417827) (lf 864776894657396764) (lf 417827) (lf 417827)) (node (lf 5839151123) (lf 9298167929425630068808) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 15570763880) (lf 7986798647) (lf 7986798647)) (node (lf 3506559) (lf 990899682509815876) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 819750800632234030) (lf 13221666949) (lf 13221666949)) (node (lf 12416622741) (lf 1080963973643681832) (lf 12416622741) (lf 12416622741)) (node (lf 139103053766813) (lf 1826924) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 134154915053580) (lf 2056383) (lf 2056383))) (node (node (lf 1946329107) (lf 927851487487967304) (lf 1946329107) (lf 1946329107)) (node (lf 1564847) (lf 7379562419573154644020) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 134155385372788) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 990910675210174484) (lf 3424553) (lf 3424553))) (node (node (lf 14832378013) (lf 918833289694183440) (lf 14832378013) (lf 14832378013)) (node (lf 12175328513094792527882) (lf 8855446063959214129210) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 1507364) (lf 16040911023) (lf 16040911023)) (node (lf 3473751) (lf 127550597431332) (lf 3473751) (lf 3473751))) (node (node (lf 88859811120682653817520134) (lf 918833290499489820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852499013) (lf 1135039061183922288) (lf 7852499013) (lf 7852499013)) (node (lf 16577667257) (lf 13288439878) (lf 16577667257) (lf 16577667257)) (node (lf 864770297789153296) (lf 1098993770148298834) (lf 864770297789153296) (lf 864770297789153296)))) (node (node (node (lf 13624369291) (lf 900827139937992756) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418983) (lf 112163608395816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 6567788569145960087572) (lf 17249050849) (lf 17249050849))) (node (node (lf 188435) (lf 138552156643452) (lf 188435) (lf 188435)) (node (lf 1728707) (lf 963882482523619380) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 115454224498751) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 1098969576328445988) (lf 3424565) (lf 3424565))) (node (node (lf 1564833) (lf 7600923328666862616592) (lf 1564833) (lf 1564833)) (node (lf 120960038027460) (lf 8265069192104676802624) (lf 120960038027460) (lf 120960038027460)) (node (lf 1990771) (lf 11140726822) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 1044932977064558634) (lf 3539297) (lf 3539297))) (node (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 8855446081551400173658) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153055660596461752) (lf 14093746258) (lf 1153055660596461752) (lf 1153055660596461752)) (node (lf 89620666974236) (lf 1098997069488488516) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 9731956871) (lf 927841589735833654) (lf 9731956871) (lf 9731956871)) (node (lf 12550824091) (lf 1135020364117164072) (lf 12550824091) (lf 12550824091)) (node (lf 1153045214564909216) (lf 14967046180) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 801722102901522452) (lf 3244301) (lf 3244301))) (node (node (lf 18790744084) (lf 1008926176385433690) (lf 18790744084) (lf 18790744084)) (node (lf 98531217821735768159698950) (lf 8855446060660679245876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388489) (lf 9932275724) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 108863999754276) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 1008918476381487120) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 1008918480139583560) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 884778) (lf 2007157) (lf 2007157)) (node (lf 3457393) (lf 882806693980307506) (lf 3457393) (lf 3457393))) (node (node (lf 1974417) (lf 8043708243428550230044) (lf 1974417) (lf 1974417)) (node (lf 104575551798932480008470554) (lf 1564708) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 891794094777597964) (lf 68727732084845) (lf 68727732084845)) (node (lf 1008913529384468508) (lf 120953527566416) (lf 1008913529384468508) (lf 1008913529384468508))))) (node (node (node (node (lf 1204363) (lf 117660831105064) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 112162266054696) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369947) (lf 14093639762) (lf 8389369947) (lf 8389369947)) (node (lf 1007711) (lf 120958627840012) (lf 1007711) (lf 1007711))) (node (node (lf 5570453523) (lf 981890277923381312) (lf 5570453523) (lf 5570453523)) (node (lf 1482909) (lf 918844286823890990) (lf 1482909) (lf 1482909)) (node (lf 1597603) (lf 12819300432) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 972888580119150612) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 900799095143464976) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477237857751474244) (lf 8855301948771138011194) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7584211047) (lf 108861583835156) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 7248412708) (lf 3457359) (lf 3457359))) (node (node (lf 55528894308389) (lf 963856087935942684) (lf 55528894308389) (lf 55528894308389)) (node (lf 133605361344659) (lf 1008919579919646798) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023639) (lf 13153992772) (lf 2023639) (lf 2023639)) (node (lf 878287698908119056) (lf 108863999836230) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 11208351879) (lf 112161864310830) (lf 11208351879) (lf 11208351879)) (node (lf 1098979476296319124) (lf 927843783054671912) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053652125) (lf 122605478772748) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 801722100888141844) (lf 1958111) (lf 1958111))) (node (node (lf 237589) (lf 1008916280780783688) (lf 237589) (lf 237589)) (node (lf 1441222253865320480) (lf 8043645206227906461748) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 134155989721284) (lf 945863686705791044) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162411) (lf 9003001981259928535060) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 8264952072126085890064) (lf 270359) (lf 270359)) (node (lf 113813212455051) (lf 8043681241621995257920) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856946281) (lf 655396) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 8117369124431514189862) (lf 3391835) (lf 3391835))) (node (node (lf 1035927981531652258) (lf 8264952078723155656732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1531274456344330260) (lf 9298122896727891165262) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16443580633) (lf 127556905664586) (lf 16443580633) (lf 16443580633)) (node (lf 112161125957648) (lf 120958627971164) (lf 112161125957648) (lf 112161125957648)))) (node (node (node (lf 9887580933094851559428) (lf 1008905279020367907) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 1008916274136809512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 122610043224084) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 8117315071340380995604) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838659603) (lf 1008919577168183374) (lf 5838659603) (lf 5838659603)) (node (lf 112713432342661) (lf 1135019268364009524) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 1004423677276291154) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 14495858724) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 8855301925681393827856) (lf 1564827) (lf 1564827)) (node (lf 14765629636) (lf 8265105220901695832128) (lf 14765629636) (lf 14765629636)) (node (lf 7986896979) (lf 127554489745446) (lf 7986896979) (lf 7986896979)) (node (lf 3342691) (lf 115461069619242) (lf 3342691) (lf 3342691))) (node (node (lf 11745419407) (lf 7896107269240841109532) (lf 11745419407) (lf 11745419407)) (node (lf 8191327264458147414166) (lf 105013293342740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 1769580) (lf 8255135803) (lf 8255135803)) (node (lf 878300893853155356) (lf 1098986069003436100) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 13892706443) (lf 864793393975787578) (lf 13892706443) (lf 13892706443)) (node (lf 1126004372998078618) (lf 1135024762163740712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876611) (lf 1044926379995160614) (lf 876611) (lf 876611)) (node (lf 3408145) (lf 882806691967041556) (lf 3408145) (lf 3408145))) (node (node (lf 6107127827) (lf 1080987066810892384) (lf 6107127827) (lf 6107127827)) (node (lf 127008023060679) (lf 7379562420672666271798) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1507340) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 14497021988) (lf 3293509) (lf 3293509))) (node (node (lf 4362346513) (lf 8043708236831480463376) (lf 4362346513) (lf 4362346513)) (node (lf 62127843434569) (lf 8043708267617806041160) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566517) (lf 115460666966066) (lf 8389566517) (lf 8389566517)) (node (lf 3277173) (lf 9002893911361545863218) (lf 3277173) (lf 3277173))) (node (node (lf 32439284441139) (lf 8043744272225569259548) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 11140849702) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619420) (lf 990873288056143884) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 95668450738216) (lf 990910679370924114) (lf 95668450738216) (lf 95668450738216)))))) (node (node (node (node (node (lf 90119) (lf 102265520603176) (lf 1044950569519480914) (lf 90119)) (node (lf 100617462112403) (lf 9298140883638609985564) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 1827000) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 5369004044) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 900825489529700416) (lf 1187857) (lf 1187857)) (node (lf 1532085) (lf 1135030259721961512) (lf 1532085) (lf 1532085)) (node (lf 1990885) (lf 122607895986226) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 101165002752020) (lf 3375385) (lf 3375385))) (node (node (lf 12550643867) (lf 702640709391581200) (lf 12550643867) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 7896107283534492270646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 1769484) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 1044942872669356068) (lf 3342663) (lf 3342663))) (node (node (lf 15100813457) (lf 9298122862643030704144) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192777) (lf 8265105225299742343240) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664576181) (lf 13154844740) (lf 139104664576181) (lf 139104664576181)) (node (lf 3391869) (lf 1098976173398556722) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7158066364012550996100) (lf 131952334995496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461703188) (lf 1080962874132037672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 68725987057693) (lf 14764728412) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 14496169996) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 1080971125838446656) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 9298086850338686091310) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 14497022047) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 81371108868116) (lf 3195173) (lf 3195173))) (node (node (lf 10478164980977407000588) (lf 1134986279256391696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 118760746303684) (lf 927853685907243066) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194347) (lf 120956211920916) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 1098993765584617508) (lf 3162451) (lf 3162451))) (node (node (lf 10773348927598900822020) (lf 6641611578635998052380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8929206034056095482002) (lf 1080981572004216918) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 13154222148) (lf 16577781943) (lf 16577781943)) (node (lf 810737552788455440) (lf 115461069619280) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 891803995751956615) (lf 1080971124630487086) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11437512784544503480342) (lf 112163071459368) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1135028616763637916) (lf 14967046156) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067553) (lf 945837291111481364) (lf 8658067553) (lf 8658067553))) (node (node (lf 810733704834072708) (lf 113263389204558) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 565315) (lf 7600959377255090946100) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 801731996492808228) (lf 3440943) (lf 3440943))) (node (node (lf 778267) (lf 7084387473004291375120) (lf 778267) (lf 778267)) (node (lf 8634058124478226456770) (lf 963882483328925760) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577312605488510992464) (lf 884772) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3318163) (lf 9002893904764476096550) (lf 3318163) (lf 3318163))) (node (node (lf 162730472685604) (lf 7379535384781250838556) (lf 162730472685604) (lf 162730472685604)) (node (lf 65426781003847) (lf 9298239990318203011150) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248755897) (lf 14764703824) (lf 17248755897) (lf 17248755897)) (node (lf 981874338628845584) (lf 107759387934788) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 1171471) (lf 1080962877555081268) (lf 1171471) (lf 1171471)) (node (lf 12953526455) (lf 123158993305640) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450596896) (lf 122607492284452) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227907) (lf 909808493555695636) (lf 3227907) (lf 3227907))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 9298086853637220974644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040680) (lf 127557845901416) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 891810587452260388) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 8043681215233716191248) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 9298140903429819285568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 13288128554) (lf 16443662515) (lf 16443662515)) (node (lf 3178861) (lf 14496170026) (lf 3178861) (lf 3178861))) (node (node (lf 1581231) (lf 927853683893977116) (lf 1581231) (lf 1581231)) (node (lf 15101272279) (lf 127556167467103) (lf 15101272279) (lf 15101272279)) (node (lf 16846315739) (lf 15570141288) (lf 16846315739) (lf 16846315739)) (node (lf 900827138327379996) (lf 1044950569250865232) (lf 900827138327379996) (lf 900827138327379996))))) (node (node (node (node (lf 1204357) (lf 107215269134376) (lf 120960775454812) (lf 1204357)) (node (lf 133603213631667) (lf 864786790262095912) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 14966898758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 801731996492808204) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389081661512728588) (lf 112163071483968) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2072763) (lf 8264952088618760306734) (lf 2072763) (lf 2072763)) (node (lf 1990887) (lf 1044932977064927282) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 972885281584218132) (lf 3490073) (lf 3490073))) (node (node (lf 14698111115) (lf 918820095554453520) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453701) (lf 1008918478931623990) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930661) (lf 16375513100) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 1098987168514752548) (lf 3162443) (lf 3162443))) (node (node (lf 303139) (lf 9298167898639304491024) (lf 303139) (lf 303139)) (node (lf 12396716473473078771784) (lf 8855419050058031251528) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104664461493) (lf 14094368850) (lf 139104664461493) (lf 139104664461493)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 138551552344104) (lf 4630618117) (lf 4630618117)) (node (lf 12148170901) (lf 927841584031383592) (lf 12148170901) (lf 12148170901)) (node (lf 123709890977949) (lf 15571083368) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 1098993765584617484) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 112163608395843) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 7379535397975390371892) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 127556168122472) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 8560235087493820203028) (lf 3326245) (lf 3326245))) (node (node (lf 14832345243) (lf 6862999522521609830416) (lf 14832345243) (lf 14832345243)) (node (lf 127557845983428) (lf 8855364999165921312826) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040943823) (lf 11140382756) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 134154915053604) (lf 3359063) (lf 3359063))) (node (node (lf 30239724199943) (lf 8855220867485170778140) (lf 30239724199943) (lf 30239724199943)) (node (lf 7852417093) (lf 1135026966556016730) (lf 7852417093) (lf 7852417093)) (node (lf 16577896633) (lf 14497136710) (lf 16577896633) (lf 16577896633)) (node (lf 837759150552727568) (lf 12348915792) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 5033271307) (lf 864790095440904244) (lf 5033271307) (lf 5033271307)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 101165002645524) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 81371108507668) (lf 8657838145) (lf 8657838145))) (node (node (lf 810733704834072708) (lf 123158993854560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1614019) (lf 8855337974269622157364) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1099000917779185732) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 990883183660941348) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 9297996761853464100880) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 1135019269169315904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 12349390886) (lf 16175194345) (lf 16175194345)) (node (lf 3473761) (lf 9002956955159259398182) (lf 3473761) (lf 3473761))) (node (node (lf 58827831894059) (lf 7896071240443822080028) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248573974) (lf 8855446079352376918102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153056760913395896) (lf 14497235026) (lf 1153056760913395896) (lf 1153056760913395896)) (node (lf 1080953530431176720) (lf 8560235113882099269700) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 11584834533905444192282) (lf 981897974504865832) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1013431976714764448) (lf 122608700391460) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 828760197903564820) (lf 3318163) (lf 3318163))) (node (node (lf 153933775552532) (lf 1080981569252753494) (lf 153933775552532) (lf 153933775552532)) (node (lf 47834058006599) (lf 8265123228703135580212) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404873) (lf 1044956066809110620) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473729) (lf 1044932977064558628) (lf 3473729) (lf 3473729))) (node (node (lf 270365) (lf 927853683088670736) (lf 270365) (lf 270365)) (node (lf 131405532684431) (lf 927853686846767176) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 1769514) (lf 16846315699) (lf 16846315699)) (node (lf 3309933) (lf 134154915053610) (lf 3309933) (lf 3309933))) (node (node (lf 16174669969) (lf 1080976071224852508) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 12819005460) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 81366679191564) (lf 16846119099) (lf 16846119099)) (node (lf 963859940924637212) (lf 127557845188688) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 1204359) (lf 113260637044776) (lf 1099005860212736104) (lf 1204359)) (node (lf 8929061900174174208146) (lf 837768490630152232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510321755) (lf 1564752) (lf 6510321755) (lf 6510321755)) (node (lf 1056863) (lf 107764488110092) (lf 1056863) (lf 1056863))) (node (node (lf 1204243) (lf 963875884313002048) (lf 1204243) (lf 1204243)) (node (lf 16980123829) (lf 8265006131814288850990) (lf 16980123829) (lf 16980123829)) (node (lf 1925283) (lf 122608701341764) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 972886381095862292) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 8855139796094808195088) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477224663142154308) (lf 918839889582620730) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1639378441600868452) (lf 97866467393556) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342667) (lf 14496170020) (lf 3342667) (lf 3342667))) (node (node (lf 1368227) (lf 900805692213231644) (lf 1368227) (lf 1368227)) (node (lf 7718264915) (lf 9298239987019668127816) (lf 7718264915) (lf 7718264915)) (node (lf 7986667575) (lf 1507436) (lf 7986667575) (lf 7986667575)) (node (lf 3539327) (lf 1044942878038360132) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13154549893) (lf 837765199141748782) (lf 13154549893) (lf 13154549893)) (node (lf 16443187381) (lf 864793387331960872) (lf 16443187381) (lf 16443187381)) (node (lf 139103322218701) (lf 16376127604) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023663) (lf 134148204101644) (lf 2023663) (lf 2023663))) (node (node (lf 172051) (lf 963880284506996808) (lf 172051) (lf 172051)) (node (lf 1581121) (lf 918839889179967540) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 1044953870738718740) (lf 3457321) (lf 3457321))) (node (node (lf 14832345237) (lf 7600869285471334072336) (lf 14832345237) (lf 14832345237)) (node (lf 12175328519691862294538) (lf 918844288031850560) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 13153894436) (lf 16040714415) (lf 16040714415)) (node (lf 3490135) (lf 1099005860212703268) (lf 3490135) (lf 3490135))) (node (node (lf 100617059360903) (lf 7600869292068403839004) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689621) (lf 8043744299713359953998) (lf 6241689621) (lf 6241689621)) (node (lf 17248985321) (lf 134153707094086) (lf 17248985321) (lf 17248985321)) (node (lf 878307490117713936) (lf 120960776077404) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 111061010333835) (lf 927840490224205876) (lf 111061010333835) (lf 111061010333835)) (node (lf 135801968320663) (lf 927851479636181032) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 122605479264276) (lf 1827035) (lf 1827035)) (node (lf 2105585) (lf 7231871355800711905300) (lf 2105585) (lf 2105585))) (node (node (lf 188423) (lf 963883580894396494) (lf 188423) (lf 188423)) (node (lf 1613893) (lf 981896881033134132) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 122610311200848) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 97859890659364) (lf 3359031) (lf 3359031))) (node (node (lf 1826977) (lf 7896071233846752313360) (lf 1826977) (lf 1826977)) (node (lf 13758972100) (lf 8855365002464456196160) (lf 13758972100) (lf 13758972100)) (node (lf 7986913395) (lf 115459861659686) (lf 7986913395) (lf 7986913395)) (node (lf 3162467) (lf 1098976173398310954) (lf 3162467) (lf 3162467))) (node (node (lf 61026049810471) (lf 9298023790048298139676) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 9298167939321234718810) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 134154512400466) (lf 2056315) (lf 2056315)) (node (lf 85766403588124) (lf 9003002007648207601732) (lf 85766403588124) (lf 85766403588124)))) (node (node (node (lf 11745239183) (lf 1008913531129298998) (lf 11745239183) (lf 11745239183)) (node (lf 16845856947) (lf 981902372551442472) (lf 16845856947) (lf 16845856947)) (node (lf 876645) (lf 7248535588) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 972875385979420692) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1080983768276009050) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 9298167918430513791028) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241481) (lf 294924) (lf 15638241481) (lf 15638241481)) (node (lf 3178821) (lf 111063023042596) (lf 3178821) (lf 3178821))) (node (node (lf 270353) (lf 1080976070419546128) (lf 270353) (lf 270353)) (node (lf 1071978770998018190) (lf 1080976074177642568) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566579) (lf 16375513130) (lf 8389566579) (lf 8389566579)) (node (lf 3482023) (lf 891813893235064882) (lf 3482023) (lf 3482023))) (node (node (lf 16174817425) (lf 8265069172313467502620) (lf 16174817425) (lf 16174817425)) (node (lf 104576584825608357357961242) (lf 778276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 909808493555515404) (lf 70926889558125) (lf 70926889558125)) (node (lf 1080953531236483100) (lf 1098999263142838352) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 1335435) (lf 119857706909736) (lf 1335435) (lf 1335435)) (node (lf 64324987412517) (lf 927840484519739432) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869853) (lf 14966997074) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 127555697704972) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 981891934036115520) (lf 10134659219) (lf 10134659219)) (node (lf 2072757) (lf 8265042160611307880494) (lf 2072757) (lf 2072757)) (node (lf 8929278100447367282850) (lf 14966784080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9002920916466635718676) (lf 3359007) (lf 3359007))) (node (node (lf 10477894764999764770828) (lf 112159850037264) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119310502125765) (lf 918844287629197370) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211023) (lf 111060607123476) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 134148203872292) (lf 3490127) (lf 3490127))) (node (node (lf 10773132748219717271556) (lf 981870486713860124) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1089990970954113218) (lf 1080977173957705806) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023607) (lf 115461874925636) (lf 2023607) (lf 2023607)) (node (lf 89619861667856) (lf 1044943977549987910) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 13355835527) (lf 963865988708352046) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 981886979388424232) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520908) (lf 14966784012) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1958079) (lf 101165002162196) (lf 1958079) (lf 1958079))) (node (node (lf 434197) (lf 1080973872671359048) (lf 434197) (lf 434197)) (node (lf 1441222253865320480) (lf 8265006135112823734324) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 1044916484659019796) (lf 3260715) (lf 3260715))) (node (node (lf 270351) (lf 8855247882485865283600) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 8265042170506912530496) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856946257) (lf 14093533220) (lf 62129856946257) (lf 62129856946257)) (node (lf 3440987) (lf 801732000385220646) (lf 3440987) (lf 3440987))) (node (node (lf 1035923583015338118) (lf 8855247889082935050268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531287651155066900) (lf 8265123242996786741326) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16443580601) (lf 13556875338) (lf 16443580601) (lf 16443580601)) (node (lf 112163273441296) (lf 1098999267706437724) (lf 112163273441296) (lf 112163273441296)))) (node (node (node (lf 1206973497100812292) (lf 1008905283517022260) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651826838) (lf 1080973869248479272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695248) (lf 990873288258060308) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248821441) (lf 747678909252026388) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838921751) (lf 1008919579315667022) (lf 5838921751) (lf 5838921751)) (node (lf 125907571875973) (lf 7896134304032744914996) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243881) (lf 1044950569250971730) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440955) (lf 127550328487972) (lf 3440955) (lf 3440955))) (node (node (lf 1826971) (lf 9298023783451228373008) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 11140956198) (lf 7718199347) (lf 7718199347)) (node (lf 3211625) (lf 120958627840042) (lf 3211625) (lf 3211625))) (node (node (lf 16040452263) (lf 8043681221830785957916) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 12819300447) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 16376332404) (lf 16980599027) (lf 16980599027)) (node (lf 819744752848519196) (lf 945866977925791818) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 11745222791) (lf 900827140340645946) (lf 11745222791) (lf 11745222791)) (node (lf 12953542837) (lf 1008926169741606952) (lf 12953542837) (lf 12953542837)) (node (lf 876579) (lf 91266713640998) (lf 876579) (lf 876579)) (node (lf 3440913) (lf 101165002522644) (lf 3440913) (lf 3440913))) (node (node (lf 6107127819) (lf 1080987068958376032) (lf 6107127819) (lf 6107127819)) (node (lf 127008023109831) (lf 918839889314185270) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 13153894412) (lf 8255283307) (lf 8255283307)) (node (lf 3342661) (lf 120958627840036) (lf 3342661) (lf 3342661))) (node (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 44535523123217) (lf 8265069196502723313736) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852564533) (lf 14496972850) (lf 7852564533) (lf 7852564533)) (node (lf 3252619) (lf 9002902918560800620594) (lf 3252619) (lf 3252619))) (node (node (lf 63225878454323) (lf 8265105201110486532124) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733439131) (lf 14966636582) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227553884) (lf 81371108376588) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 107214061027368) (lf 1044953874899468370) (lf 107214061027368) (lf 107214061027368)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561507) (lf 9003056058540317540434) (lf 77978150488493595035746308)) (node (lf 133602945179827) (lf 8855446047466539712540) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855771) (lf 13154115652) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050869) (lf 14495809548) (lf 17249050869) (lf 17249050869))) (node (node (lf 44531361898509) (lf 900827140743299136) (lf 44531361898509) (lf 44531361898509)) (node (lf 12550840477) (lf 1135039055815114792) (lf 12550840477) (lf 12550840477)) (node (lf 1876163) (lf 882810542271004722) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 1098979474081218580) (lf 3408153) (lf 3408153))) (node (node (lf 14698127515) (lf 6641530507245635469328) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 14764703756) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 107759387836452) (lf 3424585) (lf 3424585))) (node (node (lf 15101075617) (lf 8265123208911926280208) (lf 15101075617) (lf 15101075617)) (node (lf 53331750363153) (lf 8855401035659521736776) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549861) (lf 13289062470) (lf 16980549861) (lf 16980549861)) (node (lf 3416479) (lf 1098997068280528946) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 131954482479144) (lf 1089541) (lf 1089541)) (node (lf 1387172460461588500) (lf 1135006070465789992) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8389369885) (lf 14967079004) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 120952453726220) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 1135012670153392192) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 8265105211006091182126) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 14967046328) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1098959680724140052) (lf 3227941) (lf 3227941))) (node (node (lf 10478164982626875768844) (lf 6641611572038928285712) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127556839325892) (lf 963882482926272570) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 120960775323684) (lf 3227987) (lf 3227987))) (node (node (lf 1368103) (lf 7084333436405832597532) (lf 1368103) (lf 1368103)) (node (lf 6241804357) (lf 1135024767532761174) (lf 6241804357) (lf 6241804357)) (node (lf 16577650871) (lf 134153572876356) (lf 16577650871) (lf 16577650871)) (node (lf 878300893047848976) (lf 14497022032) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 1138699) (lf 1135002774548742190) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 927847081589604392) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232406172) (lf 122605478903828) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067521) (lf 118757188206612) (lf 8658067521) (lf 8658067521))) (node (node (lf 85771907383428) (lf 113263388508227) (lf 85771907383428) (lf 85771907383428)) (node (lf 581699) (lf 7896107282434980642868) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 107764958199876) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 101166210138148) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 918836588229115920) (lf 188431) (lf 188431)) (node (lf 8043708269824413548682) (lf 981896881838440512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242064) (lf 16375513124) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3375457) (lf 945847186716491814) (lf 3375457) (lf 3375457))) (node (node (lf 162734700568614) (lf 7379562406379015110684) (lf 162734700568614) (lf 162734700568614)) (node (lf 12618104422856248672326) (lf 8265123247394833252438) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 15638143161) (lf 15570108496) (lf 15638143161) (lf 15638143161)) (node (lf 981891930814890000) (lf 1098986069003206724) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 1140973579) (lf 1080962874132160564) (lf 1140973579) (lf 1140973579)) (node (lf 12953526453) (lf 131955086458920) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474265) (lf 12819300388) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260675) (lf 81369229508628) (lf 3260675) (lf 3260675))) (node (node (lf 14429905047) (lf 981902379597906006) (lf 14429905047) (lf 14429905047)) (node (lf 1026930679425286276) (lf 8043744285419708792884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 14497079404) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375425) (lf 97861903990820) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 8265042144118633463824) (lf 1826959) (lf 1826959)) (node (lf 100949364644899552838074382) (lf 8855446067257749012544) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 13556596778) (lf 16577880275) (lf 16577880275)) (node (lf 3195245) (lf 120952453726250) (lf 3195245) (lf 3195245))) (node (node (lf 1433745) (lf 963882480913006620) (lf 1433745) (lf 1433745)) (node (lf 14564384969) (lf 1564684) (lf 14564384969) (lf 14564384969)) (node (lf 16846315707) (lf 134155988795496) (lf 16846315707) (lf 16846315707)) (node (lf 112161126055964) (lf 115455969345616) (lf 112161126055964) (lf 112161126055964))))) (node (node (node (node (lf 1335429) (lf 109962102112296) (lf 1098999269853921372) (lf 1335429)) (node (lf 6863008549520194945170) (lf 112161863352360) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029609626) (lf 13557555274) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 1098969576328445964) (lf 1056891) (lf 1056891))) (node (node (lf 1225023081257508878) (lf 112163273834560) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 16980074653) (lf 918836590242381870) (lf 16980074653) (lf 16980074653)) (node (lf 1892547) (lf 1099000916571226162) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 8117450179329202356244) (lf 3522841) (lf 3522841))) (node (node (lf 14698373275) (lf 7600761199080276983824) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 8265069186607118663734) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639371844329750628) (lf 9932406804) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 1044946171204288548) (lf 3195211) (lf 3195211))) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 9298140907827865796680) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 1769656) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3408255) (lf 107764488208452) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483200005) (lf 810743601377476654) (lf 2483200005) (lf 2483200005)) (node (lf 16443154611) (lf 963870381587218472) (lf 16443154611) (lf 16443154611)) (node (lf 139103053766861) (lf 1564780) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 120960775323660) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 112163609403464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 8264979113515059462196) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 127555697705055) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 945837292856688660) (lf 3162407) (lf 3162407))) (node (node (lf 10805813397) (lf 7084360451406527102992) (lf 10805813397) (lf 10805813397)) (node (lf 1663051) (lf 8265105217603160948794) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 344100) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 1044956066809085988) (lf 3408215) (lf 3408215))) (node (node (lf 56628540137479) (lf 7084360458003596869660) (lf 56628540137479) (lf 56628540137479)) (node (lf 5570600981) (lf 1080987069562355808) (lf 5570600981) (lf 5570600981)) (node (lf 16577798361) (lf 120959567364166) (lf 16577798361) (lf 16577798361)) (node (lf 864770297587589136) (lf 134152767570000) (lf 864770297587589136) (lf 864770297587589136)))) (node (node (node (lf 5033517067) (lf 864790088998453300) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669479) (lf 1080969471201902632) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 122607895740436) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 1098959680723779604) (lf 2105597) (lf 2105597))) (node (node (lf 98966516703364) (lf 123158994116704) (lf 98966516703364) (lf 98966516703364)) (node (lf 1630403) (lf 9298059832039456702516) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1044943972181205062) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 1044926379994693668) (lf 3277107) (lf 3277107))) (node (node (lf 1319063) (lf 7379562399781945344016) (lf 1319063) (lf 1319063)) (node (lf 121509793849541) (lf 7896134310629814681664) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248952553) (lf 107763280150566) (lf 17248952553) (lf 17248952553)) (node (lf 3490145) (lf 1098969576329019430) (lf 3490145) (lf 3490145))) (node (node (lf 10994736874783047434250) (lf 8043645193033766928412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441748167) (lf 9298167937122211463254) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019664322756792) (lf 120960372670546) (lf 1108019664322756792) (lf 1108019664322756792)) (node (lf 1080971122617221136) (lf 9002956971651933814852) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957909018) (lf 1008919572671741992) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9445746397716005191840) (lf 122609640030244) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326211) (lf 7231925398996240449556) (lf 3326211) (lf 3326211))) (node (node (lf 18790662164) (lf 1080981571400237142) (lf 18790662164) (lf 18790662164)) (node (lf 98531217785703672605851654) (lf 8855419039062914973748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 1099000919389798492) (lf 15638257865) (lf 15638257865)) (node (lf 3506497) (lf 97863783039012) (lf 3506497) (lf 3506497))) (node (node (lf 2214830097) (lf 963882480107700240) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 963882483865796680) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 14764703786) (lf 16309182643) (lf 16309182643)) (node (lf 3342701) (lf 1044956066809085994) (lf 3342701) (lf 3342701))) (node (node (lf 1581201) (lf 1135019266753396764) (lf 1581201) (lf 1581201)) (node (lf 51133398278219) (lf 9932890132) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 801722100888010764) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 981874339434151964) (lf 134154915053648) (lf 981874339434151964) (lf 981874339434151964))))) (node (node (node (node (lf 1335431) (lf 113262784528424) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 864790088797028392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 778320) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 12348686348) (lf 1007735) (lf 1007735))) (node (node (lf 3422724115) (lf 981890277923356707) (lf 3422724115) (lf 3422724115)) (node (lf 1581213) (lf 8855301942174068244526) (lf 1581213) (lf 1581213)) (node (lf 1990851) (lf 108863999959110) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 9002902902068126203924) (lf 3473693) (lf 3473693))) (node (node (lf 51129237069837) (lf 810727101253877776) (lf 51129237069837) (lf 51129237069837)) (node (lf 1477237857281687620) (lf 7600923351756606799930) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1957999) (lf 12349243412) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 120952453726244) (lf 3359055) (lf 3359055))) (node (node (lf 1466531) (lf 112160655343644) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 963883583645859918) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023667) (lf 16376070260) (lf 2023667) (lf 2023667)) (node (lf 89619861889040) (lf 107764488437828) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 900822184887795752) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890863261) (lf 16375513183) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023647) (lf 747678904554389524) (lf 2023647) (lf 2023647))) (node (node (lf 1946329093) (lf 981894683016511560) (lf 1946329093) (lf 1946329093)) (node (lf 175926223028256) (lf 7600923348458071916596) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3506473) (lf 118757188796436) (lf 3506473) (lf 3506473))) (node (node (lf 990879889489084564) (lf 7896017190651223769104) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410416455883) (lf 7600959383852160712768) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 13288128548) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539287) (lf 134148204101668) (lf 3539287) (lf 3539287))) (node (node (lf 127005875364007) (lf 7896017197248293535772) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852498965) (lf 8265105228598277226574) (lf 7852498965) (lf 7852498965)) (node (lf 17248985305) (lf 13556645962) (lf 17248985305) (lf 17248985305)) (node (lf 900809545336029200) (lf 134154915610740) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 15944059559947) (lf 963877534721294388) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 963880277192015912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 1004418175557320724) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 7748380189865518874644) (lf 2105569) (lf 2105569))) (node (node (lf 450583) (lf 963883583041880142) (lf 450583) (lf 450583)) (node (lf 11953940559313576148996) (lf 1008918478797406260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 122610043732050) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 12348375076) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 8043645186436697161744) (lf 1269911) (lf 1269911)) (node (lf 14765629642) (lf 9298086860234290741312) (lf 14765629642) (lf 14765629642)) (node (lf 7852679251) (lf 14496874534) (lf 7852679251) (lf 7852679251)) (node (lf 3228003) (lf 107764488110122) (lf 3228003) (lf 3228003))) (node (node (lf 11142328850567594852366) (lf 918844285615931420) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 9298239996915272777818) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 14765719644) (lf 8389615707) (lf 8389615707)) (node (lf 783715955829489692) (lf 1044942872938086468) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 13892722831) (lf 1080971125167358006) (lf 13892722831) (lf 13892722831)) (node (lf 16845856923) (lf 1008923970718318632) (lf 16845856923) (lf 16845856923)) (node (lf 876647) (lf 134155384815652) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 8560090972305744085012) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 1080983770423492698) (lf 3959660571) (lf 3959660571)) (node (lf 127007486189767) (lf 9298239976024551850036) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145161) (lf 11140382732) (lf 16175145161) (lf 16175145161)) (node (lf 3195205) (lf 12348686372) (lf 3195205) (lf 3195205))) (node (node (lf 532513) (lf 1135019265948090384) (lf 532513) (lf 532513)) (node (lf 8781650092016033906830) (lf 1135019269706186824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679221) (lf 12349489202) (lf 7852679221) (lf 7852679221)) (node (lf 3506545) (lf 101167015788594) (lf 3506545) (lf 3506545))) (node (node (lf 131954281660560) (lf 8855364982673246896156) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357895706) (lf 1826852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 945837291111350284) (lf 68727329366109) (lf 68727329366109)) (node (lf 1080971123422527516) (lf 127550597431376) (lf 1080971123422527516) (lf 1080971123422527516))))) (node (node (node (node (lf 1597579) (lf 119859854393384) (lf 1597579) (lf 1597579)) (node (lf 64324987412501) (lf 963869282075574312) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 1769567) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 134152767569932) (lf 974943) (lf 974943))) (node (node (lf 10403094675) (lf 1008911880586788928) (lf 10403094675) (lf 10403094675)) (node (lf 16980025501) (lf 1008918478394753070) (lf 16980025501) (lf 16980025501)) (node (lf 1876069) (lf 115461069725778) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 945837291111841812) (lf 3490079) (lf 3490079))) (node (node (lf 85837127537679366701088780) (lf 927820693310341136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 128106595147973) (lf 8265042167208377647162) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 9932767252) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 118761349333028) (lf 3539279) (lf 3539279))) (node (node (lf 10773348927599102173218) (lf 1008892084880736284) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 981902380672499858) (lf 1135020369486250062) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 14497120324) (lf 16577880279) (lf 16577880279)) (node (lf 107212047712272) (lf 111063023091786) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 11208417415) (lf 981880387217866798) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258023) (lf 1008908577555300392) (lf 65424633258023) (lf 65424633258023)) (node (lf 1008927827197264028) (lf 107764957872140) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 9445859000902036996286) (lf 882786895388770324) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3557007381) (lf 1080973874818842696) (lf 3557007381) (lf 3557007381)) (node (lf 1581241) (lf 8855301945472603127860) (lf 1581241) (lf 1581241)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 9003056024455457079316) (lf 3309867) (lf 3309867))) (node (node (lf 778273) (lf 9297969740255699828752) (lf 778273) (lf 778273)) (node (lf 120410282221707) (lf 8855337980866691924032) (lf 120410282221707) (lf 120410282221707)) (node (lf 70926084186217) (lf 1769508) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473755) (lf 9002812839971183280166) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981061849222) (lf 9297969746852769595420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531287650483863572) (lf 9298140911126400680014) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16443449529) (lf 134153975529546) (lf 16443449529) (lf 16443449529)) (node (lf 927831143100301328) (lf 134152767570028) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 1206980094371930122) (lf 1008905279020490804) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653868811560468630) (lf 1135017065582231592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600452128) (lf 1044916484390510612) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 9002758786880050085908) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 1080977171206242382) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311429) (lf 8043708256622689763380) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227497) (lf 1099000918718709842) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473723) (lf 134148203560996) (lf 3473723) (lf 3473723))) (node (node (lf 1237135) (lf 918844284810625040) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 9298122889031309770816) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 134151559610406) (lf 16577896691) (lf 16577896691)) (node (lf 3228009) (lf 134152767569962) (lf 3228009) (lf 3228009))) (node (node (lf 16040452239) (lf 8265042150715703230492) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061472918) (lf 107764958093380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 127558113624156) (lf 16980599019) (lf 16980599019)) (node (lf 864776894657355804) (lf 8560235117180634153034) (lf 864776894657355804) (lf 864776894657355804)))) (node (node (node (lf 13892706439) (lf 927843788759089210) (lf 13892706439) (lf 13892706439)) (node (lf 1581243) (lf 1080983764853276712) (lf 1581243) (lf 1581243)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 945857086750343188) (lf 3457297) (lf 3457297))) (node (node (lf 6107389979) (lf 1135030262339436640) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 7600923349557583544374) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 13288128524) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 134152767569956) (lf 3162439) (lf 3162439))) (node (node (lf 6510092321) (lf 8855364976076177129488) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192783) (lf 8855365006862502707272) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936101522781798452) (lf 120958225186866) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3449251) (lf 9002920932959310135346) (lf 3449251) (lf 3449251))) (node (node (lf 92487031301390908245950482) (lf 8855401011470265925660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 1564714) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 91262015537164) (lf 139105067245789) (lf 139105067245789)) (node (lf 98966985670696) (lf 118761349546066) (lf 98966985670696) (lf 98966985670696)))))) (node (node (node (node (node (lf 1106053) (lf 105564055535656) (lf 1098993765584830546) (lf 1106053)) (node (lf 133603213615283) (lf 9298167905236374257692) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675210) (lf 14966882372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 127550328438796) (lf 17249050845) (lf 17249050845))) (node (node (lf 1224996691971784716) (lf 112163071459363) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16980074677) (lf 7084360467899201519662) (lf 16980074677) (lf 16980074677)) (node (lf 1876131) (lf 118760075051058) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 882786896194338836) (lf 3424537) (lf 3424537))) (node (node (lf 12550627475) (lf 7084252365015470014480) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 8855337975369133785142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 15570108428) (lf 16846250187) (lf 16846250187)) (node (lf 3457353) (lf 1098986069003108388) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880453062800) (lf 9298140877041540218896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62127843385361) (lf 9298122893429356281928) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549813) (lf 13557497930) (lf 16980549813) (lf 16980549813)) (node (lf 3539325) (lf 9003056040948131495986) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409392645) (lf 138549404860456) (lf 1409392645) (lf 1409392645)) (node (lf 12416622771) (lf 864791188308672552) (lf 12416622771) (lf 12416622771)) (node (lf 123709890977997) (lf 15570821224) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 118761349333004) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 1135014321366990912) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 8264961099116549947444) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 120958627864668) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 972892978165727252) (lf 3260709) (lf 3260709))) (node (node (lf 10537361557) (lf 7084333429808762830864) (lf 10537361557) (lf 10537361557)) (node (lf 1044953874296258756) (lf 1008918479200059450) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194319) (lf 9932996628) (lf 16175194319) (lf 16175194319)) (node (lf 3391829) (lf 127557845188644) (lf 3391829) (lf 3391829))) (node (node (lf 30239724216359) (lf 7379481341585722294300) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852499027) (lf 1008926176989413466) (lf 7852499027) (lf 7852499027)) (node (lf 16577896681) (lf 13288210502) (lf 16577896681) (lf 16577896681)) (node (lf 819744752043212816) (lf 120958627840080) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 1812045835) (lf 819754099167117364) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957911) (lf 963875879145439272) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1004400583371014164) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 990873288056274964) (lf 8657969249) (lf 8657969249))) (node (node (lf 98966516703378) (lf 113263389466702) (lf 98966516703378) (lf 98966516703378)) (node (lf 614467) (lf 8043681235024925491252) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 107759388057668) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 91264834125860) (lf 3506479) (lf 3506479))) (node (node (lf 778263) (lf 7896044212248988041232) (lf 778263) (lf 778263)) (node (lf 8634004080183119200394) (lf 1008918479602712640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323209296) (lf 11140415526) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3408225) (lf 118758396526630) (lf 3408225) (lf 3408225))) (node (node (lf 162734700568612) (lf 918839887569354780) (lf 162734700568612) (lf 162734700568612)) (node (lf 12617996332616565440534) (lf 8855419057754612645974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153056760913527000) (lf 884816) (lf 1153056760913527000) (lf 1153056760913527000)) (node (lf 1008895936393117712) (lf 972892981386952772) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 1140973575) (lf 1080971125033140276) (lf 1140973575) (lf 1140973575)) (node (lf 105565532897460) (lf 138552156323880) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709890961569) (lf 14966784036) (lf 123709890961569) (lf 123709890961569)) (node (lf 3285391) (lf 1044916484390076436) (lf 3285391) (lf 3285391))) (node (node (lf 153933775552532) (lf 1008923975214694486) (lf 153933775552532) (lf 153933775552532)) (node (lf 1026932878448541828) (lf 8265105214304626065460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282128667113555558440) (lf 134154915668084) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408193) (lf 945853783786012708) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 8855337954478412857360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 9298167925027583557696) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 655402) (lf 16577880243) (lf 16577880243)) (node (lf 3244397) (lf 134148203872298) (lf 3244397) (lf 3244397))) (node (node (lf 1974447) (lf 981896879422521372) (lf 1974447) (lf 1974447)) (node (lf 15101272265) (lf 778252) (lf 15101272265) (lf 15101272265)) (node (lf 16846250203) (lf 16375513196) (lf 16846250203) (lf 16846250203)) (node (lf 927831143905607708) (lf 1098993765584617552) (lf 927831143905607708) (lf 927831143905607708))))) (node (node (node (node (lf 1597573) (lf 109964249595944) (lf 127557845221480) (lf 1597573)) (node (lf 8929061901273753084066) (lf 927837185984806952) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956382669815962) (lf 13556768842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 14495858700) (lf 1056887) (lf 1056887))) (node (node (lf 1225023081257508876) (lf 927847087293972544) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1581237) (lf 7379562416274619760686) (lf 1581237) (lf 1581237)) (node (lf 1892515) (lf 107764958822468) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 8560172037099036901396) (lf 3375389) (lf 3375389))) (node (node (lf 8043618171440365453450) (lf 7895909104260166680592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874311) (lf 8265105215404137693238) (lf 57729796874311) (lf 57729796874311)) (node (lf 1639378441600868458) (lf 91269397528596) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 1098989367538040868) (lf 3244363) (lf 3244363))) (node (node (lf 352291) (lf 810733698323644444) (lf 352291) (lf 352291)) (node (lf 6107619411) (lf 8855446071655795523656) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 14765457500) (lf 2023543) (lf 2023543)) (node (lf 3441023) (lf 945863686236028996) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630814725) (lf 878300895061114926) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573461) (lf 1008906378532012072) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733389981) (lf 884831) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 14496399372) (lf 2056415) (lf 2056415))) (node (node (lf 1220629) (lf 927851485340483656) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 8855274923874838855732) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 134153237889140) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 9002956945263654748180) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682645) (lf 7379508356586416799760) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328519692063694914) (lf 8265123232001670463546) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 11945787428) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 1098999263142838308) (lf 3424599) (lf 3424599))) (node (node (lf 88859811084653856798556166) (lf 7379508363183486566428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852417045) (lf 1135030265090900064) (lf 7852417045) (lf 7852417045)) (node (lf 16577798329) (lf 127556637229126) (lf 16577798329) (lf 16577798329)) (node (lf 864780748316999696) (lf 990907379091210322) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 13624270987) (lf 900818892459933748) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 1135012667535654952) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 882810540257738772) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 747678904822841364) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 131955086876784) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 927853685504589876) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1044946171204460618) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 91266713174052) (lf 3309875) (lf 3309875))) (node (node (lf 1319055) (lf 918839886764048400) (lf 1319055) (lf 1319055)) (node (lf 120960038027460) (lf 8043708263219759530048) (lf 120960038027460) (lf 120960038027460)) (node (lf 140753663541480) (lf 108862791794726) (lf 140753663541480) (lf 140753663541480)) (node (lf 3514795) (lf 97861903990826) (lf 3514795) (lf 3514795))) (node (node (lf 10994736881380117200906) (lf 8265006121918684200988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804250415315) (lf 9298239994716249522262) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153056760108089528) (lf 127557442535506) (lf 1153056760108089528) (lf 1153056760108089528)) (node (lf 1134996725959720976) (lf 990910678431400004) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 9731956875) (lf 900827140072210486) (lf 9731956875) (lf 9731956875)) (node (lf 11585104751532957843482) (lf 1080977167783411752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564941984) (lf 14497079332) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 7305712375291212873748) (lf 3178765) (lf 3178765))) (node (node (lf 18790744086) (lf 1008926174237950042) (lf 18790744086) (lf 18790744086)) (node (lf 98531217821732469624815622) (lf 9298140896832749518900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 127550597431391) (lf 16175145189) (lf 16175145189)) (node (lf 3522881) (lf 107764488110116) (lf 3522881) (lf 3522881))) (node (node (lf 4362346525) (lf 981896878617214992) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 981896882375311432) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 15570108458) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3285391) (lf 1099005860212703274) (lf 3285391) (lf 3285391))) (node (node (lf 1974465) (lf 7896134290838605381660) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357961290) (lf 14966489108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 101165002031116) (lf 2072701) (lf 2072701)) (node (lf 1008895937198424092) (lf 1044956066809086032) (lf 1008895937198424092) (lf 1008895937198424092))))) (node (node (node (node (lf 1597575) (lf 117658683621416) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 900818886352863272) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 1826896) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 115461069619212) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 981890282822516800) (lf 5570207763) (lf 5570207763)) (node (lf 2072769) (lf 9298023799943902789678) (lf 2072769) (lf 2072769)) (node (lf 1990819) (lf 122608835559494) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 909808493958610964) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 864770297587630096) (lf 18143888187405) (lf 18143888187405)) (node (lf 1477237857751474246) (lf 8265006138411358617658) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7584211051) (lf 107762072190996) (lf 7584211051) (lf 7584211051)) (node (lf 3408207) (lf 127550328799268) (lf 3408207) (lf 3408207))) (node (node (lf 29139809902597) (lf 927827290380107804) (lf 29139809902597) (lf 29139809902597)) (node (lf 133605361377491) (lf 981897982155374670) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023655) (lf 108864805060676) (lf 2023655) (lf 2023655)) (node (lf 734172510832263184) (lf 1098986073566904388) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 4765048839) (lf 900827139535339566) (lf 4765048839) (lf 4765048839)) (node (lf 16443154581) (lf 112162668757032) (lf 16443154581) (lf 16443154581)) (node (lf 139103322218653) (lf 16376389748) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 81366679322644) (lf 2023615) (lf 2023615))) (node (node (lf 3557007381) (lf 1008916278633300040) (lf 3557007381) (lf 3557007381)) (node (lf 175930450911294) (lf 7896071253637961613364) (lf 175930450911294) (lf 175930450911294)) (node (lf 16443547845) (lf 122608700489796) (lf 16443547845) (lf 16443547845)) (node (lf 3522857) (lf 1098997066267262996) (lf 3522857) (lf 3522857))) (node (node (lf 270363) (lf 8043591143241168617488) (lf 270363) (lf 270363)) (node (lf 129206509478091) (lf 7896107289032050409536) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 13556596772) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 801731996492840998) (lf 3359067) (lf 3359067))) (node (node (lf 819750800901554310) (lf 8043591149838238384156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7852302357) (lf 8855401038958056620110) (lf 7852302357) (lf 7852302357)) (node (lf 17248985273) (lf 14497169482) (lf 17248985273) (lf 17248985273)) (node (lf 900827137522073616) (lf 1044956072177893468) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 15944059559941) (lf 981883685752750132) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 981894675969933352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 118760074805268) (lf 1827023) (lf 1827023)) (node (lf 2105537) (lf 972868788909555732) (lf 2105537) (lf 2105537))) (node (node (lf 712727) (lf 981897979403911246) (lf 712727) (lf 712727)) (node (lf 125907840344261) (lf 1080976072835465268) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 990907373118521426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 5369053220) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 8265006115321614434320) (lf 1269903) (lf 1269903)) (node (lf 120960038027460) (lf 8043744292016778559552) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 120957419880486) (lf 7852679219) (lf 7852679219)) (node (lf 3309923) (lf 12348686378) (lf 3309923) (lf 3309923))) (node (node (lf 11142328850567594819598) (lf 7600959364060951412764) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571270) (lf 9298240000213807661152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 15571026024) (lf 8389615675) (lf 8389615675)) (node (lf 810737553593761820) (lf 9003056050843736145988) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 11745222795) (lf 1135007172595253302) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109979) (lf 1080981565829988392) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1004410480183771174) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 801722104780570644) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 1135026963804553306) (lf 6107144219) (lf 6107144219)) (node (lf 113812943986823) (lf 7084387493895012302902) (lf 113812943986823) (lf 113812943986823)) (node (lf 1080992019110461640) (lf 11945787404) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227973) (lf 115461069619236) (lf 3227973) (lf 3227973))) (node (node (lf 794657) (lf 7896134284241535614992) (lf 794657) (lf 794657)) (node (lf 53331750412361) (lf 7896134315027861192776) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329300533) (lf 11946033202) (lf 68727329300533) (lf 68727329300533)) (node (lf 3539313) (lf 118759605289010) (lf 3539313) (lf 3539313))) (node (node (lf 1466419) (lf 9298086840443081441308) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 12819152934) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 118757188075532) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 1134996726765027356) (lf 134148204101712) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1335443) (lf 123156241842216) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 981883680853491752) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 1827032) (lf 8389402717) (lf 8389402717)) (node (lf 115457138689183988937637950) (lf 107757508788236) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 2072733) (lf 1135019267961356334) (lf 2072733) (lf 2072733)) (node (lf 7315726437) (lf 122609640865874) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 118757188567060) (lf 3522847) (lf 3522847))) (node (node (lf 10478164982626875818004) (lf 1008885487810969616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128107668906183) (lf 8855337977568157040698) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927727) (lf 115458653700116) (lf 7449927727) (lf 7449927727)) (node (lf 3211601) (lf 990907372917112868) (lf 3211601) (lf 3211601))) (node (node (lf 10773348921001831055364) (lf 1080949679992406044) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1089988771729391762) (lf 981902380201885782) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 120959433146436) (lf 16577880247) (lf 16577880247)) (node (lf 783715955024183312) (lf 1044946176573243466) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 13355901063) (lf 1008901984982138926) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 1080966172666970152) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266232520860) (lf 122609640030220) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 891794094777729044) (lf 2105473) (lf 2105473))) (node (node (lf 99516339626131) (lf 1135017068199903304) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581217) (lf 9298023803242437673012) (lf 1581217) (lf 1581217)) (node (lf 7047274535) (lf 122610043617348) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 1098959680724369428) (lf 3326251) (lf 3326251))) (node (node (lf 221207) (lf 8264961079325340647440) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 9298059838636526469184) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 14764703780) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490139) (lf 101166210482214) (lf 3490139) (lf 3490139))) (node (node (lf 8486322024707295297670) (lf 918834390011133980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531287651154952212) (lf 8855446074954330406990) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 17248887001) (lf 14093533264) (lf 17248887001) (lf 17248887001)) (node (lf 963859940119330832) (lf 945863679390908484) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 1206980094170578948) (lf 1008913530995081268) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106115288719541) (lf 113263388508200) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695200) (lf 81371108990996) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 801722100888190996) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 1080977173353726030) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878649893058) (lf 8265069185507607035956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129453998121) (lf 120960776134748) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 101167015542820) (lf 3506491) (lf 3506491))) (node (node (lf 1564823) (lf 7600959357463881646096) (lf 1564823) (lf 1564823)) (node (lf 44535523139599) (lf 8265123235300205346880) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846332147) (lf 1507370) (lf 16846332147) (lf 16846332147)) (node (lf 3309929) (lf 111056043720746) (lf 3309929) (lf 3309929))) (node (node (lf 131403384938639) (lf 8855337961075482624028) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 115461539487826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 14764834908) (lf 16980599003) (lf 16980599003)) (node (lf 864780749122306076) (lf 118761349333072) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 13892968591) (lf 1008913531397734458) (lf 13892968591) (lf 13892968591)) (node (lf 12953542813) (lf 1135026961187029032) (lf 12953542813) (lf 12953542813)) (node (lf 1892581) (lf 107764957872170) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 990893083024130068) (lf 3490065) (lf 3490065))) (node (node (lf 10537361555) (lf 1135030264486920288) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 8265006136212335362102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 655372) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 107757508788260) (lf 3211591) (lf 3211591))) (node (node (lf 10805813393) (lf 9298086833846011674640) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412305) (lf 9298086864632337252424) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549875) (lf 11946262578) (lf 16980549875) (lf 16980549875)) (node (lf 3187075) (lf 945853783786258482) (lf 3187075) (lf 3187075))) (node (node (lf 92487031319406406267060242) (lf 8265123215508996046876) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733373595) (lf 1826858) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 2818867212) (lf 16980599029) (lf 16980599029)) (node (lf 100066497314856) (lf 1098997070428012626) (lf 100066497314856) (lf 100066497314856)))))))
set_option maxRecDepth 524288 in
private def p31763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x522002c66d000919a633480048ccb199400246638cc6001232ec65d00091a460b8844908c21d1c3c2869101ea047c3c185d70bf21d143c586d7043a09b287ac0310df909ae152826a84db0a94136426f854a09ba1f9c44b07e50f1622683c4879311341e443c7889a0f1a1e5c44d07950d96227836486c7113c1b14333858e0cca197c2c7065d117e224845e88b7112422d445d88921172878c17d21e1033622980cc88e3114423850d185a24342853c17b214d40563259014a16f140c85b50978ada425a83cc4ab0345415e0ca9056a04f0a9483c42ef858a0bba172c4b505c910c6218902683c30ac40f0437588ae0dd2171c2cb05c5101e229840685bf0b2c16f434b859e0d2a1a2c2cf06890d0e1678342a0430654810436f88ae0dba1b6c45706d90dce22b837284af0abc12b425b855e096a12ec2af04b90e6e168839a84f30ab413c41bd832606f20dcc193037106fe0c981be841b06541064211832a08421d1c2d107450e76168839c836f064c0db4305859a0c121efc45507bd0f7622a83dc87b711541ed4255855e095212cc2af04b108560ca8214841f06541074213832a084a183c2cd060d0c0e166830285ff0b3417f4301859a0c021a3c2cf068d0d26167834887430b441d043d788aa0f5a1ecc45507b111b6228846c881f114c207440b88a6102a204c45308111036229840c88d71144235446988a211a2237c45108dd435616690f4a19f0b44867449989324352829c45520a541ce0ca9072a0bb0abc82e45138326144a880c031206143fe09980c6a1fb03ac87dc7490d0f1df434350f99dde0edc77e41bb89aa06ea7a1c41f21ad1ac63be86b08e671d3c39946d58efa1b5272ace551e8543de26984cb0b91077e31e81df02cd43d602084d5060d01de03d8077004543ce2468017210943c6224864b08bd43be32584210172437484690e8a1db437c2a74f419e820ebc1d58e8a9e833a9c1db8fc6873f0b441cf4e55a1da39541db8f40a1db0ebc1d58e52a1d7108486b50e982de439e07a811e9f930ebc7e44fcb876e0ebc7e550e582e21d44871c11f0d331bc434c50d782fa435a870c0fd0bb20e3c1f944638892118a86fc5250a46126a86ec44902e2108422f50db96b60e3c5b050018d961bca7e9ceb91fa60eb48004f4b8c4618ac305439f8ada0e7a7a1ce5d1e960eb47a150d998c233741d68cca873f02ac1cf50d78892192c22f907d0575435624680170379434e27f804908fa07343ac86bf8dc61afa173c34d05cd434605083a0a19f114c22a839aa19b134c267863c83fb06440fe50cb85a202841cf50778c9e41da864c2d1073d431e0c984cb0371431603481d6a18742f485f50c18a6214b424d50bf831e01240e744718cb211c285ec75b0cdd42ee31586210b9d42e632085f8a0770b1c281903b216f063c02681ce8df31d0c37c50b58a9a152c31e4dcd9b9a37841d58d9ea16742cc1da83a91ba542ce6e683af1bc142c6244848b0bd9408e26a9022a15f02f408f50ad8c6218b431581b504ba05740f050ab8cb611ba854c51d055201a40ea42b98c8a0ae2853c4490c8e0e2423050a5858612a416a50a3895613fc0c7804903460734850c75b0d41427e844864d0c79426e32d909aa13b16bc2e0863c8d971dfc365509b88a20614238509980ea02427ecd099095e12ac7ec50999e0a129c7834fc59f8a3f0c2568ff69f8b129c2548fc4a12f02ac1d14241854e090280ac2a320294256166803b00fe0c1a0ddc1930082076c0dd509387120df44b550918dca1b063c586c0a11f05440b18090a11b1d1c845c7850d2142262ee85db0935421e2828534a10b064c0dd50238326408a841c507068e0d0c00d85e30935420607b83f4a0ff14740d381d686e3115c03f8370a0fb1bb43a6c74f0e9941ee1539014a0f3176407e826ca0ef148c31e507588a60ab42f5863ca0e715b40558210a0cb11f483285108ba312940d042ef898600dc17745cd8ba2188c2e650718c9e182a837c7670d4941b6075906b8e561e2c34150698bea1442833c47d20cb1d8c3bf8752833b062c0ce41a3831600a40d150638a7e418627e850ca0bf13fc28650598dee1d9e3bd87668d73416435c505d8b4a039412c505b8316068a82cc77f0de5415e2b585eb04254156257821f0345414e2d280e507b51c2e385877f0cdd41462d385b30c79413e08c8060819b177c20540c7819a002c063504d88a211c2825c5ad0b7e18f2289c4cb049600f40de450f8a2611cc287504989fa1442172c2cb06420b92823c09d0136059a1b8c53306e10b8616582e0a08b115c1b847018e861c02821c50d0a6e13da81ad0350d7141063bf870a8dfb0b2c173465f8cbe1bf281ec09f019140c616590308eb71dfc35c470d8032032a37fc6ff0e191b3627f903c8cc319843ad46678cce1b3237fc6610dfd40fe16582e4a07b1d8c288503b866219ae33586bca073144481bc70b206b1dfc3b150338c82151a818c4b705cd1c4604f80ca8cd719ac38846ad8efe1ab2817c74b0cfb1dcc33e502d82fe04d2815c0df01c6008a814c0e101ba008a813c5df020a102a812c0690119408e02081bc85770a8c15d50218452027c108501f87620e947d8501d861a36aa0cfc18b033d406e5b8838912b940661c183791731405e80b8d0d005233c280bc027005a33ca80ac17d0571) (ReplayFast.packedGroup 6 0x46ba91bc06f00e2008a91ac6552461471632891c4a25344a415d523381ea175c1364773830a1dca918c18108d948be0c1904ca45b192c915c17b070a118a914c59301b6090a34fc6ab0d3d080e814802304060962913c38306ee27d2912c37d13bd488e5c6838317a9488607283dea43f05dc07740a5815202940b3521d89be0c5a8c1c1772305486e2ea8419217148660ba82b8a42f041419d840ca42b14cc03f8372a3e3036c8f8521380620322908c26f241f1b64373515f8bb2457a906c1792152192436086e50575482e07b841b215d482603486950cfa02328bbc17b22ee02328d8c16d016e46c407852078af2088a902c0b702d6047a8f2d1e5023d415e10990570ada102a901c0dd04a948061b087198e321d2a8ffc14104d947f620f817723ed47ee04f820ca3f303941ee51f788be442688485f8a3eb0b441678408a3e7051404651f18b2609028c2c385230947ae19a91eaa3df15e405e8eb88e3b1a6c38e51ed8212059a887d10f011947ae310862523d310348f3c1572089479634b86dea3c7458c2fc469188461a428f0c0f707e5477e0ab840ca3bb1ac40e251db8cea1bea8ecc6690d79475e3878662a3ab198437a51d38302464a8e8c6870dd20aea8a2c5df2289473e17b836ea35b05c405c91ad21b9473686390230651472e82380c8a3930e3c1e351c79b8a34e40e08d50a38b10cc237411d817204728e1c7390e8d47060c08435232546fe1c783eea37b05cc04651bb857604848dcc6970dd946de29b81f4a233194488c4665875e03aa080c0d301a207f4333866481ff03fc0808022a36b035407751b38ac2432a38bc7390e2d420626f9080a36345ec04651af88c646b687d80f0a35714448d4c6750ed9469e29083608acf159c31e51a58a4207528d1c4e723431984351519f8dda1d34231519d8056017a8cdc0f50241466631981e0a32f108c3218330a04b1d2c33e9024a32b03d42eb826ea32719642375191896e40fa8c7c645231b0aec2fd918b8ef21b9a8c4c51506c5461e0829144a24b05f4892511ba23615128c2c17b2307118c87d80eea30319843b2517f865a0d828bec6510866447a8bdc6870cf545e635586faa2ef40bc23151758d8219da8b9c2bb22e31a2c077516fa052096a8b6c06d06c545ae2f5840e8b23164c06d83ca8a3f175c07a82a50846190c0b884490e8a1d1c36b908b0ef209bc136811f024217ec2fc878b009213fc2ab80950a1a1d8c3ad86cb0ea607340fe85910a3e1d528b4c3892249448e28d9122a2cf147489787770a89459639b868ea2c71a643c3516181fa1764137515f81fa0fd28aec5290a9d456e2659084a2b3035c0775157a23a03a28aac1050819454e28d8360a2a30b4c1ac514f89aa0c128a6c1570121452e07b841d229317541fa514782ea44b28a2c3350819450e2559141a0f244fe8378510a27b0cd41b8513b830210d42375139866a44de08685eb081944d6179836ea26702e408f513185e60dcc31983dc8a9303a434687408a8715243088542a25f05bc896c649057544ae215846ea25319fc3765119886e4462893c6e70575449632582bb20fa0cc2891c06b06c144863b885468eef1bbc3bb511f830611ba88ed08b0d09446e8888462a2330604237468b8d161bb288bc2eb062d445607b85d522270e3c1f951118e9a1dd2887c7150ced443629081d68d6f1adc3bb5081811a42042a3510b8baa0fca884c7790e8d441e8539105a05e0232881c1812099438627f90bf0d7f1afc34f50d386b20d4c19a843ea18b035c07550ab8c8a05bc15d86ed0e9a108c87850838cd21a72840c6810eed41ee2938372a0ef149c2a7506985e60f7282ac06b0119413e321842308bd40ee68683af1a891e4e37087508f231b5c136478f815615b4109478d800e004c065478b8bf2129c2fd41df8562077a3c2c18f21a51e0e013904e8f03129c834477f889643822eec5dd20ed1df6026903a85cf0b3c173477b855243123b9c45121550ae615182b88e9f112c8404743805a41522e8c18b0ba11cfe325907a8de30b3c841419b8316066a0eac2a903a9073e0c781ce839b063c0e6446182f24092198c44908c1090e1538242836306340d841af831a06ba0ebc2a903ad0b5616383308343062c0d041ff832207fa15bc2a3056d0ad615182b485870b0c16a42ed858a0bb2178c2c505e10e56164839487e3112c1f843f588960fd21b0c44f06c10fbe22583ee8d371bc434d46ef8de21bba370c6f10dc11b2637886c88d6f1bc435b468d8de21a32340c6f10d0105263a781488d2f1d3c34b471b8e9e1c6a371c74f0e7d19fe3a7867e8d171d3c34540058dc60012355c6e30d5519d637186748cd31d0c33447218e861c82339c7430ce51dc63b987708e331dcc38c47078ee61c1a362c7730d891ace3b986b28e531df439446d18efa1b42397c77d0e5d1c163be87048ef31e143c147398f0a1ce2393c7850e4d1b663c286d88eab1e2c3aa466d8f1619b239bc78b0e6d1cae3c5872a8e2b1e2c38a46d78f161b5a369c78b0da51dbe3b787788e1f1dec38746718ef619c238fc7810e3d1d4e3bf87528cbb1dfc32e47238efe1c8a30fc7930c3d1e263c6861e8eb31e4430f47578f1e187a3aac7890c3d11f63aa847c8ea71d4c23e469f8eb211f234ec75708f9052634e81488d371a7c0a4466d8d36)) (q (ReplayFast.packedGroup 6 0x332c94252d189fe1094288520989fe012401484a50de61bec37b875b0cea1d9c0e6928524da332e0e88083193632f615e81f498ef13fc0248029094a062c208922725f20d3463b92f70de61bec37b875b0cea1d9c92a81cd250a49b407a816d2412047a63bccbd196e332c63b82c90aaa4b42984c217018d4c1e2288453083a108c5e8530586ba4bc28edd1db00bd4c0e1ae876320824b1297dcbef25f630c49138c2b0c72189c2a792fca60304cc97fc231018d4bf624f845108aa304460d8c17009613f429f90630ec61dac8208673258a0ccc928837f071e2f2a97dc02917e94be6099845108a64b9297bc2c30622305a38ec71d06c132d61bf806b22ed31de22a8457097e12f463b90d519694bd604f8212834712940d152f3857a3132117c563013e08bc10952f1806e130c17652ef8222031a976d0fd08bd4bae005839ca5d312441d152e78ac6084a971c34d25c54b96304843ea5c7114c22b83450686002424086fca5c30a7c06352df8ac6163296ec15302b604d28d2c06d23494b6e12d820ea5b3192428d81790702444689082ba8ce344442a346638ce2198a890d1210dd54b4e15c918ba31617e2967c24504cd489e22a845323a948962b090cea3ab02841ce51a185a2425a8c6c6450baa46328a7c041229d4536913922513ad410e32985ce89cb47542724dbd82964532689c655223d11f623e821b043a343223ecd13043e34ba23bc0250016001c1c6847708fa410c6a290b31bb60d346e48de71b7a12ac93a91a11bca17146ca5275809613f493a52cd89920c0a821c3af08fb11dc16c82db0062001c1648d0d1a52062c2578555259a3494967834d1a3a349c68d84fd08fa410c962835b06ba0c0c68c5043a0821d8c821447d89fa12ec264847d1a321c3c1ae92c4a59f00c469483a71a454b360188d27006234a42aa8d0d095e062c23b82c9259a346425e92cf1a4617d49699064a59f00c4686818b069a347468d84fd25a14b360188d0d0aaa12bc0c582d9000e0b241d38d23069a347468d84fd20c64b443b184bb20824b34181447785b600c416f84771a524b3c68c831b1a414b5e32985c725ab18cc2a752cf806234349678d1d1a4a12f46938555095e062c16492d125a713fc68852d1a0ce49b2967c03105b60b7c1908d20a5830f9c23852a38bbe101a8d0c4a520b6067c10c81c11b0236546ae82452582122c0de447785b60b7c23b8321075e376a23bc3af08ed1c8e0c5874288ef0b6c16f80250016001c6f38de51a8a37246ed831b1b6612f487081c11aba11dc39150e1893e4a8c81dd1a1033d1c8e24f82c9037a42146ca824503a235cc6c0855b0f0911de6e4849f0916428483c86a50ece49b427f8d7285b700c4012800b0012001c23f849d0902120c25b82dd05b612d487083af1bca379c81d8d0b214241e435287670e4611dc9368dc88e4741e435186610d4a1d9c3508723012e37248318dbd06920d1c1f5839507820c146d99215254607048428d5ca59b0d6c96252518096016a870cd2508fe0b246938d0d1a5233c42aa90e120f21a9435187670cc24b34928853f1a394b360e08d0f210a07448518d10a4a31274928850ca59710ec22292c9820a103a963c59907d139c610d8e70a58b012c96250e18316120c24e82170436344c68a8211042609141348d0f1a2212fc87052c589fa0b52961c2450379428610b82191b024b041098d5d04d207048508d72a583085c10882451b29428627f819f214242fa910c5a524414afe0088346a073012c27e903905a94af60148cfaa56708dc15682ab02664aca95dc4b1005e416a95cc4af0aae068495bc1fd0d961a8295ac2b90cda1b928ddc16f23754ace30482a0a56313fc28852af8dde0aea956c3cd06094aae35681aea55307c427b52a785620aac0fa478189fe1e02952d06f0a194a8e25e853f061e1392950c04b05a94a7e94f876aa09346a48245181893e12f4187853f09ca4604286529f8ce64a1237fc6ff05a92fde5fb863b0c524a7615882ab211e153c0fa529b837211fc0db9299800e40fa94bc6bd0ce6495a94ac56121914a4e0098007046e032285bc04918fd1a76380869c8d7f140c35f90b6a5231ae416144e38cc2138a947c00700260322946d1a109c54a2e15682af05624a2c0db46f98df20b0a945c013042a122c0dc528981964a1e14f858ca50b012402d5249a4920b0a941c4ff0ea52fde93c8bf6a503001c171527f8a060b5293ec00b0df9468e25291a30ba149ee227806d029149e615782b1218d49de27a85c6a4eb1a8435486a5208219cc3b382d500b60e042865273a372047a938c4b521e949be354867300bd49b629f850ca4d701342818332a4d31a9c933c76f0af9499619082dea4c70c84930c4b505bd497e055856d04290b9601882e4a4bb1aa4339805aa4b71b2430f52598ac6083a92bc04900bd495627f90bea4a719c4352525188ea138a927c3cd219549362648304a497028406451b7810646da5bec2af0556099a4b2c2a50bae1d524afcb7d12be2dec1c0896492bf0e241be895e96fb259c5be837f171d49268bc819e8acf15ac2b345fb8bae17ea923ce7b1f5a087c77a52458a3a0e1c2a351a780da469a921c141011949060278352a40305ec035920108c548fe26c8324a47b04342f5840aa3ef190c8fb523b8caa172a91cc177070a) (ReplayFast.packedGroup 6 0x3bac7994e719ce23c6c720821d1dc90486846812088fb11f49a5427b84f64e8e10a82389dd7087410f8eeaa743190c20f845ea73f052c205539d871e0f229cdc3e70b8d4e6606f83a0a72f03548c153958d164bda9c9c64708c54e46323845a9cdf39d47244e3f9cde38fa9c7c42908194e3636a8242a7170de45a853898c96460a9c3c175016e47440765385814e059a9c1c64b1e154e062f88754a6ff039412d537d87c6173a9bdc68701d94aae95586a0a6f324ec9bbc37b15c149260179248a6eb05341ee53739ca2086c72e5371814e4d129b7c7390dcd4db605283a0a6d700a49b39284a6d300a40009367a4a6067a9a0c5c526814d9605b80e688fb11f4092cd29024708646c040f1824604dc09240ed81e204e40765363827e047a348c6430d214d869a780410a664c529afcae112760dfc578535d924224749adc37d123d4d66522837d14954d5e01e81bc9e1705d48b94ee3843a38da71fcf0b1c7e087477153558f1e09729a9c42d0c154d460868278a69f0104842534d96a60ddc5b2533f807a4cfa9a5c47d1a894d265a9837f16c940766eb901d1b394d1e6d98de5061a36921e9c03f07a60c129a2c27104254d0e31686250866182a9a0c5bd09711c060bb84628d5f087476142ef8d5e1c04177533f849606f299ec175233d4cee87e8462a673164c99bc2eb079541b683683caa66b027c108519f8c9601868cf901480bb02941d1400180c2000402e44e589ca0b0a999c09518754cc61c391ec8d7f0b1c35f51af82ee46ba7c3c1791f0d31f62098c7ca0c712ac83150e18052438295cc21b257149b624f926ca65f08dc063520186fe48028fec64323f9459e3249166a3df10948f75307814e4c1a979c17125e54cb6014819ea65708d45be5329893e418a93dc2a924f545a60bd9168a22b106c88a507f855241fa991c4b126454af601792bca25706048955217885e485a993c16f0571465e0b89196a28b10b48a25187885e461a992c07520f510c62298430a64700bc161532194be0dfc531531f809213fc0e6531d87ee0d22878c41321e147e62d291f892f71314263863c92f325e45c4896306fe2de24afc97b12bd4c6e082840a92f325e41c2837b177525e64c2837712f136a66e7830f1b514c6601f8300931336ac1858d9c92fb05540a6813492f725f44bd837b070e2efa4bdc97d12f60de44c453178a0a0d2a4bec38507060ddc4be5315899a0c0a989c03b02cd4c46988897106f62e62988c38506ee25aa987d30f070a0e0c4b9530f92e20e1c5d6530d96a20dec59d530b961a0dec582509180da14841b24f87856a42443bd4f83819204d26d7c17f00e2059a6cbcd971b5e36641878da09b2f36bc6cb4f7b84c206e274acd6719fe371c8518d38835f12fc0d74e719ce2086410f8f829ce339c47524e6f9cde086c10c8e949cdf39bc10f8f7a9ceb4c2c7c3821f1ce94c2e10d82191d7936be6d78dc5061a369a6d7c311061636ba655cbf7038232aa983c15b02b24bf62b38212a5f7115c03a8166a5ef05d407552f3882e117a968c0b9017626b2961c38f08363aa293ec1f9044547b603586ed0cfe023286cc52b0935433e213833523d611bc0a5814f081a18b4822509780d60e0428d836299db1894316860a99c319342e34cd988a647b2654c17f213131f63bf91c308b931c60b8811e824305c40904c6b82de466a631c39d1887120c93e4c3b8aae07f23a1c21f043a318a367c4d90e861b3c6214bfb843231c23a1c5bd09b21b3c61d46f9932e0df44ce46cf88821b3c91286f9075a33b466a46f98d9e1d0c65f85bd19251b3e3a18c0718d600b42528743015e2fec22a8453076e0c3486c8c7d05a2425c1ce90cf191a024c009848b0aa2086436781fd047606f2367c6f90d9d31ae3a18ca918d60edc63a4ca9995248946364ca98e860eb4635474399524b8c66c9225015e405c5fa8be9182230dc6188c170316129493a874299b302bc80b92e30c72189c26c8be90a9e4bf46184ca999c24b0c66c8ca9075233b62de8c9e9953338466c85bd195133669688ced075e3362968c3b507523372961d225184a0ed461b4ce98e021aa2670d2c3244a33841da8ce8a58733841d48cd4a5070ddc5374c0b848a084400992c297f7115422b8c0b21aa2fea904c6270c6a17228c0c2bd04cd334e114903c9997107c5de4c39888230e265bc18f093e4a0a63bd1d101d5314e6698a08888311045fa4bff89fe4602220c44118611dae0419284888311045ff84ff009200a461584a50c72189c629926d0a9e1d8c3b5875b0ce6073494281d101064bcc0fa444197fe4bec63b844099371bec33a92848883114c22b834309020d1400c8009185618e4313854f09fe00a4252845108a6326c35486a50ce61d9c92b926d0a2204442f784411995326e27f8029094a41e410b8cb71936482497b4cb78ed619cc92b81110185326e93690f5196d31de5ff84ff005230ac2528c770222495c33a876d24da305a63bcbff09fe00a461584a518ee495c33786750ce61d6c3b686a924aa49b4288907904d217bc10b8c9b057a0a8263bd2fb17fe30ac63b84ff009200a461584a50c72189c22884530a9e332c29f926d0ec61dac3ad8673039a4a140e8808303ea0a5c15e8ca9260e334e5ea841717ad332e27f80490052129466992d10ec61dac3ad8673039a))) (q (q (ReplayFast.packedGroup 6 0x3948fc9053269e4d52a60c4ef09d24222a5fd1a5234e1c6c36346cf8d9e30aaa5ec655209952ce16694b2a977191c3218b68a973108420989cca96f2f445eb841d14093e4e53d8a83083a2672797c4211e5d3e3626f85429f173e347c58f9306163e6aa43c4b1290d511e0b99446a71f177c9c753c78b3e4f1a8b6c52122d952d6255932ca7b719549ed537f8b4a4dfa9a7c4d5269d485e2f39216a14300a4850471d889e1c72944c237251142061c3908082030354080546fa8de4e4a9b0c4cf26c152ce266849a9937326c16154af898a12d427b5019838a1ac43744feba95e40641bb8b9a9e8f070475e4e239e263d1c7118f631fd612940e0936a9ed351a47b44535898a14d2a58c2f323f152be80c8baca95b03bca55c68b056952a60288403021d518ea3189d49d7b40141d68ebca94b0eac1db94a503823aaaa53ce5303823f2c7eb547da94a51f472654a587560edc72154a38c923c2a729ce3d1ca6070474754a19b5236faa4fd0d7132152760c19098947703dc07a8a3aa937133c0dc5493a92629929b1c0b926c535566eb8d55038234f2a4cccf5292f428c6a35495a14635aaa49ca6306fa297aa48c0d7078d356e6f18d430382356aa47ca5314b20df452d548d80e60242a45d48b225933f667e830d1a0d519ea338b72a9171ddca32527f809a49fa841c3b1074a374a6abcd571a7e07046ee4f2f8826266a78fc037210533d667a81c11a0d391e78f8e47075e3cba991ce791d0a0eac73e5179a57645e49915013894a404aa44cd31290352046c854878952128c7984fd5894a12ac2588fd4a90b133c8425483899e076c84254818382352a8d1c4bf0382468a7d8d481076e0eb47d854819f2e0ebc7c74d798aaa155c6bc547fa8fe345c68f83ab1a5151fea3f83b7075a374aa3fcda5075e366aa3ec3ad1e45351e6b781c11a8d3c067808e3d075e3c1a090c1710241162e1bc8a6c8b07162c2c190dea8f7232c1c188cea8f3207c40390eb0fa151de532837914bd51d66b08d6f0622359aa20c367210d4e160ca93848adb15b4a205473805a345a8d5c4ff009246ac02d547189523f629c5c175271551be3238670a8db2d245a38383166544863249121225d518e4f5837913c5505e07a91ba9f173e34188830f1f154e2e0bb94168c7318ec31c80a507393a3675483ab1d1931c607b841718e14d369a68b3b28c62cf29a6d34d07064e2aa35c35d116151a6252936aa49312c4924546786fa2daaa32c6490a89518e1be8b34a237191c88d411d82d60472a30d07d2029517e39783c6a8bb161c2e5545b866a0dbaa2cc14d02ba0242a2bc2cd05960c8aa2ac5d501ee10741f94793a32e1e4c8ca545382da10449ee545192660ddc497544f88660d62a26c37f1669512e3c79220836300dc0d85133884a44caa24c31109464922a23c17502d6241aa19c16b016e50caa22c4151399510e0be84628bef1de42fb5385a70a008a1ddc0bb0af20eeaa20c0ab074150fe214860aa87b4c444ae53a385064e8a9bad375209950ee1c48b48a87305b40fc93d0a86f052c237543586ee25fa986d30d12ad4eee3168633277550ce0fc91e4a68b18ec31c863304ba059c9c29344a6f702dc9bd53858c7618e40519384a8630284062542f899a0c1a776ce4b043a3bb2a16cab715521dfc55c542b80ea0dba73bc21b1ced50a60388042a84f37046eb830f1b5550965668ac9082a2b1aa11c9891b81508620d8b5ea83f191c9e9541d899a0bfaa0dc18308d9504e23f9412a833274c20b8b629607035c06a8b02a77f4f349df541782d6273a807c4ab201d50565a48b4706fa2d02a09c4810a694fde0b793f72372046aa08c505068d4c86990891aa81f247c1bb891ca81b00ec18151f183f247c2a05c307065150260fb9026a80f00640624879832a225c9a88878a80b02e4212864327a54fce9f98682a80703dc0a44b2f8baa2cba569c41515a5500605c89c4a7ff0de456753fd88424f4a9fdc4c509ed4ed621080b902e60e1422e90fd0e8e04fc9da53f9802a0c0a9fbc16f05754fd60bd837f08c54fce07b866ca7e3122c2488534a7df02dc9b1c16b26c60aea9f6c0b902ea109415c93638dd21bb4343869726c54fae0a683daa7d303d493d53e7887233b29f2c9650dc94f8e12c825701c242129f0c62d0c66082c9ecd3d904b9458e2129162a7bf0f8c8fc53dd81ea42ba9edc3e7245d4f660aa8278a7af02e49e953d58326065412b53d382d6117c3a487470d0e422c9b1d36301d5445622691150baa1ce43c453d1884a479691980f523c9436629790d8a1fb108405c90fd08b94f3e0ba80b718ed038e1ed83d701c60c0a9e6c2d1059a0f5a9e5c19505a215b424d53c985a60d4a9e3c20504b13ba610e8ee8a78b05dc05c90fd21b94f0e01f825ca783176407e83f2a77f40ac1ee4121824211729ccc3dd27320f5a9ded0c9081d4eee207815507bd4ee605d8a18a76f02ec05c89a2a76b422c63853b38baa03dc8b1c5f922c6047a7ccc0d71e153e367d48f99061a3e32331c105085e103202fc66300bd4ec600c801301014ebe100905ca75b039412e53ab830a4712990c45926414ea69a78324a74f036c1e453a5817202ec4dd539b8c4a18cc9cd534b8c4a18cc13285c8a1cb43941984a2d81aa035c5164eeb84c6172273ac17702e6247a737ce751cde) (ReplayFast.packedGroup 6 0x1134224844f164a0cd45f08bb511a60da4167865507ce344c8958b7712ee27bc1c38425176e2ee49a186f497c30f8c9fd8b25066a0cec1b4832f186a113c223844911b216fc65d8be1298a316e66b83ab075e33041728c5aa98b0b3ca624cbb889e1124592833527f616fc46c833b059e0cbc61a844707620e9c1da947b17ba32eca62c401072e54c29fdc36907160cbc61a83e51e153336327863c994f33341858cc2993b01d41b94b2586d20c54167838b065e30d4227844b088e11241f283e311de2eec19b8f0b0b8a16fc5928b5f0556314429395130aca32741d38ca698a311242258b89089e2eec5e88387130a01d427b93fb18a151ee1728bec9e1733ac1d883b51cdb330c62e8c0f806240fa592c1470c263c2a37ac653298a182a18ac38b186a113c2258447027a051c226844917662f1437a8bc723a639b4293865913f20ba4237815107ce2e0405c80e90d121c1c18a83ab0762335c2b2839a8deb112c224844d178a0f9c6898b81070e26021b4c44b089a112420886f506d22c945e2843513f22fce05c8143027a051ca3d4b25889e11342248427066a2ed21b4cb2507ee306461a838b06d22c941fb832f17e649941d5953498130eac6024bf397be303c1924bdf86360c7ca948cc2964b1bd4225844d173d0da637a844b089a23241b48b9e919311342248ba086d30ff41fb83690dea10441978c3508ca10a421582cf089e111c2268b9511922e944f2833f0af22b44a7e80b9164a43641b981630c792c9609e844d0ade07dc10391e516490da637a844b089a11245d08b9f07fe0ff41fb86f507160cbc61a844708ce119416f8bf306d20d9c60483d302ce2f7c5ee4c09888e13242688be30c792fce22382ff29b613245f146f58dea2fcc604834d0716330ca9ac5c519213146264837298131bd462883cd089611241f18c092a670f945c44c0986163022628cc51186951ee07486852116047a5efc3ab17bd1bd661a86f507ee31461d58c188deb0ff41fb86f5059e0e2c1978c35089e111c224947b069a109c216833519862f7465d88d917820ebc2ce857918a22b7c11585bf0ade54c64bd849aa80f0024a03547b986a0cbc1c583f7181e3012617d47b116d303e87a926519b60ebc62e459d898e167424d46f58dea0cec19f844f08920f8c5cc4bf387c6112c2248ba68deb113c225844907c62eec19b8ba687170e2c37a4be783ca4d3a1c5d531071630746178c3509420cbc18d82df207e0d34012803117ce303c5f68bf324ea1c8aa98c6f518460e2c60e831b065e30d41da9527a07e00c45f646f5985e1bd4602438b87160c3c604438b986a30bc250838a8e3f17d428746f5862254cc38f86f52a614ab632a84688ecb113c225844d08922f141798bba8de71944917432f986a1bcc3b2832f185d418e3288468865f54d49568bf3181e0cbc820876320c54ab6187830908fe54e4a9382e1000e302460e92ad1831549e23f84831812550c19a9526aa870bfc60e83cd1831549e60e9527183154e616d83a72a720d34611553986120b823b2c7652a715506329854eaa7f194ca9ec5990b8d54ee00980c4a81b14fc6174765893a0e2c617472186d250321c5c44f089214fc1c5871f0e421d943af850d08ea1382a9cd5350de554de01883b518b91c460188710aa6b12d46145039a07215e483c46f38de63012a99c44f089214fc1c55527879a0e6a379cc352a4e120ca9986f30df654bc82086ab185e2fcc19783ab181e30641fb90d10e462fb2a99cc2f2a632fcc01790a4aa5f0ec4611552d865e33baa95cc05062230a2a94c3ab19b5549e602830906163074241847f18120eac60c83cd060a004c864432f889e112c27e832eaa4b195489d55238cb211a2a90c65920ed07f62ad81fcaa3f13f4199551d8c8e0cc2a8dc38907022b7aa1ed43d16e20dfc5b555198afe161486c5517855e166c31e55158c925382a87c0412a1d544e27784e9093554462cc85c89cdb1964293846f029e0dca71ece3d043e086c736550f89aa0c0aa86cd411a660c3469a4ee18b420f7271ece3d043a3b82a85c567041d15962b485650c79542626581bc8abb157c2ae863caa0f178413c550589ea153a886c17906f60232884c643083e15e42eb910908b53296036910c994332946508166aa071484a80c1a70ef541ae83583c8a9ff422c37382b480c319240be838300c153f62cb8595093553ee17492148a8b146c1c08544a9f31664a7bc2f320d205741b954f5a4a21c2c962512982f244a404654f382e603baa78c68b225953be30782baa73313b4a7745db8bbe176c31583e519c216149cc82f921113b8e3238ee286830d041ba54ef89e64222a76c64d0c1553ae17992149dc705ec1c484629da73b8c7694f778afe3382671cbf718de07046714ef99eee3ed410d8ef8a9d3069c12154e78b320f721ccc399081d539632a94e387ce11a2a70c51d00d24202a6fc4b5207d537624484910742004c18154db85fe5074a6cc4d10c79535e0c981e0a6f34de4a6a892f06f224caa6ac38707022b0a9bcd379159546668cc825ca9a710d491a403b80760c02a68c1790575533e241903ea4b7113c154852124b6075a7ebc56107353af675e8fd6a7f3123c9fc54cd860a00ec82254cb80620b82a64c64523164862a63c50706855316a60854ea98718b4310854ea6ab)) (q (ReplayFast.packedGroup 6 0x18f42f382fb059a0bcc604833506a50c7e17e815d02ae0c542b88619028604f430984490c6618b4297852b06d60f741ef82d10ac20f941f185b918121c945b89187228a30d217ecc1d07ca301418f8c1d062a112461483cd07a20bf4822833516e21c3c2dc83951986153c663853f17590e56223831119b62f8c1d2863d07fa33aa17ec31f0c5a30746028c29079a0d9c20781090216308c96485270a560bf41668bdb062a15c430c8143027a184c22485b9185e10b447e802306a630240188581072a4e945f648fd91fa30643f74c35972230644ee4c2f919654642224c29862a11241b7833516e21c3c2dc8724983310948f19132980b0f8c60e470f896e0b7a18fcc1d0e1e0c7c822836f07c63012604c4b7207e003424d4c058a560c54225844911de52cc25b8353174d0c7e60e83e50e1e0c7c60e4bdb8a5e0bec1b94725994e0c441878cb2863f0c5422584490b7a0f8c2dc8b890e4a0dcc17d831f195a0c446484725971214bc1b3831f1f151c3e60e83150896111c224870f07ca1c942de85b917b632b42ae830f06ce3252387cc1d208a149c387472587c62e22387c3150b72112c224839507c62f421cac3150ac2158c2a8940d089611346678c8b19b602641ca87250e1e54b218fc2cf096e40fc16f800d063d2fe6312862329ed2fce2268ba497c304240114bdf83ca2a82587c44f08920d4c5cc4ae5885e2e62464c3d907ae05743198372916f52f42cc93ea8ecb16641ed438b88662e7a1b4d09b089a112c5ab910313f20da484586e7264d0da60a1813d22650cbe32a922e862b0c5460e431f866e126a18ac44f089611342248369062a0c7c5e28bbb065e0f341b6942b0a4e26145e883872a650cbe1b48315089e112c224831f177623bc2268bc511e20e2c1978c35088e1e441e8876505f62e24464904502ae053c0b18075130a0e1c5d38bd115ca2c3c45b908919992c3e2258449161e04d421c8bd30af20a645754b0f85ca302460c4ae599b60eac1d78e6c9193112418f831508960da42268bc5089e2eec3c887651712149c5e88387130a232465489fe9193112c2248315063e0da42268bc5089e2eec3c887650a4e0e2c1978c35022222dc14d8aeb017a031c6288c5c916f112c22489ff17a610fc2128c5b1e151e461b6836f0c6605741ef431f86d20e2c61a8bf30f220c7c5ef836d06de18b41cbc157081d0c7e5f98369063e0db41b48bf3063e449c1688315065e112445b842d11920e5c46590d8863f0c7c3c848c9889a11245729126916f0b443c88bf3062a0da41978c35089a11241f288e7179a43642bc8ae7063e149c1b8942b06de057403e88b7269607d245bc449089a2a942e293c714ea521458781a717f11e465f9831506d20cbc2268449116e1e441688be111922f3447e8c2891932fcc1b48315116e1e445f0852705a20cbc2248c05224e10b44648c2f185130161b48bf3062a22dc3c88be10a5e0cbc2268449079a0c14003903f174210b41a74be1889a1124822836d02ae0f345e6914517411e4645b8bf3062a0da4197844919762f841668791208a30140ab88fd164f177c207479197e60da418a88b7184611243c88b91085a2dc23c8c3690c5a103c9648bf3062a22dc65d8be107a20b34611916b0892477c1c38791085a42644c547918a4e18b42088315065e18640a1813d089230bc22289e9164e436414d856f15aa07dc9ee87910d1d477e1b48bf30a4e0c5445b8c2308922f5c2168bac9977308c2268449179a2b962168ba0916f0c541f4836923ce0cbc18a8bf323be11245f082cd116e30144658ae5085e1fba45bc36917e6479c5f083d1059a45ac18a832f027a112431692c9197622dc4ee8b1d21b215bc0fb80b927a132ee197831517e60da48ef841123ce45ac5f082cd07a218b49648cbb081e0e1c93290998296426265dc5270c5a04f422488f9166232ec50252658c5a04f422487c71222252465dd0d90ade02e465d51e7865e0da418a8bf308920b441f483cd072e0db4a15852721b222dc3e3838711f1477e6119127079a0fa2893c36d06de18b48ef4c23880e102431691e697e70c541b4838b065e30d4227844d08922ed446c88db07ca16645f98f0b1846101c2048b2502aa13241ef4c23986a0cbc1c5844d0892113c18a8bb5224e2f041f28bf31e160da41cb926528f60ed46115265889e11245bd88db11b22b944f991550bce544c1a88fea97e710442278449062a49942178bf313e549d693a9078a2d704348b5526588920c542278b98a24f113c224831507160cbc61a9127085a2e62893c44d0892113c5da83e50bbe3c2c2df860a98530e5c86c431586d20f8c18a91271852113c2268bb9219e2e92893c655062a44ac1f18369089e1134893814b029e119c0c2840d0c5a41144f793ed1699449e1f18655062a44ac237842715ca11344f24ae58172050c09e814722ae44ca18ac3e3186a112c0a1813d0c2611345cf8315086a10cc4fc8bc90af22b941478b5722663306845912698531944660431f87160c7c6144cd7a11644ca660c429286e4e3a65dc1f723c930161b69045079a0bec0ab8b25081d2f869dd836c964b178c2f3849a8deb149c822436986d20e2c61a8b2519d61bd41d88cc28deb0da41c58b2519d61bd41978c352a6e1bf2592c6f5065e499460283692a5e30d237ac3691846) (q (ReplayFast.packedGroup 6 0x18246738ce5094e17bc6378c81177e13fc8a04bbf97920ab41578bbe979305440ac815f02c62f241188ca0979331046378c57005a085c15882ab19ca41e425586a90d4a19cc3b38c810092417c8db805a978f4cac65041ad8d9606342ab80950ea619740d68c3a977f087c10d8c5723f6321a5ddc6ed0e360e0428d806b22fe0d5209dc5670429023e0ec90848113022409d808e97730a9c06a869a976f191407b841d23752ed6035910f212d2ece19891c307e92e7e89780f524212e5e1f3909a97030bcca154b7d88fe122c2c64b7780fe15949b64b0f834e01a428e877b22ea0232586c5870b992b961318adb8b36173a338c51d0c8e3b8c1c4867095430fe41cd4829895620a24fdcfb1264527e64468889004507f6076817523a1026604c81fc93e338f47bc82191d21261601590a4930300a482d925300b120a601492748fa747e49a7937e83a7166c12c41ab85562fdc5ee818d18d2260410b8299053631fc61e8cc5216e00a427f907921461a8435481d30eb61b2c0e78985199227c46478231189e025461d823d0356069c33487d3101220a408b82b50be64f924f8c9851992260415682af190a497c1158cb9075e313a4c2c9810466323a4c0cb7d191d25de25592a529691ce615682af04520832392d1a924ad1bde0c780490cb918660c68f1e8c271bdc3b3905e8bbb0e2453645a1a556067a2c1d34f00fe543a298c42302e247da224cee320fa44b2223c4190efd0c5620d91e085fb106c90591650efd0be639c872c84bf4fcc0754143856214c431e413d99ee342c10d8cf281bf113c09e82fd0896097c06f844d07c62eca09ec25f01be0f9c06f825f07c6037c17c84270ee6097c17e83150ae218642278143027a051c309844d11aa234c5bb8b4d0caa344c2dc913b12ee27bc1c393cf18322edc56d8bb90b06153a1b5c4c905fd0be612f80df05fa113c22683e31729097e06f836b255a109c18a80df06d60cf417c82fd0ae218642278143027a184c12f436b862a037c17e8619089e112c0a1813d0c260dac5cb8571086610d45de8c1913e10dae95680de867b10ac91a425f84be278a17cc651085211a212fcc191739037e17e8315067a037c227844913e615c430c8143027a184c05c85bb18322f042c380c71895037e1b5844d0892113c17e8bb507ca166419e89f3062a15c430c8143027a184c06f8f7713f1037e227844905fa0dac2268bb50b32037c17c833d13e6097c46d88d9062a15c430c8447028604f4309849b017216845ec8c5d18322f042ee8bbf0a7e317a2d0c9f30ae2031c2c389f88217042c5f0436b983a0c542dc82fd13020bf406f950f0892113c19e89f304be11345da844b17760c542b88619088e050c09e8613207e001c1819315259a16841b5908f0e4a261431e85df13f330645e049858b6e0c52392d48914d90dae17e80df04be40fc00392cd262a55044af40df983a112417e844f01be2dec19e89f304be0c542dc87250172549a06fc2fd067a0c541b589850892113c2268bb513e6539c06f80b913f2312c2dd832893f300c40624985889a112422783e517690dae22482fd089e11345da83e506450cf617e844f089611245dd8ae5062a0bf4227844b08922eec2268bb511b2236c12f898513f20dac082833d207e00c4816895f21be194c5f6433d91b2236c1b592170936168416c82f907ca4efc19e8354930b0bf42278449130927e6227844905fa2e6212fc44f08920bf418a84b704be26161ac8b9884bf0c5417e844f089611245dd85710c3204f43098411173210bc216825f17824b4c5a8425f85fa113c2248315096612dc4c289f903de2efc2258bbb07ee11fc0f18aa114da4ea44fd853f19b631e466181a7075a2c346568c5d04be031a4fdccef18e6070463d49f9862a12dc17e8b0e930b0c5425984b705fa260622784492a562dea464ca05070e244217ec2fd062a16d42db8ca288630c6c387438b85e623221b5c55f0ac24c6a1b4c2a122d648f419a8444863f4abc3c342fd85fa0c7c2258449089a2f1418a836b13f60e2c57380bb13022f3421891b317b20da24c0c5ef089a0c7c22482fd062a0e2c1b589fb08962f144c0858d0abe461c5d04981862a12dc2258449089a2f145d0842f06b10e2e226844906d627ec2258bc50ae2186409e86130b0e0a445e68b5907161e1c37782b8871717e42088ba1066a0d521b4c44d0892239c474844b178a111c2ef951906d10dae05c8111089a112447388e908962f1430c8447028604f4309836b179a177ca8c8587018e2f641b4cc4b0b5618f218fc2fd0896113418f83e708d2440c4c0836907162f224c0c2fd219e10a45f982fd062a18640a1813d0c2611344f2836b8ae2306218fc2fd063e0dac18a90cf0e1e30742dc952a86d7433c2268b6c863f0bf4225844d1702307422582fd089a0c542b88619028604f430985b9063e26045cf913b22fa27e460c8bc8863f0bf4225844d070e41dc5e342fd85fa053c0ae8075063e0dac18a844b089226145ed8b89070e2f442938bed983a2f8e2dc854e97b716641f2906891fb12cc2a7431f85fa053c18f836b87c6413218fc31f05fa0dac2cc807502c60574223863d11fa0b3417d82f3062a11244658b250966153c9878b7091fb0f7c200836c872b1d8c82f436b863e0cd41b682fd02c6111c18a855d0b32) (ReplayFast.packedGroup 6 0x8416582d1213205e445c877511662c0c077859328fe1a0c062872b07223fb445a47fb87da0b2c1668d970b8a46ca3cec7f5104a20043fd879d21e6203c40a837b19c5205606a94f302e61a2433e808d20aa018c66788148ff70a9c166932503d620543fd844f00da450444893db1032208406b8593243e05dc34186870e5619b43a48fed01e64e8440e8b27105545061669325102a0b2c40783ed1b2e17148db50f385960b3466d882490cf194c93b47f58fea098413182cd05a2488443383ed0b7a171416582cd21e6365c42850f3911a05d416582cd21e61ba434380ef01da035c459950d043e4d1a879c88d19bf05d415a4867a2a6219a47ac2cb059a0c92433c7f504c6223413082cd05a24884476886701ae0fb41f388fb01764e5480a47f5859a0b4491083ed2282337c47680d721e60f9c47d864b21ae4f1420884130fea332447a50f3890a0b2c24682cd117a13dc7c54cdfa28207c48dd90a521e6337c16682d12442454c8dc91c385960b348d9cd83236636128dcc8b301ae46e28ddc0cf02ba333c8a991b982ea0b2c16682cf1b0636146c380ef0d1219f48d988b106ba41543db479988221e628dbc2cd059e36146c3835d1b11397e16682cf1cbe4e228a0c88d04fa45028d9c30b1b11462e2c98feca2ff0b2c1668d969cbf50ac72f517588424f72671cce3102942663db81792132192c23191050e9622c433e8cdf08c220da8b1d22107d1454e16582cd19b5236e16682cf06f20e0ca1588daa283166c24a8021091a0acc00e93e3051e084a882c06b06fe44149fa50b7890a12340f784f705960b3485b511ba8c248b2817d02f08c1443e15180f7256942de6cb880ea14b166c12d5099870a39a283ec64308bd097e22580b904bd41a67f682f9088d0d3e16582cf08660d3a7f6c38f274d3a1e75283ab1d0d367e6cf8dad061a3772638c0b718e13f560bb933a91370df444d4e698f6e0dfc1c488b119c622f272fc3770706237a71bce371cbe086c7344fc181ae4bda7bcc17b22093d068c593269e5f06946524f1f83da22322fbc5f70e8d3c2e16682cf06fa50ac4584f078c8a44a2782c6490a8d3c0e90291b924313ade93994d09ce7166c2e54e6d82de03dc08f4e3d8baa19142fc4e07a41e48ca43dc15b0c791a7e2cd8256872b1d6c1ca4499831612ac27e869f20b50fb616582cd28460fb424c9457101e21ec6aa4daba5224c7a43dc2cf1b6e0b346d59457090a123427b8ce328d637021f6c3ed04c236321f6d45710a212540108485059e0b446e58db71a7a381c43782111af6086c0fc8ddb10f60fb467b8dd49c0f34f4a2b8851092a0084242800f1c0e35ec10d82191bb64a246904e07a8ae0b3416892211166372c24a8021042609a41c7887a99ef18242c64cef8c5618842e54ceb8c9a51720d8c4c30361339e7a08fd11d6e0eb47ff4ce5859a0b3ca154b27859e0b44593488d911a0b2c167835299c70b341678cc6803b079400e48a787d24b1c1ef48a3849a06f243dc2cf05a221ec8b588b48f8b0b3416880d501ae21cc91088e88f331084209879919921f1200ec1e30039227e16782d12545226e28d911a8e2f454c38b874e91230f942cc93cc803b079c00e488585960b3c1a7480b817a15e48b1401d803a202a1c8c42b1991036606c839107911ece1f38c288eeb16641f193cc803b337c44888a30a361ecc1c0806b05960b3400e88a70c8205cc04690810cfe22143ba923f0a8d00763d988a319be22441c0806b1136227c0108017003a003c4fc843305960b446cc8dbf074a370a44dcce3113605ec046867d0e96104c8534ce3859e0b442ef8407085a223266fc533059a0b3c03f837499b713d41924ccf859a0b3c2938374999b3fe47e783ab2019332608291f4998f149c1b642018402074a662d2e70f1e029c0664cc38b36095c87b93e2997715a41cd4cb989ea0f94a9f4c8f991e298a659c42513d132b607e8bb2994f09849d74ca380160024095810e992b3cbc7c944018c7a10045ec4c918b121732647c9952156299a645cfc11fda0edc74f4c8782e2105c8724c8580a20d2a640c37715e127c671e89f098ff107c5334c7ba156240a63cc5610b1931ce75b8e45043639ca637c64d0b9d31a61fb843e94df29bc1bf8a8098bf2fcc055905298bb10b40664c5b8caa440a62bc5610741314631986250b9d313e7ea94871e0a127c7814c4b8afe161424d4c4187121a42572c65715c930f62688599060d30ee01582c2986b166c12e4c2f80ea01bc1a344e58056128c25f84e49853194421984689847381c08c8e48983b149ca1742db85c20b6c16f4c0587064e4c3a487051809302632a83e3245d30161c1921c97e716949d649f193e23c1a5f6d29724a92f8628383fd06912f7627794fc97b315941d04bd187fa531a5e4c4b70b192f1e1fb83a0811701ac0b782a3089e44b496c86ed2806022a2a2c06b089e1ba437686870cfe05241b0c0e70226021a045c6eb0ee21bb438d867f0c9205e42a2851b00d6127c1b0808b09fa015428890372a3d2efea25905c82c71204248858c82bf3104640804918de2f1c014926f18de33940af816302a205645df94b519ce338c2dd8ca0978f31043188bd117920aac1568111054218a43058cdf02be058c0a8815902322f1c62b4bbf977e41e25e8c11118822f2415582ad0542))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc420864905761bac3b886e50dae1ba4368879f051620cc07a85ef0ff64fdc1368221044609ac2e986170a0212bc01480490f0e073441f86bd0eb619cc3b1928525620e24a3247fb905a07e4418819503262fcc41d87b7106a05bc42086490feb0aec37486871f811e1e3db883502de210432482bb0dda1a5c87484110f3e1e1c328860a8f3f1edc422879f0faa1fd43fcc82d0ff220f407582a08ff31edc41a80f7083a3c0a3fac8450f3e1fc63ea828310661edc41a87bb82de0ae4376869701ea44ca3cfc7bb0dce1de442282990f6e20d4144883310821fc43cf87f5107e107c8b447f5905a175c00f800d030215e490d90b9107a10440828f828fe31eec37387791082211414c8289106620e441687f1107e15e42eb841f21711fc621a8d128f771edc41a914710811e1e3dd87e90f0e0a643ea47878f7621142b887b7106a1fc441e87870fc51fc63db883510821eec42285710c9203ac41985d7084a3d023c3c7870dde4c9a3f4c497090e16323f1c41d1c791f663db921910691eee3db883510821eec14f87d502de0a2c14d86090c0a20cc41687d9107e44bc376869722e91f6623687f9032616f42dc94888f7721043dd883f032a052ca8388330f6e20d43ec90ef0fa91f663db883502fe1e7c3e2c38926791eee3db818303e91ede3e287bb04fa20cc07a816b19ae1a143e6883101aa07b43cf87c1016e1eda3e6c2bd0f9306540c9869e8f8b0a5c42247c182e6039a3ddc2950fa91ede147882c8f4b05ac8ab90e681d70434075452d8a5a07823d0c8670b9a166c1334363801e530485a42eb85d61c5439583630c364cda3cec0b9017626c23ccd02f24591dd610482788ce305f41be851b002d1866007865309ea43b2246c5a90b6a18f2242c4bf094a070427344498c6618942e343ed829e055c17381348723003c2f285e92a250d466bc8d810ab6374a1a7c4c30c310b4620d842508422f4a166c17102de05b44ab40eb832a17ac13c402182de05b43d7401d881e10242ef8444802f1924888400f8042007400782cd002e1fec42888b90eea22cc06b8175225a1ba434380eb01720a643f142cf87020b2e035912880432234147800f090a123400b853709ee0b348bf8850803b003c22c834f0042223400e82651b1100761678021003a0b2c00782cd002e21443d2882f09be19c2167c021111a003c85b42cb9e3e0086224800f8042003c446817d07223394010800f111a005c16582cf21ae4cf4208837d06a2231a010c00f111a0fb41f382cd002e217c3e28175225a1ba434392f701720a643f8400f87da0f9c1668021001e0b4442f826505221fc4062873f81723452168c0210596003c168873f04ca0a4406289fb07da16e447a473f802e191c44882cd10aa035c9e282950fb112560ba94f125ed112600b80610f3a4cf21c8c01721ae11243cc434f869e005c3ce88b8869f005c1c1834e859b1fec166434f870e236c3e442cd87da085c010800f0e7e125420882cd069e0f9c064839111d21e8405d87b68723003c1f6873f092a0b341a78021042e03241f382d1059e45ac16580d7072221fc05d87b70f7627ec3e080ed111a1a0c13186d323e221ca3e0d4a3002d1eee00b85bd0b723a0429f8e828f6f0b2c1688e9d1cf616f474343918e7e125420880170f42487c87d9390869f0fa421388ac859b1cfc1f682170042003c16882cd07ce22cc45a80c901760e3c73e85bd1d5e22b42bc834f11810b3639f83ed042e0084165800f059a0b441c888e911e222e406480bb071e39f42e2832487231254208873f0f420e423d4c5c5248d1e8600b837d07121e8446a8ce50f811e8600b864702ee035c05d92ec8f3b3c2c7344791837a471a24ac73f092a1e7239fc3ed002e0b3416782d124420f943ba879110de22c445c80d50c8e0df439f449585a20b3c203862123ea052c237889f19920b34893916b042e005c24a8021090a003c065858d0f421ea41be87e923de238a3d4c495042e12142c6800f0042032c47f91ef0fe11e8624a8217090a163400780210196084c738479d87da085c010800f0f42221445683e701921ea43ce88e911ca104c05d8ea08f53005c46683890f751e760078021042e0fb406483e7002e1ea41c788f10c8e1e723d4c2cb05a23efc7f083b31d391e8644283ed0f420b34167942b07da0f9c00b88cd118e0df41c847a1801e008410b80c905960b4445988b501760e3c73e8e891d5216f41d88eae8f3b035c39fc0bb1fa90e4600b8647017646ba0f9c30b1c7d005e3e691530f9a0e443ce87f5002e1fec166886f0f6e4c940f588b1106e01b429081a703ae1b0c36086d50dca48a439f88b30eea22e200bc88d002e07cc3db4017911a007400b848d037a0b2c16681f30f521e841f691c3034e17146a78d59061a35323e6c801117a0e443e687f510ea0354407888d1cbe05d447d80ef0eea339434188ed11be1cac99c480f872207b43e6480187221f343fa88750f3a22449ed880e87230e448a9880107220fb41f388910f3a203e47688fb0b26036c9c1921f003a1a0c42186d329d120061c887f505960b3466d887487231fd41c887fb10dd0e4600b879d0fea12340de87fb117a0e446a581a703ce20da1c8c01707da12340de8495004216f41c8801d111a20dc13281a7042221446ae8d2b043635221c8c00f0106) (ReplayFast.packedGroup 6 0x22c4425476b8326085c4498299046208cc3ed887710da1dac05c8e3490db06540c98dfd1c1637a44368e0c90ef06540c98ecf1e76396c7a6886d812a1c8c2ab92b690d708647274847851e07d23b5c4ab0052211c83c829b05320a3c14186a90d4a21dc3ed886d10d619cc3b393270dca1b5c8ca876b03d607440fa853720bd22f633786730eb61aa445e48c78f460a3c3d748bda4aa07e483c48b984d6064c6a54835866a20f2135c26b106a224e0ca819304c21a7a41ac26b03d6069c14d8299051e0a0c43b87db10da1eec43548018dda1f2634b884284d707ac0e88195002a121c0c9848f001a1f2415e88b917e609ac40081f50cb222b4067814d25820c1482685c5207e365c4588882900322e4a2c88ac84d7064c0ca88b917e61f2415e88bd112620d413588ad01ae05340aa889d03e2228432380ef0d0e1d2422f8411084220043ef48358f920af445e8193032a22e45f981eb03a207d444e87af02f607ac03488930ca6035c07786890cfa023441a838520ee13d444148bd917222f445680cf2705230629387ca917b064c0ca8bf3116a239a45cd1810f9122de2bc841f0bf11f263e481eb034e211c24b8195003e121c0068d751a62086c10c8d952512345245ac0d7116122ce6a38d2c916305d4a56483f907e0d4a0ffc55b03fd21ee0ac887a915b06540c98c34913f05c48ba48918c8a17ea446c51d1e092226988943c910b05e4a8a487f80d644323bac3e529f1041e083877484030984100487d846e43fa43cc64b288521d62b48aa090e70f8c45b439982120e62438c5951eed21be32594ba8e73027c39c40df81be305203bc00f03a207ac03b485f894a428242ac17121c921460b590fc908b10749d9410183220402421c16b22651afe0c786be908305bc905483f86b210bc1a5483d80ea411241dc1950326035406b87ff17e6205a41cc01f001a032a41bc1d103e920d644e87af06fe223a419c41d240920c62e985d50bae21e2417c6e50d821bb4154806902f21dec3f8c23f029110de32294d1264e1e5a167c25d0ffd09ae0ba8177113907ae13582cf086e20c40f5882f06fe1e6a0f5c7f103d6204c1be882290630b3c135883103ca1e6a418c831059e09ac0f18806906310dc0bd919e905f1fc44094437859e10dc40f42cf84d6079c16747cb8ca65412338c64f0a9d0b3e1678671086e09ac3f888cb11860df4467467184d6079413582cf086e1fc40c991c709b2078c33887cb11ba23e4450806b104b192c8944671886e09ac3f888cb118619c444442cf84d6078c1674819904a1f1a3dfc38907022362167c819086e09ac3f887bf059e1f2c46e88f911421fcc1bf87ed88424492167c7bf103210dc13587f1059e1f1c3d7882f0f2d0b3e40c87bf086e09ac3f882cf111e1f7c44e837f059a1084853874b0cfa4152167c7bf04d61fc432494d1059e1f9c3f6841117750b3e40c843704d61fc416788d9105f108441542cf8c920b3a416c6ed0cfe05e4410c38120a91efe40c843704d61fc424b84870036124c14f829910420d2c1aa8411026616343df87cb11ba23e4450837f22491efe13587f1032a1efc41587af10960e2473847bf886e09ac3f8819511b2216c3df87c69043206414c829f086e09ac3f8842f104220b444e88d90f8e19245dd94d0905b121c24b858d105e1f3c452882d11c120be20f882b0f5e212c1c485791fe520b65dd9014905745a4892882586fa1ef2410c43704d61fc43e588dd11f22284480837f103b107c892481983ca09aa400c01f001a3e0a3f6c43704d61fc43f387ef0fe60df489247b78f6e23bc20d87ee8f6f108420987ec886f09ac0f284368f0f05e489644378caa1e1c21b826b10020f9c3db47bf870239c23dbc7f1092e007c00a848f08d241341948427029a053c18383a129ae18cc1ed4787886e09ac400913b0fe2125c0ca801f03262064190831d1852426c234904d0822109c0a5814d029e0e84a6b919907b218b413c82a1042e1e1c3db87bf07023a523c3c26b03ce22843f989010f0e220240cc8010fe2125c00f8015091e0f9c2348323084e0c1c1d088b69003079c243848f09ee200240ac4270695203e0068487207d20361bd838711b920063f893f903ce121c0c9800d207e365c457880d0f6a22ec1c091c68ff70c841a947f999ea33ca3eac65508dd10de13581e504d610dc0f387d50f721fc446188a900d6233c28d911911a2078c3208889102205e484047d58f721fc446188a900d61f940b681e7119e146c0f188891022192484044378f7209ac0c984370faa233c29481e1029e4b023eac7e504d61fc4461838102da078c44491ed225d10de3dc87f1118606043ea843711a24b0446783810c821fc4461806b03c644a444447f180fe14cca6b47d587ce48d217cc2f90efd1efe3e787a70f561f0c28087be8f6f238443888d310fa235c280c59320d109ae2808845053620b43db883504d61f540b787d9856a4dec374479f816e03b23c3c5d701ea19140b79327282e463c37286e70dae1de435e826e8a0309ac2f787f10a011af63c58395872a4c7a280c8450faa1edc3fc426b84d61af4280883e8d7b1af414f841f10891af61448833053e0a64422882d0bae1edc41a86450fb21b9c3bc85790bf114068e0883884d709ac3ea829f0f3d09ae3cf829b105a02dc3db8835105a)) (q (ReplayFast.packedGroup 6 0x1f0c34b8e6c82370e1c1c088c3115e1ecc470864102362e5c447411ba9a21bb434b865507ce44ec23487e70822109c05c8e6d11ad0086010933d0e3a046c0be844f0aa60082227c8e1052e223a0bec11b0f9e05f414b87ae82fb046c3e787bd004207ac38e851d105640540be948b0dda1b94375871b0d821dc48d391a5111a127c14f8797082e49ac82086cc82371c74010811b089e107c415444f8f5e0a543cb87ed118e1a443d5411b80421c7408d81eb00d2113c21188d8889f113c2a9c17b0c8e4412227c7e7052a223a08dd33d004307ac38e811b0aa6008438b889c8043154c0f5811b0e3a008422787df0e2f192440e444f8aa6113c38e811b003e005400d800d2a4a234441789f88aa7008414a84c180b21f42227c29700421304227829f0fcd130614f87ee889f046c38e8021053e1f7c32494d10dda1c6c891832d0fca06262198354823700843cb87bd0f8e046c14f87ce82370a543d781eb24321bb438d91a7065a1ee421a8354804307ac38e851d0982154c3de87ab00da046c3e78641004207ac15988c70f9a1e9c0fc92330dba1b1483f879a804303d40f5806d089e06540c980210f5e0aec37686e524f61b044b280cf03ae163c11f825d0f4d046e07a8795022207ac28e8195031217bc14b829b00421ebc3d18839224219248b382bb017a127c37686e50d2e1c6c360811b234e45b48d28503097a46ac832802903f638e22a9c1eb0e3a14dc0e885530d7f0a5c0fa45538e3a13042a9828f02da016440187fd104e03d42eb85598c82202a2a9c71d03d614dc41b41b181aa035c0d844c182221c74260855904fa0a2c2a98819114a1924a6886ed0d2e21022acc28b0f9d1306260855905061e8a2acc4c10bde04442a9c27d0506154c42944c18e3a1904075826903d61474154827d00421afc3de87c30f5e113c03680f70baa10748c682bb0e2e142c37686e50dc61c6c3608755221645b48d284c10ab11afe32080eb105e225c41880f7101515662ac86be905f07ac320881da9a21bb433f8460903303ac14588f68fdb03ac3e1841704fa44943d7471d8fda07bc38e933d16491c7638e8059103d1fb638e87ed0fe6206414a88a0903323e414f881d12011fb638e88f91032240414b87ed11412066211912511420a3c13e88630d22220238ec819105e016414581eb109601a415487d11026200c0b6852101ea20442198355065a20ec38e482f905e212e02c879a905f206442b884b059f0a0c0f582a9032a064c02c8b251542200c3e8881302f2191421b80f50bae113c29086ed0dca49ec3aa80cf0b1e20bc1674857851e212e59387d780b21ff22a9c1eb0a42113c3eb816d10d20aa4150884b04d203ac322932710ae1bb437286e70baa10748c686e30e361b043aa87790bf2129c8a5916d234a13042a986be8f434b0427a83e7030a1e82593c497090e16340ca88391ce1206614f8299103223fa592c059100d2a8602c88269363016440948ff80b2204240cc7e9032a007c00691c110c6032473847bf8f7e206247dc42f020a40b247ac4b30b1923c601f931291df13cc27681fe91db188431683910a9d23a686b8a4691cf13d43d048e580fa008a471c0f722164dbc99348dfa69e0dc4a8748db81ee05c45d948d9871205ec883469d87024d6a176c69d05d909d613a82a091ab2efca87937e91a7175420a87550e8a41f2466c6330c4a1722465c0bb01ae4e5415a42ef8062492a0d8c2ef036122f626694d885f30be48c5400f801e312a45cc00f17b921b60078b248b3b003c2ce410b801e042a07fc00f01fd1fde00793988bb7003c2ed47eb801e53023edc00f29f91ede007916e8f4b003ca8c476f801e544a3b5c00f27091aee00790d88d5f003c91b4203801e080a353c00f2181199e00790de8afb003c84f449b801e42221d1c00f205109ae007902a8047003c01141ff801e126a02cc8b903fe08ec02c8233230101660ff823b117209ac1d1805923020af40f5829b0afa02e43fb80d502ea3d0c15a87ef0dd21b5491482430fd6186c6048f870f2d15f605c87de80b30e8c0ff88b9057a09ac0ca81930cce1abc1188e5b1cba38d47288de91c9e41e42538557005222f402486a10d4e1a943ad876f0ece49542be87810be601643ef80d50f4901660ff82b70dd21bb4343869721d2016406a87c08d5f199c00f8193001a032c42587d71cb6397471a8de91c9e05bc83c82b50d421a94376875b0ece1a5c92a878121d1199e00f800d042e032c46543a3917207fc11d8299230107fe45c826b032a064c3b59181115a033c0ff8ecf1e7621dc1d18e5a83ff064c45c826b0ed6007c00681ff0cce03246f4466784d6064c0ca8e0b1bfa22e43b59181115a033c1d1c2190fb507fe45c826b0ed646044568193032a2fcc15e8497090e21b435785b70b7a21dc0ff9287092e121c2c688ad029a05540c9819517e6125c00f85ff0c124324205846d0f6e3ce410c8e5883ff05340aa8497032a007c0c98ec31c6a025446681ff054217fc30490c9081611b43db8eca83ff064c0ca8ec31d82125c00f826901d649541d186bb1d92199c0ff48cd892e121c94346af84d6007c00686af0192232a357c19503261abc76882191e791abe0ca8193043e1aba465c19503264dcc71a4877803e0034064486d917209ac3b59181115a033c3edc8b9057a) (q (ReplayFast.packedGroup 6 0x1fbe7468eb88fdb166c77547e9845643fa298c5d70a611f9e0b793648fc701ac28d9080868b0d1c1a2850708151f7e55d82811559054e0a988f08faf054c45e436382a60d8a246c15309191f460a9950a8803054c20047cf82a62f623e6c15323951f1e0a9904a8277054c09d414382a6050a3e1c15325f915960a985648abb054c2ae47bf82a6536a3dec1532a2d1ee60a98dae8f6b054c4bd47af82a642d22b3c1530acd02960a980a483bf054c0ef47ab82a643323d3c153213915f60a9857c8f47054c82847a182a6411a31ec1530c79059e0a981668db705bc66090e88dab05bca7f884080bb054c2b2805c8d9f1f6c2e546cd82a623c418146358caa0f8ca9e46278052009c71d44c38a7e417a14ec43b053a10f222bd0d7148911560f8888888a741e4014925c88a307c449744418916120c27b43ad89861d4a0b2c299087d054e5fa815308a230945f48165180e4b8c6088c311052305a0b2c16517d2307c60185c5088105961db83ad0c4e30da0b0c0f7190d056e1bf8a4482a7085c2288c2521fe054c36a815b18ea0ebc622415b82a630dc10f8bee82a7054c2de815b197e054c2288c250b7a18243668217096e16342b18c8882b7056c0a985bd244a0eb466a415b88a2309497c81530b7630e20a9c16108a6056c0b281531941114e3668c8308ae32c4633821f189a18d422984552342327c17283ab192518d690484578d9a320c10b8451184a058422a863508ae158c36d8c2b0d9e069412d82110026319c30481c125be11fc25b83071926325c18692488db71b3464184b30ac6085c2288cf718491b363d086cd0432319a366c7a1015e07dc36685bd0db51e860fb87a1189a30e42dd86cc8f431144612821721fd1e6e36580988f2f1324183479584f20a823aac4cb09ed1d0e974834a8dab114c22a86cd23421b5462a462f89fe4192228c4510e8618bc1d487550b724cbc62c475588a218bc1d48743265e30e2317c4510c4f489460d44518c4e18bc208860b0e86114422982d10eaa104c20c8a068eab114c22882d11406107c4ff47438e86104496e4743853e489c057875508321d0c3ca8c3f0882327c2e28cd48eab1d0c208845102a6056c2298295053e04d45af845308a22f4c32280af08a6114422a8bc502ea1fd23a1c453083e104c3a1829f052a2d8a3a1c29f08264cf43aa81f10e851e56228845508a62f341c78bd28eab104c22984570eaa0dfc6654755883e261a3a1c45308ae107c5ea837d17791c5e38b8ba708322eba38ec41317511c5e20f841317551b863708baf174e10744f446e18dc227b420a89e68dc3105c2118baa8043008456c46db97f6322236accdd043e31b2366c6cd18c2311410d8c468d9b1d0c646821918e91a46210841313cd187617082df000e11fc18145778a66115c1588b768aa710a488f45459956319224bc6432309124e2c993a6889b3bb410f8e76886f37ec10f8e0883f316242c081fe828f4d3c8fc40eba0e645aa010cad315a9005602c80150ffa0a6414d828f05061f4441388070f76200a00fc3051b2d005602c8021002a07bc592829f05121e6c413880302f20ae437387791022175c32291c1116e207a00ac059004214dc00f801506b607bc592879b0fa205e415a86ed0dca1b9c37186d70ef2051c40180eb0516206c4138bb70fc6452c20e918d0aee4b1481b9060828f1a5c0bc81eb00d201643e88217055206540c9826901ea0a8432781470ffe2fcc40b844d0292033c12e84931e95051e0bc8496804307ac0e88059109610dc3ff81f50042208c13e8295104e147440187d10c82175c0fc80f502da051a120c21f1cd5051e0f58069055209b436d86df0dba1b8436a86c50ef615140a3861d048115163f8861e898302ec903449781ea07e413685d30c16124e20890ae889f177c9a9443783d607443e681f4859f16642e541f381ee20ca00fc01f03de016400a801f0f36201c293865303e619143258827103e18245f1846883e7194c10b88070a4e15c422b94d10dd21b440f988270bfe0a7c14595170fa2200c3ff80bd24f907ce2f787e882fb191c2a3411b80d22362065c41d11c5007e00f802183d6074435f401f842e1fa200dc655208a0db40a7904d07ce0f8c182401583d6074400a801b0102008408d884b02fa032c167843703e6007c461837b1151007e00d801f002a00345cb89f883e713042288217092e065400a8487091e0034181844f06f6223c15581852756472c81f858d03e627c2227c015091e0c0c2288217092e0654243801b0926003444188af05561dcc0c293ab084e472c2c688bf069638fc2bc835d089d130632c94e3042e125c24384330b1a1e82227c1951d363df410c8f0e859f237440688bb11420dfc5cb88f8819705f4425811b004205e416788dd101a22ec1bf88f9119e113c3f980bd019610cc213890111e619142bc88448197003400f844f042e032c3f98497090e232c47583e1185224042c691ee889f060421a846b07c2232c47542cf859e212c01088ff238210de02c881f06fe204a167c84b098226c40f581790552016441d8545056905f63eb829b053205f4167884a82fb212c08d8021051e218c429837f06f6216c42781852581046e01087bf02361ef43dc83790f6a05f43d987ce82fb2e5c3d7865507ce316c2348797086e104421380b90dda) (ReplayFast.packedGroup 6 0x18b42b786ba869f155c04a804909fe0d3a743d46716e1205640a8358874b0e947ff4b29894a4da241dd14d13ba20ec5024a6f87120e04594469d93ea244c1bf8a048bbb4d74537935d0d3a1772741c6bb06e539fe532891b0712298a64dc02b193539f64f589e306fa27a273dc42708ca39de85887aa9ce319141654e679ea208647334c2588b230921c8c6530721130e24f84c291b7105c46d4e3b82de38ea735c4ab256139a603780908bb71fdc2ed4d598ad6356272fc171209d0e5e29583968aa719442a94e5d8702448a10ac56b04290e662f183989cb307c400a43f787ee0d3424083490032120c1d047ab834a1eaa728c4d30c79217e10f885e9c9f05b475b425f82d6097a045c381011530660b58c189c77112c8874c7782ea31da71cc5a526a9080e9ea82029c6b4c845314e339f9e3f441da8e8a902b20541a94c3183e200546184799870a1e62636cc6d06a530e612c93d50745095661c819304a938662ab81009c1b02dc4e24b2587522c947e64e0b802242123dbd3d50f6d38262b283da9c031a1c90f4dfd8bae53226fdc0a702cd37be92891a920c136c632985c89b0336045a34daf9506292c9f6899c9b032ebc9f689e89af34fb45d7426b84d60f6a618c66718612b767e98add1f921fba2fbc41f084227b2198c6430bee0cc2637c59918dd35be3f587a69ac714a4a4d4d5984e6083a6a7c7fd210913c627881fe9a9309cc11387c29a8f01640074cfd87f210ea05fc0bf0182008a67bc0d722e533d61878db299cb05fc048460f81ae05dc9e280b90c1e41b2671d29f20bd3376024845299b7148c2928bbc99af148c29281f91199335691e839f180d333e0d281b90f572fdc3d54ccba5ae161430c4a55a69e13249e1830489332fcc9a79220858f0b1c24c4a358a9e41dc98b4a298ca6152c2d78390828f051c5f948cb82ea232a105ca351452295c17c8a54840f081c10582669993297452c8423132532fe0c180909963042c2044cab82aa014c1d14ca1980e10fa10ac277014e08522f6c3fd0bd9327e036925a992f36f481645d1a51a1742649c0d51161323e0d38ca4974f108420f89a08d231a445d3841b13d1323620b8b709913323c5214c878fb60e42641c2ad02cd1b360a98bbb0d9932067338f6f076a3db2501c413140531e66398d8898eb188c96a4c739b060c446c84c6d86960ffc1ac46ff861e35021aecdc71b620c3c6f14099a0020262026c503009a0d7437f930498cf4a649664c6195aa435c559434f858a0d3a62cc5571e35315656490d71561314e559933d15a931365f9950f23f1312e0dc81b708fe4a02623cb71224a2cca622ca63267a290a450c415114130fe599933d16e130e62d18258986f168c12e4c3587aa18f2618c50903fd17962f485e511dd279e51e85d7150512b625684b128e23cd213cc2790bca279a02ec05d0c7930ae1138231015930966298423082a280260fc4c91dc1306e2f28278982318ac6084c178846511260ad0f70b92166c0df4c118a12168a603c5eb26a1300e2b290c897f70ce482247ed8cae1fb25fac7fd036d2fbe315827304b9181e300860697d318ac139825897c709840fc85c897bb00e40de4bd99dfa3b7c10e8e3a97ab33f467d4bd382a60c025ddcbbb06492ef62248c5103f2099a5ddc32b07ca50ba5d4c64d0f792dde3d581bc964f093431e4b2587661fba56ec7ef076e3f4a569c0ad0045206e639881b1dd23caa550d51107d129b61bf8b4093f3104c20f8b6293e3003c46649e78bd207fa158c2b10fae42524d8c0a52191181e303863c92f704c4233818692cb11146348352920338746f783b51c3123e647c83b3076a3e5a47ccf91076e3eea47bc3b11cfd23ce1db83b51f9d23c63eb8302861b349468b830d1a3123ae73f8fbb075e3eba2d1c5a30b3e07fa471c5070c7923862d585b70c79237605d80ec91af159c81048d18b62170c31e48cf8ad617b2463cde31b460c346d848c39ac2358c1868d6e917f166c2e448a389a6228a00ec01d087922f67de8fb9076a3a0a1bbd30d06ee254245bc62b0c421722457cd391a660c446a048a9813e212a452c7db0af922761c28aba878f1eac0df43c58e921d143978737078a0f1c30a889c9143175483e87490e8a1cbc39b83c7113b04fc1f94897896e31e2447c0b901762412446d0c32509220e7018ed7004e4a1224dc64d0936182a440c86d106d21e6028816690d3042c205419ba4de066a38fd06f0e3d218e25584af1d7d216e01493670052494242bc59901c5214e59a838116791bde94286f70cdd213ea288938886f10dc719484b8ace0842420c37906ee2f5a41dc37913e5205e40b883b06f2320241dc81715c20e0c56f483995da2bac1be8adc906f141c1a54405880a21ea419d019057520c648c837f14a520bea26894c905720ac5e0837b131520ae1c29434904f21b4206405d90da01721c8c2ad072218f2411c04b08a5207e1ae94f4903b18f430582ad0541206e639821f04323e1240cce011df6046471d481795962b0c1be8ac89027503c1bd838514d920361c18878900f1abc048480382ee30123ffc17322e21e1a1cbc33f0bce0e5c1ba464b8176192c9fe446d8ca210a4236407780ee07823fec03d0072059a3fad37f073d1fce10e93328fe3006406447ef8fde1fc475783b11d111fc61d283a71d21)))) (q (q (ReplayFast.packedGroup 6 0x4746087908484eb059c13a863ca397089c8e1c207054103ae075820ea2db45b44ab51bb9bb60eac6e54b2b87120dfc59551b9937224141c489baa36f275420d8b6ea36715e452e43f98aca0fe28d7c3e71edd2f862328be0a34f04a4827519f86de0db403e9484a333432c8ea848b104d46161e6839ea2ff1fc406483a3013e09728bad34f04b945ce123824910f709dc43d8166a2e307046ae516f9a4a0704687516d86fa0e244a84b7f97262e441be8b7ea2cf0e045a848e580f2239280dd30f20362dca5cacba3172a2e82486c37d1219283e28e851b141d35360f68266961f05cc5874399925e0e24564412f87320832094c12f0252059a3f8c0090fe130d66a681c11b410fe686883f9186a33328a9c4af24d2416a8a6cb4708262d1213bc16704ee3d4a8a0c3a304b944ce2ef8cbaa10725a45c9838116fd3f461c08b549cef39dc8424ec587ce0f8c1804ccd8aca432a1d2c3a51999366e8418d9b074e36921d2c3a507623b121d2c3a51fa1448e209841f15dd1dde3bb912ca223232c5d04a07820a10224ffca07083227fa10ad28b03722fd410a87aaa21f02a4a5447778eee150a4f9c39b27e24282488c02b1c05084634e8911070227ca053c0a704213f1e90a902320a13b161d38fc68a1b3b14286510d90da103a883c54b072131fe63f8a62a20b10944ce504792360e145314f859f0a00440099046a1fb298c8758994a1f74c9c5224cb38bee32cc5d750358b22291a5fecbfd1859073e27f905f206a073a87bcd33061634d2879c09f0f8543b62cc937ca1cb0f9c19550df8016300a76ac2ff0602184e24492be89cb139463c85370c252ff663d8bfc89cb36340f880150a9613941f184e90b7213bc76a90df10da32ec4fd80c70266474a86fcc010f8d10061e78400a1b30c2c68c50cd8616361244ec89d1259430e86489fa915317fc24644e5915231e427249f183e20054291852513e143060958444a0b32dfc4b4837f17213bce0f8801519ae5502778c65303e200541c887c29cf30f34a0e48a989ea363473c8c011daa194c6c685b90a9614dc6c98d5f19f2360c27f802b1a6222a485c4db3861636ca3b4d2670ed13b5610b85371b2633e46c18d5f005613fc85c8d309d0b05ec83e4e79a6fe0fa263dc4ff2171247e69083b71bb523e648b933d123d23de48b891f18f6248a418c8f91cf223dc7424349809e0d22417c82f1675204e40988309d8b416416146139b2633e46c18d5f0952184c61d44e5a91214dc2724d4b922e435c48f4cab82ba32aa272cd9119f2360c2728d4a9c133bc476a8ef51d8a01347794c1f83ce4d3a2cecc1f03fe167470450b989564a9482d50b7875e362a85acd311b2a087c68a50a18aca0e6a84fc00706091c7e255871f033d4276a66836aa13312ac82f509381021e82087c013021d0f6611b83d90f4542263d58d4ea103060ca465069aa1e41a283fc65922b940ae8158f74906320c452c451f8a3e397a158d0d5056214b2836c37300fa456a834d37f05fe4c64268825aa0a314cc8284dd79b82375c1888d9ca0a301fc0f0410f8022043c3fe504f800e54ea825d3e3218d1fd63fa925ea08f043c0a9503ba69e0c8a817c03129bd40b616c8032a0573eb410d8ef4915334c46ca821b043e35d44548d14a053037485250218ffa456a47ac5b30b4e4082269c0b902c10f662af85fd11e90f5e8a7905320460f5c1ec84d326ad40862be855d11e940666c785f51b253d4e6fd82129da71aec1b64a0385a2107c5014e379c6e3b4c10c821f1ea53d3691e8f4ca0030d641a983fd106d3f2e4be825c9f0b3e141824f0196d210545b04ebd967e2cec20a8b389cab39547804e8f9d7a3f2c74783ab1d553f4e05b883a9e8f509462a4e559caa3d1c7e94fed876e3c6a7eac54f20ee5042780d47d1e012c962328b2508853f4ea538e5497af13d496b498b97ae3f4c4c5838117813f4e1be838912fd3f3e2088c609f9b0f948fc425f8552097a5cac37d17293c7678e8e45075e3caa7e4c3e529cd3f0602c94789f7f171c2b288ee98b331647724f47a94a3d1a7dec0d70ffd328665082a091b7175446d4f85a1621f5a1f8c0f707e13e0e17a833703fd04ae098812b02cd3df6085840e9eef0abc6fd9202982318cc6084bd7931a2f5c1bf8bc29bf7028c6fd4b2590da18f256ec52509ad1fbe56e87ef076a2c9256dc65515b53dbe13386551dbb166c2e34ed39da63b721a1c8e306853c0e2ff858c978f4c742488bc6990703dc78140a7814e028c641820e9edb238c1a44f4da6360a82422d44710893d0628285070f4d3cf62138d129e7716349f8855c91c714144714eed922a288c1c48a2092e33bb44b84f3994a229941c18a629e3f20dc98b87bc9e1f1aec64e4f0b8a0a141c468488d89fe2232782d47714a1097e06b825e9dfb109c1ce4eeda12625cc1bf8b9a9dd7297c532838112353a1e7f58e869dd32b049ff8ad69dc32b3c56b837d15a93b469af951b12660df449c4485890a129481d4ecf9442286c1be8a228287050c99f81de9d972ea41334ec98bfe3a32761c7bd16ed3b062c2857c9d731ef41334845816e211275bcad712620e2456a4eafa192339a5f0cbe10c79080e2cd82029d53122424084f69d372cf486b8b8e9d23108420f89e092e325c45cc838117593a3631586210b8d3a2e1b98e898c66) (ReplayFast.packedGroup 6 0x38aa726c3a7076a37d2723c3a71a3d390e7238b7f96fe39341d48f2296ff0e9c1da8e4291d323a453a484190822dfa839cc91207d3f4e0f8948e8b173f4c2c581f115013f4e0f8838325052f067e98816908321045e1838317811f9e0ba94ab0fcd407e20883550dc13eee69283111a2d3ebe0168d1c9f2f09940fa4f2d96760e2459e4ce38cae07d25d8cce30c9219145d84ce3969219045a5412f8952338a075d07301d645ac0974e8187c6539a611ce81004e386a5eecc231e59213e427837b070a2b7a3a1c15d04b22f7201dd14f20a200ec3a14c25984a52da7c8cf911f2e3eea7c8d01f1f5e0eac7c8501fa03e0e9c7c752818c5618cc246527d8b8a139293dd27b157e0a7c4d6527b85360a6414789d2a20f2bc40f88938965f2cbca644f359e6a2b5243cc5ad220d030e04e80c28ed7365410d8d74814f029c12388790ed5029e2b380a6a4ef00a4942527586124922870c1c121c1419e27f906720bd49ce014848583821212937c0b90176263a8abc0d722ad49ae0b593e8840b08142cf50358c56188c3d590349ce7195c1318e72a4d305d432484df1065499e06b816b0a93106c76080b90a91437e86f86fca4cb09840e9525f8a962392271d4b512ee1a8c23a84e2a4bb1e3c5f9525ba6fe4d3c5df525380160b8263ecabb1552373455c8c7d156d492e0f3915a8cbf197c178509f85be0b8423f909ea47f12d43aa523d926225b4465894ea46f22dc305522fa0d248828d4d25723524ac28b9cedd04cd03060608032814f45cc0534c0b890611fc60551778a7e0c44286511386520b7a5fcd22f17f13b0607b911297ef06945fb81931d81214e429894c892f190c8bb8496a3c3031c74f5177828a45da3e9c2630fa52fe61f082f317f247841b946b78d6e0712175c06b20aa0bac33b522f85e6189431983e126e948b62ea91be8f2f1e5c1954c49989206aa914d3d504ae158c0ff4efb9f2245e477d4e079c0e4c9a5b9c17702ea2d1a4aecb7312ba0e045b55035849a06e2451d035144d1ff63fe88a2a44f293486b8a8080db2dec0368a9a9797232c5e5520f82ee05d455d43c78c7a09341e3511598220972876d08d2415276e87889daa00727ac1c189e89fbb2b541c18ad69fa707c47e94fd986060f841834ea5a972483a6eec4cd288136b66ee830f1b5933d667a8de497572eac752430d861a4d1a7c4c59919c120de22788370c153dce56a90ed1e6b44945594f27895644fca5a4f219e4e14fc7944ebf86fa2aea22bc37d08ad32be2558f30835b0b140d64c4998920edc6574e298546192488a49ff9fba3c8471488292005123e6a4902b1b2a360c10d830b1ee5121e247848709ed11362268f891e6a086475f44ad895a3f62168c2d113fd489650a90d71441487e25b8c0ea43b01441a352179ab648463fc888d11652c9e0ed8b26a41f50844e75209957a435c5784f4d9bae4934a114f339b9234e410d8d76991b311c4ea8c8d16dd1d0e8a781e120a25072201cf4d190902a6054805108061d0a798d2071e62129c7995207894a128424f8f349aff35fc6a1821b1bcd480e1c18a20a3f73794692821f1a81476e0de8076a39f14e49c0516d82ea05cc4ab44d189a20c1a8b3c64308c5448e4aa8957082a256a60bcc172831212e8b693490712459a204caa70b222b9a156c2ad10950d161a28408922b245450d837f144144161bf8a708187049c0614c1d8c662fcc12e80e11839056e86b815a85ef001c00982f6a1ef30e43158f7c9b9711dc6e54d7d9a7e378410d8d7c974f2e9c8828a82966314a4a424a6f94de2cc2569c0ff15a52cbe2eb8b2e9b9b373455d4e518372526c8588e509b0317dc6c044d78c7a135c43650ed95aa107c56c410b821610fa3cbc797064530ee8ed8c3aa1cb18b420645cf8caa0f9c2e750bd87ce48ea849d40721260312643d12315e610645754c678636319a5f1c4ef190d224e4498be29a9343dc69c4a0389ea4392101c261040518863108a0291a701f48e748bb8caa43b2366c01503e222ea10ec63b0d9906b610e81ac8897112c46942ed858a0bb2643c653190d2f8e2cd8be2940718b46a449ff940627fa5fdc5170a321d4a4fbc2f717f525064a08483219524366ca83a71b151a761c089f685ef0bdc47242118d3a08441c4869d121a08420e6c04924ae42f40e6419b8052066a386c0090e193e5e80f8f96a3f332ac12c40a58ada0e6c1d08bf303b2029243dc53300fe21ea2cfc48b0b3e4f8a8edc02b23b537360bd892c9b37366c6e651f79b2a360c1d58d8aa3eb00c41954e279bee38c41d78e26a3e311dc6e78d3b0382354a8f7c3e718b5425684a90d503c147b65d88381173914be0ec825c85eb0bd4297836ca3c750ec4a74399a3c60e6456551e799e633c410f8d0a97572eac1da83a71d39467e1b8934f233d24ce49994d526ed475635d9044a3334dc409a493392660de449d4ff99212277c1c089d69fe7390478883af1e353a965d58fe1075e3a825d5cea51fce0ea47f9498788362eaa4a5ceb1201a0ebc7fc4941a3aa04148cc42f99296260c4a082f9130d092612482730c7923964728372a3c7478c49d838515e1478e1c3838312710ab6156820c8217042c8864bfb804623945fd516da2da256213ac2a1055a09d28f0c14f20992f4e97d8bd2a3bf194488f51d382a63b12186c21f0619)) (q (ReplayFast.packedGroup 6 0x3262748ce91172210944ee4ea7848a333a730c4b30aba07fa723c4c910ae0daa674c7d703fd332e27f81cc98c710ac0828135830204d2389d2c50e261aac2539038859f0f8c32a82ce98874b1481b8f2285e333a41784c0b8c5609dc12c40539b7a014a5ecd2830ef52b1614a81f4921b01240258d64841b0834621820e8737318c1cd4901a98641c231ccd9706024bac17043019b2e0b6ca5041538c724ec41ce410382a60bfc3df81032161054e0a98300917b05148de487189ea21c4665481982a64b32120c17501ae456434186870e561ba4a7783ca831318f42ef8342811730a412085b90482022c8be8015086619443d9903f0012002c40c88bb252a30a40a8818911c611bc0a580cd06961e944544819848216f4614424185361ecc2199119018e022c81f800b1c9a258432893430f9d04965ec812504360902313c7630eb64c7c6af453d9a4e14f4684426d81ea09b2045c433096e0a6c24186510c161784045820f211a1274219829b230217bc45e8ac51202189c8d4890d10312b167ad8f5d076a3982486c4ff08fa450a045c4b7053612d4045908d05ae243421986510c16530c676848308fe4eac8be81f503a22b14605808f1c8e0dcc23483e30075391e23e89331d292b168be93ab0866194430594c303ea33b422781e1029e02944b0d0b31a52391c691490d896e0a6c32884330c1617847a591c5029a09643c7890c81170a6c84684330ca212dc3058ced089e0b5c25a917d22324eac2f7846f2986053c31a8f0b116e07d40f0803b18164854045492f925e2b0c55892d91595022e4b0847d158a26bc5618ab11596035c045494b9ffe252c69483a71d4d423688c829b018d24364868d8ea11309146ac506d9216278c1c089ea82a3054494040a782a2029a7dfc15121bd3e160a891d2878f05441e349f382a227ca593c151164d09260a882489a9f05446a74f8382a2424a43dc15110f5135e0a884d69ca305447284bd382a22f4a7b6c15123a133360a88ccc9ea705448d34be182a22f821fcc15107f13d060a890c082530544094440182a2100279dc15121e516760a8859c915305444544f0b82a24282778c1511f093b0e0a8908891eb054447a4c0382a2300a743c1511ea5043e0a8810e964b05445924dfb82a23db26b7c1511bf504ae0a8812a9a4b05447a04cd982a23c2a4d8c1511361238e0a888e2868705441a14c9982a23b0a632c1511f7d31260a88d6e8c0f0544303405d82a20172478c15111e12dde0a88b7691c3054447048d182a223425fac15117e922960a888a482a705440a947d782a21f5a1b1c15106c512360a8848c8fa305443e847cf82a21f3a3e6c1510f991f1e0a887c68277054409d47c382a21f0a2b2c1510ac915760a8855c8f7f05443df4c3382a233623dcc1510f711ed60a887b48f5f05443d7456782a2159a3d3c1510f4d15f60a8857c8f4705443d147a182a21e8231ec1510c79059e0a88166985b0cd42178354861f0c3c6c44c2782a2193c2ef87b4905f245c520837b14890dde6138377105d309e417838526190ece2118171232e42348cd43b187660ec2610d0c9182705449f8856492c3031c447896112124b0c4b14c0d82ea46d2600d0bd088902060a8928f01021f3222ac4551d0d2ff60a8854b1de12fc65cb93db288d2fae0bb816b13d12f968969015175923761c3837912d51a2e90c868b11b92f1e0a88f3a903b3e0c8ea463b876e349200fc309003d18de293921520d918c62fa8d288c5317d495843b1876234a2097c02b025d151625a84c9063a13da155c4b50df906ae0ed915a82bf149c84e8cc682b300a425591a882a318a431d929d211e06ac5f88c130a8a05445f28c2d02b20d346068bc7105105660d5926302bd05469538c0117e214dc0a8854502b204d431490170c6218ec31b82ab0b76207410b8bfc8a8b151481781aa978f2fac10f8c010b7630ca2a2c63b035618a40af832125390abe1a68bc683570abc6138c210a8a06ac5f583b702be16f46194c218a8a06ac0af93010b7a30841d88c328a8b319415785450356512464c42af989230041578231230149e627f850c989331242dc815e9893057c2e28c48a04349e4810529f86e60842825c4cb20954a5e0c986670a52167c6b1529187ca0ca2946c65322b92cae2b18bc88ed332141aa453d8232377a287c1ed16651286250853d0ed2143a537cb2b14dd403621f835485db13fc1764fff92960ed41d48ffe91e738cc47983b320193eee7dd8d1ca1b3436468e43ad858a0eb2945c0b9135d4a26743911928c54a1e9a7915b06493ebe7d78d38a5074e3436151f98a3a075a8bfc26121492f1e1fb86fd0012002c5e3516d8956416a46bc22d25cd1ce639c88d69e4712a48304ec188363b023fec6370ff909de318827687b34acc1ec4c67896a319a726c6511e450d0620f8e4c811f00e4047407980f20d028b5c17722d918863188620964b2c94222421d899a087247ac4b311e9029615780a4a15f4f548fc487790ee45fa200c40118051436254850c8897190c2254933861224ca13bc56b04ed4276264909c9cf710cc73d507d8baa10541f74c31801e53b219dc1ff067630c2791c5df287d33060ba8cc1215d11465648ac3102e0dfc2284e4d82ee41f267accf51b911bfe69c86ff1a690c3e6c8830f1b0938ae7268d290752) (q (ReplayFast.packedGroup 6 0x176265803d037a093c12980e50476456c0ed87c30a2605740a68193090611042df830900ba02623f2d1791eaa3e548518e128fa7144c6c6479b8a424af477740998f363bbc77b8edf01320b0a3cdd05b22f21a847b8879b1f1d1dae3b58d308f87132c01e81bd049e0374072915b042e144c0ae814d03b61f4409290ff0f9a00c43e18ef88fa3132c0c988f48f8716e47c885bf1805049e093812d02cd1e661f194d288e311c46e4475989ee42c43da471383e2151230ec09f0452484a20ec63d04e61f0a1d4c3a9200a0ed475543d387520f4a1b3cb6f13aa10745ba430586ce0c1418d82db1ba110c69a78d5687a7401c1da8eac86cf0c6c1e6909e860b0c6c3cc82db05be11fc1708007060a0f34788843106361e6416d861d06b60b7c23f82e1000e0c141e68fe707a20f4c00494cb1c421c4c7ed872106ce2eac5f086071e811cce39987588f330c6c170800705be11fc18283cd0906532c80b926305b610c469d800b1b9e14fc6808d1f10be31ec6b4463984564cd22f6c2730bd90a9e15382a3054a2bda1fdc10f03790fde31c8d9706020b8416f83f707f6002c24193bc8e4b0d4c03046a78e4a417a301c5791a51090e0d3877b0c36090a2fec5ab1d6215fc2c286a68bef004c109459d8b4e238c7304521805600bc67944719b6636921b0c54b03e200541c8854d0fa240a45fe42eb81ae4e72120c5fd0c0618f20f4c0d702e60baa03ec16b0dd21bb4343867f06c20522030c47100fa11640f485210b3a271c99e8e7d13d601844ea90d704822794a588267053617da120c07d03d216744e3824113d511c603e81e913d6167423889c68b3b35bc290807d03d227ac32383890f8a33144e34471a28e1bb43a6880d08e1148629081e913d6167452c8d6e8b3b01f422c8beb0a4207a44f5939303da078c48590251351148603e89c71b1a4cf44e381e913d601f422c900308e327541f289e50483035c22c90d7092a360414d879c83d307bc0f489d5138e07c4485807d03ce1e644d441e983d223044f141e983e2242c035807d06fe20944e3407d93d231e40f8890b0a42275479a89ed0482278c1bd806b00fa3c1c4e3407d8482278c0f8890b0a4227541bd817320aa19ec382847109b2445c4f289950cee1b0403e81e913521f4ca8189be88e307c4485852113aa09044f1837b02e6415433b86c100d601f479a89ed1e0e271c0f48ae5135226fca818994848301f432a84710a4e426c0a6814f138e1bd41b982e920ee1f94277824113ca1664471859c80fb07c4485852113aa05cc1f189e501ae0bac4f1807d0b8a49842728fb5a29e18da03ec1f1121605cc29089d507c6279406b82eb2a42278a00dd04500fa006a79ac1f1121614844ea81730caa1f9479a83e313ca035c17589e30a4e41dc7aec7eb0f8d0bae1bd82ea9e6b14844ea87e51e6a36342a58c489e6b19c4224870f1bad14864ca92c1030a271c0a683e709ea07c448581730caa1f9446089e303ce26a4290887113da191415d86e50d82540c3bd89bf034a166c12e8adb1dba09845958a0298f327a44f58c79138e19240ba8995056e1ba43438f351eba27547da8bf922b227927dac90b13d619244f1906d05953d7648589eb138e19240ba888524d21f8c4d481a520a2278a79acc79138e192415b86e90d0e05d48ac8c0913c931e60f68c7913da0a4c3ce80c71216296468e4c7998f235be0f6890a98f326543208b9713aa05cca708c78998b098c9cb89be98f3078c4d44a59870e0e244ea8b9713d126c69819328909f0ed47da47ab817202ec4d746bf873a4684785801301ba521412e41df8916157c0ef81be819b102c0668b7d10d909be3a2874b0dae19f4921826e8ccf296486b8a40880b26c4673405b8106243402d426b8b9222dc2cd8cce81c707c400a80e304d60ce41edc0e307b6057437a44018c7a21b46fd428583e2005405593cb0a460f3a09dc239050a04ea1e7c40118061f3c41383cf08090ea61d383a91a51083e4278450832b1b0436b91ff23f1028e81b8563045a0a2c10980a300261eac1078195211e18cca41825b0b760caa0cac6090bfe08b414f8667018e1eac302941b0b0a42343de8563032a1aec1458297198a3d741aa84551e69199e2c286050bfe42343de8563032a1a9c33386be8f57158c63c86050c12447c7db8585032a42342ff83e90b4a3ac435386bb01ca07c411685bd214a48bc46a87ab015635bc1d04fb78b7218248468563045a06541458213198a002c00c80130c1218142ff87bd0f4a3edc5dd835520613cd63488f350176348a6b7d087226d31e62de8563045a0a2c10990931ade0a7c14b8187206e182481c8cc507ce18242dc8c79236e363a849c605029e158c116828b0426028c84693710bfe423c3198e3304b5423e302908d0bfe1ef2846c22d0516496281cd0370c120d627aec22d0c1218142b18213198a3d7281bc22d0c12158c0ca828b0426083c662800b003240c47db83549fff166c1b14fb98f5642127dbc6050bfe1ef43d28f1e9ebb006478f4f5b83e200543334f4ba062002c94a41eb83a207ac35340df81be473a5dcc0df17711d5e06f87568293037c0a4466d81be19b234dc0df0d35187e06f861e8f13037c3c4475981be1d62758c6050bfe18f2719c1df1d8523ce7d38fb90a7e3eda1d8ce3311e60ec47584f23916e) (ReplayFast.packedGroup 6 0xe24428814511b1115e0a2885081bb3b0430a82ea8157516419582d71b1a09842cd825d0156037476e40aba8b2166c12e832b05b236341308877065e16dc32680ab28b222b419582d90d5e339431289f70c9a36342cd826110ee405c19781ed03e2020c1508269242e2e9c6d7922708ae388a055c0ab041207b40f880830542044464b84111aaa489c7118f211c4e2ca48079368930f0a846c98d5f04d222324b9d1bb1b39250646695408ffb250450341438ffa050a1d6d525018d06360c683ac92df00bca39433b9cb20cea47ec18f20cd23ae8278f82908b04444224497870a125a46bc4a322ed050e0a18ec2909f193491b484786123d32408c335233d1c768238a50867f116419f871d1952115238ec42100c10cfe38e845908aa104400a901b0a4e20442ef864f23d20cfc838855d11fa07fc6138670902320441c2841f16e9204620f89748e3b211c0f8881107061c72423c811070a104c4b7481188262dba400c14d02ba3a1a3ffc92314e207a453c47d39d5a14fc755408b8116513a39fc0f706911cb61c38f07028a1ffa311c6432455173e0308425130d0d26400932681bf15c432084d90692037a21dc5c5065d03360668832880f06940f043498b1e171a17bc061018e1cfa103c207183504ee2e985f8819b0694828400d82760ab4006813b019a0f9ca7293db0b9e195445d94bd23de173485d8c5119222c348898443002a1f6c7df814b2062103c003833f187903366c6813b060a362400680cd2912016417b84b720621604003800b0c320d24a2c81e5036e080446b81d2869325c490a884685ef04ec18280cd00b252246c488cd116e55041a4897105ee48546718c988693233409d8305019a52241f28d89193a0d2423f808f012205fc21d80608693233409d800d060a22dc066948907ca1bf487a8007047232641cf86230c9a0a646008cb311d503366c4800d0276204406688cd2a8239fc64e9492819b12dc2c086191cfe3c3ca49400d827636243968d8d060a0f941f383491b7a101c3e98c9d285632a43198625119a12dc8188f4b001200346fd87a5088a03323e9c1f10fa63b82203d45903e200c406390f5207a4a3c4278ca908fe074c03981bf2912524a1a4c13b1b1a0f9c182872d1b120054203897112e600c488090f505de233445b848106e60db487f8869069125ce6c4813b1b1a0f9c2038eb70fa702ec68a4407827636341f383e50e5a31d432988c12a82530c6d889f120623d2c3e980091faa101c38b8d8e8e5b04ec156c3211b1909ee39f8060827749844b9870f119a04eca65830505be0b6c1708483000e002c396827b0c9a195c3298995055a491c7b94995932a1152156c299088a32cc6c7427b916e2334a8887bd21920ab46d48f232912286413d8c448e5b2dc4550864d0cae2dd47a18b32827725cc38794cb060a0b4c1f1865524c20b6c17085c9119a22dc005858f0b3626a420883f716062db41e4872d0e4e0ee405c80bb00c204ec56049a992e60f8c170800b05be120c864870f29962582156c217055a11f24b9d26112e5265664e901a92e71c3c2e6495d895e12ac7fb4911967a0e145b2490b96920e1c4a746058bfe18145bb8b271f7122fe32a88be8c5735ec10d8dda89e30f8c91a42598c562fa412c822b1e7513ae27584f091eb2ae455f9455135919ae98f866b25892226444802f0052387a46ec59709d22b72444c9111dfd21a698d904f10d1217e18e8e468a43148495e8d32909f031c0bf87cc904b12dc2b18f5a901b14a429285271c1650423e9d031112e1c3c00483e728224b2a3e8c219035635d23e1ccf909ca360c29b8c1f1b1236141858d5f005649e46c947b7a2b652142a7456d8ada21ca3cdc179063d0146920805102cd0c1e18183e5060d1a462cd87b6887707c40f680b9282a43ac5d68ba10863035c24a414788aa051c62b800b20620ec619585bb1b19051e0f68146853b304c1d041479b1a11540a390d10f36120c87a832a828f07c4a498455053a051c19483d519c210ec22a8329192e1a440f28430853b0e741cd80130f2d051e2d7856d0f86057403983dd028e1c4c133829d07611f0e2d7945901220f740bf8713087a0ec23cdc1f121a217040f28c128b672dbc17e8b6c8b4f257446e8b9b06f625ca2ced01b198e2222271c00b0f9d0c7e322831f1c79101625584e287b33044857435781720842129c3371da506ae11680dd8ac6028c2c64099818e1eac68a405d818e4b4468a403d818e3452010c03d249600f4a84851300ba06ac167809901ba01740108513088248fc86141ab81320174010815d029a06ac07283e9247e10142418754835700f4a84409980ba008401e85130996456c0de8253049e42f40f18239099600f40de80e522b6017428980211a2a1f0c067920f017202640d589ad15762af4323897d0512117c3a28737285a10bc63041ab83562bc43ff81e5127106ae86b80999a2a1044427832110610176259803d0a2605342658193035616e42d985a71cc21e8c3e8857d0b3a179ca5e8299203e4b947d94021899600f40de825322b6076c3e18513029a064c0f3805d096616cc3d18bf70eaa21b42ce8309195600c42dc83d9046e0d5c77d846b00410176265803d22b6079c0de80e503a21f0c28987d305ca12b43cd805d219634c46ca8cf91b26428c7aa83ab1eb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c118808f0475042ea18904f021518166c48231230236248e3824b1b12471c11882ef1b7e4bfc0998127053e370c0478b7d074e372211dc127018d068e6c48d39034608ec68e91c703b607446b38dc7238e18146e48e95042e08646bb82451ab22382302c21f214633fa11dc1a303a20fec68e8dc9043e3a520d1cd9916ee347469c8d89170208ec7d78dc90346156e10c8d7683470fec6b38cff269e068c35486a50ce61d9c54280950ab5068e83c81a31fe9156e1fd8dc51b8e068c350804904660fec0c58dc51b4e0b1425e8cb70cd2156c01a8dbf0c0a225a11dd34f1f5e2e6c6c487230d421aa435286cb0ce61d9c54287f30476431c0db81b9000e004c23f848b075e36fc81f929121912a167c08f4f1c22426494285371509123e247904a973736245c0c2bd044e4b3a5bbcd89238e17146e04a85810632f2124c249054127eeaa0882525ad261e02491d9263d1c6672e8719214d25be1c18992926708ac38846038176180a206c63d1bba103246fd263209914d629a87c6914b3774632483192de416a3f5cc5b018d1f9605c80bb13711f4647183528f87261c67c45839a7a3764a4a8d0288ef34346788d1b1052349a1fdc5bb0b7236321a5cd8919f212d41a5921f1b26498468a834d1a62361c3e88828869712d46c48cf924c20d346c98d87181e34c485a8828842711dc81f4041842601048ad8013218e0a6c14584b509060a7c3c685c51c723aba020c4830902064c4778213069607940f381db0b8a1e9c02085df042619341268607052e12d414f846906b2406c646434b8536084c14b826684270a6c970829b051612d468a82130b060492109c34b03a20fec10945838f1e3ec21fdc4b51a2a0c243f290f88697120c14d828b096a0a7c8ad90c724b60d2a109c4b50f86084a1a5c0130f1a430a109c29b0426193414b828b096a132c14f8583069633b4a7685df03ca1fac0c383fa8fd7008412c883086970a6c109864d0c021fac0f2834a8fd7408c9b087bc869710442c1829b04260a5c2408041242a257c1a58c468b070a7c25a829b0426160c30082cf1c9a193401084cb011e076c64c8f0b1ea627ea2c1c2cf1c9a53b465d80c713f5084e241864d22b6431c66180130516084a247c59b218d0106184849b247e0c24326829f091e453c811934f0b0601049b088df0b3232642f082970c0e267c0f2829b01ca061c0b38c0b221e17143b2448f914a004c184849b28460a6c2d685c508820a2c24782132096079490a849b284617143f548a58612126ca11829b0b8a11048ad92150516123c0f287eb92663622247c4711a92123c10f92f51a29126e24d81e7218e07c400a8ffe8a13456c52c80112001126e0f880150a96229454287a309de13a43f5876f093613942848b29869a00323d1c1f1002a1fac3d14b0d88ce0b02540c1f115012bde837905a950b07c42a58a81802a3122452c48b0922120c4524a7d876e436253bc3e52961200ea7d880294cb1474a804a5b87d23632529c0c7274a3452526c2f3066a449a51fc67d0dd60ad230bc60d0c2e151a029c06f00a528c61198eb10541206e40d8f468e73092439c422984523cea511c9b9082626da50fc18b03223b9210ac24504290b061608186943b40247928f691c591ed666483831f251c7638e81f11e710d2e220864d002a18043da81ff096a10cc326844f06a60d2c299895f1b110d2e5d48fc706960024008801923b5284e99e833f867e435a508c65907ce13d4779854f04c2336a29dc53b0be2187a4cfc3e32559246652989190702296a367d0c70ca608147ad87bc8caf195c36748d985061e52280ca251426284450e8501143d11ae8d98a1684af11ac46c8a2304ae1a2c52642579462095c14a899e946311ac46c8a2315020d043a886ef24322934490827d147d24862bc85d723f92366235828f05320a0c526899f0f7628fa235ca8505362a1414f80c7133e02e42358a4d14463454145864b1502194446c841b14ca29f422785bd1a4123662358a4d150a0a7c4cf80b911b224840b98a3f29fe43a2235c2971509105620a8e8484af09f451f828f14460a5c54288d9124205b405b825707c629dc212915727b9095e14b828f144602dc13e8a3f150a061446c892102da11ac208943323ca28c40fb82630b362b940f1825709964f8a46cc8d903da293246cc8d915ee2a0246cc8d902ea0a7c542946127412bde0c1865508de299489d91c5084e267c542873f14f92b762ca856e954343c45c64a798a36191c9004a59a69e18da503c1f1002a16bc1c849f7884e11a24f6c4ab202527ae68683b71a890b7ea65870f03ca498c16f82e108fe1204241800700164214a4489eb277234524f5d3a30caa224a4f4cf39293a3c124f2c1270f19278e04f9212903b207474149c78302271a4eac4272559271e1f194bc937f3c648bc8fc2821f043c7dc49a98baa499a4cad32726de452a451c1f103da228c52688d9a1d6267a451c1ed08220e0c1be88a3085a236433381ed28b22f6c4cb90eb1489236632381ed2716117c3a487450e5e1cdc0f6949f21ae292406e8a46914707b4208843f1146199c46c8335170123665388f431489228e32381ed2716117c3a487510e5e1bbc46c83351145236653890fb132d228e0f68811285620d417486330c5a36f4a2c840f073e097489688a28d5f) (ReplayFast.packedGroup 6 0x816277865309d20fec7e281f1002a166c10285c504c609842a583630f5e28a44368e39150a044462d825902be2964283876f119e159452a8c3702ba3a2a12ccd9903e2005467f82ff284609644408045187509661a98c3e840b166c1fd84e50cd2456c0098bfd09ca0fec2778669049e4d3c32984e9111236640f880150a6e08143678f5b03fe13e412c8fab08e21432334c4e5218e194c661447188e23662330c37d11f6454400140818fe202022e8c4a50ba118ee8828a828c5f20ac82c46298472049450b461faa4a2b02302c909129a25a44ca89628b6b52bc22442418b5616dc25b82410aba058c5be81fe8b4312bc4f645599e123b6c0268ecc81a3034406986688a733f4c01744e78c0e04ac21f44a3923e3672161c2c3094604bc6ce81c10b8a3682238ca7d08e1128e16181c1025e128c2e2891e894718ec6f242c393d634ca097cd151b060edc6ca402f805e068c0418cff025e34e4a348d66825f00bc0d181f104ae33fc16180031a3a07940f68d990106371491f83fb0a8a12d495494af1aa237246d384bb193a00dc5078d39004e12bc2d0885b26d64da4a5f9121148900be01783fb1b8a33fc69c80831b8e359c258812f26d6137c64d402f9a7212c401780831b9233fc6e384a31ace15e48d544a39b8e33fc69c808308a601246b344a18b8a1d943cb42c38942347425182c306363702251cd3905860b4c0d184a11f5e0c240418dc719fe369c25594b50d521a8c339866124a21e0c6da8dc3055e36fc1d78dc907f6371425e84e685bf0b9c0038261036d0b0e2508faf0612020c6cc819305861bec33a82df1106390216fcd99061245e410b82df2491128625182170942064c6cc8309010645e47018c9b1dad128e2508193111236640f281ed28b236f418481f109464a1c16186fb0cea14e46c491c70b8a17042d783231742027c20e8ddd00b633fa29cc309249234e2251c7b90f1912861698002867f0b4c7e284a909460fec7fa42df83460b4c0f2945916ee4d3c192832307f6132c8ad808f13ca1ea20efc2df03da077c38e8c4483bf077c654806105be07b45b9945903e21284a36833f19262eb458592690c9206949c3917f1fb913ee9bf822717e5128604181a319fe0b4c01581931b8e34e46b3888d025e01248d585d701ea156422941df83ca07b416f81f101063fac62281a31b8233fc169802b0326371c69c8d67111a04bc02491ab04d2137c22986411b8a085c88481df0b8a496c1f442df997e0b7c604949d2102060ca2c8dbd03e22f4c6cb830105c219540058c2085bf07b40f88ea9065e171461782df094113561ad91a508aa420454c44a183e2128426a85c51bb20cbc5b98d3d1b8251b422a8be519521ba403086871b6e340c3cf882889ab362425084d5030652746de8819219a360a26ac08308aa0d6c2908d9319f253d46c344a19b2e128425fd49d030636f47c28dd68943128422a837103e22dcc250946d17ca1ba434384551b2e020c654934f00c23ce4a3a87f91ab622bc3cf8cdc8943365c5f391c718890f6624584cb25b50e9e7068ab0858f339c2e28e8e847b095c5258a21133a29ec51d86490836330211dcb4722222b5211bc0c70fca3452101c0b900c1066e222819a83bf2e6454e8b0b0a36069c35b8546837f085c6f18d071b72208c6a041bd896a16fc3ac41af8a3614745ef419d816e01820cdccb31aad064e25683fb189d064656d859b07f648ea0a8d253184103260508c208007366400180c9181e11fc018808f0322413c063940702a10646018812d05321f320a8c203037903266cc8003019205440c8832909aa08c4047933f047506462de823126020bbc6e48dbf074e370a0a8cd990006068c6c680c902a20644115821700620a64141829b2862064c0cd8fa71b9206741d38f10833b25740ce86a50ece25747ab86291f55066e1a683e70889064e01880c50136501c82794310326066c0df82d707b2077c21f84671cf606bc3d041df916e3df20dfc1930dfa1114221847f08ce30cc87b81af83b206fa0cdc3551f4e32c42e741918192278c0a883e7006243fc1778193116e21a4a76902b190e3e9a0a8c031096e08dc0d581510b6a031c90980c30fe24a4c096829f013630e40ef858c81930b946e04093893e3c62001c0031b1237042de8dc8800736640d1819104620bbc2b886050c3a287c980800318b23c5c7638f111e323cc478a84bf059217d43178ed68007031c17780031fca0e9c7f84003895e00c4064809302220bbc1638f451fc633447bf8e211fc2155c10d8029296a17d40cd92b90d424da438f8f2723521284001823d0d5a14e427d861f035e1b2485442c7858e0e9c7a442c78aaa0b241d38fef1c4a12fca5a86a1196e3d920c8cd990322068611589e2832336640d182c71eea15c4302902b05de06442ab8f3f1dea38547d48fa3097e12bc01482c903421a843a98fab09fe3d5a163cd9903463bd416380291c290b1e7ba82170c0a2e6c2ab8217095e068435287670c0a532c79f8fa91f5612fc1638f9d069a3e9c3c08f5697370c2479f91a31f51181617286050462363231cc6392055181630282ef21fe0fec7d18fad074e3e9a302c5af1735068e6cc860503452e86133945904b92a162d782bd14520d8c15046059b12181454285af04622e6e018887723012a163028d890a26)) (q (ReplayFast.packedGroup 6 0x49bc14d8dae832b06540e981f104aa15145f381ed03260c2401c802f119a0c2c6548835107a0d34427948904ae1ed4479430b83da064c0e981f104aa15145f3803929120a4e2c5802e84ab074c0ca81ed03260c2401c802f03e20c3c25a848708820fec7878d95069640641aa8841053e0a6c32688370e1a13420e9c1f103da064c184802f18e60fec2208d8d1b06365418583b71b0a345492791f6832b07b40c98309007200bc22a8ca900c207c4a3682f70536133a0c9c3df032a00e401781f105ee32a477080bb1a2a04cc0e983df1b7a06540f88039005e0bdc6548ee1017634540bf809100de363c38b834505de064a0cac3df03a6020c0ca80c7202e1f0a0cac19507be064c16b82d903ca36f4a2c803903e204440bf87b919ca0a242288be7210a456c5fa84890916095497a91991a2a0fb4208829301764822228c08319f2000433a86730eda1aa43338d5f2912364c36684ff063a129c288857908a1199e69894b51b2508de02e90d7046d14d601781f11cfa5054267d0eb1af111460418d5f19f21b346c980490bea114c6c782e71c110f7e10b8d9319f2357c041804908a634c2149c02f0526364c01780830a7e386c7cd8c23103d0a4e7cf853f1f41064e0c98cf883a70a7c0ca81d3053601746c6829f018e3454937864d007208dc86b841106b20d54190884f0b52238c6a39489099e22a20e9c29f05360bda0cac1f100720a4c01781e5032a0a7c6548841269a14e414c864102ea0aec22886e50af23d0c36086cd15363cbc5bd419583a606545f3803903e2199ca448cf90a8a064a0cac039032a296a0c9c0830326357c64d8d82832b06540f294590072020c2cc83df0132085c14d8e910a6a33e46c98d5f1b1e012463484531c1114d601c81b70372001c6c7847f207e25920cac1e528b206540e9c29b013101063aa83fb008106560e981f7214a06541008098832b069401c938b03e20a4c017853528da2cec4e28b3f16224d344088647032a2ce43a292f28a6b06940f880390526192415d86ed0dca1d3436b853503e200bc5c88b211082409c5ba8811244514d60f880390526065458e8e5f1385065636b85d7246606544d34311805e368c1888de2807314d40c1865503ca32fca2c8dbd0072023c5fa9021182a11fc24481ab04a914d629a81ed10320794364d3db181207c412b802f293a32fc3648a0f00c645f479e9525145a1c741bc8a2b148a29a453889970e3e29aa40cc59b103114d69ed81830faa14d41a594888a6b07c4a4481830faa0b3c9ed8ea9210214d443a948907f647da40cd45904b51b36a4483fb1b290b3e36682ce801b16f400647bb844e42223d4c9cf15762d4403591b08f0725a4049817903e20aec376874d16ea1e0c5c890590f5230b455047a98f062e448d689e08f072dd48e089e1017207f23acc6532206498493e44f1817203b2236c46d052610342788a528d9b0fec45d446d85260a3c59e84f108da277a149c40d0d9a0a54529875905262e4a3accb8f0d9a0a54a0289de8d9b2e3c59e8e9b21d6107c3ac89de881b1b344ef840d171e0af459e90150dda1d341a08759853e2e4a366c40d171e0af42108e9a881b13c44ef840d167a07b4132829704fa098c4b38acb0f562e4c58f9439160d103627889df08da2b2c20688cb07c62e12236c29b05062e4c3dd8b1e881b13c44ef86550d9a2b2c36a88cb17162e142cc87591726393421485df08da17f40a5814d081a539a278d119052a0a2414c8b93167a2c7c56585d7119615e4a648b85082213c23bbc33521ca20d23acd3ed13bd1d4e18d92148ccf3324333471f8b2638a238eca411326297471d8a568df747c43fc46cf8106114c681453583e2527429a832e8d9300bc0f889e88d6f2c5c1be8b148d5b02dc68a44d18d5a34521e8c3d109a11ab601781f117811a9682492508d4705941ac466992120e244ef44b182f21dda252c4111a261152183caf315c60dfc49e420588aa024e69c809307f633fc102802912ba068c99686a90ce60c1c252811924ae0ed47b3430799fe08140d1809307f6257499686a50ece0c1c29b8ff120be3d92252c0031f5e068c18385371d423904751871f1a510c1e69c8307012614dc67f83fb040a00a44ae8d990346000c0cf8ea30d4a1d9c8308e97069a498c74f4471949632b452443079b8e0c1c67f853708e236640d1834d1a7225dc27e84ff1ebd11c604983fb08e10c1e04983fb1b8e0c1c0d18471840a3fb2183c09307f60c1c78d83b71b32498c7894307812633fc29b820512ee366427f92631ec5024e6e28d3919fe08140d18093265a1a943b38dc70a6e417c6b342359b2e45e2102ccff0052079c29b82d3040a08d48e38dc7269e365c2524235840a0b4c29b8cff1b8e25dc92484ff28e908161028307046a14dc67f8471005214341db84ff1cc90816169820488e30edc751430787f63722102c309040908d66c4830719fe12c429b8dc91b8e08d42388d66894b143427f8d66860f15c416984a5097231d4a6181e72a82194c6d885c70a4a149c7ad8669269e0c1c8e392748cd315c4aa085230a4a0b4c25c8d970cd24f2c79991788cd30eac6df4307860e39e40038cd315b9129616984f50409024e252809288e300ac97786a686c74c7c76b425989ea4a32102c1e7040a431c27285c5057a0fec13382311915) (ReplayFast.packedGroup 6 0xa840568c07087e007401c82bd0542301c6de87951d1a02b4316918128b2166c12e8be7193a028c1f28150814700bc0f8847d102d010601c92ff202d0076a2c803903ca0a6c8c0801d0b36028c8ba80f0803b007401c829b2302516445694ed0bbe031c02085db02a332ec4b04041853600e48c0859b018e00746769459015a00bc0f8804104ba11f45f38c9d102d010600e828b05361e3c0638960803b00e414d91810b365164456828b03ca17bc6de80ad03e2182430381510b8a063c0b781df003a01020efc18f21fe12d47178d27098a3ca480881f1043e1c8c8a986a90aa219cc35d908700b5063e01c9301202d05be14d8151007246040b7818f00830a2c0f280390b8a38e42cd945903e211040368041108e17dc12e418f85160a6c01c918103ca05442e2859b0c0e36f4a2c80ad03e2007681d801d064505be14d860902a200e42e2816f0bde020c87f818f19e246ac688418f8bde0a6c01c860902a217140b7818f03be383c27f8e31227e1c8a0efc5ef010646ac3528d65069a1e720c7c0831c0a46ac76c416f8956129c79541518c1200e414d864d051607b42f79301202e05bc22781511702063c6ad8caf0305063e056802f03e2228c11e4183810622cc8d587f882a3182401c829b260210440f680ad03e2054423e920882a307940f6829b0822182401c91810b364c040a881830c021934a2c825d1f72004c0f8816f089e0d348cf829d093202b401785410a7e39bc4ff8839071e26d49eb8ae6830702b469392d121ae1f920b7c60900720a6c8c0859b19c2054498086070c0210440f2864d03da516405681f1060a05bc12e8fb9000e00d437e82e1093a504c184835b0306063c2268c60831f00bc29f8e6f18c1060e05681f1274a48246948d271cde38fc71b8575097a063c176416f8c1200e414d9301202e10440f685ef015a07c40418b8102de095c9d292091166356c3fc8d290af646aa0b7c28b05361e3c30480392302166c6708151060a02b45c0916306124884980841103da00bc0b781830a82018411d879d27a5060e6ad926f1d7505be304803905364c0420881ed015a00bc29f8d5b244a49bc21b8e4b24e6396a0a8c039053646042cd8607051607946de9459015a07c4069934f003b377412e83530f1e0072078c0390b7616f4194942700d902b6840949d015a45f4379865103e203c4931830527b630240368151060103c605686f3007203c42e280d281e332fc038949d015a477c3798fd907a2133430340d39b2e0c9403640ad83da02b2036c03903e201b2056c183015a1f52036c06d0819032e05c8c76815b4f6c1978cbf00e236f4840949d01a600bc0368379030600e423293010b7a077c21380ad034a2fd41228e7708fa0a0c55a9269143502b6069802f00da00e4065949d1b7a16f40ef80f102de0d742a0880f084e4c0480b846521020de420881f10c6a16c44f980ad044e0a841348287132e29149f78a1a850f020c90840ad830600e46de945921022e8493280ad0d921bec403416f83063e12078c0cb097e365a069c0d3082203c40f88bb126c62d22078d3db01a6032c01c81f1081a4c0480b8427197e01c4840949d0822020c32a832f181216f476289f306ba365c67a94a1094e0d3486d83af02de0ad4376869701e243a46f7888d1cc5034e2088039005e07c44e88a0902ea0ae437286e70d821de4a4e8cbf210227d403889ab234a4f6c20680cb28c6109c9808a01202e463471e857918f60cbc76286fe819710ec01c406d83da01b414380cb2a4a034c59f89e1225e1bb434b830b0822109c5c6833d817239b2185cd1300d9097e97f803881a7032c03681e5197e018c6048f3d2a4a034c0ba912d0dd21a1c9f680d302ea45644ec40d383da2cdc59c8a8f04be2712065c06d0a1e032c19e80d306150cf61438b7486174fb403040d380720cf42e1912a81970a1c5ba828703e20c2c287802f16de2dac8a385d50dda1b9436080cb05323ba425285792991032e371869716de17540ba88ab054600bc041836700c21d3c5db80f70196047c1af8027012e052426a80d30ded0a1e143830ba93a01b2143c06d0aa644648be91b703da00bc0f8928916662dbc32480b90daa1b6c5608287163501b60f6802f03e20c2c9a681750c9244b4376874d00da0df401781f10682210414f90dd13ad01b601c81f1005e07b4185934d02ea44b437286d70d821bb437486d116f6146c29c81e500da2a6c64781d7160a06941a28841074e2e0c130802f03e207b49a688cb15910e9e27d8bf3159207dc2604345805e11540f28a9b1b7a2dec0f8829f051620ec58e926b01ae2e0c27d8bf303ee1e3c8138c5d17110c2e1858ca913ba07b49c58b3b225a1bb434b86491b7a0d144ee80b903da2cec141829b163a3a44874434583da2cec56486d517124fbc208877716e10c2e65481ed0c8e0c2c1a289c5074e4ff21a2cdbd19524054376874d068a01847a189e1228a276a1efc32d20f90d16185940506890d2e0f88335106a16d41a94345a1de192c566828b15550c2e654828305360c2c7a18b2121de2782185c29b195207b44e29405167d0a4e01781f10526523a12ad203142d074e01781f1089e0cd44204195805e07c45ca419392de267201cc1d303da064c1848039005e07c412a8be70a8a065490f8d152912095c14983831952))) (q (q (ReplayFast.packedGroup 6 0x14c1f280a3007216c4a2c801d1b7a1ee40bf809100ea0162051c01d007200bc0f88c97057a104414c941521ae08ea03ac06f003a00e405f861d006243d423f808f2282460202cc0390b860f942de85c5003a05fc048807328b236f43dc81f11776234402c80c90266366a02cc01d192e51fc14f8cfc80a732a400e404195ee39aa01ad423064601b200ec035015a01040f6801d191100d601c805304c2016401a804103da00740568ba701e20a1c8054035806a016402081ed003a36f4a2c80752262028c0788776814701040f6805305060a9c0f280ad271607c412b801d0146293c5238a491496282c51385930a3a112a051c0ad0082007464a81ed00a60a0c153938b03e2095c15a86490dda1d3406980a31505034e05681ed2716117a051c2b50dde07c412b8649005e28bc4f38a75165e463c2c9853a806b014c1418059007208c480b80ad008207b49c5803503e2095c2dd801d005e020c0368f3903260a4c1c183790696292c54189e7147a29ec64a8649282e463ca7a899480a700e401a81f10082095c0f685bb003a02b401782a10b8a014c0368f3903260a4c12a83830696292c5418a7b192a320a029cdbd007200d402081ed040e516413388ad0b8a02b401781f100a6179447787a70a5614141a994928083010402cc0390b8a00d2020c039006a16ec0208217044e08c413081e501a6431c3898d030146405c02c905b0d5219cc04192851ad5028e0518d43094e3512051c4ab095e379a02ccd431a5a35146978d2b1a1a0d3c69a4041808200d401c805903da13cc056938b003a36f401781f100a60c8c15081e50146081c6ee86bb06a61c94a0a8ee1056a1f9c376813f0d2e32cc9024053807200d40f285bb04ce1c4ca2c84b529ce13b42e0801d1b7a02b40f882a10bca081c13c87a7020e1aec5c08933210e50a40298023205a1114610894a81a700e401a85bb012d028e020803500b200e42dd801d0f4e179415080978462128a02dc0390b5e17042dd81f11a4a2292020c25f0082348401c80350b76376c1db8d9c808300e401a81f1088207b402c85bb015a00bc38984b5247e52bc787934d0082085c1138231202e348469e8dd922da1a843658ddb1af6324c3f94041807200d42d785c103da00745d0824904cd00d601c82bd006a08cc00e82a1008236f41038bc8808300d40b785bd007100d600e80ad00720af401a80d305d205bc02d83e500822e9c6d788e921ae183c4c84041806a05bc01c8041044e007405685c3041212e4069805903360d4c1ac8cd9087e25941fe8add19d1016e01c80350412010415e8217010601b4457831100b61fe4229804928e9016e00e81de806b516401c8041044e49940f2803500b6473405682bd003a020c6aa8c8901e22e9c50e405b807200d40f282bd003a01b4a13934f1aaa077a01ac039057a0074056802f03e200d4036818f00b600d40f29459007201041139265003a02b404b8c4b0335025e036801d015a00e42e182bd014610fc04b40a3815a0fa400e81f10072170c6de802f02a206fc0518840837f50ac41a83cd0c5a103a051c0ad005e07c40514151815a00bc0f8833503a6028e9a693ed1075025e01c8041195e0a0c0f29459044e49941189017003a02b40f88e510306355c2fa8c2509be379202dc03500da00e40f280ad057a007401781f106ba4d3c6ad818e806b007401c85c300820a0c0f29459044e49941189017057a0f9405181511ab6342469381b7199e06e472880350026178c23f83eb2192016c16f83d31bbd016e10b823d121a016c239847908f619bc339865d0d52025c04a905b1dcd05460568ba71bbe03c464440a38072010415e81e5003a02b40df80a308fe0b5c7bd8150837f0f9401c94590082089c93282bd003a02b40f885c3050607940178e5105a210fc6ab82571b5e150451690d7278a2642051c0ad0072010415e9459044e499418d81e5003a06fca4d80a300ea516c0a840a380725164020822724ca07940df949b07d60af41189017042e007404180a3205a0a1c3fc88b3250a012427f867508a608f43b68d4505ce1e046ab4287815a00bc0f88257174e1be46d7854127ad06fe0568039057a3f0418d85b10b86135c1f2803928b201041139265061207940db81b9000e004c23f848b0976432401c8caf0462405c10b802f0106258417381bf0a7e13843af87610eba19cc355876700b6416c82f8dfe81e302b4078802e847b243402d866f0cea41043b683331b76085c017808308a649b4786420997ce034a051c039057a00740568534808300e400e8dbd28b20af48c082a1115a081c0f280a301a612e49a78bef00821aec468816f8656375c0364041803a00e415e82a104d201040f280d3269e05bc056802f03e2524c1ac80f1914636ba051c039003a0af415082692302010412f80a3170205bc07880ad04120c6c0558c88841307c412b80ad003a00bc03682550706180c541416f850e356a078c03923020af400e82a104be028c1048b81008236f4103826928b222b40788f0f02de01b41ae828703bf01b4056802f03e2063e12b83831b5d05be05682d702a3066c64440f184d20074056802f03e20544078832907ca33541688d5704ae36bc937941f0df10546a2c942904d200740568445069a014c011902d01e301b4149828706b9028e01c82bd003a) (ReplayFast.packedGroup 6 0xcea23cc5070bd90e0e0b59364868b0d1491442538922094a052c5610149028e23c83830145077e53781de8caf0e1c1c180728c5f0e3c041418f84120e1c55e4091831e02441bd8bc2831f0e1c1bc818e857f0afc09681868c333e2c04c41b5836a07d2307cfc7050d18161c485fd9ef23b8a051c385014517de796817e8a3f2bd443088651376147c557455f8abe3c0a246c48d0bd307ac0fa41bf8abe17a40df45bf8de21e9a284c91102a110ee15480690d350fb65d3843b02b636ba1e7ce451bee3ad47498eb321c2395a094c5371bbe34fc63d8d6c8143171427785bf0b5a0b9427284cb01420d4c47182ab02521f1c0f385088253358c2949297049e4f1c9479084814302843f484ef0b5a0b9427284cb252e1d0c29c83ed004204a2050c2e509de16fc27284cb0b72366c0508285252e0f3a028c35300a231b22f2c7d31d39178e0ed81f4805b00b4020401d803a214a2eec01d0f05176e00e8668860f007418345b5803a18122d3c01d26f10d5e00e862e848300741ab4015802a0902040c01d0101042e00a810a8b470054542459d802a195a2c5c01d121515f600a8a108af700745864575803a32f22acc01d12310b0600e82c08aa700543fe4545803a16722a0c01d0ffd13ae00a84ea84a70054129453b802a17f229cc0151eb90f3e00a83ce88030054200420f803a083a29ac01d125d054e00e81528a5700544384511803a2b12287c01d105d141600a881c86ef00741bb44fb803a4a7a270c0151861135e00a8c3689ab00742d344d1802a21e2267c01d1f2d133600e8c7c8983005492f44bf803a48f225dc015222912e600a8e88894f00748b544a5803a448a250c01d1229127600e8d4a893300744754495803a212a244c01d1b990be600e82f8890f00748f1447b803a46e21ccc01d073111e600e88c888e7007480d4465802a239222ac01d1ff1114600e90828897007475b443b803a23da21bc01d1139103e00e88f8881b007440943fd802a44321fbc01d1c690fb600a8b2487d3007477543d1803a262a1e3c01d10890f0e00e8970877b007476843a7803a3bb2108c01d04210e8e00e8e7e872300545f1437d802a335a1b3c01514510d9600e897a86bf0054413434f802a17921a5c01517790d1600a85a2866700742ee432f803a223a188c01507210c2e00a88ec83f300540fc42cd803a0b32180c0150c31003e00a800e85db005445c42e7802a21b207fc01501fd0b7e00a87f685a300543ed42b9802a1e92155c0150edd0a9e00e9446853b007473a4293803a25e2143c01d12bd09e600a857c84bf00541d141f5803a07d20c3c01d030d095600e87b0849300743d6423d803a24aa11dc01d1279082600e892c840f007449a41ff803a24e2011c015004507c600e891a83db007448141e5803a245a0efc01d1291075e00e894283a700744a341bf802a07fa0d7c01d1249066e00e8928832b00744934193803a24720c7c01d12fd060e00e895082ff00744a6416f803a25a20a8c01d12b1051e00e896a8207007449d40f1803a24fa069c01d12d9032600e8930817f007448240ad803a248a055c01d120d028e00e8912812300744c64083803a254a039c01d12ad01c600e890e80df00744a2406d803a253a02dc01d1305016600e895a80a700744ba4039803a24da017c01d12a9005600a801d803a00bca92802f00a6007488c817f007219549ed832f18121f542e2912b00da040c01ac3f710ea0c02017c03503da007401781f11952016c9a68817053e1a2c4204035806a0074654817f1cd200e402c883f06a63364692816e80b300d400e805b19ca01c4039806328b232a40bf8e6900720b4c16c806f07ca170c0518263115a0a7c02c81a5042a520c1e385d3012202bc056835505123c7c04180ab017e451c37286c123f203247a18661154503264658aa4817f00740558355065a00bc672807300c632a435b80bf16ce2d445ac8a93035e19042bc8c9f03ae1b0c36387290e360ef41e18364817f0074654866112422d52055c1f101562d945b48921163102ae0f880ab1e862f2a055c1f111962f3a041c1f1010602ac8838af51e862af2055c02f0156451c24a86ed01ae1d34573834115d102b601a801d05b200e4037817f1cd2339403883e528b2028c45685c300e6016410a9483078e04cc04840ab9d7e2ad2048d459003a325c43a8ad280b300d416c801d00b201bc1f280a30072098c14f831b0b8a0b5c017805b19ca32a40f88075192e405c1f684110156095c767809126b102ae00e8309022200bc04187f91ab622cc4868caf03061a9c29f8de50af226042ac8d36814700e402d8d4c80eb166c43b406f806a0b5c16c803900b2007402d8ce500e636f40bf82bd051246042cd806f20422e8443b878f202e0fb40418f1d00ea02ec3018e271d6a3a6443186a48123232c86b8603179901d678e8dd91c4e2434367406f803a33940398329269e02aa02dc2990039016600e8ce500e632a401c81f10b760a7c2de85b702de0b5c1198bc6806b014c00e817f007200bc0f894591b7a02443dc88ff00e601bc02c803500b6325c15e828908220a64a0a826718c238e4465819480b7007405f82ef006243d43b282ab08fe502a01ac01d02fe024403994591b7a1ee4017803902de00d425085bb09da13cc0a3805b09464c04413405991fe)) (q (ReplayFast.packedGroup 6 0x1a2436086d30cfa1c1c3b88243152202cc10b83e31a7a079c5a48821168209b45fc8b3284db01b45a4882100ba162c5d884df0a8e023418b83192576146403382f08167009c13382ce804f0c2c0368b4702f609b40138b4120aa19f43a5806d168e09b40bd939322ce11745a48b4b0822197483885df2299009e5a3806d11822d24136817b272618143a4874b028a019c03286870cfa03a4044802700da2d1c1368887111602cc428805e8617290c0368b4702f62ccc1c2805d1696190c3118cb50e962d0433e808d00d22a440498b33168e200c5a442d580d21812136ca6d1182121a104c3e717ad063ea7682df1d9105b629981f48147018404a80bd07ce028a04acab3031e082404a8abd04da26b40b68abb08421c6419683812792068c50a416d82da0f9c136818f0412025455e838105a905b604a8abd1562063c104826d135a05b41858ab100ba0822185cabf0c821f8c50a42b185d22ed2136c209012a2af40c7838100d609b42fe8aba84db5494559418f812a2af4104826d07122aec55a8ab3219e2ae40c78ab117f22adc8f787b3135a26a455f426d956a09b415883e723de0b5696891e0856312042448abb04da025455e853315661dd489e9215156e2ae417480d727261d2439791c884db2ac404a8abd04da137c50a426d84122ac404a8abd00ba2afc320826d0e0e1dc49228a8704df4854174831684db08245588095157a017455f86410e961cc439e922b15762acc32a90cf22762ae447a89ad071a03744398ab682031a0434691bd028a53ca04ac09504120404558809306f62acc55a85272a42022c8e084e900360a8419b839082032acc8e0808b05424b041f384f50616052c50189fb0f29025655d80951562024c104837f07122ad44608abc812b10dc04940558846429c3a3877921161d1436b87510712190c15285fb246603d48cd85d70f2601542fc8557020210ec04a866c824302ac4e7838506fe0e244e289c911822742076c00f0c9a4d4a04ac067130d017614f829b018e017404a80b91a41028e0638d2080bb025402e80ed053e04846148a050146273c0e5c64902a744a40a288b082430a7c0304095824203b4184829f054e015c02687d9012904861f1808b05360174090829f018e018405c8d1c82430e1c2c58ba311962b5a02ec309053e054c090805d00ae022c03041538536126c007864d22e61732090c49b0612003c326804d01160f8ca90890129861efc01a405d85360a7c15387d9001e126c05b8537053e017413380c71a1a11f48f391fb048a343c69381c1080903b622c8309070a4cf46e08095276a015a04ac057053e013410b864d012a292c3cf91b10f521a2403486b3152641440d281c509be079c5b2409586ee0e1c0908b6480af0a7c9c585ef0516015c04a89c5015627041c280ed13a23b8c4c8874b0ee219f43a4870509be3e3404483190c2e12a401591a904dd03b602b829f012a271405583850fc20a2c4e087dd27160134007864d0bde126c0f389a500d2264404686770cfa1b0436b874b08c61174308841103aa1dec30581cb034a06a42ef89cd1ab6409c65781fb20c9025602b829f001e4cf486b841119da0ac405185da80af0a7c9c5804d139e085c15a86e90d0e1f94076404d8536013414f800f0c9a015c4dc8153012a104430585df08362baa0a9c3990242083a04ac29b00ae0a5c007864d012a2bac2278c52812b0a6c02b8a2105162ab414b8abb03fe013414f89b9091a4e2c2ec809522be054c51f887e82a72aec0ff8adf02a6482444284df0c9212c45cf866b282d054e3268121893641da04ac1ff0e7a1d0433e86ef08c244bc54581e715e1015e026829b052e123414f938b0516003c2f7853b00ae53b420890d7086e2aa422e80f50e8e422c0a9811e80af4e2c2e985df099a105c07b90d7109a0824424843715521174090826f0e8a1d1c3a5805500ae1b5c39b908b0cfa09b41fa811f011a415404a850305aa019c8eb453ba4f6446c05f44cd8072446c55c448d853e003c3268c55135e2b2420884170c16177c563404d85360a5c0264237871e459418a41538fca4cf4968404d85160a7c0c380c7091a13342088601244a08dc29d84f51182079c6308601202e0f94007864d0bde113c0878d5b116632bc0208d2b009a054c72a404d86120d3418d8d37009a34d229dc1f50a660ef2266c29f018e0f94007864d0c160b7c89994c30fde07d43a983bc891b0a7c06383e5001e1934629844f091a10447528a230c164cf489987e515d64b0c573448d899a435c5758aad13722b9c2ec9266846f003ca7688d1082208da15ccaa715d6462c57342b18a7219c2007c3fb052e17fc32e857f0b0a1234007860920c5003e2d482b90cba19342ff853b0fae003c2c38c6f056207d22c3c64d0bfe14ec3eb800f0b520ae4330865d0c1216ac47183550786161c74f453b8b520ae432e8329050e3e9429d84808b5319742bf85850b5217a475842b9857222a415c865d0afe161432685ff11c231bc333832b14b5199e4708a5b03ea01fc2829031000e326482845878cba161c14f93a5065e4b443e287e48c5f18bc01746618b0e4b8232ec57f0b0a3d6c3d1867081e34c2c07842298e7208a22f6cc6710bd11e62b5847882bf23040af4481812607d2129c48104a500d618480348923514c039433b85ce) (q (ReplayFast.packedGroup 6 0x11140274009803e149c460826703f613a42d785c509de07842008009002200649268464809f007c2a685bb0a4e08c42d788e30c7a0aac2e285691295007e00f84f5010e034c0378147003e013c14c803d04660a6c049820907ee355c0308b9d08462e62043c1e7037200f4692808681a7007c01e804f046632e2037c14703de013c14c803d046208cc0f3829b0506085c0374087a98600f402781e7038901be80b82a700da01841518cdf0dda19fc037806b00fa021c06b81290a7a2e9408c863080df066c03780d301ae49aa0a3c01f09ea104400f8309007a013c11881ef202e08cc11381e705360a0c14c8217065a14dc03680610546337c37686e50dce1a5c38d86c10dae1de40d581b1035223140a38b9d164601a403e8e07232a37f40e48e1883632a3454f85d7232a224463586450d7906a61968537194a469484881a503520ba41628d5b064a32bc157835111f906ae38d8a37141a297c9358ca50362424200fc03d009e0984102803d009e08cc00f863509d2093a00fc1e7036e00f41028659009e08c480b82170a6e3b5446e824f1faa002400882e1003e06ac528424f807a152c27785be8313525c6ad403d807a024a027c04f0229029e3298eb8809f07bc13386530b36238c1a387f103de194c133859b11c60d1c00c8343049e013c3de818920ea10745e88fcb0541013e0f7865304ce166c4718347002200241a1824f0a961494049804f0b7a40c45dd8dd7040a0c0c63187ab079d013e292854b0c5a07bc32982670b36238c1a3804f00320044004921d0686093c2e380a704ba11f4128879518c63f3c4be4251920210a402640a784ce166c2e388e3014e0d94205905727960a249a082c1235e0b82127c1e7206a093c32988e2849f079c0dcc3470022456c4069540836f06e430981b6840307bc036406780ce02320fdc26709de281c9f08f5a83c3497482941ab9ab606ac45941c58ca6098466741ab89fe143463d8d32831f431c2cd83fb0b9505b665991550e2d057e007818e825b0cec1d04081825a0202068c0d118ed04566c4803d99f2364c69884ab1abe04546c78029007a345408c81590d4e406429f8d9507f6364201ec03d1b06057c1728d8c82bf34c4014803d1b06364c6af84ff1b2214fc26190b912ee1d8c313821729021d6c0e882ef269e42fc6c58d8504d20b2425e8cb70aa207ec97a8d74822b00f46c1811502be361c1a6800d1b19057e01e8d83022a12dc0d58d7502be345467c8d931a620864414415f90fa045608a803d1b0600c40af8217207a1daa0afcd3119f200f46c18d9310522ca46c3411599f234546ca803d1b06364c69890b51052361c15790b6807b00f46c940b38456031a01ec2d319f2360c0158d5f09fe00f46ca83fb1b22235c6c4403d99f2357c0248d83005615c48fb8d31007a039427281d103ea09f43fa876b22f231ec22983871b1100f66c18cf9007a14dc05983fb0042132c6ca808f076e34546af80e503a207d48ad828f13c9039698f90a30eb61d8c2bc8e6a8167364429f8d88807b33e46c18d311abe00ac25486a718f6044410b80bd0079028e0518d8903de11ca051c28f014602cc0ae90a4816706140518f7703de09f434f92e71d0e110445f40a383de061432d80a3229e0a3c059824f01ca057c0ab937104e24c1c13b848303b63ee428880070229057e0c281ef051e02cc12780e504a2028c8a7865b02ce38cc04781d90c5a11fc288841d00160456171861881cb11042659371011e059a059c1e3091e01e414a828f0146453c0598d9715821ab403040b383c6196c3878cc28147061432d828f20ba03942d280a304e615ac46a887b24b5028e82e80e50b4a18f4719936104e22efa03cc295051e031a036c06d004e47bc03c406d80c201e4036815f168201ac0598b4301ae05cc013816d1042021c5a481e715220aa40e286830d0a19b48458113022a0bc414180a2838b02cc5a1806d02e645620b6c06d01662d0c06b867b0d0e02e43e0415f80f223040b6802700f219541f3904d029e0dcc174802700da02cc5a180790caa0f9c826814d23de0184a72841101ae05cc05180b901d21a0c342872b21161644178820115f501e60368a4302e602cc5a18b3303d22d0402e807916922ec4a708a9100fe14cc0af914f03c1057e03680b316862ccc0f48b4102e601e45a48a4300ba2ec4a709215152101e6599806d00ba009c32a80b3168607a45a095210a4e13bc274815f1f6a1d6403080790b1e164c31e840111c60c4457d82e7119e002400c905114aa130203cc06d00ba2d2c0598b4303d22d0406b817300f21a34077c0b901d101e601380b32a42057c19684e909de149c32a8b430e6a1d041e583c922960ba41c68b45072e01e41688400816701b4077806102d609b459982fb0b16290c5a4802701664f7c1748bb5168201745d894e1152201fc2998b4b09be07840d2830b237a05040e287c90d690c2e26f91dd0cf50bee136806d166602cc2d280270cb24f7c1f182e905f62d04834950f189a01ac1bd826118be46f433b87152312107217dc3e301ca1d949ef86590a4e548417d87bd0aca0aac283801a85e301840b590e7162509b6059802707c203bc030816b01ca169405c80a3194e49941308b1303ee33ac9e88b4a81df271c01340b394862bec1e0802700da05cc06a80ef0d06) (ReplayFast.packedGroup 6 0x379c6858225095600a43538f6a80df006c1ab8d7f0bea35f2021c4110af20c7a01fc00b004614e42d687c70622010c00d85c509ca024c20684ef181e13a417385ad0b72405c01f8361119e085c27c80ca808713bc329804303ce4a643db404389d213bc3e382e70b5a0c442e285390086233c0f3848e808716b432987d10011002e32980090aca0aac00580430b5a1f42021c00b0ca615941558009008601bc27240438ca615941558009008601be2d787d08087194c0f3818e8017194c2b284ef09d20024a6f800b025900fe11c8125041d004e27784e90046194c966836b0026166431e82e70f9e543c1b584e910ae17b493e40238ca6149c83b84e909de04543d382e70046010c01f81150046194c83b85c50b5e13a4293806f07b64272037c653001241dc2e283fb069a40bc4a5403f822a008c329800920ee13a427785270f4e0b9c54085c506ce16bc1fd8cc706e6094c31b834d02ba0aac467825d04ce1594118894a8047194c004907709d213bc29381150f4e0b9c54083670b5e006c1a98359066e233c01183730c6e057412e816504cd008e2938653001241dc1a983370556159408a8a8106ce13a427787a705ce233c1ac85c50b5e006c1eb872120a2008c01f80e304ce0304869403f8036493401f84e68047414c52a401b8012196404591c10046149c83b83fb09d2006c19b82ed05560e4431e856703de01bc67780a104720a82037c0090cb2008c293907709d2006c19b82ab0aca21cc1fd84d923821714a91904d069a053c83d924d209e0b1a021c4e329bd008e00480930132196403783e329861efc01180110a9e148c40a91c1209e405c0098007207e120c864907f020e0d5423385250086353c0948119042e11dc8c883af19ea37946ae84851a8904a66d48d3b1b9e12146a94119801202640378023002219642a78523102a004c1f18007207e120c86481072322530c3df91c1209e024c08c847723f6349c68c8cf11362346a08cc00923821eac67a83af2941010e03780090046004404c86590a9e148c40a801307c6001c81f84832192041c1aa846718ea46446d891c1209e1494a6187bf20fe05540ab8043034a358c10a8f7b04c619642a7851520fe11f400480932382025423b832f1f0e4eda083c009298619641a68a35273e464a04cc0230022001c03780090cb216b4a6f835311c62052011c06f07c6002404c80230b72171405085ad04720e7c80b8217238207bc15384ef09d2024c045865909a21ebc2e982e7119e079c27c88e30f6e0d5420880cb0a1e041c2a08118820f14dc8c7864521720aec37387790bf234ec1d78476819714dc3668d93217234ec1d78d14813301bc01181ef0012470404584d10541008e037865920fe1edc01180cb013216f408340998012470404c41078012470406387ab011634a423580d3a2de3432065c023001219642a785230a4a41fc3db806f1d8a0f8c04991c1011614dc10b81f91de6224c9a58b030462089c80b80cb1ab622cc63d8caf01a1032e287899314ba191406540d18a6e1fe44598d451a5e417c27f80490ec6343469a81ad1a55008e32c907f0f6e31d40378ec506ba365c37f80d3232236c40118045842e002429b8231202e42e463d847509fa22cc2e88c81069a3d82011c659001201bc762907f0f6e034c0f78c751b2e46446d8835d0dfe12aca6183e301264704045853704ce031c80b82a104d24f64083839f0046528402282c901a2073c45940d18316143c2a0819f24de191406886a881a700246cb86ff06ba31d403783e30016009401882dd01a636c40f780090cb2153c7ad852318ea530c29b8129042e42e463d84751166089c2e8856f1dfa3202094c0092382022c13391c30012135c2b7814d073a109c8c940d38b7a0c3a037c06f000e04a2037c0d3012605b4037836b29be26220b6cdd723224b5a094c0d30cb204a4a6188f1284d04a60048d0301a6548c213865900de152c1fd88471e16372ca6f40d38012548c213909b01264704045811901a601bc0049523084e426c8e0808b02522cfc59b8147938a26a459c41298012548c21391c1011604a44f089d90c8a3e62094d3ed0bba2e1c5c6860d24cd0466287899314ba1cfc52b40d380121964826814b213647040458537298631d42a792d72086149429181f90fd61eac15088d913f62e046ad9017116649e4729406f80121964826814d2a46109c7408873259a5374003801129be2052027ca1316e10026100800900de01840c092c1009e548432c854f297a464c29283e305fe00d445a8b6c801307bc036806f00c2013c00480d329860a7c08c8ad50d162eba08cd0d7082205b2069c06f05320182037c1ef00da337c374868709e1013e037854d0a9600f427484ef0b5e1e9c2e2827918b6013a037c0930a9a152c01e800900de028406984e909ea16bc2a2909d07f20f6a069c06f24e2002406982050dea055c0498545099201bc050803d0a9a152c2dd83a50aca4344277835e81a7034c03780a10a9a152c01e85bb074a159427590d10bce1ebc1ea832281a701bc050854d0a9600f42dd8ccd074901be27a926100dd021e1e6947e80df00f42dd801f8b8a128a004c115003e149caa081ef003e00240f38a590cb223042938a810f4e13a42e284ef0eb2013e23482e70885002600f81e714b2153400482990536))))) (q (q (q (ReplayFast.packedGroup 6 0xa1e0e8803c82df045415e816f043a2cfc324878703fa1ba43438c0d161202ec1308acc850b0a1410e816f071205ec9c986050e92051434380e9017202ec4f0829115990a160b7821d07124cf459f427780a23f4402c4271817610c2136c151084a062a134c2090c82120489e837114920cb446d4259a27a00f212bc209133a0e240f6425380c202f45604007800e147a0efc00703bd094600385e2849f001c2fb41b5800e06d2120c0070c1d0076003801c843b001c2364215800e169a108c007048106f600381bc841f001c2ac4209800e095a102c0070a11080600393a483f7001c29a41f9800e14420fac007178d07be00384fa83cf001c26a41cf800e29ba0e4c0071761071600384ce8377001c91f41b9800e12520dbc007090d06c6003847a835b001c1cc41ab800e47b20d4c00708a9067e003844a8337001c1f4418f800e3c020c5c00707a1061e003844082db001c7544165800e0f0a0adc0070779055600383a682a3001c1084143800e0e8a096c007066504a6003886e8233001c143410f800e436a086c00709ed042e00389ba820f001c5574105800e2a52081c00715c103c60038b5281c7001c0a840d3800e040a068c00713a1032e0038b008183001c57840a9800e2d92053c007163102860038b488133001c5b04093800e2bd2048c00716b5020600389fc80df001c5044057800e2b5a028c00716d101160038aec807b001c0fa4023800e114400380908037001c2ba400b86b649fa004c007155e08f41c48aac800f008c004800700a2530c00d800f29da104432780ed001600f4295857b22ba07bc145810f25fe0a6c045809311824b440698a4b02b60792011c0510012001c00d81ef0c9e00f414d852b04ce530c076915d18ea0f9435f800b25fe003c045947f05a653b4208857b0516043c66f90d70dd21f9439480d3077229d41c78a7a803707bc08a80230cb2001c028854f0afa4e6c00d8a0280470024003802306b20d4c028800b11821f2c21f818707fe087419240238016001c00482d700a20c0402b894123960144004800700460d3400587cb0a4a0b6416b810b00ae250463a8867202e0c6c12c94c30126230465081c507da356c657804480af002400387cb0046002c16b83010b02209465040238012001c16b8051298631d400588c106aa008c32987cb0602160447188250ac2100c3ca40238046001c00482d90016230412c81870931008e004800705ae014400589410602472c004800700a2250463a90170ca6219c18d800b030e0b5c180855106aa32e4a61809311822b7405481430f2a02641f68d5b0046127c022c04501a1010e173840b069a0ff2005c11503de0144021800b0466006e00394c30b7a015c194400b80de0144004800729860a64053852900860b6408888c10a6e002c04080a11ab61fe400d88b281430144004800729860a64053804311ce0c6c16b8f5b0aa24f9c294851504ce47042538093118206941228099060e025415a86ed0e9a4e840ff8f871515026629b8e3f1cde38dc22682c5097a481c47e406f80a2002400394c30532029c312804311ce0c6c29482672382024c46084a100de09143db928f1c7e39bc71b8bff089901be00388c10012470404982990942239c02894c3014e4f9c292862504ce31d402182d705b214dc03a806f082225f412e828507522dfc715840507a501be003809311821274301863a80af029c133882503763072028c4f5000d010e00384f50012001c1ac842f06a6230432987cb146a00445dd4029a5365222011cd5b195e405c29b87f91ab622cc63d8bdd0d4d001e0f78006803732bc353400b804a020480b4007800e002caa04019892e0792005c0230036002c2068092802735148b88de48017002c10b801b000e0df429285230ca6224c1a5804d004618b429481c501260d5c1bb81f91ab632bc3fc85370462405c4598c7b0d4e0e548558d2b034e03c2005c0230c5a001c329800b0026006413482890f2a006c049840d0a6e00a43fc8d5b116613fc85f875b0ec6426401fd26d1a8100a6294862d1d4e045200cc0230036024c1bb820f00260d5c32282b70dce1de4005862d00120a84014835900324c6c177878f112e11f200cc013000e008c00d8093081a0ddc1ab82a10012002c32282b70dce1de4014835506b2044437286d70c66194c1498a350022006459887f92912356c45982672426405c4be8bed28120972014c1110046006c1bb8645081a14a431680070ca6002429b8411026604c421790171d860a4c3fc8d5b116617543c586a68027008c00d809306ee083c3168633000e00240078ce100ae03b436a8292801714a429185250c5a001c0118009029605540ab805100160a7c4f8828b09c203b41338ca31eda533c9a2400b8046148c004801b00160a840868c852019002e0ab8155001204140958768800f152c00d803f000e363400584e909de36343d382e715021a8c004400b87f6001c274803f002613bc3d38a8105ce008c00d800920020d4c1ac94230fe211e440d4007807e363400384e909de1e9c1738a8107f6002c11882991296006c21f40078ca6079c01487b7000e537a014c0230036024c1bb803f1b1a2a041ab8645041e0adc37486d109d213bc3d382e70526281c1fd80090a6e168c08884a72302010c1aa8d25119e135c4be80af00de) (ReplayFast.packedGroup 6 0x5c5448833004a44a2026d45f0e75010e003808b0476003404a93ed017e05d4069864119ee081c3cc80c8805300a405888548053429c3a3908b02f6015405a90e6800f010c04a8079000e0014892802880870134021829503c6268a03cc0430052107c051829700f1028e014841f0086001c04a80a30f8a02fa051c029000e025414f87c5047501361438297050e00a4026841f008601e614a89bc809b074401e8043009a0a5405f404d800e00a4002817b204a429a021c04300521084003811b009a00a42108171000e0014a8e8747211604440c2823c809b00a4210827d0052001c00291250129010e026804303c602540148171000e0014210951d0ea21bbc8b48095264e08ea021c29700850136003802908421abc0d74043812a43ac01440078052001c04a8043053e0a2c08590ef020d010e0498029000e3d0c04a4007805209f414b8295000d00e61c783c4806f0cd48a2844f085a4a8c0848a4d252900d6007844e805303040028dc70182001408a8a21006a12040e881a305a600a41848cff130a1ae41644035818207fc00281e315162c3c1318aa680532b240608a2109be07fc0028009012a00f432481792252005c419802580c614542034009857a0452002c035071200a40cf81ad02b600141b8819115162b9c154851d004a0134579864100122a9c01b80eb0072124c2048043071a0ba42dc84f309720db2021caa715ce0bd42498409071a0ba41b7832502ae0b5c0214039806a0e2401481ad02b600140c8837115160aa428e8025009a2bcc3208009006e2b9c55385930e5e1d5c2eb8c07155900de5738aa70b262bac15c85d50e6500260148005004a0024131803702b605548cf9488806f06b43fd819e804b00a40d6815b000a234c17a8371001200941318e7315ca003c0b184b322b60d12012c03500520e240ad800506e22a2c28e81ad03222b9c553859301b605540d38bd8800b0024014815b033e00d41c48381070e0ce419a80790e761cf43a0872f0d8a00140128035070e0e041c480290012067c0ad8339066a01e43a0873b0e5e1cf43628005035a53aca588a8b02aa29945534025857239cc1fd8ae4800b2bac42c885d02b606b41f282b915ce098c06b82eb02e60e3c30d803905d24854545877b08760694978803701f603e43488703004a001203cc029006a0e240ad819f066a2bac19681ad00f201341f28af315ce321c9164079806a0e24014800902b6067c19a8aeb065a0acc0d680a3190e00a401a838902b6067c19a8aeb065a06b400482b301462bcc2ea807907dd028e0af87df0822457a004c0a30dda03f43718029001206c401a8389012a056c0d6819f065a0cd4575899508362bcc1f8804d00f103f601a8389005200243f280a30dd21a1c04a817902b606b40c890c515cd028e0148009036244bc04a4009805200d41c4809502f2056c0d6819f070206f41b88a8b053e2bcc1aa8411085e2bac2ea800900f2028c1f793c10efa4832004c19f06aa10bc57581ad0822056c1b88a8b07ca2b9c06b828900121dfc07e816a837b00a401a8389012a06b40de83e51f7a2b9a0dec029035a00d41c4815b033e0cd4575829f15e61754643832d012a01e41f780a38e821bbc3c34079871a0e3c1c58ae6807352445734029806a00340148094806b00d403c823b0116003c326804d02be067c0ad81ff089e10e432380390362028c1038bdb019e4f12051c08b03fe43743a487450e5e1cdc06e4079806a01e401c80a30caa0f9c4fb80c883232f6c0ae9134814707fc20f80a3032209f411e419183fe107c0518295036205c472f87472116061619790e68147435c04a407980f207fc0ad84190baa00d41a087450e6e028c09782071d821dfc0d8827f047904be1f28bdb07160bcc0ae838d07be0dba051c07903fe0d043a886ef228e025203cc035001a47bc04a873f017d00d610a81ad0116195400680c9047644ec04a90cf017e1cfc01c402980f20e0404580a300522b64567806117f24c9c56886e901ae1a1c10192f6805300a405194e5082201e4324808b006a26f457780b901ee393a01ac02900f200d2051c079070e022c56089af02de00a439f8ac680f30e1c8f7861e806b0e041c380350e7e26cc4d78bf91f7a26d201ad3ed136d00a6867842729ca5352006cb97213601e401485b9001a0af40974029857a061432d82cf0ee60034045807903c607e4147827d0052109c778861880530af413d400da13601e43b98411057a061432d82cf01160a5414781e304fa0034213834d1de206f401484b703ea2f24595919f0b3e5224187820a805309ac2e488cd0fda52242ca836d0a020b14148400d857a09f40c2865b03c60a3c16787730146003446f8305006a0834014862882d710ec3a04169a0a2006a051c26303220f9c051408b81160a6c0b49119018e418c1498d2082d305ac233818502d24464030829b001e53944cf94ed1c9a12fc2f0805d163616cc560416b87ce0a6c88c816b0b8a0bda0b5c29b2232031c030816b0ca211bc149842907c601841298fbb043a2b045b78b6d04e20bf403682811635094e16d83050736528410e825316de2db41c785e485bb02f411142d1865a29e2164cd99137e45e41b142c7a42a1202162c209041e0e1c1bc8192855f0dc401e42ab99ea17d46d642938866080a148c639248d)) (q (ReplayFast.packedGroup 6 0x41545da867b05d21a1c7e6915916b1004612786570409001e008806d22a2001a008c06d084e006403c801d09be001c169803d002219546e28dd706f20e1c23383e30c5e060c2bb8dce8023025401e8011003a001c16980a30076508a04ac3fb00da109c0038011012900760368011003a54944e2401d811600440b78425002201e40368111011605bc32080070172007421380b116722cdc2ea80f7012a15c460c409587c60b4c25186352376061c868401d9a46031c10b91791a7d001e00380790022006432a809500da068c234834d007a0dc400e8379070e060a05ac03d04a206d459381bf1461025604a800700f2004400c80b51b4252f426f8d170302500205ac095000e0fec25140958022001c04a81870caa11a40368427205e43441fd8972812b00440038079003202540a5814d0302068c03683ad016a368429f8da2816b00c40629431185641ca04ad4bd000f01e4008806d012a02d40bf8173011605bc20c8425167227148678b35104219dc38a83e3000e397205ac011012a022c0b7806d07c62cdc058803d1a0a377c6c78d3f03a216f46f08d6d0af2428a058c08b02de109c21a8146812b006404a81a28147171408a409580da025403c8379070e060c867802f0baa54941f180ab24ce020a050c51b2065025600c8079011601641c381a280f3028404a80790132109c04580511baa109462d80d0812b004403c8099219e03c410e83e301c607a40484079811601442ea865500f2024493380d12276028203cc6550022087404580510832038c1f18dd5007a21cca5e8c5b1b820534068837b1d0202e40788d210a660fe2008c0110116014403c80990baa038c036817307ce5494a5e80d1029a03dc933809117f221cc2b680f1071a01aca2a87410d322ee40f980cb24ca001203cc06d084e539202bd14b065a0aba008c06d0022433c5fc805700f2020c01785d501ae54945f88549015501e603c801117f201b48678173014619541f3952529ca27342088095017200a42b886850e4e0efc16983b081470044036838f219e2fe432a83e729ca02547eb8ffd1fbe14fc1fd8ffa80f3015c0088bf900da433c3208b570caa0f9ca9294e5297a272c0a78079012b00f429983711e160d344b94085807a07442c1407ba23a0e0a03cc571078e00142c085890a0900461f3807900ae01b40088b4d29a627244ea89a9169d0046008807900da534c02b83810156020c21289d5005e175407b8ec1054e1d0405c90e2802300640d182d300f20c8c036801903460b4c24090d50f2e004403d852d102901e603689d529a6015c32094e5297a1664439856d08220a9c0a683dd071a0ba403c85d5012a028c1c089c901ee51544058741000a1a64932811d15fa02145dc40a3815603dca2a87410d32210a04ac01929ca068c16982cf06560fec0d182d32602322a03cc02f169e0e045da405780da022c02c81730caa0f9ca9294bd13ee274c0a68b6300ae2d7406b926700520e3c30a906a80af022c02c8bf91f922d5413b82b08053035c0774019948600a4a928a4b00ae293c1a0874b0cfa08240f2802900f20b54505841f003228cc2eb864102e64154522913d06e20cb4238407983ca08241c48079149500a600c8a3300ae293c2eb880510120794104899101ea00a45258095070e0e045208a4517f2433c4218a47046e292204ac1e5003228cc02b8a4f132203d405c88430d261a54343867d012705cc45e80e8805303d4320838908463104014405783ca0824045864d14960a7c3238389132201b401a84d31491006600c828b149d006600c80570126290c52585eb03ca08248c3866305a22912049c20903ca015c525838902e626448cb874b0cfa01b413488211489015e02b80190caa0f9c4fb8a4280af0a244c882090c82015c52581e5041229041c38019050600148d881e500d629148678a4280af079452092390506001405b80928033015c52580190146015c144820903ca292c1c486470e021d1439b87490e5e29242098991087e037404a8fe8814708240f2805714960e2452486470e021d1c845829b051a00146388990812b0f94523405780ae024e144899080f30794104838723de290202bca490116293c2ea82090c8207940b980f7101601561418004803329040f2805d0032293a022c2f3058d010e301818a806f44f40364025a7da062a00bc239024a0012003c32d000d003621691eb006d001e631842b0aa500160038005001a0252002c0570dda19fc0218055000a05e48f9800700ae009400b94e5082219541f389f70086015400286ed0dc619fc372804502f20a8c0458079137a26dc049866d229201a4035832d13460dc44d9409382f2490a03cc0570dd21a1c021817901dd015e02a864929a2010a02ac007008a042c04593ed0125011600391ef002f015c003952500860114002864929a21bb433f91bd0282015400b8349131d015e00b8a1880ab005c003808b144901161048017802e009602b80050396010a00bc017008a085401282150086192426f82cb1585011600b80070caa433c89d83ad008a001426f928b1a390116003808b0089005e00386550116005c867913b00aa0116049810b0e7e011202ac04302f20acc0028649019a120200bc2b3042a07ec00b80258086001c04580931ce2040a00bc04302f2221432487872662) (q (ReplayFast.packedGroup 6 0xac093801d03ba08a2015c001094e0ad43748687019e4bda00ec52f024d0046063801105a600c460782e505de484c23f809d0136229c0c0829502ce00f403f808f003252241628002803301d41334011800a044487f800d022a1714008821d0a4212b40578295053e07e4000816f03a2451c37486d1003a088c0fb813d003235ca00ec521003a34142fa8d08803b00646b885f51ad9006602481cd187613fc6d140119b3e5434463934717aa17d40ac88c2801b16f408a4007a7c207aa000c01d000e000414f938b003200440dc81b702420034015838901320a6c002920b26f61a4a015c0e3005e191c14d90dd21da001200cc00700020a7c9c5801d0032038c055939305360a2c3a3800503ae422c44f4019800e000414f938b003a00640158039082e11743a3908b006d00e630280d080570074000829f003200ac0a083eb000e4e2c145803901a2270432380450bb252e41968bb28073000400e829f0032001c9c5841708ba1d1c8458007053e4e2c01bc29b24160012015c06b01e22724323829b02c202f400240198002007400c802b0c0a0262015c00f0c9a00aa00cc001003a0514007864d003200ae227806c803302643239182800300ac00c801d0252001c000938b006e305c22f874b0cfa011c01c89d2808f000401b8007003a04a49c58c1708be1d2c33e80190056011c01c89cc808f00ac00c801d0252001c000938b006e305c22f874b0cfa011c026832d009632d44e4404d8baa2ecc0a091bc80974e2c22f902506e22692023c01d0252001c000938b006e305c22f802b00321d2c33e803988ae0232015c01d0252001c000938b006e305c22f87472116016401780ab01ee210a00cc01d0252001c000938b006e305c22f87450e6e06e409080190712016402b802e8033001c0dc800102420074094938b006e305c22f87450e6e014402b8098800300dc00e8007000200640dc802b0712014404c818f082a1d243a287290e6e04bc048810f088e0eec02a80a680570d6c09480e300b200bc25285d50056065428e84a708be1d143608737025e020c317844707de442c3be814103a900ae01785d506e24854a75832d05d2020c31788a107de04e402640198002044401b801d0252001c00c802b00b200bc252845b0e8a1cdc0368039065a4f240d1404586e2120201cc5d50612452409b8046805700dc0258b6300560074771800113f201745aa82c7008a0ba401c8b5c80bb3b8c3a5867d00d646f2025c01900560074771874b0ee2012c0008309022217f403281a3187633fa015c0010612044401b801d0252006407180510132063c0bd805c800300dc00e89f900e6001c0088111006e0074094801908b61d243a587050e5e19f40008099005e225444c84df02f61f8c033808928de181460283190c361464032802b233a017c33780d90cbd000600e8177000e004403981110002001c0088cfe80030074094845b0e9619f43a287370e921c1400080e300a2175482a808d01e2018c0a0806917660fcc082832d0a660dd4174831318860eac1984001803a04a422d874b0ee21d1439b801909be3e34a37851b00f2095412480590002012c337904117f64b141c9907c80f3137ca3785170a36116c3a587710c2e1d243828605063205040328bb3233a1c2c9504073800e00440888037003a04a400c817f02e60a1475e8b3900bb1754023404b89ba142c2a14047834633fc19f8c3b008e012c5d94037803a04a402e8cb5007a01cc01b80f080e7007402e8ee30c0a1d240a28e0080bb017402c80ab007a0074003806d085e44f40dc841f1b850176036801d00e6016472f874b0ee2038c00382cd003200f489e81b90306146c44d817d01c6136c02c850b03a2397c3a486d104aa01740eb8283180e00140fb857905b901763c9853100ba0eca039c007003a01cc0dc8259036d01ce00e8129196a001c16684630e9601b433e808d00d201cc5aa913d152d01ce00e8481025201b465a913d01e2108c357405d8ae61e1200ec007003a01e400c80a91676137c03982cd00ba2d9c32087e316a253845498b3b002253ec03983170e121a04346807b8172024a03cc007003a0b34054807300f606e45a8806b014601e45b3864d001e0a6c0af828b000a2c5c15280f509221a3c38a866d00da425c067844f05d23f245af82fd16b101e604a8005000e007403d81b900e62d4403582cd237a19e48458425017201e2051c2cd00e60f945ac91bd22f600a204ac115042e001c039807b16a201ac0dc801d059a02a405b91bd04ce2ed433d82e90d0e3f3407380d716b101ee00e8111000e0254002811504ce01ec5b3806d0542028ca588b5901ae0e0c342908b0e4e07cc5af836922720e3420883ba8147001c03d8b67012a0454002801d022216f4063860280f70254003811504ce007400282cd05162c5c03d83e516b20bf401e803716bd01eea58815f16b2124406b807a812b001c00e82cd00e6006405c809515fe035407386830d821b4c1218fc71525025614d8b67012a29dc5ac40958172109416680290d0a422c03cd0e705062c5a00ec0070152273c14f8b670c8201cc0b98019003a004459d87e329c22d4454984df02021c24137401d800e273c14c8005022a099c00e803d00fe41441258245024e11f42de8d211a7a08646bd401d80e605cc05481b916a2) (ReplayFast.packedGroup 6 0x360068563003e00d2006c02d003e001400682bd216a0a54388402d803e00b42b18035801a003c5e4402d805a007c0068003007a00dc1338245006a00c404f844900ed00d6016801f04ce09140068003008600b400f8267048a00140068003043e00d201bc00d005a007c002861d0052000c01b821f0087004c0044037800600d68b78008805b007c002800d034242d200fc22702290036006822b003e460400f82bd007a003404f862104560044123824520a200d41448127045e4bd40f081dd09161e9c84a8327005900d6059800c805b3b7432a80090232471a00fc00d045600446c6400d805a007c1169181005a007c2dd800d048a00be6aa8008805b3634006c00d003d009e27f80bd0399007e08a801f094600b408a8027044e001401491fb005e4922016c115044e001400f84a3005a0c32017c01303820edc687402da30a51fa013c027022900a615e8028804f089c0138004805309443dd88d0804f345c10f8da4804333ec6d1931f1ac100660078896802f087c091400b9cce002c0e0886a80173cdc0e08f508013002400080190caa008400b800b23de44ec104872d14a1002e0058a67002e549400c4017805a00f401080190002002c1048027002e00a43968992805308240ba912d0dd61dc437686e30dd21cbc37286550c920a8c1f394e513ee10444cd85d50f36463406f80290702265c1b88bf9065a46fc4cc4029841202842a389970c362fe41758998802f002c0008019004200b4013820902ea44b401e8655002e0c241f394e513ee00a40178371069a36649248f12805f1cfc104882d14d500a61048175225a1ba4343838100521cfc535402982ea0dc45fc832d132a00a453940178016000400c8021005a009c1048175225a00bc1c3820f219e005c52b402f8dda19fc374868700f5009e1048175225a1bb433f86e90d0e26840138a5d070e01ea013c20902ea44b437686970caa0f9c01394e4805b002c5338209000205d489686e90d0e00f4010802d03360e1c90a8a5105e6298410190c4805b018400081750042082489686ed0cfe02340a08348804f27dc208833d14fd008600c80212a4a07c2010c001001602b49f681ec803300040058209004200641c48f4301590066010812d00162a0c104800102ea44b437387790dda1b8c374868700320abc104832d066a29ec2ea921b08320fd41f7813f0cc9008610480010c92054c20740198002002c0a18a6318fe4492005c08b00160a5c000829f21f9002e14d8297053e001400082090c92022c14e912d0dda1d34005864b04ae1c02005c64d011600d4000899d0daa29ea003c2410079000e00582ad057a002c00082d3000e068c1048649063a120490a81d10b5e13b425a84d90006451c7d78cff0dca1bac36b87710a8e145428d85170f4e09e40c98a71069e0b9c0bc8a3914d6458400b81cc800f0af4005831d064200f490a8001003216ec0108267000e00b40bc82b50dda1a5c01b8027005d00de045829f02be08440a881cf082243a2017c2a118b6062a003c5c1001612d41a787a7164e001a016c00b063a00841338fcd000a00f490a8001003216ec013802d01160a7c16f816502a203b436a864b11962f12016c8cb00b5009e3018004804300bc016800b063a0c8400c82610536085c01e921500020a0c0108299006e4ab42088041004e109c1a682f908ee02e434e806e80830a9c01cc0010822191415d86e90d0e00e48ac807101020e044f740398c8a0aec3748687054602e41a486db218a050409f807d03a500de0c582c102a2059c079834880430534a5e84a70316191415b86e90dda1a1c3a6869705320082017c00b063a0c8401e921500020a6c7e4814d050652f40c5829904da19147a1821102a21b6c0ef402d80160c740ae802f1f9200b2017c01900160c8418e803d03ba053c90a85bb096a001427685af297a09e4021402d80160c8418e803d029e4854000829905060a6c1538cdf0dd21bb4343874d0d2e52f4010c21102a2062c13690c5068243a45964019846200c415e803d0032031c0ec8021024d005e99386ed0dc61a5c21285d5063e39b41d7831480170fec00b800b205e34f46908ddb043e021200bc00b096a0fec017400b8b8a16e40058e1d037616e401b902f0b8a005c14187f5001612d41098dd2801700dc10b902f202e06ec2e285b9002e0a0c3fa8039051e07dc26c8045001634541d78f59095e416c35486730d421d6c0168c7b2146495492b92770be217cc154851d1c0e48cc089811700d21b7c36e86d902921b143b88789019e1dec922858f04b608fc57c400b808a498401b8217205e405c0dd85c50b72005c14187f5007212bc82d86a12082011c6f48deb1bea010427f85550bea06346fc8df1069a319c0058df2808f0ebc70b4045a05e349c2e285b9205e06ec01b801705061fd41d78dd0807316e425a8cf3042634ea01bc4b5021a171481785b9002e122c262803704e61f1a01bc4c710020f62017c2bd02da1672015c119086a079a013c1ab00a5004687f80c700220d6401580af053e0a5401381c903f900ae063801106b21dcc03680af030211bc31f81fc80230044182831b181e11fc87f802b018e484c1aa81810e421e82015d0ff00220c6c607847f060a00c41aa8721057e1f32008c0c7022a004405781f903c60f9c13385c30b62)))) (q (q (ReplayFast.packedGroup 5 0x6746914017801200d415e803d03a2085c25b8267001e16dc2d580170222002c00dc4b70abe2c9a005c197001a356c3fc8ccb0015005e15e803d001a0a8405a93d9215a06fa003c2bd007a074400b4003822a006c0e281d1000e0c2410b9179046208cc00184ad10621a843ad80208007006c1189017046607140e8800904c2085c00380030b42416c350875b003e408c01383e70651009e003801b038a098400481d1000608c480b82170466168482d86a10eb6007c811921503b6076414c826500020a6c1849179004b068c01281ee803f22cc6ad931f0ff1006e0028007057a006c0e8801f0b7616bc2e084f309da005c8c080270a2607640ed8b27024e09e41a782a0804f4604013801f001a001c2d785c502d22fcc12e80e10f2d007e0138007003e16f41954039857a0b0413a4037916630d46ad8dab0ff1007e002801f0069009e004800705b20b5c0018005032e0af400d81d1004600d400785b70b1a157412888b31ab61fe4013916e804700348c092ff0fe2166c12f801c803f00441954017801a005c71b844d1a52086c0728dec802722cc6ad87f901ca004a003c115000e006600185bb0b8a025c2e285bb000a00343154007803607440118007042e08c411990170b42416c350875b0032010410b801b03a240746ec8d0304c2408c85188b300110066003829b050608cc14c82170046006c0e882bd00320984004801f204606243fc401f85a6010c90a8635054e00240b792ad0072068a00cc2170036074413080091bb2509c8119498800f006c01180070076006415e8001008a08748a386e70ef21bb4371800d06b20d4c208832d003e04c4099842f230200dc0529052803f007c0b7821d0c920a8460385b522d2011ca5e8635029615c409d8794808f27748a58b88808b006c003803b0046375c00cd18120a60bbc00c8036803f003c7c440078046006c15e8045203a001c000821d228e1bb438d86e3000a00341ac9215008e00ac099801e800f0014045800f053e193401a8ce11dba1e342cb80070f220022023c2a1180e05bc10e8353242a0cb42da8e5d13ae452c5bc40458036010c01194d30caa0af400683ad255a52f401b9181069a053425b85ab016a12ea021c2d3242a002408c81a28047006c0218217053208c411982830536405c2d0905b0d421d6c0118045010e00ea022c1d1008a2f54463931f118501160e88041a2f20082011c23300360af416980230076098431a8009000e068a011c21704660af400d81d10002485474a8023023218d402093ed035101061ae80410555010e00885bd006f001401ac00d08f900b6221808b0879007e006855b1a39) (ReplayFast.packedGroup 4 0x1410b82bd0002337c37486d102be002c0578221044a07dc2b88e8d0f2a47d4061400b800a085c15e815f007a076412891810b36092c00385b729ca00e2002c2bd000a0022003c0031a8a34341da8d3e800b000c01e81d100020014118823319be1ba43588007034a356c3fc88b309fe4c7c3ad876305860b4c01f81a2800f070c001c11500320af401e81d1000e00141189017046600242d0905b0d421d6c00f800300420984811823480070af401e800903a2001c0028231202e08cc2d0905b0d421d6c00f81db03b20a6414d800305a6002c1828261001a068c7e381e6801b0b4c00083e71f8e0092005c007057a0212003c217001a0af401e80070022002c2dd82670b5e17040098133003a48c4125800e80274bfc003400f8006003482881651e65002e10b800700220af401e81d10012065c0cc800d0016003c13385ab25fe00741258dd7006d003e10b800700220af4000800904ce3dbc74684490b36129c76582b50dda1a5c05782bd007a0744001800d0026092c00e82a10f2a018460380f30dc2047a005c217000e0af401e80310045001e00585bb000d002e00b800f0222002401a82bd0b7a085c1338033007a0744001800b03b206cc12580ff025604d46eb832b009e0002007c035001e085c15e8003001a0a8460385cf005a)) (q (ReplayFast.packedGroup 3 0x34f2005c005042e031c00282170016000c0048d411a1a137c100400b8006001c00282170f56392472580030f56087429f8e40800f0af40028217000e0044005400d842e00442de802908f9001e003832a801702ec0064007805e002c0028217007a099c0ec859b048a092c00e812b000e16dc00d400b857a002a006c0031a19002e00685bd000a085c0058001001205a48d78cdf238e1ba49bd8150801b00bc005c0050016003415e821704a200f413381d9049a092c2bd86070b8609d2006c00526120af4128800b000a085c967800d002a0caa006c47d0009002e15e8005042e002c0088267048a16f423e400b8006) (q (ReplayFast.packedGroup 1 0x2400084d902ea0ad437486b10006071a002c003001e16f400282170022002c00382890026390c0068ff302d200aa009c21700221e3c23e400f8006) (ReplayFast.packedGroup 0 0x8a8005057a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31763 : (runProg 6 (evenMask 217) (s31763,get4 s31763 0) p31763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h44 h68 h76 h84 h86 h88 h94 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31763 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4204 u84 84),Z7839,(R u1 Z4 1)⟩,⟨Z1262,Z5184,Z1262,Z1262⟩,⟨Z2338,(R (R (R Z5982 u4 4) u28 28) u68 68),Z2338,Z2338⟩,⟨(R u94 Z3213 94),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z349,Z4502,Z349,Z349⟩,⟨(R u94 Z1530 94),(R Z5307 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2526 113),(R (R Z6330 u44 44) u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z7115 u28 28),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z646 79),Z4726,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,Z5605,Z1813,Z1813⟩,⟨(R u49 Z2718 49),(R (R (R Z6725 u4 4) u68 68) u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3649,(R Z7251 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z788 79),Z4889,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2040,Z5774,Z2040,Z2040⟩,⟨(R u124 Z2995 124),(R (R Z6817 u4 4) u68 68),(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨Z3868,(R (R Z7616 u104 104) u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4240 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5231 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u42 Z2361 42),(R (R Z6014 u4 4) u68 68),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3248 127),(R (R Z7016 u70 70) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4542,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1549 94),Z5484,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2543 49),(R (R Z6474 u28 28) u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R Z7154 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z695 u30 30),(R Z4781 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨(R u63 Z2826 63),(R (R (R Z6743 u4 4) u44 44) u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3694,(R Z7280 u82 82),Z3694,Z3694⟩⟩,⟨⟨Z888,(R Z5072 u84 84),Z888,Z888⟩,⟨(R Z2134 u106 106),(R Z5803 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z6845 u4 4) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3992,(R (R Z7665 u28 28) u118 118),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1364 u28 28),(R Z5258 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2398,(R (R Z6082 u44 44) u70 70),Z2398,Z2398⟩,⟨(R u63 Z3266 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z502,Z4588,Z502,Z502⟩,⟨(R u88 Z1649 88),(R Z5542 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2608 49),Z6555,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3536,(R (R Z7173 u82 82) u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z732 15),Z4837,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z5717 u38 38),Z1912,Z1912⟩,⟨Z2873,(R (R (R Z6761 u4 4) u68 68) u82 82),Z2873,Z2873⟩,⟨Z3741,Z7356,Z3741,Z3741⟩⟩,⟨⟨Z974,Z5127,Z974,Z974⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨(R u124 Z3115 124),(R (R (R (R Z6864 u4 4) u44 44) u68 68) u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩,⟨Z4028,(R (R Z7749 u44 44) u104 104),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4409,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u124 Z1424 124),(R (R Z5279 u38 38) u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2478,Z6168,Z2478,Z2478⟩,⟨Z3320,(R (R Z7070 u28 28) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),Z4646,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1760 u106 106),Z5563,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2668 u60 60),(R Z6676 u44 44),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3596,(R Z7217 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z753 79),Z4862,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,Z5744,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R (R Z6783 u4 4) u68 68) u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3800,(R Z7465 u85 85),Z3800,Z3800⟩⟩,⟨⟨(R Z1181 u85 85),Z5156,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2273,Z5939,Z2273,Z2273⟩,⟨(R u127 Z3154 127),(R (R Z6880 u4 4) u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4147,(R Z7819 u104 104),Z4147,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4211 u84 84),(R Z7843 u44 44),(R u65 Z20 65)⟩,⟨Z1273,Z5191,Z1273,Z1273⟩,⟨Z2343,(R (R Z5995 u4 4) u68 68),Z2343,Z2343⟩,⟨(R u94 Z3222 94),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4518 u38 38),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5423,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2530 113),(R Z6432 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,Z7131,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z657 79),Z4758,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R (R (R Z6729 u4 4) u68 68) u70 70) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3660,(R Z7262 u82 82),Z3660,Z3660⟩⟩,⟨⟨Z811,Z4898,Z811,Z811⟩,⟨Z2050,Z5779,Z2050,Z2050⟩,⟨(R u124 Z3006 124),(R (R (R (R Z6822 u4 4) u28 28) u68 68) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩,⟨Z3880,(R Z7632 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4251 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1317,(R Z5237 u84 84),Z1317,Z1317⟩,⟨Z2377,(R (R Z6019 u4 4) u68 68),Z2377,Z2377⟩,⟨(R u127 Z3252 127),(R Z7024 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4554 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5521,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6480 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7159,Z3495,Z3495⟩⟩,⟨⟨Z704,(R Z4804 u38 38),Z704,Z704⟩,⟨(R (R Z1869 u68 68) u104 104),Z5683,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6747 u4 4) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3710,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3710,Z3710⟩⟩,⟨⟨Z924,(R Z5093 u38 38),Z924,Z924⟩,⟨(R u42 Z2143 42),(R Z5808 u38 38),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u124 Z3100 124),(R (R Z6850 u4 4) u68 68),(R u124 Z3100 124),(R u124 Z3100 124)⟩,⟨Z4000,(R (R Z7670 u28 28) u104 104),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4377,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1371,(R Z5263 u84 84),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6122 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7050 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4598 u38 38),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6566,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,(R Z7182 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z741 15),Z4845,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,(R Z5722 u38 38),Z1922,Z1922⟩,⟨(R Z2885 u24 24),(R (R Z6766 u4 4) u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3760,(R Z7379 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z1037,Z5140,Z1037,Z1037⟩,⟨(R Z2212 u44 44),Z5856,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3119 124),(R (R (R Z6868 u4 4) u68 68) u104 104),(R u124 Z3119 124),(R u124 Z3119 124)⟩,⟨Z4036,Z7755,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4418,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1447,(R Z5286 u84 84),Z1447,Z1447⟩,⟨(R Z2501 u104 104),(R Z6194 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3325,(R Z7081 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u44 44),Z4680,(R (R u12 (R Z587 u4 4) 12) u44 44),(R (R u12 (R Z587 u4 4) 12) u44 44)⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u124 Z2678 124),(R Z6688 u44 44),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3616,(R (R Z7222 u44 44) u82 82),Z3616,Z3616⟩⟩,⟨⟨Z758,Z4867,Z758,Z758⟩,⟨Z2016,Z5751,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R (R (R Z6787 u4 4) u68 68) u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3814,(R (R Z7479 u44 44) u85 85),Z3814,Z3814⟩⟩,⟨⟨(R u88 Z1217 88),(R Z5161 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z5956 u4 4) u68 68) u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R Z6885 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4160,(R (R Z7823 u44 44) u104 104),Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4218 u38 38) u84 84),(R (R Z7848 u44 44) u118 118),(R u65 Z24 65)⟩,⟨Z1285,(R Z5222 u84 84),Z1285,Z1285⟩,⟨Z2348,(R (R Z6000 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R (R Z6964 u70 70) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z4524,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u94 Z1538 94),(R Z5455 u38 38),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2534 113),(R Z6455 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z7136,Z3452,Z3452⟩⟩,⟨⟨Z671,Z4764,Z671,Z671⟩,⟨Z1830,Z5653,Z1830,Z1830⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z6733 u4 4) u68 68) u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,(R (R Z7272 u82 82) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5062 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2087 42),Z5785,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3036 63),(R (R (R Z6826 u4 4) u28 28) u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3885,(R Z7648 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1326 94),(R Z5244 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2384,(R (R (R Z6024 u4 4) u68 68) u118 118),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R (R Z7030 u44 44) u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z460 12),Z4560,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5532,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6492 u28 28),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,(R Z7163 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R u94 Z713 94),(R Z4817 u38 38),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1894 u38 38),Z5702,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R (R (R (R Z6752 u4 4) u28 28) u68 68) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3721,(R (R Z7290 u82 82) u118 118),Z3721,Z3721⟩⟩,⟨⟨Z941,(R Z5106 u38 38),Z941,Z941⟩,⟨(R u42 Z2153 42),(R Z5815 u38 38),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u124 Z3107 124),(R (R (R Z6854 u4 4) u68 68) u118 118),(R u124 Z3107 124),(R u124 Z3107 124)⟩,⟨Z4007,(R Z7677 u28 28),Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4384,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1382,(R (R Z5268 u38 38) u84 84),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z7055,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4618 u38 38),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5553 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6629 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,(R Z7187 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z745 79),Z4851,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5728,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2912,(R (R (R Z6772 u4 4) u68 68) u104 104),Z2912,Z2912⟩,⟨Z3764,(R Z7420 u85 85),Z3764,Z3764⟩⟩,⟨⟨Z1129,Z5145,Z1129,Z1129⟩,⟨Z2223,Z5863,Z2223,Z2223⟩,⟨(R u124 Z3123 124),(R (R (R Z6872 u4 4) u68 68) u118 118),(R u124 Z3123 124),(R u124 Z3123 124)⟩,⟨(R Z4122 u84 84),(R Z7762 u44 44),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4438,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1479 94),(R Z5291 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2505 u104 104),(R (R Z6216 u44 44) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R Z7100 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),Z4696,(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44)⟩,⟨Z1791,Z5581,Z1791,Z1791⟩,⟨Z2685,(R (R (R Z6713 u4 4) u68 68) u70 70),Z2685,Z2685⟩,⟨Z3620,(R (R Z7229 u28 28) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),(R Z4872 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R Z5757 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R (R (R (R Z6791 u4 4) u68 68) u85 85) u118 118),Z2965,Z2965⟩,⟨Z3829,(R Z7568 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5167,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2317,(R (R (R Z5962 u4 4) u68 68) u82 82),Z2317,Z2317⟩,⟨Z3182,(R Z6892 u70 70),Z3182,Z3182⟩,⟨Z4176,(R (R Z7828 u104 104) u118 118),Z4176,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4232 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1296,(R (R Z5226 u38 38) u84 84),Z1296,Z1296⟩,⟨(R u42 Z2354 42),(R (R Z6007 u4 4) u68 68),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3239 63),(R (R Z6978 u28 28) u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4535,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5464 u38 38),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2539 113),(R (R Z6466 u28 28) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,(R Z7147 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z4774 u84 84),Z689,Z689⟩,⟨(R (R Z1844 u4 4) u44 44),Z5660,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u63 Z2811 63),(R (R Z6739 u4 4) u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3684,Z3684⟩⟩,⟨⟨Z879,(R Z5067 u84 84),Z879,Z879⟩,⟨Z2128,(R Z5792 u38 38),Z2128,Z2128⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z6841 u4 4) u68 68) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨Z3980,(R (R Z7653 u28 28) u104 104),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4334 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1338 u82 82),(R Z5250 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2394,(R Z6032 u70 70),Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R Z7040 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4576,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5537,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6546,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3517,Z7169,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),Z4822,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1901,Z5712,Z1901,Z1901⟩,⟨Z2860,(R (R (R (R Z6757 u4 4) u68 68) u82 82) u104 104),Z2860,Z2860⟩,⟨Z3735,Z7328,Z3735,Z3735⟩⟩,⟨⟨(R Z965 u84 84),Z5111,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u42 Z2158 42) u44 44),Z5827,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u124 Z3111 124),(R (R Z6860 u4 4) u68 68),(R u124 Z3111 124),(R u124 Z3111 124)⟩,⟨(R Z4014 u38 38),(R (R Z7683 u28 28) u118 118),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4405,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1390,(R Z5273 u84 84),Z1390,Z1390⟩,⟨Z2454,(R Z6152 u44 44),Z2454,Z2454⟩,⟨(R u127 Z3298 127),Z7064,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4634,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1751,(R Z5558 u38 38),Z1751,Z1751⟩,⟨Z2647,Z6660,Z2647,Z2647⟩,⟨Z3591,(R (R (R Z7197 u44 44) u82 82) u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),Z4856,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5739,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2926 49),(R (R Z6776 u4 4) u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3774,(R (R Z7428 u28 28) u85 85),Z3774,Z3774⟩⟩,⟨⟨(R u88 Z1161 88),Z5151,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2237,Z5883,Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R (R (R (R Z6876 u4 4) u44 44) u68 68) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4136,(R Z7768 u118 118),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4470,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1499 u85 85),(R Z5302 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2519 49),Z6283,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3393,(R Z7108 u28 28),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z631 15),Z4710,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1799,Z5598,Z1799,Z1799⟩,⟨Z2700,(R (R (R (R Z6719 u4 4) u28 28) u68 68) u70 70),Z2700,Z2700⟩,⟨Z3639,(R (R (R Z7233 u28 28) u44 44) u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z766 15),Z4878,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2036,Z5763,Z2036,Z2036⟩,⟨(R u42 Z2984 42),(R (R Z6812 u4 4) u68 68),(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3847,Z7596,Z3847,Z3847⟩⟩,⟨⟨Z1236,Z5178,Z1236,Z1236⟩,⟨Z2327,(R (R Z5967 u4 4) u68 68),Z2327,Z2327⟩,⟨(R Z3200 u30 30),(R Z6897 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩,⟨(R Z4194 u84 84),(R Z7833 u44 44),(R Z4194 u84 84),(R Z4194 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4206 u84 84),(R Z7840 u118 118),(R u1 Z8 1)⟩,⟨Z1264,Z5186,Z1264,Z1264⟩,⟨Z2339,(R (R (R Z5984 u4 4) u28 28) u68 68),Z2339,Z2339⟩,⟨Z3215,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z353,Z4514,Z353,Z353⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5309 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2527 113),(R Z6404 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R (R Z7116 u28 28) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z647 79),(R Z4751 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1814,Z5611,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R (R (R (R Z6726 u4 4) u44 44) u68 68) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R Z7254 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z793 79),Z4893,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2047,Z5775,Z2047,Z2047⟩,⟨Z2998,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2998,Z2998⟩,⟨Z3874,(R Z7617 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4242 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5232 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2364,(R (R Z6015 u4 4) u68 68),Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R (R (R Z7017 u44 44) u70 70) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4544,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5487,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6475 u28 28) u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R (R Z7156 u104 104) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R Z696 u30 30),(R Z4783 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5672 u38 38),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6744 u4 4) u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R Z7282 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R Z889 u22 22),Z5088,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2135,(R Z5804 u38 38),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R (R Z6846 u4 4) u68 68) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3994,(R (R Z7667 u28 28) u104 104),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4360,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1366 u28 28),(R (R Z5259 u38 38) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2399 u106 106),(R (R Z6084 u44 44) u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3267 63),(R Z7047 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4590 u38 38),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5543,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R Z7175 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z734 15),Z4838,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1918,(R Z5719 u38 38),Z1918,Z1918⟩,⟨(R Z2882 u24 24),(R (R (R (R Z6762 u4 4) u68 68) u82 82) u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3756,Z7361,Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z991 u4 4) u24 24) u28 28),Z5128,(R (R (R Z991 u4 4) u24 24) u28 28),(R (R (R Z991 u4 4) u24 24) u28 28)⟩,⟨Z2203,Z5836,Z2203,Z2203⟩,⟨(R u124 Z3116 124),(R (R (R Z6865 u4 4) u68 68) u104 104),(R u124 Z3116 124),(R u124 Z3116 124)⟩,⟨Z4030,(R (R Z7752 u104 104) u118 118),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z300,Z4410,Z300,Z300⟩,⟨(R u124 Z1427 124),(R (R Z5281 u38 38) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2479 u44 44),(R Z6184 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3321,(R Z7074 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1761,Z5565,Z1761,Z1761⟩,⟨(R Z2669 u60 60),(R Z6678 u44 44),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3613,(R Z7218 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),Z4863,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,Z5746,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R (R (R Z6784 u4 4) u68 68) u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3810,(R (R (R Z7469 u44 44) u85 85) u104 104),Z3810,Z3810⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5157 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u124 Z2274 124),Z5943,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3162 127),(R (R (R Z6881 u4 4) u68 68) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4152,(R Z7820 u104 104),Z4152,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4212 u84 84),(R (R Z7844 u44 44) u118 118),(R u65 Z21 65)⟩,⟨Z1274,(R Z5211 u84 84),Z1274,Z1274⟩,⟨Z2344,(R (R Z5996 u4 4) u68 68),Z2344,Z2344⟩,⟨(R Z3224 u118 118),(R Z6919 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4519 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5427,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2531 113),Z6439,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R Z7132 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z659 79),(R Z4759 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1819,(R Z5621 u38 38),Z1819,Z1819⟩,⟨Z2764,(R (R (R Z6730 u4 4) u68 68) u70 70),Z2764,Z2764⟩,⟨Z3661,(R Z7264 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4900,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2051 u38 38),Z5780,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3009,(R (R (R Z6823 u4 4) u28 28) u68 68),Z3009,Z3009⟩,⟨Z3881,(R Z7643 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4252 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1320 94),(R Z5239 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2378,(R (R Z6020 u4 4) u68 68),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z7026 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4555 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5522,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6482 u28 28),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,Z7160,Z3496,Z3496⟩⟩,⟨⟨(R u94 Z707 94),Z4814,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5684,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z6748 u4 4) u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R (R Z7286 u44 44) u82 82),Z3716,Z3716⟩⟩,⟨⟨Z934,Z5099,Z934,Z934⟩,⟨(R u42 Z2144 42),(R Z5810 u38 38),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 Z3101 124),(R (R (R Z6851 u4 4) u44 44) u68 68),(R u124 Z3101 124),(R u124 Z3101 124)⟩,⟨Z4002,(R (R (R Z7671 u28 28) u104 104) u118 118),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4378,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1375,(R Z5264 u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6123 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4606 u38 38),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6568,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R Z7184 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),Z4848,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R Z5724 u38 38),Z1923,Z1923⟩,⟨(R u88 Z2892 88),(R (R (R Z6767 u4 4) u28 28) u68 68),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3761,Z7387,Z3761,Z3761⟩⟩,⟨⟨Z1038,Z5142,Z1038,Z1038⟩,⟨(R Z2214 u44 44),Z5857,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3120 124),(R (R (R Z6869 u4 4) u44 44) u68 68),(R u124 Z3120 124),(R u124 Z3120 124)⟩,⟨Z4038,Z7756,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1468 u30 30),(R Z5287 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2502 u104 104),(R Z6196 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3326,(R Z7095 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4682,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨Z1770,Z5577,Z1770,Z1770⟩,⟨Z2679,Z6691,Z2679,Z2679⟩,⟨Z3617,(R Z7224 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4868 u38 38),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2022,(R Z5753 u38 38),Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R (R (R (R Z6788 u4 4) u44 44) u68 68) u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3816,(R (R Z7482 u44 44) u85 85),Z3816,Z3816⟩⟩,⟨⟨(R u88 Z1218 88),(R Z5162 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,(R (R Z5958 u4 4) u68 68),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R (R Z6886 u70 70) u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4166,(R (R Z7824 u44 44) u104 104),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4222 u84 84),(R Z7852 u118 118),(R u65 Z25 65)⟩,⟨Z1286,(R Z5223 u84 84),Z1286,Z1286⟩,⟨(R u42 Z2349 42),(R (R (R Z6002 u4 4) u68 68) u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3235 63),(R (R Z6972 u28 28) u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z406,Z4530,Z406,Z406⟩,⟨(R u94 Z1539 94),Z5460,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2536 113),(R Z6456 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R Z7140 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z676,Z4765,Z676,Z676⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5654 u38 38),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6735 u4 4) u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3670,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5063 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2089 42),Z5787,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3037 63),(R (R (R (R Z6827 u4 4) u28 28) u68 68) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3886,(R Z7649 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z4322,(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨(R u94 Z1327 94),(R Z5247 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2388,(R (R Z6026 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u127 Z3257 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4568,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1606,(R Z5533 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3512,(R Z7164 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u94 Z716 94),Z4818,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1896 u38 38),(R Z5708 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R (R (R Z6754 u4 4) u68 68) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3722,(R Z7291 u82 82),Z3722,Z3722⟩⟩,⟨⟨Z960,Z5107,Z960,Z960⟩,⟨(R u42 Z2154 42),Z5823,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u124 Z3108 124),(R (R Z6855 u4 4) u68 68),(R u124 Z3108 124),(R u124 Z3108 124)⟩,⟨Z4008,(R (R Z7678 u28 28) u44 44),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4390,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1387,(R Z5269 u84 84),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7058,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4626,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1712,(R Z5554 u38 38),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6640 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R (R Z7189 u82 82) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z746 79),Z4853,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5729,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2914 49),(R (R Z6773 u4 4) u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3765,(R Z7422 u85 85),Z3765,Z3765⟩⟩,⟨⟨Z1142,Z5147,Z1142,Z1142⟩,⟨Z2224,Z5865,Z2224,Z2224⟩,⟨Z3124,(R (R Z6873 u4 4) u68 68),Z3124,Z3124⟩,⟨(R Z4123 u84 84),Z7765,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4456,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1480 94),(R Z5298 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2510 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7102 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4698,Z618,Z618⟩,⟨Z1796,Z5583,Z1796,Z1796⟩,⟨(R u124 Z2687 124),(R (R (R (R Z6714 u4 4) u68 68) u70 70) u82 82),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3632,(R (R Z7230 u28 28) u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4873 u38 38),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2028 u104 104),(R Z5758 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u42 Z2971 42),(R (R (R Z6792 u4 4) u68 68) u85 85),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3830,(R Z7569 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u88 Z1228 88),Z5168,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2318,(R (R (R Z5963 u4 4) u68 68) u82 82),Z2318,Z2318⟩,⟨Z3188,(R Z6893 u70 70),Z3188,Z3188⟩,⟨Z4178,(R Z7829 u104 104),Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4234 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1297,(R Z5227 u84 84),Z1297,Z1297⟩,⟨(R u42 Z2355 42),(R (R Z6008 u4 4) u68 68),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3241 63),(R (R Z6979 u28 28) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5469,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2540 113),(R (R Z6468 u28 28) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7151,Z3460,Z3460⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4775 u38 38) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1846,(R Z5663 u38 38),Z1846,Z1846⟩,⟨(R u63 Z2814 63),(R (R Z6740 u4 4) u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R (R Z7277 u82 82) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R Z885 u22 22),(R Z5068 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2130 u106 106),(R Z5793 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6842 u4 4) u68 68),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨(R Z3982 u84 84),(R Z7657 u28 28),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4346,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R Z5253 u84 84),Z1341,Z1341⟩,⟨(R Z2395 u106 106),(R (R Z6056 u28 28) u70 70),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3261 127),(R (R Z7041 u28 28) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4578,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5538,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨Z3522,(R Z7170 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z728 15),Z4823,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,Z5713,Z1905,Z1905⟩,⟨Z2862,(R (R (R Z6758 u4 4) u68 68) u82 82),Z2862,Z2862⟩,⟨Z3737,(R Z7330 u118 118),Z3737,Z3737⟩⟩,⟨⟨(R Z966 u84 84),Z5112,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u42 Z2159 42) u44 44),Z5828,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u124 Z3112 124),(R (R (R Z6861 u4 4) u68 68) u118 118),(R u124 Z3112 124),(R u124 Z3112 124)⟩,⟨(R Z4016 u38 38),(R Z7684 u28 28),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4406,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1392,(R Z5274 u84 84),Z1392,Z1392⟩,⟨(R Z2475 u44 44),Z6155,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3300 127),(R Z7066 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4636,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1754,Z5560,Z1754,Z1754⟩,⟨Z2654,Z6663,Z2654,Z2654⟩,⟨Z3593,(R (R Z7199 u82 82) u85 85),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z750 79),Z4858,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R (R Z6777 u4 4) u68 68) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3794,(R (R Z7430 u28 28) u85 85),Z3794,Z3794⟩⟩,⟨⟨(R u88 Z1162 88),Z5152,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2238,(R Z5907 u28 28),Z2238,Z2238⟩,⟨(R u127 Z3151 127),(R (R (R Z6877 u4 4) u44 44) u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4138,(R Z7797 u104 104),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4476,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1527 94),(R Z5303 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2520 49),(R Z6287 u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3394,(R (R Z7111 u28 28) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z633 15),Z4712,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1808,(R Z5599 u38 38),Z1808,Z1808⟩,⟨(R u49 Z2705 49),(R (R (R Z6721 u4 4) u68 68) u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3641,(R (R Z7234 u28 28) u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2037,Z5764,Z2037,Z2037⟩,⟨(R u42 Z2985 42),(R (R (R Z6813 u4 4) u44 44) u68 68),(R u42 Z2985 42),(R u42 Z2985 42)⟩,⟨Z3854,Z7604,Z3854,Z3854⟩⟩,⟨⟨Z1242,Z5179,Z1242,Z1242⟩,⟨Z2328,(R (R Z5968 u4 4) u68 68),Z2328,Z2328⟩,⟨(R Z3201 u30 30),(R (R Z6899 u70 70) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩,⟨(R Z4196 u84 84),(R Z7834 u44 44),(R Z4196 u84 84),(R Z4196 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4209 u84 84),Z7841,(R u1 Z18 1)⟩,⟨Z1265,Z5187,Z1265,Z1265⟩,⟨Z2340,(R (R Z5991 u4 4) u68 68),Z2340,Z2340⟩,⟨(R u94 Z3216 94),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z357,Z4516,Z357,Z357⟩,⟨(R u94 Z1532 94),(R Z5311 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2528 113),Z6410,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,(R Z7117 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z648 79),Z4754,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,Z5613,Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R (R (R Z6727 u4 4) u68 68) u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3654,(R (R Z7255 u82 82) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z794 79),Z4894,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2048,Z5776,Z2048,Z2048⟩,⟨(R u124 Z3002 124),(R (R (R Z6820 u4 4) u28 28) u68 68),(R u124 Z3002 124),(R u124 Z3002 124)⟩,⟨Z3875,(R Z7626 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z35,(R Z4244 u84 84),Z35,Z35⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5234 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u42 Z2367 42),(R (R Z6016 u4 4) u68 68),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3250 127),(R (R Z7018 u70 70) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4550,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5495,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z6476 u28 28) u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R Z7157 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z697 u30 30),Z4799,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5674 u38 38),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6745 u4 4) u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,(R (R Z7283 u44 44) u82 82),Z3701,Z3701⟩⟩,⟨⟨Z917,Z5091,Z917,Z917⟩,⟨(R u42 Z2141 42),(R Z5806 u38 38),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3063 127),(R (R Z6847 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3996,(R (R (R Z7668 u28 28) u44 44) u104 104),Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z194,Z4366,Z194,Z194⟩,⟨Z1369,(R Z5260 u84 84),Z1369,Z1369⟩,⟨(R Z2400 u106 106),(R Z6104 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3268 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4591 u38 38),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5545,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6562 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,(R (R Z7176 u28 28) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),(R Z4840 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1919,(R Z5720 u38 38),Z1919,Z1919⟩,⟨(R Z2883 u24 24),(R (R (R Z6763 u4 4) u68 68) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3758,(R Z7377 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),Z5138,(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨(R Z2210 u44 44),Z5853,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3117 124),(R (R (R Z6866 u4 4) u68 68) u104 104),(R u124 Z3117 124),(R u124 Z3117 124)⟩,⟨Z4032,(R Z7753 u104 104),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4411,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u124 Z1433 124),(R (R Z5282 u38 38) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2492,(R (R Z6186 u28 28) u82 82),Z2492,Z2492⟩,⟨Z3323,(R (R Z7075 u85 85) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z557 79),Z4676,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1762 u106 106),Z5572,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,(R (R Z6682 u44 44) u118 118),Z2670,Z2670⟩,⟨Z3614,(R (R Z7220 u82 82) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),Z4864,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2003,Z5747,Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R (R (R Z6785 u4 4) u68 68) u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3811,(R (R Z7470 u85 85) u104 104),Z3811,Z3811⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5159 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u124 Z2276 124),(R (R (R Z5954 u4 4) u68 68) u70 70),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3163 127),(R (R Z6882 u4 4) u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4154 u38 38),(R (R Z7821 u104 104) u118 118),(R Z4154 u38 38),(R Z4154 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4214 u84 84),(R Z7845 u44 44),(R u65 Z22 65)⟩,⟨Z1282,(R (R Z5213 u38 38) u84 84),Z1282,Z1282⟩,⟨Z2345,(R (R Z5998 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z6931 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4520 u38 38),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u94 Z1536 94),(R Z5445 u38 38),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2532 113),Z6448,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,Z7133,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z660 79),Z4760,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,Z5628,Z1821,Z1821⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6731 u4 4) u68 68) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,(R Z7269 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨(R Z3016 u106 106),(R (R (R (R Z6824 u4 4) u28 28) u44 44) u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3882,(R (R Z7645 u28 28) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4314,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1321 94),(R Z5241 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2382,(R (R (R Z6022 u4 4) u68 68) u118 118),Z2382,Z2382⟩,⟨(R u127 Z3254 127),(R (R Z7027 u44 44) u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,(R Z4556 u38 38),Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5528,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6483 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R Z7161 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u94 Z709 94),Z4815,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R (R (R Z6749 u4 4) u68 68) u82 82) u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,(R Z7287 u82 82),Z3718,Z3718⟩⟩,⟨⟨Z937,Z5104,Z937,Z937⟩,⟨(R u42 Z2145 42),(R Z5811 u38 38),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 Z3105 124),(R (R Z6852 u4 4) u68 68),(R u124 Z3105 124),(R u124 Z3105 124)⟩,⟨Z4005,(R (R Z7672 u28 28) u104 104),Z4005,Z4005⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4379,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1376,(R Z5265 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6124 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7052 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4608 u38 38),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6591,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,(R Z7185 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z743 79),Z4849,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1955,Z5726,Z1955,Z1955⟩,⟨(R u88 Z2903 88),(R (R Z6769 u4 4) u68 68),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3762,(R Z7397 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R Z1046 u22 22),Z5143,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2217,Z5859,Z2217,Z2217⟩,⟨(R u124 Z3121 124),(R (R Z6870 u4 4) u68 68),(R u124 Z3121 124),(R u124 Z3121 124)⟩,⟨Z4040,Z7758,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1470 u30 30),(R Z5288 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2503,(R Z6212 u82 82),Z2503,Z2503⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩,⟨⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),Z4684,(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44)⟩,⟨Z1788,Z5578,Z1788,Z1788⟩,⟨(R u124 Z2681 124),Z6700,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3618,(R (R Z7225 u82 82) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z760 15),(R Z4870 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),(R Z5755 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z6789 u4 4) u68 68) u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3817,(R Z7483 u85 85),Z3817,Z3817⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5164 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2300,(R (R Z5959 u4 4) u68 68),Z2300,Z2300⟩,⟨Z3175,(R Z6888 u70 70),Z3175,Z3175⟩,⟨Z4170,(R (R Z7826 u44 44) u104 104),Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4224 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1287,(R Z5224 u84 84),Z1287,Z1287⟩,⟨Z2351,(R (R (R Z6003 u4 4) u68 68) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R (R (R Z6975 u28 28) u70 70) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4533,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5461,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2537 113),(R Z6459 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,Z7144,Z3455,Z3455⟩⟩,⟨⟨Z680,(R Z4770 u84 84),Z680,Z680⟩,⟨(R (R Z1842 u4 4) u44 44),Z5655,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2806,(R (R (R Z6736 u4 4) u28 28) u68 68),Z2806,Z2806⟩,⟨Z3680,(R (R Z7274 u82 82) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5064 u38 38) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,(R Z5790 u38 38),Z2109,Z2109⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z6828 u4 4) u28 28) u68 68),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨Z3895,(R (R Z7650 u28 28) u118 118),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨Z1330,(R Z5248 u84 84),Z1330,Z1330⟩,⟨Z2389,(R (R Z6027 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u127 Z3258 127),(R Z7037 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u12 Z470 12),Z4572,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5534,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3514,(R (R Z7165 u44 44) u118 118),Z3514,Z3514⟩⟩,⟨⟨(R Z719 u70 70),Z4820,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1899,Z5709,Z1899,Z1899⟩,⟨Z2855,(R (R (R Z6755 u4 4) u68 68) u82 82),Z2855,Z2855⟩,⟨Z3724,(R (R Z7292 u82 82) u118 118),Z3724,Z3724⟩⟩,⟨⟨Z961,Z5109,Z961,Z961⟩,⟨(R u42 Z2155 42),Z5824,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u124 Z3109 124),(R (R (R Z6856 u4 4) u68 68) u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩,⟨Z4010,(R (R Z7681 u28 28) u44 44),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z249,Z4400,Z249,Z249⟩,⟨Z1388,(R Z5271 u84 84),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7062,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4628,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1735 u38 38),(R Z5555 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6656 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),Z4854,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5731,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R (R (R Z6774 u4 4) u44 44) u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3769,(R (R Z7424 u28 28) u85 85),Z3769,Z3769⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5148 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2229,Z5867,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R (R Z6874 u4 4) u44 44) u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4130,(R Z7766 u118 118),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4460,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1483 94),(R Z5299 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2514 49),(R Z6232 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z7104,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),Z4700,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1797,Z5585,Z1797,Z1797⟩,⟨(R u124 Z2690 124),(R (R (R Z6715 u4 4) u68 68) u70 70),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3633,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4875 u38 38),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2029,(R Z5760 u38 38),Z2029,Z2029⟩,⟨(R u42 Z2975 42),(R (R (R Z6806 u4 4) u28 28) u68 68),(R u42 Z2975 42),(R u42 Z2975 42)⟩,⟨Z3831,(R (R Z7571 u28 28) u104 104),Z3831,Z3831⟩⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5169,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2319,(R (R (R Z5964 u4 4) u68 68) u82 82),Z2319,Z2319⟩,⟨Z3194,(R Z6895 u70 70),Z3194,Z3194⟩,⟨Z4180,(R (R Z7830 u104 104) u118 118),Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4236 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1298,(R Z5229 u84 84),Z1298,Z1298⟩,⟨Z2358,(R (R (R Z6011 u4 4) u44 44) u68 68),Z2358,Z2358⟩,⟨(R u63 Z3242 63),(R (R Z6981 u28 28) u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4538,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1545 94),(R Z5477 u38 38),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2541,(R Z6471 u28 28),Z2541,Z2541⟩,⟨Z3465,(R Z7152 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z693,(R Z4776 u84 84),Z693,Z693⟩,⟨Z1847,Z5668,Z1847,Z1847⟩,⟨(R u63 Z2815 63),(R (R (R Z6741 u4 4) u68 68) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R (R Z7278 u44 44) u82 82),Z3688,Z3688⟩⟩,⟨⟨(R Z886 u22 22),(R Z5069 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2131 u106 106),(R Z5795 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R (R (R Z6843 u4 4) u44 44) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3984 u84 84),(R (R Z7660 u28 28) u104 104),(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,(R Z5254 u84 84),Z1356,Z1356⟩,⟨(R Z2396 u106 106),(R Z6062 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3263 127),(R Z7043 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4580,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5539,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z7171,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z730 15),Z4825,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1906,Z5714,Z1906,Z1906⟩,⟨Z2870,(R (R (R (R Z6759 u4 4) u44 44) u68 68) u82 82),Z2870,Z2870⟩,⟨Z3738,Z7331,Z3738,Z3738⟩⟩,⟨⟨(R Z967 u84 84),Z5114,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u42 Z2160 42) u44 44),Z5831,(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨(R u124 Z3113 124),(R (R Z6862 u4 4) u68 68),(R u124 Z3113 124),(R u124 Z3113 124)⟩,⟨Z4018,(R (R Z7687 u28 28) u118 118),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4407,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1393,(R Z5276 u84 84),Z1393,Z1393⟩,⟨(R Z2476 u44 44),Z6159,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3317,Z7067,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),Z4638,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1757,Z5561,Z1757,Z1757⟩,⟨Z2660,Z6672,Z2660,Z2660⟩,⟨Z3594,(R (R Z7201 u82 82) u85 85),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z751 79),(R Z4859 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z5742,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R (R Z6778 u4 4) u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3795,(R (R Z7433 u28 28) u85 85),Z3795,Z3795⟩⟩,⟨⟨(R u88 Z1165 88),Z5153,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2240,Z5915,Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R (R Z6878 u4 4) u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4145,Z7805,Z4145,Z4145⟩⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4482,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5304 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z7112 u28 28),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z634 15),Z4718,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,Z5600,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R (R (R Z6722 u4 4) u68 68) u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R Z7237 u28 28) u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z768 15),Z4880,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2038,Z5765,Z2038,Z2038⟩,⟨(R Z2987 u60 60),(R (R Z6814 u4 4) u68 68),(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3861,Z7611,Z3861,Z3861⟩⟩,⟨⟨Z1259,Z5180,Z1259,Z1259⟩,⟨Z2329,(R (R (R Z5970 u4 4) u68 68) u85 85),Z2329,Z2329⟩,⟨Z3209,(R (R Z6901 u70 70) u82 82),Z3209,Z3209⟩,⟨(R Z4198 u84 84),(R (R Z7835 u44 44) u118 118),(R Z4198 u84 84),(R Z4198 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4210 u84 84),(R Z7842 u118 118),(R u65 Z19 65)⟩,⟨Z1268,Z5189,Z1268,Z1268⟩,⟨Z2342,(R (R Z5992 u4 4) u68 68),Z2342,Z2342⟩,⟨(R u94 Z3219 94),(R (R Z6914 u70 70) u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4517 u38 38),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u94 Z1533 94),Z5420,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2529 113),(R Z6430 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7130 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z656 79),Z4757,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z5614,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R (R Z6728 u4 4) u68 68) u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3656,(R Z7256 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R Z810 u76 76),Z4897,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2049,Z5778,Z2049,Z2049⟩,⟨(R u124 Z3004 124),(R (R (R Z6821 u4 4) u28 28) u68 68),(R u124 Z3004 124),(R u124 Z3004 124)⟩,⟨Z3879,Z7631,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4250 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1315 94),(R Z5236 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2376,(R (R Z6018 u4 4) u68 68),Z2376,Z2376⟩,⟨(R u127 Z3251 127),(R (R Z7022 u44 44) u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4552,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5517,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6479 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R Z7158 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u94 Z703 94),Z4802,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1868 u68 68),(R Z5676 u38 38),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u127 Z2840 127),(R (R (R Z6746 u4 4) u68 68) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3708,(R (R Z7284 u44 44) u82 82),Z3708,Z3708⟩⟩,⟨⟨Z922,Z5092,Z922,Z922⟩,⟨(R u42 Z2142 42),(R Z5807 u38 38),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u124 Z3099 124),(R (R (R Z6849 u4 4) u68 68) u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩,⟨Z3998,(R (R Z7669 u28 28) u104 104),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4370,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1370,(R Z5262 u84 84),Z1370,Z1370⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7049 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4592 u38 38),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6563 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R (R Z7181 u82 82) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z737 15),Z4843,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1920,(R Z5721 u38 38),Z1920,Z1920⟩,⟨(R Z2884 u24 24),(R (R (R Z6764 u4 4) u68 68) u85 85),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3759,(R (R Z7378 u44 44) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R Z5139 u38 38),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨(R Z2211 u44 44),Z5854,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3118 124),(R (R (R (R Z6867 u4 4) u68 68) u104 104) u118 118),(R u124 Z3118 124),(R u124 Z3118 124)⟩,⟨Z4034,(R Z7754 u44 44),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4412,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5284 u38 38) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2493,(R (R Z6188 u28 28) u82 82),Z2493,Z2493⟩,⟨Z3324,(R Z7079 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u28 28),Z4678,(R (R u12 (R Z586 u4 4) 12) u28 28),(R (R u12 (R Z586 u4 4) 12) u28 28)⟩,⟨(R Z1763 u106 106),Z5573,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2671 u60 60),(R Z6686 u44 44),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3615,(R Z7221 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),Z4865,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R (R (R (R Z6786 u4 4) u68 68) u85 85) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3813,(R (R Z7473 u85 85) u104 104),Z3813,Z3813⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5160 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u124 Z2285 124),(R (R (R Z5955 u4 4) u68 68) u70 70),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 Z3164 127),(R (R (R Z6883 u4 4) u68 68) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4158,(R Z7822 u104 104),Z4158,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4216 u84 84),(R (R Z7846 u44 44) u118 118),(R u65 Z23 65)⟩,⟨Z1283,(R Z5214 u84 84),Z1283,Z1283⟩,⟨Z2347,(R (R Z5999 u4 4) u68 68),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R (R (R Z6941 u44 44) u70 70) u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4522,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5454,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2533 113),(R Z6454 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,Z7134,Z3451,Z3451⟩⟩,⟨⟨Z669,Z4762,Z669,Z669⟩,⟨Z1824,Z5639,Z1824,Z1824⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6732 u4 4) u68 68),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,(R Z7271 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5059 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2084 42),Z5783,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3018,(R (R (R Z6825 u4 4) u28 28) u68 68),Z3018,Z3018⟩,⟨Z3883,(R Z7646 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4316,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1324,(R Z5243 u84 84),Z1324,Z1324⟩,⟨Z2383,(R (R (R Z6023 u4 4) u68 68) u118 118),Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5529,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6490 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩,⟨⟨Z710,Z4816,Z710,Z710⟩,⟨(R Z1892 u38 38),Z5698,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),(R (R (R Z6751 u4 4) u68 68) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7289 u82 82),Z3719,Z3719⟩⟩,⟨⟨Z940,Z5105,Z940,Z940⟩,⟨(R u42 Z2146 42),(R Z5813 u38 38),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u124 Z3106 124),(R (R Z6853 u4 4) u68 68),(R u124 Z3106 124),(R u124 Z3106 124)⟩,⟨Z4006,(R Z7674 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4382,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,(R Z5267 u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6130,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7053 u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z512,(R Z4610 u38 38),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5551 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6619,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,(R (R Z7186 u82 82) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z744 79),(R Z4850 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5727,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6770 u4 4) u68 68),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3763,(R (R Z7416 u85 85) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z1048 u22 22),Z5144,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2218,Z5861,Z2218,Z2218⟩,⟨(R u124 Z3122 124),(R (R Z6871 u4 4) u68 68),(R u124 Z3122 124),(R u124 Z3122 124)⟩,⟨Z4046,(R Z7759 u44 44),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4432,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1471 u30 30),(R Z5289 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2504 u104 104),(R (R Z6214 u44 44) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3372,Z7098,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),Z4694,(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44)⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨(R u124 Z2684 124),(R Z6703 u118 118),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3619,(R (R Z7228 u28 28) u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z761 15),(R Z4871 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),(R Z5756 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R (R (R Z6790 u4 4) u68 68) u85 85),Z2961,Z2961⟩,⟨Z3823,(R Z7487 u85 85),Z3823,Z3823⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5166,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2316,(R (R Z5960 u4 4) u68 68),Z2316,Z2316⟩,⟨Z3177,(R (R Z6889 u28 28) u70 70),Z3177,Z3177⟩,⟨Z4174,(R Z7827 u104 104),Z4174,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4230 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1288,(R Z5225 u84 84),Z1288,Z1288⟩,⟨Z2352,(R (R (R Z6004 u4 4) u68 68) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R (R Z6976 u28 28) u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4534,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5463,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2538 113),(R Z6460 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7145 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z682,(R Z4773 u84 84),Z682,Z682⟩,⟨(R (R Z1843 u4 4) u44 44),Z5659,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u63 Z2808 63),(R (R Z6738 u4 4) u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3682,(R (R Z7275 u82 82) u104 104),Z3682,Z3682⟩⟩,⟨⟨Z878,(R Z5065 u84 84),Z878,Z878⟩,⟨Z2121,(R Z5791 u38 38),Z2121,Z2121⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6839 u4 4) u68 68),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,⟨Z3978,(R Z7651 u28 28),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4332,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1333 94),(R (R Z5249 u38 38) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2390,(R (R Z6028 u4 4) u68 68),Z2390,Z2390⟩,⟨(R u127 Z3259 127),(R (R Z7038 u82 82) u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4574,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5536,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6544 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3515,(R Z7166 u44 44),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z726 15),Z4821,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1900,Z5711,Z1900,Z1900⟩,⟨Z2859,(R (R (R Z6756 u4 4) u68 68) u82 82),Z2859,Z2859⟩,⟨Z3733,(R Z7294 u85 85),Z3733,Z3733⟩⟩,⟨⟨(R Z964 u84 84),Z5110,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2156 42),Z5825,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z3110 124),(R (R (R Z6858 u4 4) u44 44) u68 68),(R u124 Z3110 124),(R u124 Z3110 124)⟩,⟨Z4012,(R Z7682 u28 28),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z258,Z4402,Z258,Z258⟩,⟨Z1389,(R Z5272 u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6150 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7063 u44 44),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4630,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1750,(R Z5556 u38 38),Z1750,Z1750⟩,⟨Z2645,Z6659,Z2645,Z2645⟩,⟨Z3589,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),Z4855,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5738,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z6775 u4 4) u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3773,(R (R (R Z7427 u28 28) u85 85) u104 104),Z3773,Z3773⟩⟩,⟨⟨(R Z1154 u24 24),Z5149,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2236,Z5870,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R (R (R Z6875 u4 4) u44 44) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4134,Z7767,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4466,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1492,(R Z5300 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z6256,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z7105 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),Z4706,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1798,Z5587,Z1798,Z1798⟩,⟨(R Z2696 u84 84),(R (R (R Z6718 u4 4) u68 68) u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3635,(R (R Z7232 u28 28) u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4877,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2035,Z5762,Z2035,Z2035⟩,⟨Z2983,(R (R (R Z6811 u4 4) u68 68) u104 104),Z2983,Z2983⟩,⟨Z3832,(R (R Z7573 u28 28) u44 44),Z3832,Z3832⟩⟩,⟨⟨Z1235,Z5171,Z1235,Z1235⟩,⟨Z2326,(R (R Z5966 u4 4) u68 68),Z2326,Z2326⟩,⟨Z3198,(R (R Z6896 u44 44) u70 70),Z3198,Z3198⟩,⟨Z4186,(R (R Z7832 u104 104) u118 118),Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4238 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1308,(R Z5230 u84 84),Z1308,Z1308⟩,⟨(R u42 Z2360 42),(R (R (R Z6012 u4 4) u44 44) u68 68),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3247 63),(R (R Z6994 u70 70) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4540,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5480 u38 38),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6472 u28 28),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R (R Z7153 u44 44) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z694 u30 30),(R Z4780 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1852,Z5669,Z1852,Z1852⟩,⟨(R u63 Z2824 63),(R (R Z6742 u4 4) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3690,(R Z7279 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R Z887 u22 22),(R Z5070 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2133 u106 106),(R Z5802 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z6844 u4 4) u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3990,(R Z7664 u28 28),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4354,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1361,(R Z5255 u84 84),Z1361,Z1361⟩,⟨(R Z2397 u106 106),(R Z6080 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3264,(R Z7044 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z491,Z4586,Z491,Z491⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5541,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2598 49),(R Z6552 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,(R Z7172 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z731 15),Z4834,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z5716,Z1911,Z1911⟩,⟨Z2871,(R (R (R Z6760 u4 4) u68 68) u82 82),Z2871,Z2871⟩,⟨Z3739,(R (R Z7336 u28 28) u104 104),Z3739,Z3739⟩⟩,⟨⟨Z969,(R Z5118 u38 38),Z969,Z969⟩,⟨(R (R u42 Z2162 42) u44 44),Z5832,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u124 Z3114 124),(R (R (R Z6863 u4 4) u68 68) u104 104),(R u124 Z3114 124),(R u124 Z3114 124)⟩,⟨Z4026,(R Z7748 u104 104),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4408,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1421,(R (R Z5277 u38 38) u84 84),Z1421,Z1421⟩,⟨(R Z2477 u44 44),(R Z6163 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,(R Z7069 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),Z4640,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1759 u106 106),Z5562,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2666,(R Z6674 u44 44),Z2666,Z2666⟩,⟨Z3595,(R (R Z7215 u28 28) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z752 79),Z4860,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1981,Z5743,Z1981,Z1981⟩,⟨(R u113 Z2943 113),(R (R (R (R Z6781 u4 4) u28 28) u68 68) u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3799,(R (R Z7461 u85 85) u104 104),Z3799,Z3799⟩⟩,⟨⟨Z1174,Z5154,Z1174,Z1174⟩,⟨Z2241,Z5931,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R (R Z6879 u4 4) u68 68) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4146,(R (R Z7818 u44 44) u104 104),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4500,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1529 94),(R Z5306 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2525 113),(R Z6310 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z7114 u28 28),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z645 79),Z4720,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,Z5604,Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R (R (R (R Z6724 u4 4) u68 68) u70 70) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R (R Z7250 u82 82) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z786 79),Z4882,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2039,Z5767,Z2039,Z2039⟩,⟨(R u124 Z2992 124),(R (R (R Z6816 u4 4) u68 68) u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3866,(R Z7612 u104 104),Z3866,Z3866⟩⟩,⟨⟨Z1261,Z5183,Z1261,Z1261⟩,⟨Z2330,(R (R (R Z5972 u4 4) u68 68) u85 85),Z2330,Z2330⟩,⟨(R u94 Z3210 94),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u94 Z3210 94),(R u94 Z3210 94)⟩,⟨(R Z4202 u84 84),(R Z7836 u44 44),(R Z4202 u84 84),(R Z4202 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31763 ok31763)
