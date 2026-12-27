import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s32725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 1062939679261065252) (lf 57349)) (node (lf 1351717) (lf 963877535526600768) (lf 1351717) (lf 1351717)) (node (lf 7583965263) (lf 7822347334334842257472) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399416036) (lf 1044946171204460618) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885902347) (lf 3473755) (lf 891820483057057840) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 981868287690506264) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248573974) (lf 1004379691844468744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566565) (lf 101164196954120) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946329107) (lf 783709901133471768) (lf 1044942872669454404) (lf 1946329107)) (node (lf 32439015923739) (lf 819750793317302300) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369885) (lf 909808494965243924) (lf 8389369885) (lf 8389369885)) (node (lf 16980599027) (lf 1098955282677366796) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 119857706909740) (lf 6107389979) (lf 6107389979)) (node (lf 1630405) (lf 1008919572671741996) (lf 1630405) (lf 1630405)) (node (lf 15638241445) (lf 122607492284464) (lf 15638241445) (lf 15638241445)) (node (lf 8657969217) (lf 101165002260500) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3359035) (lf 9002893903664964468772) (lf 1335443)) (node (lf 12416508069) (lf 1008919577168183374) (lf 12416508069) (lf 12416508069)) (node (lf 120410953392339) (lf 7896161339924160348238) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 990907373118521426) (lf 16040911055) (lf 16040911055))) (node (node (lf 3020136461) (lf 3342691) (lf 134148203872304) (lf 3020136461)) (node (lf 7583834161) (lf 1134990677302935576) (lf 7583834161) (lf 7583834161)) (node (lf 1761433) (lf 1004423672310235144) (lf 1761433) (lf 1761433)) (node (lf 2023543) (lf 1062924286098538504) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 1008913529116033048) (lf 990902974870585418) (lf 116558232961156)) (node (lf 16913006778) (lf 963886874261880860) (lf 16913006778) (lf 16913006778)) (node (lf 1843423) (lf 1004396186398179364) (lf 1843423) (lf 1843423)) (node (lf 14020102025498824900700) (lf 7748515293456293724172) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 270363) (lf 819750800632234030) (lf 270363) (lf 270363)) (node (lf 58829979607051) (lf 1117015860944044076) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577798375) (lf 1004411580500721714) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 9002812830075578630164) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 801731998506172454) (lf 11074084997)) (node (lf 1400875) (lf 1117009268907638868) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 9150548947436481200212) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 1099005860212703327) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 3277173) (lf 9002956961756329164850) (lf 13892706443)) (node (lf 7852040213) (lf 7896134288639582126104) (lf 7852040213) (lf 7852040213)) (node (lf 67626072629275) (lf 122607895674892) (lf 67626072629275) (lf 67626072629275)) (node (lf 2039929) (lf 6272631652368769122316) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 105564055535644) (lf 9003002015344788996178) (lf 14429642887)) (node (lf 11806492703664705503264) (lf 864786790262095916) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 942183) (lf 1004423674189283364) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 1044912086343876620) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 1135002774548742190) (lf 1269903) (lf 1269903)) (node (lf 7315628107) (lf 8855301942174068244526) (lf 7315628107) (lf 7315628107)) (node (lf 16175145189) (lf 891820484734795844) (lf 16175145189) (lf 16175145189)) (node (lf 3522833) (lf 7748524305053594992660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 1062950678538584106) (lf 11208351879)) (node (lf 26941055131685) (lf 1080987066810892384) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785941) (lf 9298276023513268551766) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662515) (lf 6051198663690790535176) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090458612383752) (lf 3539325) (lf 1098993770148298834) (lf 10035389090458612383752)) (node (lf 7010591510958326464662) (lf 8855446045267516456984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1062926485121916940) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 6567806579146423091212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715631349909) (lf 107214061027372) (lf 101715631349909) (lf 101715631349909)) (node (lf 15369674949) (lf 1135007169977434156) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 1004423674323501094) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 7453223277486374420500) (lf 2056431) (lf 2056431))) (node (node (lf 532513) (lf 878307492936286266) (lf 532513) (lf 532513)) (node (lf 100949364644900102929465358) (lf 9298239972726016966702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1004413780866187334) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 9003074038853966594068) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 801730898994544676) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1008913531800387648) (lf 15369281669) (lf 15369281669)) (node (lf 7584096337) (lf 7896161332227578953792) (lf 7584096337) (lf 7584096337)) (node (lf 138554371817700) (lf 1098989367538212938) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403029131) (lf 3375457) (lf 990899676335603760) (lf 10403029131)) (node (lf 855780147877691534) (lf 1134990677302804504) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650887) (lf 1004392885984198664) (lf 16577650887) (lf 16577650887)) (node (lf 136905641320661) (lf 990866690986606600) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1677893637) (lf 819744752580083736) (lf 9002956971651933814852) (lf 1677893637)) (node (lf 11584834533905444192282) (lf 981880382318559260) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103322218709) (lf 945837291984273428) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315739) (lf 8560090967907697573900) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 123151745310764) (lf 12550627467) (lf 12550627467)) (node (lf 1630345) (lf 1008922871206674476) (lf 1630345) (lf 1630345)) (node (lf 16443547845) (lf 122608834625584) (lf 16443547845) (lf 16443547845)) (node (lf 17249050849) (lf 945837291111579668) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1044925280483409956) (lf 872488965)) (node (lf 15637880999) (lf 1117005968225271886) (lf 15637880999) (lf 15637880999)) (node (lf 133605361377491) (lf 9150539936938691559502) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 1062964968028889170) (lf 1974385) (lf 1974385))) (node (node (lf 9463480452) (lf 3260777) (lf 1098999263142838320) (lf 9463480452)) (node (lf 7717969971) (lf 7600842268271616311320) (lf 7717969971) (lf 7717969971)) (node (lf 2040021) (lf 1062972116733624328) (lf 2040021) (lf 2040021)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 1116999920173121560) (lf 8117513259410799607882) (lf 1677910023)) (node (lf 2064576) (lf 1135023662652096540) (lf 2064576) (lf 2064576)) (node (lf 1843297) (lf 1004400584444756004) (lf 1843297) (lf 1843297)) (node (lf 16980599021) (lf 9002893890470824935436) (lf 16980599021) (lf 16980599021))) (node (node (lf 221207) (lf 878307492130979886) (lf 221207) (lf 221207)) (node (lf 1053962173398212802) (lf 1135043453861691436) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781959) (lf 1044957721042681906) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 101165002522644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 1044926379995037734) (lf 13221601413)) (node (lf 58827026554891) (lf 1008923977362178134) (lf 58827026554891) (lf 58827026554891)) (node (lf 51132995510293) (lf 8855446078252865290324) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990184) (lf 5460866824533992112136) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 927837190347636870) (lf 3424633) (lf 909834889216999492) (lf 927837190347636870)) (node (lf 169332575600660) (lf 7896161310237346398232) (lf 169332575600660) (lf 169332575600660)) (node (lf 138003542139083) (lf 1004411577950584844) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515496) (lf 7231862344203410636812) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 116561319460892) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231119008) (lf 1008901980485435436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892581) (lf 1062972118612672548) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 8560280119092047478796) (lf 1056863) (lf 1056863))) (node (node (lf 1826967) (lf 927841589735833654) (lf 1826967) (lf 1826967)) (node (lf 7315529797) (lf 9150512897748741242926) (lf 7315529797) (lf 7315529797)) (node (lf 16712081641) (lf 107758515519556) (lf 16712081641) (lf 16712081641)) (node (lf 3424537) (lf 9002920916466635718676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 1044928579018293290) (lf 13356032135)) (node (lf 59926403964965) (lf 1117015865977405536) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443482325) (lf 9298239996915272777818) (lf 16443482325) (lf 16443482325)) (node (lf 16846315699) (lf 8707529810309797806088) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 3441023) (lf 1099008063799459948) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 95660598984732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 1004392886789505044) (lf 8389369947) (lf 8389369947)) (node (lf 16712016057) (lf 8707628891700623392780) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393365) (lf 105557411594275) (lf 12416393365) (lf 12416393365)) (node (lf 1026937276495052932) (lf 1080966172666970156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 105014769352746) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 8560027921910960783380) (lf 1958111) (lf 1958111))) (node (node (lf 15100813465) (lf 954870335869190202) (lf 15100813465) (lf 15100813465)) (node (lf 131405532717199) (lf 8855301946572114755638) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 1004423676470984774) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 765702099828031524) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 101166076264484) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1116999922857476160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834460741651) (lf 8265105220901695832128) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584210991) (lf 120952655151184) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3490145) (lf 108857020432432) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 864774695634173976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101255893) (lf 122607895642120) (lf 15101255893) (lf 15101255893)) (node (lf 136905641205973) (lf 101164197216264) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704491029) (lf 878307490654584856) (lf 8707908145663846449220) (lf 5704491029)) (node (lf 12550824091) (lf 1135002771930857500) (lf 12550824091) (lf 12550824091)) (node (lf 138553499295962) (lf 1044916484390510612) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846119099) (lf 909828289194442764) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 131948912074796) (lf 51129237069837) (lf 51129237069837)) (node (lf 1908873) (lf 1008923970718318636) (lf 1908873) (lf 1908873)) (node (lf 1892455) (lf 122610311200816) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 1098959680723877908) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 8707908128071660404772) (lf 1409392645)) (node (lf 15637717129) (lf 963886879429279828) (lf 15637717129) (lf 15637717129)) (node (lf 8043744303020015894674) (lf 9298122896727891165262) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695729) (lf 1044956066809110620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9463480452) (lf 3244397) (lf 990893085037396018) (lf 9463480452)) (node (lf 837769598262853778) (lf 9150368770466037219352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843353) (lf 1004384090159480844) (lf 1843353) (lf 1843353)) (node (lf 16712130775) (lf 6567707499954620760076) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 10939105308) (lf 990907372917112912) (lf 5838921751)) (node (lf 516143) (lf 1117010363385823260) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 1004411579561197604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050869) (lf 909804095912099852) (lf 17249050869) (lf 17249050869))) (node (node (lf 778263) (lf 963877534318641198) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 9150404811357684154414) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642343) (lf 122608835559494) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 1062950677062189076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3244363) (lf 101166478655530) (lf 1105927)) (node (lf 102816082649227) (lf 1008926174237950042) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509879316) (lf 9298239993616737894484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1990771) (lf 828739306377019400) (lf 1990771) (lf 1990771))) (node (node (lf 5436219407) (lf 3187075) (lf 1062957276547874884) (lf 5436219407)) (node (lf 11437512784544503578662) (lf 9150539907251877609496) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675210) (lf 122604942393356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1693423836756607080) (lf 8560027917512914272268) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1261025489527685140) (lf 123156241842204) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 614467) (lf 864791188308672556) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 122606686961702) (lf 1876131) (lf 1876131)) (node (lf 974943) (lf 9003056020057410568204) (lf 974943) (lf 974943))) (node (node (lf 1318945) (lf 981891933365026870) (lf 1318945) (lf 1318945)) (node (lf 7315529741) (lf 8265105211006091182126) (lf 7315529741) (lf 7315529741)) (node (lf 8255283307) (lf 990899676537126980) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 1062930883168305172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188963496369373188) (lf 3490133) (lf 97861903990832) (lf 1188963496369373188)) (node (lf 59926672416781) (lf 1117024662070427760) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416725) (lf 105012756471820) (lf 16443416725) (lf 16443416725)) (node (lf 66528306159701) (lf 738665111048454152) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 10939293740) (lf 909834882237677636) (lf 12013707411)) (node (lf 12416639129) (lf 113254932512796) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057749) (lf 1004400583371014164) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 882782497342357516) (lf 8389615723) (lf 8389615723))) (node (node (lf 6789122479188201341064) (lf 113260637044780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12027664488512300269574) (lf 963875879145439276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852630117) (lf 1004411579963850794) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 8707610881700160389140) (lf 8658067577) (lf 8658067577))) (node (node (lf 303139) (lf 1080966176089964602) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 8855401025763917086774) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68726792478765) (lf 1098987168514957382) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162407) (lf 9002776810074652622884) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 7453367401470543560740) (lf 1597575)) (node (lf 15503581351) (lf 954876381639639118) (lf 15503581351) (lf 15503581351)) (node (lf 102157552558725185994768402) (lf 8855446067257749012544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 129749620613200) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 115454224498736) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 981868287690637336) (lf 7583703087) (lf 7583703087)) (node (lf 1843415) (lf 1004411577682149384) (lf 1843415) (lf 1843415)) (node (lf 1135043461982863572) (lf 9002893888271801679880) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83572884127876) (lf 963859940656201752) (lf 1044943972181082182) (lf 83572884127876)) (node (lf 138001260109995) (lf 1080969471201902620) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1098959680724000788) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 1098979473544347660) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875818004) (lf 136347495456812) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7181295691) (lf 1080983764853276716) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 134155384815664) (lf 7047274535) (lf 7047274535)) (node (lf 9482761497348356702400) (lf 801722102901522452) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 882796790993518630) (lf 4630683653)) (node (lf 127554490237064) (lf 1008922877850550356) (lf 127554490237064) (lf 127554490237064)) (node (lf 1744981) (lf 9298239990318203011150) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1098999263142862940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385039) (lf 3457393) (lf 9002902918560800620594) (lf 385039)) (node (lf 8929061901273685835922) (lf 7822284261949826400280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 105012756086796) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 8117234002149041668108) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 107214061027356) (lf 1062977062656868432) (lf 14429659287)) (node (lf 1564847) (lf 1117015860944044060) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 122606553006116) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527069) (lf 8707773006888699510796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 1080959579020197934) (lf 1319055) (lf 1319055)) (node (lf 5436432397) (lf 7600923345159537033262) (lf 5436432397) (lf 5436432397)) (node (lf 1621361844068098148) (lf 122610311954524) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408145) (lf 7748515297854340235284) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 1098971775351783466) (lf 4764803079)) (node (lf 1053944579064422562) (lf 1117012567442522202) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416787) (lf 8855446079352376918102) (lf 16443416787) (lf 16443416787)) (node (lf 7718199347) (lf 8117197971152999383048) (lf 7718199347) (lf 7718199347))) (node (node (lf 3288604681) (lf 3391869) (lf 120958627840080) (lf 3288604681)) (node (lf 101717107957927) (lf 8855401009271242670104) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130745) (lf 747674509326467084) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094462613) (lf 136352529055772) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 981884780365135916) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1004411579695415334) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 738671705970737172) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 7315628045) (lf 8855446057362144362542) (lf 7315628045) (lf 7315628045)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 9002956945263654748180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3490135) (lf 12348686384) (lf 1138699)) (node (lf 26941189349415) (lf 83565836730392) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 107764958093380) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389599349) (lf 765686708812726280) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161436819) (lf 83565836787736) (lf 8707773037675025088580) (lf 14161436819)) (node (lf 136902151184537) (lf 123151745122332) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725987057693) (lf 882786897200971796) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 945832893065068556) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 116553870237740) (lf 3959660571) (lf 3959660571)) (node (lf 15503843527) (lf 1116998268757737516) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 990885382885965866) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 828755799856988180) (lf 8658034801) (lf 8658034801))) (node (node (lf 1351843) (lf 1135014320964337722) (lf 1351843) (lf 1351843)) (node (lf 7583965263) (lf 8855392020763685584954) (lf 7583965263) (lf 7583965263)) (node (lf 8389500973) (lf 945866978798223434) (lf 8389500973) (lf 8389500973)) (node (lf 3162411) (lf 891802890870849572) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 1098968476816900132) (lf 155653)) (node (lf 3020201989) (lf 981890282822516800) (lf 3020201989) (lf 3020201989)) (node (lf 7584096337) (lf 7896134310629814681664) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399416036) (lf 1044957722653294666) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033385995) (lf 3490139) (lf 909834881834975280) (lf 5033385995)) (node (lf 96218744414351) (lf 1008889885857382424) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134471) (lf 666607518017028104) (lf 14430134471) (lf 14430134471)) (node (lf 8389566549) (lf 882780298319101960) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704425491) (lf 783715955561054232) (lf 1062957271447371844) (lf 5704425491)) (node (lf 67623924949035) (lf 837765192095219740) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890978005) (lf 1004413777510744084) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 828760197366693900) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 119859854393388) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15637995717) (lf 1080977167783411756) (lf 15637995717) (lf 15637995717)) (node (lf 16443613413) (lf 14966784048) (lf 16443613413) (lf 16443613413)) (node (lf 8657838145) (lf 882786895388868628) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8707773020082839044132) (lf 1597587)) (node (lf 11208532105) (lf 1008919579315667022) (lf 11208532105) (lf 11208532105)) (node (lf 133605092925651) (lf 8043735292514105196622) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911023) (lf 1004423677276291154) (lf 16040911023) (lf 16040911023))) (node (node (lf 237581) (lf 3178857) (lf 1098993765584617520) (lf 237581)) (node (lf 11216124835161333678124) (lf 6715398552731947221016) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1843413) (lf 1044909887320743944) (lf 1843413) (lf 1843413)) (node (lf 8121147507) (lf 8707908112678497615880) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558434312324) (lf 1080953530968047640) (lf 1044946171204337738) (lf 116558434312324)) (node (lf 16913006778) (lf 1008922871206674460) (lf 16913006778) (lf 16913006778)) (node (lf 1827035) (lf 105014366699556) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 8117450174931155845132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 878301994572759086) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 1135030259721961516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257831) (lf 909824987639660594) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 882806691967041556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 882796791798988838) (lf 13221568645)) (node (lf 32438747504683) (lf 1135023667417153620) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 9298122900026426048596) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 1099005867393450088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 3252619) (lf 9003001997752602951730) (lf 11745222791)) (node (lf 169328146415636) (lf 8265069170114444247064) (lf 169328146415636) (lf 169328146415636)) (node (lf 104576584825608357357961242) (lf 882782499154460684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 738667307924226060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905047) (lf 107215269134364) (lf 9003074078436385194076) (lf 14429905047)) (node (lf 11806492703664705503264) (lf 927837185984806956) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 843843) (lf 1044925280483532836) (lf 843843) (lf 843843)) (node (lf 1056891) (lf 1062926485121794060) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 1135014320159031342) (lf 1564827) (lf 1564827)) (node (lf 6241738765) (lf 9150449847353957941294) (lf 6241738765) (lf 6241738765)) (node (lf 16712016101) (lf 1004411581708681284) (lf 16712016101) (lf 16712016101)) (node (lf 3326229) (lf 9002902902068126203924) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 1098979475557613610) (lf 13355835527)) (node (lf 26941055131661) (lf 1080987063388209219) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 9150593986731289870426) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 6567707497755597504520) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 3359103) (lf 1098999267706437724) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9298167903037351002136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 1062972117002059788) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114361) (lf 828755799320117260) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780629) (lf 100066497314860) (lf 10805780629) (lf 10805780629)) (node (lf 14295801989) (lf 864793387331960876) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 1044957720237375526) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 738671708118220820) (lf 2056415) (lf 2056415))) (node (node (lf 794657) (lf 927843788759089210) (lf 794657) (lf 794657)) (node (lf 100949364644900102929432590) (lf 9298276001523035996206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 108858027147334) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 747687701318516772) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 8560090981101837107236) (lf 1106053)) (node (lf 125355399856260) (lf 1080969474624847936) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 138554573168868) (lf 1099000918181838922) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476770955) (lf 3408225) (lf 1044942872669356080) (lf 11476770955)) (node (lf 1071961176664260774) (lf 783709901133545496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430036119) (lf 1004393985495842824) (lf 14430036119) (lf 14430036119)) (node (lf 139104664576213) (lf 1062924286098276360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46730922074117) (lf 878301993096364056) (lf 8560280149878373056580) (lf 46730922074117)) (node (lf 11585104751532957909018) (lf 1008901980485435420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135030266232520916) (lf 1004418175557320724) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846315707) (lf 8707664920497642422284) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 123158389325868) (lf 14698111115) (lf 14698111115)) (node (lf 1908933) (lf 1080980466318344236) (lf 1908933) (lf 1908933)) (node (lf 16443547813) (lf 122609103093808) (lf 16443547813) (lf 16443547813)) (node (lf 17249050817) (lf 990873288056373268) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1062939679261327396) (lf 1409359877)) (node (lf 15637733513) (lf 1117005970372755534) (lf 15637733513) (lf 15637733513)) (node (lf 120410953375891) (lf 8043744299713359953998) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856913457) (lf 1062972121699680338) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9463480452) (lf 3309929) (lf 1062977062656868400) (lf 9463480452)) (node (lf 92487031319406406267060242) (lf 7822203197156533583896) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1745049) (lf 1098953083654496264) (lf 1745049) (lf 1745049)) (node (lf 7986667575) (lf 6124985642184786214924) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 1134996726496591896) (lf 9002956974950468698186) (lf 3691192343)) (node (lf 532543) (lf 981902372551442460) (lf 532543) (lf 532543)) (node (lf 12987084341976450695248) (lf 122607895871524) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16980599005) (lf 891789697402585100) (lf 16980599005) (lf 16980599005))) (node (node (lf 221199) (lf 927848737299611694) (lf 221199) (lf 221199)) (node (lf 981897982089117834) (lf 7084369475098456277038) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781927) (lf 1062972119552196658) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 945857086750343188) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 1062940778772955174) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 1080981571400237142) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672045589) (lf 9150593983432754987092) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753663541484) (lf 6051162634893771505672) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288457229) (lf 3449251) (lf 107764488208452) (lf 3288457229)) (node (lf 1499191) (lf 8043735262827291246616) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 909804096918732812) (lf 121510733373595) (lf 121510733373595)) (node (lf 1693423836756623476) (lf 7453223273088327909388) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 18143619751945) (lf 117660831105052) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 1080959575597105196) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1098968476817285156) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 8707854071681992327180) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 927848737836482614) (lf 1564815) (lf 1564815)) (node (lf 5436383245) (lf 9298086850338686091310) (lf 5436383245) (lf 5436383245)) (node (lf 1974505) (lf 122608700489796) (lf 1974505) (lf 1974505)) (node (lf 3473689) (lf 945837291111841812) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3277139) (lf 1062942977796210730) (lf 1122313)) (node (lf 59926403964941) (lf 1135030262339436640) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832803989) (lf 9150666047623862812768) (lf 14832803989) (lf 14832803989)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 3473791) (lf 7453376426261984362564) (lf 5570453523)) (node (lf 12953526455) (lf 100059182366748) (lf 12953526455) (lf 12953526455)) (node (lf 6241869853) (lf 1004393986301149204) (lf 6241869853) (lf 6241869853)) (node (lf 9445854497302812360888) (lf 9002776796880513089548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805780617) (lf 105564055535660) (lf 10805780617) (lf 10805780617)) (node (lf 1630279) (lf 1116994970222805036) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 122606955397162) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 8707601874500905631764) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 981886984287633466) (lf 15101075617) (lf 15101075617)) (node (lf 131405532684431) (lf 8855364996966898057270) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 1044943972181205062) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 828755800930730020) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 990893084097871908) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1135012670153392192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026216531) (lf 8855401031261475225664) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 122610311200848) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3514795) (lf 1098987168514752560) (lf 11476885643)) (node (lf 3288719405) (lf 927825091356885016) (lf 3288719405) (lf 3288719405)) (node (lf 1761493) (lf 882780300131205128) (lf 1761493) (lf 1761493)) (node (lf 139104664461525) (lf 1098979473275912200) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980732527781374738436) (lf 927831143637172248) (lf 9003056050843736145988) (lf 83418980732527781374738436)) (node (lf 16845856947) (lf 954863182198259740) (lf 16845856947) (lf 16845856947)) (node (lf 138553297944788) (lf 1044957719029415956) (lf 138553297944788) (lf 138553297944788)) (node (lf 2072701) (lf 101164465651724) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 131954482479148) (lf 51129237020685) (lf 51129237020685)) (node (lf 127556637982856) (lf 1080981565829988396) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449944167) (lf 127558314950704) (lf 7449944167) (lf 7449944167)) (node (lf 17248952545) (lf 828760197903564820) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 15637880969) (lf 963886881576763476) (lf 15637880969) (lf 15637880969)) (node (lf 8929188018558074372242) (lf 8855446074954330406990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186161) (lf 1044957723861254236) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1155204) (lf 3285391) (lf 1062950679075455026) (lf 1155204)) (node (lf 1089973376620322978) (lf 9297942723055982067736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2039961) (lf 738667311078342668) (lf 2039961) (lf 2039961)) (node (lf 16712130743) (lf 828743704692031500) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 4496654364) (lf 1098993765584617552) (lf 10268893331)) (node (lf 1581247) (lf 1008926169741606940) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450596896) (lf 909817291058266148) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224653533) (lf 7748542315054057996300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572614215221262) (lf 981891932828155950) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436432453) (lf 8264979110216524578862) (lf 5436432453) (lf 5436432453)) (node (lf 13282196226605860044900) (lf 122609103994954) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 1098979474081218580) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 882798990016774186) (lf 1006706695)) (node (lf 129205167055019) (lf 1008926176385433690) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308438262509764628) (lf 8265123247394833252438) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852679251) (lf 7231754255613330292744) (lf 7852679251) (lf 7852679251))) (node (node (lf 3288440841) (lf 3219847) (lf 1098986073566904388) (lf 3288440841)) (node (lf 11437512784544503578646) (lf 9298113859841822457880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191345281055680184474) (lf 945832893937762316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130805) (lf 8707601870102859120652) (lf 16712130805) (lf 16712130805))) (node (node (lf 1261021641035644936) (lf 123158389325852) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 680003) (lf 927841584031383596) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1004400584578973734) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 9003074034455920082956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 1008906383028650038) (lf 2214830105) (lf 2214830105)) (node (lf 7315628101) (lf 8855401021365870575662) (lf 7315628101) (lf 7315628101)) (node (lf 7315742795) (lf 1004423676336767044) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 1098959680724140052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122439) (lf 3359063) (lf 990889780730806320) (lf 1122439)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206597) (lf 105013293342740) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131123) (lf 8707601867903835865096) (lf 8121131123) (lf 8121131123))) (node (node (lf 14161191059) (lf 117660831105059) (lf 7748542345840383574084) (lf 14161191059)) (node (lf 16711622839) (lf 116553870049308) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767837) (lf 101165002383380) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 891789696731316236) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 113262784528428) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 981890277923356716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 1004413778987139114) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 9002758786880050085908) (lf 8658067569) (lf 8658067569))) (node (node (lf 319523) (lf 1080971125435793466) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 8855446061760190873654) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389533805) (lf 1099000917913403462) (lf 8389533805) (lf 8389533805)) (node (lf 3211559) (lf 801730896981262372) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 882795692287361060) (lf 1204363)) (node (lf 12282290311) (lf 954876383787122766) (lf 12282290311) (lf 12282290311)) (node (lf 102158438002440724053245970) (lf 9298167925027583557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 129757338239056) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 3228003) (lf 120952453726256) (lf 1155085)) (node (lf 4362477613) (lf 1008889885857513496) (lf 4362477613) (lf 4362477613)) (node (lf 16711950551) (lf 1004413776705437704) (lf 16711950551) (lf 16711950551)) (node (lf 1117027414004498644) (lf 909801896888844296) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954846693886673028) (lf 963877532842246168) (lf 1062958370958999622) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 1116998268757737500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1098959680724262932) (lf 778331) (lf 778331)) (node (lf 14020102025499227619420) (lf 7305793435686459179020) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164982626875817996) (lf 136352529055788) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5302214667) (lf 1117012562409111596) (lf 5302214667) (lf 5302214667)) (node (lf 7986798663) (lf 122607895986226) (lf 7986798663) (lf 7986798663)) (node (lf 3162371) (lf 7748434233061047418900) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 91264834207782) (lf 4630814725)) (node (lf 1044936279761125512) (lf 1080980466318344227) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 51132995625029) (lf 8043744303011894837332) (lf 51132995625029) (lf 51132995625029)) (node (lf 111225898279995991999184976) (lf 1099000919389798492) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 647183) (lf 3482023) (lf 9002920932959310135346) (lf 647183)) (node (lf 3422855189) (lf 8265006119719660945432) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278171) (lf 122604942131212) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781943) (lf 8559955859918876213260) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 107214597963804) (lf 1099005860212703312) (lf 12282159251)) (node (lf 1581121) (lf 1135030259721961500) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 945846088077295652) (lf 843877) (lf 843877)) (node (lf 16980549869) (lf 9002920912068589207564) (lf 16980549869) (lf 16980549869))) (node (node (lf 1564833) (lf 1080971124630487086) (lf 1564833) (lf 1564833)) (node (lf 6241738821) (lf 7822284274044454305838) (lf 6241738821) (lf 6241738821)) (node (lf 16175145191) (lf 127558315606120) (lf 16175145191) (lf 16175145191)) (node (lf 3440913) (lf 8117450179329202356244) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 828760199379959850) (lf 4765048839)) (node (lf 1053937981793255562) (lf 1135026963804553306) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916693) (lf 9150593984532266614870) (lf 14295916693) (lf 14295916693)) (node (lf 16577896691) (lf 8559919828922833928200) (lf 16577896691) (lf 16577896691))) (node (node (lf 5436219401) (lf 3416479) (lf 127555697705040) (lf 5436219401)) (node (lf 135802102669491) (lf 9150548914451132366872) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1044912086343999500) (lf 1810525) (lf 1810525)) (node (lf 17249018101) (lf 8707610877302113878028) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 138549404860444) (lf 10268893333) (lf 10268893333)) (node (lf 1728707) (lf 1008906378532012076) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1004413778718703654) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 828752501322055700) (lf 2105567) (lf 2105567))) (node (node (lf 270361) (lf 1116992774085738550) (lf 270361) (lf 270361)) (node (lf 12249124504285802479628) (lf 9150593962542034059310) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885787659) (lf 3539287) (lf 120958627840048) (lf 2885787659)) (node (lf 25841409253391) (lf 783709901133414424) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 122608834625599) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306045013) (lf 8560054936911655288840) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7748434236364146507923) (lf 89620398571544) (lf 9002920942854914785348) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 131948911886364) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 1004410478975811604) (lf 8389369941) (lf 8389369941)) (node (lf 8255266907) (lf 990868890009862156) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107144219) (lf 116561319460908) (lf 6107144219) (lf 6107144219)) (node (lf 13893165191) (lf 1135012667535654956) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 1004423674591936554) (lf 6778560549) (lf 6778560549)) (node (lf 8658034785) (lf 8707628896098669903892) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368227) (lf 927847087293972544) (lf 1368227) (lf 1368227)) (node (lf 663631) (lf 8265105217603160948794) (lf 663631) (lf 663631)) (node (lf 110016824881924623630630956) (lf 1004418179181199434) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195179) (lf 90165322580004) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 828760198977306660) (lf 286725)) (node (lf 6778363941) (lf 981891934036115520) (lf 6778363941) (lf 6778363941)) (node (lf 794705) (lf 8265069192104676802624) (lf 794705) (lf 794705)) (node (lf 131957302051044) (lf 1062960569982378058) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033517067) (lf 3539291) (lf 107757508788272) (lf 5033517067)) (node (lf 131403384971431) (lf 1080947480969052184) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650899) (lf 1004384089891045384) (lf 16577650899) (lf 16577650899)) (node (lf 112434676557187077582389332) (lf 909801896485978120) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946361877) (lf 783709902542848024) (lf 1098986069003206724) (lf 1946361877)) (node (lf 67623924949019) (lf 864786790262095900) (lf 67623924949019) (lf 67623924949019)) (node (lf 139103322218715) (lf 81370236452884) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 7231925394598193938444) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 123151745122339) (lf 12550627475) (lf 12550627475)) (node (lf 13356277897) (lf 1117005965339246636) (lf 13356277897) (lf 13356277897)) (node (lf 15906676933) (lf 107758515421232) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 891794094777827348) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 9002920925262728740900) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 1080977171206242382) (lf 15637733541) (lf 15637733541)) (node (lf 133605361361107) (lf 8265096221399022469198) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 1044950569250971730) (lf 16040714415) (lf 16040714415))) (node (node (lf 368653) (lf 3211625) (lf 1044956066809086000) (lf 368653)) (node (lf 1466419) (lf 6862972505321892069400) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 1044957718224109576) (lf 16711950549) (lf 16711950549)) (node (lf 8121147495) (lf 9003056017858387312648) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1080971123154092056) (lf 1062960569982255178) (lf 1237015)) (node (lf 16913006778) (lf 1080980466318344220) (lf 16913006778) (lf 16913006778)) (node (lf 1827031) (lf 90166329212964) (lf 1827031) (lf 1827031)) (node (lf 16980599029) (lf 8560172032700990390284) (lf 16980599029) (lf 16980599029))) (node (node (lf 270351) (lf 837765199141748782) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 1117024657037197356) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 97862910869554) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 891813891221798932) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 891803991053746214) (lf 10000375941)) (node (lf 25841543503883) (lf 981902379597906006) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135158293) (lf 8265123246295321624660) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 1099008059235991647) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 3375481) (lf 9003056040948131495986) (lf 13892706439)) (node (lf 169332575715364) (lf 8855364980474223640600) (lf 169332575715364) (lf 169332575715364)) (node (lf 104576584825608357357895706) (lf 1004410478438940684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122665) (lf 6567779557548658819084) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7896026202252887867526) (lf 113260637044764) (lf 9003074085033454960744) (lf 7896026202252887867526)) (node (lf 12953526433) (lf 954858784151683116) (lf 12953526433) (lf 12953526433)) (node (lf 843811) (lf 1044957720103157796) (lf 843811) (lf 843811)) (node (lf 1056887) (lf 1098955282677628940) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 864791194952532022) (lf 1826971) (lf 1826971)) (node (lf 7315480589) (lf 9298023799943902789678) (lf 7315480589) (lf 7315480589)) (node (lf 1908965) (lf 909834883244310596) (lf 1908965) (lf 1908965)) (node (lf 3375385) (lf 909808493958610964) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 8560172049193664806954) (lf 11208417415)) (node (lf 59926672416811) (lf 1080987068958376032) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470319253) (lf 9298167939321234718810) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 828743704423596040) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 3383707) (lf 1062977067757174888) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 9150666008041444212760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 1098955282677751820) (lf 6241869909) (lf 6241869909)) (node (lf 17249018089) (lf 765688907835981836) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094446217) (lf 107214597963820) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369543813) (lf 954865381221548076) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 1062972118746890278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 7748371182666264117268) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 927848738104918074) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 7822284278442500816950) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 1004418178912763974) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 6567788577942053109796) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 8707664933691781955620) (lf 1138821)) (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 8855392024062220468288) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 115455096930384) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3440993) (lf 1062957271447273520) (lf 13624254603)) (node (lf 1071961176664260750) (lf 819738698689380376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 122604673695752) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 8560090965708674318344) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704458261) (lf 837759151089598488) (lf 8707854102468317904964) (lf 5704458261)) (node (lf 11585104751532957843482) (lf 1080959575597105180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123160135155924) (lf 990873288258060308) (lf 123160135155924) (lf 123160135155924)) (node (lf 16846250203) (lf 9002812825677532119052) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 131948911886371) (lf 14698373275) (lf 14698373275)) (node (lf 1613961) (lf 1117009263874179116) (lf 1613961) (lf 1613961)) (node (lf 15369543845) (lf 122609640030256) (lf 15369543845) (lf 15369543845)) (node (lf 17249018097) (lf 1044916484390125588) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 1098968476817162276) (lf 2483101701)) (node (lf 12416491657) (lf 1135020366734786638) (lf 12416491657) (lf 12416491657)) (node (lf 133605092909203) (lf 8265105228598277226574) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926084186217) (lf 1098993765584724050) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9463480452) (lf 3342697) (lf 1099005860212703280) (lf 9463480452)) (node (lf 102816619585683) (lf 8264925054926368129048) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711852185) (lf 1099000913752653832) (lf 16711852185) (lf 16711852185)) (node (lf 16712130803) (lf 6272559594774731063308) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 1135014318682636312) (lf 8707854105766852788298) (lf 5838675991)) (node (lf 516155) (lf 1008923970718318620) (lf 516155) (lf 516155)) (node (lf 12986944728738600452128) (lf 1004410480049553444) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224719085) (lf 8707754992490189996044) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 954858789453594670) (lf 778267) (lf 778267)) (node (lf 1053955576127045770) (lf 8264961095818015064110) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15503777959) (lf 1099000916571226162) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 990893083024130068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 8707908129171172032550) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1117010368419266646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541480) (lf 630578717843881992) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3288457225) (lf 3506553) (lf 945863686236028996) (lf 3288457225)) (node (lf 30239992635415) (lf 8265096191712208519192) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139035) (lf 1004413776973873164) (lf 138003542139035) (lf 138003542139035)) (node (lf 1693419988264583272) (lf 738667310071709708) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10330320810210796666888) (lf 119857706909724) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 565315) (lf 1116988373152940076) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1099000915631702052) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 9003001976861882023948) (lf 1007727) (lf 1007727))) (node (node (lf 1826959) (lf 954870335600754742) (lf 1826959) (lf 1826959)) (node (lf 7315628113) (lf 8265096203806836424750) (lf 7315628113) (lf 7315628113)) (node (lf 2040041) (lf 945863680263340100) (lf 2040041) (lf 2040041)) (node (lf 3490073) (lf 990873288056635412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677795335) (lf 3391829) (lf 101167015542832) (lf 1677795335)) (node (lf 26941055082509) (lf 1135030264486920288) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416773) (lf 9298240000213807661152) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056519836713138) (lf 6272631650169745866760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 3506559) (lf 891820483728162884) (lf 10134659219)) (node (lf 106115288719513) (lf 102258474057756) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605853) (lf 1004396185324437524) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 801717702841729036) (lf 2056315) (lf 2056315))) (node (node (lf 12416458905) (lf 105557613084716) (lf 12416458905) (lf 12416458905)) (node (lf 47834057990151) (lf 927847081589604396) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 882798991828877354) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 9002749779680795328532) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 123158188531864) (lf 1008908582051905594) (lf 123158188531864) (lf 123158188531864)) (node (lf 1071978770998051014) (lf 8265096208204882935862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941613) (lf 1062958370959122502) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 765702101975515172) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 1062950678135930916) (lf 1138823)) (node (lf 12282355879) (lf 1135014321366990912) (lf 12282355879) (lf 12282355879)) (node (lf 50033618214931) (lf 8265123235300205346880) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 127550328922192) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 3539297) (lf 111056043720752) (lf 13624369291)) (node (lf 62125695688749) (lf 954846689523761176) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711868629) (lf 1004410478170505224) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040563618513108) (lf 882780299124572168) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108257235091) (lf 927848735823216664) (lf 9003074065242245660740) (lf 117108257235091)) (node (lf 12550758555) (lf 1080963973643681820) (lf 12550758555) (lf 12550758555)) (node (lf 138553499295956) (lf 1062930883168428052) (lf 138553499295956) (lf 138553499295956)) (node (lf 68727329366109) (lf 1044936278015803404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10477894764999764770828) (lf 136347495268387) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 1117010363385823276) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 129749620613168) (lf 7986815079) (lf 7986815079)) (node (lf 17248952513) (lf 7231925398996240449556) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 9003074047650059616292) (lf 4630618117)) (node (lf 101166211170440) (lf 981901280086278228) (lf 101166211170440) (lf 101166211170440)) (node (lf 8929206032956583854226) (lf 9150593980134220103758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722499121) (lf 1062970465587028060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 3375473) (lf 1098979476094484530) (lf 1171471)) (node (lf 1089971177395601554) (lf 8855256894083166552088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1117015867253227672) (lf 1004392886252634124) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577880279) (lf 7231790286609372577804) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893319) (lf 13086588956) (lf 1062970465587003472) (lf 10268893319)) (node (lf 1564859) (lf 1135026961187029020) (lf 1564859) (lf 1564859)) (node (lf 17248821469) (lf 1004413778584485924) (lf 17248821469) (lf 17248821469)) (node (lf 17249050861) (lf 8117477196528920117260) (lf 17249050861) (lf 17249050861))) (node (node (lf 1319067) (lf 1008901984982138926) (lf 1319067) (lf 1319067)) (node (lf 6241787979) (lf 8855274920576303972398) (lf 6241787979) (lf 6241787979)) (node (lf 1621357445551800420) (lf 12348809296) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326217) (lf 7453367392674450538516) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 93463857463338) (lf 1543577607)) (node (lf 129204361715851) (lf 1080983768276009050) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832804051) (lf 8855419057754612645974) (lf 14832804051) (lf 14832804051)) (node (lf 7852679219) (lf 7453115184498247565320) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435924489) (lf 3244411) (lf 111063023091786) (lf 5435924489)) (node (lf 11437512784544503480342) (lf 8043744270026546003992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029675162) (lf 1004418175020449804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 9002749775282748817420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1261025489527685128) (lf 131952334995484) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1614019) (lf 954863182198259756) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 122607895887910) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 6125057704176870785044) (lf 2105595) (lf 2105595))) (node (node (lf 270365) (lf 1008913531129298998) (lf 270365) (lf 270365)) (node (lf 6241689613) (lf 9150548926545760272430) (lf 6241689613) (lf 6241689613)) (node (lf 7315742763) (lf 1044942872669577284) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 8117513229723985657876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122437) (lf 3408215) (lf 1098976173398310960) (lf 1122437)) (node (lf 11068532859376786243596) (lf 1135039060579942512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510330671253) (lf 122606687084582) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566579) (lf 9002749773083725561864) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013723795) (lf 123156241842243) (lf 8117477227315245695044) (lf 12013723795)) (node (lf 12953526425) (lf 117653515894812) (lf 12953526425) (lf 12953526425)) (node (lf 8389402717) (lf 101165002645524) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 909804095509233676) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 116553870049315) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504384708614) (lf 1008911876090232876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 93464864358442) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 765693303735009300) (lf 8658067553) (lf 8658067553))) (node (node (lf 352291) (lf 1116994973108994106) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 9150666024534118629430) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 111057050402890) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309863) (lf 101166076002340) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 8560172045895129923620) (lf 1335435)) (node (lf 15503646887) (lf 963883583041880142) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020455122562727954) (lf 9150666030031676768320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 134148203995216) (lf 16040943823) (lf 16040943823))) (node (node (lf 3020005387) (lf 3260771) (lf 127550328799280) (lf 3020005387)) (node (lf 62126769446957) (lf 1080947480969183256) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101255833) (lf 74773166686216) (lf 15101255833) (lf 15101255833)) (node (lf 1135041812513980628) (lf 990866690986868744) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558434312338) (lf 981891931351760920) (lf 8707908146763358076998) (lf 116558434312338)) (node (lf 16980123835) (lf 963883575726948380) (lf 16980123835) (lf 16980123835)) (node (lf 778327) (lf 1099000914557960212) (lf 778327) (lf 778327)) (node (lf 14020102025499227553884) (lf 7453367388276404027404) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10478164980977407000588) (lf 138549404860460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 50033081278475) (lf 1135026961187029036) (lf 50033081278475) (lf 50033081278475)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 8560090972305744085012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 990883183661023270) (lf 9463472261)) (node (lf 127555698213000) (lf 1080980466318344259) (lf 127555698213000) (lf 127555698213000)) (node (lf 64327672045651) (lf 8265105231896812109908) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991998988336) (lf 1062977062656868447) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301985295) (lf 3506545) (lf 1044932977064804402) (lf 5301985295)) (node (lf 7852154917) (lf 8855301930079440338968) (lf 7852154917) (lf 7852154917)) (node (lf 50033349713947) (lf 801717705861644300) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 8707529812508821061644) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 102265520603164) (lf 1099008059235991632) (lf 14429642899)) (node (lf 1441187619047604256) (lf 1117024657037197340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 942181) (lf 1004418176631062564) (lf 942181) (lf 942181)) (node (lf 16980549853) (lf 945832893065330700) (lf 16980549853) (lf 16980549853))) (node (node (lf 1826977) (lf 1116988376039227438) (lf 1826977) (lf 1826977)) (node (lf 7315480645) (lf 7896071250339426730030) (lf 7315480645) (lf 7315480645)) (node (lf 16175145191) (lf 129757338861676) (lf 16175145191) (lf 16175145191)) (node (lf 3457297) (lf 8707745989688981749780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 801734197529428010) (lf 11208302727)) (node (lf 1053944578863022218) (lf 1135026965952036954) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510330785989) (lf 9298167937122211463254) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846332147) (lf 8707493781512778776584) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661311385608) (lf 3441021) (lf 129754720993360) (lf 10035389081661311385608)) (node (lf 135802102669479) (lf 8265123213309972791320) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1044957718492545036) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283577) (lf 9002758782482003574796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893321) (lf 138551552344092) (lf 10268893321) (lf 10268893321)) (node (lf 1613893) (lf 1080963973643681836) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 122606687223846) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 7231862348601457147924) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 1135014320695902262) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 1098986069003329604) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033271307) (lf 3359067) (lf 129754720993328) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 864774695634042904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 120959097626716) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 8707628889501600137224) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 83567380365336) (lf 945863679390908484) (lf 1220629)) (node (lf 1116998273120780440) (lf 136347495268380) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241820701) (lf 891794096455729172) (lf 6241820701) (lf 6241820701)) (node (lf 8255135803) (lf 1044912086343614476) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 117658683621420) (lf 3959644179) (lf 3959644179)) (node (lf 127008023109831) (lf 954876376337989676) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 1062972119015325738) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 9002776801278559600660) (lf 8658034753) (lf 8658034753))) (node (node (lf 1400995) (lf 927848738507571264) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 8855446063959214129210) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 990902975072010314) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326251) (lf 990882084149395492) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 548869) (lf 3506479) (lf 7231925407792333471780) (lf 548869)) (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 925777) (lf 8855365002464456196160) (lf 925777) (lf 925777)) (node (lf 138554573168874) (lf 1062972121162809418) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9597722763) (lf 3318163) (lf 945863679390810160) (lf 9597722763)) (node (lf 131403384971407) (lf 1116976278524887064) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134423) (lf 738665112055087112) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028083) (lf 74772159791112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 878297595049787416) (lf 8117513256112264724548) (lf 46731190542357)) (node (lf 67623924883483) (lf 927837185984806940) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766869) (lf 122605479264276) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 801717704855011340) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 123156241842220) (lf 14698111123) (lf 14698111123)) (node (lf 1908935) (lf 1135020364117164076) (lf 1908935) (lf 1908935)) (node (lf 15906676901) (lf 122608700391472) (lf 15906676901) (lf 15906676901)) (node (lf 17249050865) (lf 81369229557780) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3506491) (lf 990882084149657636) (lf 1089541)) (node (lf 12416508041) (lf 1080977173353726030) (lf 12416508041) (lf 12416508041)) (node (lf 120410819158163) (lf 8855392031758801862734) (lf 120410819158163) (lf 120410819158163)) (node (lf 8855513644349823500462) (lf 1044957723190165586) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3020136461) (lf 3228009) (lf 1062970465587003440) (lf 3020136461)) (node (lf 3959873587) (lf 7084333434206809341976) (lf 3959873587) (lf 3959873587)) (node (lf 15101239449) (lf 1062924286098661384) (lf 15101239449) (lf 15101239449)) (node (lf 8121147479) (lf 9003074032256896827400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 1116982327987077144) (lf 1098989367538090058) (lf 1677910035)) (node (lf 2064570) (lf 1117009263874179100) (lf 2064570) (lf 2064570)) (node (lf 1827023) (lf 122606552743972) (lf 1827023) (lf 1827023)) (node (lf 139105067180253) (lf 8707745985290935238668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778273) (lf 864786796906020910) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 1135039055815114796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 1004423675128807474) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 909828289731313684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 909818389563260966) (lf 11074117765)) (node (lf 58827831894059) (lf 1008923975214694486) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 8855419056655101018196) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 1099008066416705644) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 3408249) (lf 9003074055346641010738) (lf 13892968591)) (node (lf 169332575715348) (lf 9298086838244058185752) (lf 169332575715348) (lf 169332575715348)) (node (lf 121510733439179) (lf 891789698409218060) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 828752500785184780) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1253401) (lf 113262784528412) (lf 1253401) (lf 1253401)) (node (lf 17248559289) (lf 963865983540641836) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 1062939679261450276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 8117513225325939146764) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 878307492667850806) (lf 1237135) (lf 1237135)) (node (lf 6241787973) (lf 8265069182209072152622) (lf 6241787973) (lf 6241787973)) (node (lf 16712081641) (lf 1004413780731969604) (lf 16712081641) (lf 16712081641)) (node (lf 3408153) (lf 7748542319452104507412) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 8117477213021594533930) (lf 13355901063)) (node (lf 24741897609229) (lf 1117015863829921888) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804037) (lf 9150666044325327929434) (lf 14832804037) (lf 14832804037)) (node (lf 16846315731) (lf 8559955857719852957704) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 3408255) (lf 1099005864776204392) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 9298239960631389061144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 1099000914021089292) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018041) (lf 8560054939110678544396) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268876937) (lf 102265520603180) (lf 10268876937) (lf 10268876937)) (node (lf 125908377182341) (lf 1008908577555300396) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1099000915765919782) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 8117306064141126238228) (lf 2023647) (lf 2023647))) (node (node (lf 12953329817) (lf 954865386523361338) (lf 12953329817) (lf 12953329817)) (node (lf 113813078204559) (lf 7896071254737473241142) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 990900776048754758) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 747687703466000420) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 9002812838871671652388) (lf 1204357)) (node (lf 56628540203047) (lf 1116998271643877440) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757764691) (lf 8043744292016778559552) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211023) (lf 122609640030288) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3473761) (lf 1098986069003108400) (lf 11476787339)) (node (lf 1071961176664227982) (lf 837753097467297816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 101164197339144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 9002812823478508863496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946329093) (lf 864780748853870616) (lf 9003002007648207601732) (lf 1946329093)) (node (lf 12550824107) (lf 1116988373152940060) (lf 12550824107) (lf 12550824107)) (node (lf 1135030266232520916) (lf 1004423673115541524) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 882806691430170636) (lf 16846250171) (lf 16846250171))) (node (node (lf 981886983751221386) (lf 131952334995500) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15637979273) (lf 1135023662652096556) (lf 15637979273) (lf 15637979273)) (node (lf 9003074085041038983332) (lf 120952655151152) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249018081) (lf 1062930883168043028) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8707854084876131860516) (lf 4630585349)) (node (lf 15637880997) (lf 1135020368882270286) (lf 15637880997) (lf 15637880997)) (node (lf 8929206034056162730178) (lf 9150548944137946316878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695761) (lf 1099000918718709842) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155210) (lf 3178861) (lf 1099008059235991600) (lf 1155210)) (node (lf 133603213631667) (lf 8855220865286147522584) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040033) (lf 666609717040283660) (lf 2040033) (lf 2040033)) (node (lf 16712130791) (lf 666609713886167052) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 2953076764) (lf 9003002010946742485066) (lf 3691175955)) (node (lf 516151) (lf 1080981565829988380) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 891802892548751396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719069) (lf 9002902897670079692812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 954870335063883822) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 8855256906177794457646) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1908841) (lf 122608701341764) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 1044936278552674324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 9003074048749571244070) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 1135024766928781398) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544308438262509879364) (lf 9150666041026793046100) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753663525096) (lf 6567671468958578475016) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5435940873) (lf 3539321) (lf 1044942878038360132) (lf 5435940873)) (node (lf 65424633258023) (lf 8855392002071987912728) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 76972189941772) (lf 138003407855819) (lf 138003407855819)) (node (lf 1693423836756623464) (lf 8117306059743079727116) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10330320810210796666888) (lf 119859854393372) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 581699) (lf 1135002771930857516) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1004396186532397094) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 8707908114877520871436) (lf 1007711) (lf 1007711))) (node (node (lf 8191210140627507527822) (lf 963870386754863158) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787917) (lf 8855392014166615818286) (lf 6241787917) (lf 6241787917)) (node (lf 1925227) (lf 1004418178778546244) (lf 1925227) (lf 1925227)) (node (lf 3244315) (lf 1044916484390387732) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1677795333) (lf 3424597) (lf 882803388063301680) (lf 1677795333)) (node (lf 59926672416805) (lf 1117024659922944112) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295802005) (lf 9298276037806919712880) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 6567779555349635563528) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 3539327) (lf 9002902928456405270596) (lf 10403094675)) (node (lf 136902151184567) (lf 105557411594268) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 122605479002132) (lf 6510321749) (lf 6510321749)) (node (lf 8389615731) (lf 101164465389580) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416393353) (lf 107215269134380) (lf 12416393353) (lf 12416393353)) (node (lf 12027736550504854511682) (lf 954868679756480556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258149) (lf 1004410480452206634) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 747678905225494548) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 1008913531397734458) (lf 1335331) (lf 1335331)) (node (lf 999912930287337614) (lf 8855392018564662329398) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194667) (lf 1062972120894373958) (lf 7584194667) (lf 7584194667)) (node (lf 3326245) (lf 8707628904894762926116) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1098979475154960420) (lf 1204359)) (node (lf 11745419399) (lf 954876376337989667) (lf 11745419399) (lf 11745419399)) (node (lf 102158438020456222141603906) (lf 8855419045659984740416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 127558314950736) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3162467) (lf 990902974870536240) (lf 13624500363)) (node (lf 4362477615) (lf 963853888912719896) (lf 4362477615) (lf 4362477615)) (node (lf 14430150809) (lf 891787499385962504) (lf 14430150809) (lf 14430150809)) (node (lf 1135043461982863588) (lf 8560172030501967134728) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 117108257235077) (lf 954870333587488792) (lf 909835981749305414) (lf 117108257235077)) (node (lf 16845856939) (lf 1008911876090232860) (lf 16845856939) (lf 16845856939)) (node (lf 1826911) (lf 1062972117538930708) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 1062950676525318156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 136350381572140) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6107553867) (lf 1008926169741606956) (lf 6107553867) (lf 6107553867)) (node (lf 7047274567) (lf 129757338239024) (lf 7047274567) (lf 7047274567)) (node (lf 17248821441) (lf 7305712375291212873748) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 765703201487142950) (lf 2483200005)) (node (lf 127555698213028) (lf 1008922875703066708) (lf 127555698213028) (lf 127555698213028)) (node (lf 8929206034056095482002) (lf 9150666037728258162766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084153425) (lf 1062972122370768988) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 122891) (lf 3441009) (lf 9002893911361545863218) (lf 122891)) (node (lf 1089973376418857106) (lf 8855274908481676066840) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 1004393985764278284) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 666609716033650700) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282175639) (lf 95668450738204) (lf 1098999263142838352) (lf 12282175639)) (node (lf 1564855) (lf 1080987063388209180) (lf 1564855) (lf 1564855)) (node (lf 15101304993) (lf 90166329475108) (lf 15101304993) (lf 15101304993)) (node (lf 17249050845) (lf 8560199054298754662412) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 1319063) (lf 1319063)) (node (lf 7315529803) (lf 9150422825756193669166) (lf 7315529803) (lf 7315529803)) (node (lf 1621361843598311524) (lf 122609640865874) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375377) (lf 882786896194338836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 1062942977795948586) (lf 2617319431)) (node (lf 837765199679471754) (lf 1080983770423492698) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916741) (lf 9150566962934502342742) (lf 14295916741) (lf 14295916741)) (node (lf 8255332403) (lf 630578719991365640) (lf 8255332403) (lf 8255332403))) (node (node (lf 5436219405) (lf 3375485) (lf 1062960575082758218) (lf 5436219405)) (node (lf 93696104730988573316399126) (lf 8265105198911463276568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130793) (lf 7305658327697637818380) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261025489527668744) (lf 131954482479132) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1630403) (lf 963870381587218476) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1004410480183771174) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 6272631656766815633428) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 1080963977066709046) (lf 4362346525) (lf 4362346525)) (node (lf 7315431437) (lf 9298140893534214635566) (lf 7315431437) (lf 7315431437)) (node (lf 8255266891) (lf 1044957722250641476) (lf 8255266891) (lf 8255266891)) (node (lf 3473693) (lf 8560235087493820203028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1253513) (lf 3424599) (lf 107764488110128) (lf 1253513)) (node (lf 1433647) (lf 1135043458626453624) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 12819300447) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867093) (lf 8707610875103090622472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 107212584484888) (lf 8560199085085080240196) (lf 12013756563)) (node (lf 16711688377) (lf 119852807585820) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 122607895740436) (lf 6510321693) (lf 6510321693)) (node (lf 8255332443) (lf 76971183046668) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946378251) (lf 116559171977260) (lf 1946378251) (lf 1946378251)) (node (lf 14430101703) (lf 1080969471201902636) (lf 14430101703) (lf 14430101703)) (node (lf 7852564549) (lf 945849386612178986) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 6567806583544469602324) (lf 8658067521) (lf 8658067521))) (node (node (lf 417827) (lf 1135009371618508858) (lf 417827) (lf 417827)) (node (lf 6510223439) (lf 8855364999165921312826) (lf 6510223439) (lf 6510223439)) (node (lf 7584194605) (lf 122609103142986) (lf 7584194605) (lf 7584194605)) (node (lf 3326247) (lf 882795691481890852) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3522871) (lf 8707745998485074772004) (lf 1597579)) (node (lf 8486322024707295297670) (lf 981897981551394894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 9298239982621621616704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 134155384815696) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946263563) (lf 3309923) (lf 129749620490288) (lf 1946263563)) (node (lf 7583703085) (lf 1116976278525018136) (lf 7583703085) (lf 7583703085)) (node (lf 2040023) (lf 1004418174752014344) (lf 2040023) (lf 2040023)) (node (lf 1135043461982748884) (lf 1044909887320621064) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 954846693886673028) (lf 1008895936929988632) (lf 945866977925791818) (lf 954846693886673028)) (node (lf 1573050) (lf 1008919572671741980) (lf 1573050) (lf 1573050)) (node (lf 778319) (lf 1004393987374891044) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 882782498147827724) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164982626875768844) (lf 138551552344108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829174300683) (lf 1080987063388209196) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040927463) (lf 1004410480989077554) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 8707664924895688933396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 1098969576328527910) (lf 10000343173)) (node (lf 127555698196616) (lf 1080980471888609364) (lf 127555698196616) (lf 127555698196616)) (node (lf 51132995624981) (lf 8855401042256591503444) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225898279995991730552880) (lf 1062977070374420584) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745222795) (lf 3539313) (lf 1098976173398556722) (lf 11745222795)) (node (lf 7852154901) (lf 7822347312344609701912) (lf 7852154901) (lf 7852154901)) (node (lf 67626072694811) (lf 1004400582834143244) (lf 67626072694811) (lf 67626072694811)) (node (lf 9150697582724241866934) (lf 9002677717688710758412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 107214866432028) (lf 8707854110164899299410) (lf 12282159239)) (node (lf 1441222253865320480) (lf 819750793317302316) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 876647) (lf 990882084351082532) (lf 876647) (lf 876647)) (node (lf 16980484317) (lf 990868890010124300) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269911) (lf 1116999921649516590) (lf 1269911) (lf 1269911)) (node (lf 5033730061) (lf 8265006131814288850990) (lf 5033730061) (lf 5033730061)) (node (lf 1908967) (lf 134155385372788) (lf 1908967) (lf 1908967)) (node (lf 3490065) (lf 9002893894868871446548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 101166478917674) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 1080987063388209187) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206611) (lf 9150666042126304673878) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662547) (lf 9002641686692668473352) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090458612383756) (lf 3506557) (lf 134152767570000) (lf 10035389090458612383756)) (node (lf 135801968418983) (lf 9298140881439586730008) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 1062926485121654796) (lf 6510321755) (lf 6510321755)) (node (lf 16712114409) (lf 765688905688498188) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416393367) (lf 95668450738220) (lf 12416393367) (lf 12416393367)) (node (lf 11953940565910645915652) (lf 1116992771199516716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925283) (lf 1004418176765280294) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 7305649324896429572116) (lf 2056439) (lf 2056439))) (node (node (lf 6509830169) (lf 864793393975787578) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 9150666020136072118318) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 9003056024455457079316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885804043) (lf 3391835) (lf 134152767569968) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 954846689523630104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672278) (lf 129755190755423) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131093) (lf 9002776794681489833992) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677893651) (lf 107212584615960) (lf 990899676335702084) (lf 1677893651)) (node (lf 1531963) (lf 138546786959388) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 114248065300118170422165562) (lf 1062926485121531916) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 6107127819) (lf 117660831105068) (lf 6107127819) (lf 6107127819)) (node (lf 8486466157489704943750) (lf 963883575726948396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 1099000916034355242) (lf 16443580645) (lf 16443580645)) (node (lf 8657969249) (lf 801722100888240148) (lf 8657969249) (lf 8657969249))) (node (node (lf 1466531) (lf 963875884313002048) (lf 1466531) (lf 1466531)) (node (lf 6510223439) (lf 9150666026733141884986) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 1004423676739420234) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391789) (lf 1044925280483147812) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p32725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96291fc3592295134629184d0a47b0d541b443b186b20ec21d5c35907550ea61ac83a88d3f07fc34f43ef8a4e0fba1f6c52707d90fce29383f285c70cdc17142e7866e0b9a174c33705d110be1ad842e86370cd418d421f83f6087a12ec1fd04b90ac60ff82b0856b07fc15a443786b610da218c35b0861123e292848e85c30cdc17042e5866e0b9215cc1ff05710ace0ff82b2856f07fc15b425f83fa097a1bfc35706fd0eb61ac83ac875f0d641d7443586b610d226cc52309b1135629184d489a7148c26944d78a46135a29cc5210a7148ae1ab922a8b570d6c2d551fb83fa47ea8cdc1ff2335462619b91888ff701343fd523b82a248e644687c991961f2291bc03906bd47668ec835e90f3224c43c481b9196206a91ac61b0c8d48ce235811ca46316141b4522f8bfa17fc2b2522d8316048a915c0690b5a0dfa914c0c3017e00921afc34d06bd489e28c87830a5d10ce1ad8432a44b111488352238ef61474261840d10fa21fc47288db111221d429781a308fd48863bd84f3242a487e0ec889503321f6e41c87daa41b079490644c383021bf420684c28a671464299521d8c2e18542b2521b866e04dc17052198a321dec29786c7242f2234464c8cb1191485628c81d909e614ba909cfdb221e110c8a052118eae1d7c3a044338cd610ca907cd1d1c5e110c6ef50a3a11e3e4422190a2886703e421951a18f0e46842d38564a41b14643c1852f234a0d02905c3590bd61592904c1b5037e05c23fec82b0ff907260de81c902e1481e0278368a40b03cc21a52038a4a148425a45ab8a46149421745a78b56169c3b6520186b603cc21951a18f0e46828ffc35b08651ece2cb80590b6e01c445588870f653cbe7978f3b07be3d12877d0ef21f60f7c88251fd817209fa8fdc5eb012e09728fcc7710cf21c6a147c339051d082e0fc858b041547de2b685b6a3eb188c30f8564a3df07d403d824e86931e5c1a451eda3da47bc79183bd1e9547be8f691ef07763c9a8f9c56d06bd47c60fc822105ca087a8f7c3c123db3ce479a83d31e393a061e783cb077243d2728ce511d0203547774e5181ae036c72851eb809604628f4c3350cba198418d51e787860efc88651e583ea021412751e183f24782420c8871081478e2c58696a3c3011c10551df8b061cec34b51dd8e7a476e2348698a3b3210c3e1c82b0f85475e0888198a3ab18441988299017209f28e9c777067d474628c877f081214c28e7c7f90fcd473605987850ed9472e1ab85270a4a0dfa8e4c0850499471e2fb85f3174547168e285790aea44528e2d01f0ae2408289ed1c5220615dc89e51c58ae215cc88251c381f210da169c32f05a50d0e195834280c70d5c03180c706fd470604683aaa37f20b4401c8e5100546f628c8531032e22d644587d391b61f4a381c8b510b102ce38187010ac902be057800d016546ee04683aca373427c1de9094a36f0ccc3c882ef069146d68929103235e43c2892d125077e0ef47a15125a24a0f5c79851b386660d228d8c17b098946be1e283bd1e3d0fc629380c707e146b604683aea3571c2421284d4a35346a488183d51e8546a61e983d91e3d44d679f913507ae43fa8d3c57d0bbe18128d2c8351123224c448434383ca0d0a8d1c6fd03020c2a8d0c6150ed9467e29183350e221db28cec1eb0691466e33580f9056946662ce805b06e91ec63f488d30f61465e41d88a306be19fc2db51958f0e1d028c9c87311ca1f128c8c79d1075463e39f8606a31b0984103518b862a073a458c8c31161462635e814305c9461e2b0854d06d1190e32186410ed946163348711056d460e0aa91818d9e45fe3e68893119945f6238811ca2f718643255179837206dc147876505cd45de30d828ea2eb0cbc09586a905aa1b3c40b88e51189048e38284d4823b048c007811ca2e745cc137826d1cb945ce72582711ce51b9604580a88daf1b5c372876ca2df0d648b751718c9e058408c464f90d6073c0ac81188c9319243ac864ea2df17ac04b83ac90d703bc07681ce800b166400285b70fe321ac3f843f18c4a0fc2146c339051945b629383f08fef16042c591128f531ea43fb484d910e213245ac8e5116921162c691668f3b1e744224005800a00042cc821090d7234445148579176215a3fdc3550ff51fe646887f88f471e8c4354007800e0004452c59706e51e7e3cf88a4901b1e8c40648478f3e211a3fdc58908f20da2144c33905111fce3f988d30ff545ae0b48118a2d323443f8516783f2082a8b2c5990b6d458e079845b02411ef6447860b91761ef20a0c13d02820092303c60b0a96181a8b0c13f0276009209ac135026600928afc0b9052e03823d6c64b0afa19321a0c32b06811eae30884030efe146c05c81e30a62222444787ad0f5621f43de88b9098a037c1e2863c8d3f03c415a46998d3e153434c5057a0023b7c1399056a00309bc13682611dd13fa6761900104d63fa28aed035200609c476a515b84e609bc78051598c7218d487250d7a2b2435c1eb90c8a2b30f141df90d0a2af07ec00c8557043d455616c82fc840f07c4103515383f61554157821ea2a3453c50682991351453e150829713751d763ae875b229b018403281cea29701241b45149808a0482018c031229200a40168ea8a29300c473080331c9100c60158031006e392a8a3c1e5067d) (ReplayFast.packedGroup 6 0xcb441087a70616049415282e4a663070426b532f8f3e225a995c21505160a243b2932aa65b0854147932b838e0b9a92ac0c724a94ab608092aca65301ac10685af04794c9e0249230a64b1f244188340a6470dec1f7530183b2041c9809214a4e3079493851b9a3724212990c54b0ab61a6a98fc041263b161c8b3531b86f60fca0cbc107032d4c6643f888aa62f0d040cd87d910694c5605d80dea58b4b141af53138c1e02ec8de53118be64ba2987c79325614c360358392a617172c30c92dea61322442985307841a08f23efc60b0fbd4c1643f885aa60714cc980d23902ad4bc630880b91112223c401860b1172475497880dea5ff3bec77883bb1de94bf642c83e0a5f71ad43b652f9872e4bde30983e0a5eb19943b652f38c2609f2978c26b0c794bbe0259166a5db1e7c3f452eba5d60f541e19082a5d742241df9096a5d302e430891bca5cf1e9c444852ca5cb13e43ba8530a5c7178412c52e184da3b9296fc7950c994b76460882ea5b7078414d80a525414b6610a82e7038e45da96bc797255d4b56004884f06e94b4e299923902a9493e3bf924f24814b0605092c0a5a3083411c52cf85120a3c30f825ca59b02bc77b47bb8f921eea965c1792593066c963c7d3111614b2962c7ef10854b0e3de8532a5830a7c05c824301be475495fc8030f6d4af60e38170a5771bf41cb84c4a5730cfc92d8154a56f02f41f152b58e221362959c61b2563172c32652af83ce0bd48d952ad82ea0662955c6ab02621202954c13705c949be307926ea54f3b3477282611ded4a9600782b4a547011405552a1868249e406f529f875a46d294ec7d50f920542470c71d0fb71f6c470519d8b96467294dc5cb0c914a661398ee4a52f060437e830ca52b066c3eb80dea5270604262529186f21592947c25b06354a369278530a51704b40aa525f833e497c0a752898c1e0f8293ac1d924e94a1e0f1860f24bb497431e5285831a1c4426b528386ee0fba940c107033149fe1868241051949de93b927d906a2244299527b8f020d0293cc7bf106920061a08275100220ca93bc783068149d69209273916a066a938c78306824694298526f81760f82936c179033549ae84483cb1df549a604680b0a4cf0f247785265833622d429852638e0a135a930c837117d497e3e987c6a4bb4964299525b8f9a20d292cc8911179495e30d828ca4ab189414652538c2609fa3ebc60b0fad49463d1883ea49f1c74926c8c11115492e3de80e0a4930ccc1a4524790821f823fec7fd0fc5488e83e907707ae3bba8fec7a7111147ce3d287e0a3cf079c8d951d38366227a8e4c0a30be61dcc0ea91bd81be18f43e088bea36318641f951af8c3219128d4c6f31195468605d80e0a33b186432651978eea13e4921518d88823e0a8bcc6e5015202fc144515f917218f28a3c61b051544d61868829112923be07c866b056d23b60fd91a091d715dc8cb47ab89be1eaa474c6a72445239e0ec91bc8a5f1dec29748e5a35244d2261c51b0985238e1e291e691b700bc8f9436986b20da246cc33123f9234e19591d291a317648e448cb8a3646c2461c1bb22f122ee3c9919c914b0d3c4524893876e46ba443c56f231909f6198827c849707d4125424f83ea093a126c1f504990e8e1a883a2910707848af45318a3214c21b7c34f06dd0dd61a7837485ab0cbc16a421383e6084a108c1f3042109fe198827e85af0cbc16b42d1865e0b42140c33105010aae0fb82aa90730cac8a3433f86560cfa19ec32b0679106e1a9841a86e30d3c1b84373869e0dca20bc353082d107e1a9841e88330d4c20c44c58a3613121f0c51f07c11f7641c87dc906f20e441b4829907220a240fc839103d1f0641c87c08367224c0d94871912621c23ecc8930fb1218644988609057224c44147bf91261efa3e6c8930f99002641580088fdf20ac3f747b590561ed23d2c8870f4922e645d88b890bf22ec42f480191762002437c8cb10dd204e465881290ef232c43b48c191b6236243fc8db10fd21b646d886c90ab236c42a482391b6208a408c8db10211ffe46d87fe9137239444d47a791ca1e9a43ec8e510f921ce472887290b3239442c482191ca208240bc8e5102d22ce45988c08dff230c37f41839186060a428c8c310a1202e461880a9013234c40447e591a21f923cdc8d10f35219646888648ea723ac3a948d591de1d4a450c8e70ea5227e4768752913b23a43a9489b91c61d4a37fc8d50dfd151e44e85469133226c2a348979132151a3f2c8970a8d1f8e45085468fc3227c2a341b38fc606ca3efc7e103651f763f281b28f9f1f7c0d947a78fba06ca0c1c7cf030500263d380088f4b1e9400447a18f4200223cdc79b00114916026847524790c26196830886170cb4185430d865a0c3223fc51d08fd120628e848087c7147c1f1441d86a61072921c5190a5d14ae28c852a8a5b1464296523186aa48c2916c5232459489e0f292268247148c091434983d60d228a5c3552295481e1aa9206a41707f4905520586b64812920c1e323a10d0e3c18342a3cb17648f251c186b247028e1c66b238546b61ac91aca30b07fc8c251a3865a468a8ddc359237546661a79198a30f01248c351ab8a4646aa8bbc33922ed1fde2c687f685170ce4145429186720a421fac52707e9095e0fe825684b707f412d425983fa)) (q (ReplayFast.packedGroup 6 0x105aa40c38b047d51fe187825ca883177ca20547d8e0a1342a3dc5e10c1151e62f08604a8ef1ae42b254758bbe0eb2a39c5eb075d50e62b4943928e34bb4103546f82da057c0e7546d8b32015c108546b8b2e01641b954698b324d32a33c2d905694e5e35e9396a8cb510c0905463898e4812a30c77d28bf0cfca2ed4510d950c9619a83330649516e37191dca62f075c98b545981d6196420e54578bbe1822a2ac2990421514e371869aa8a320dc467544f906e0d02a26c77d0681512e235915ea8931cf434c47a98f52210aa23d169042151160079443803602aaa20c73f0c1146f62f991bca87f09cc103543d8b2e50ee02c85b508020dcaa1cc5970c5e16d2a1bc597286b18e42da4bc185260a6c5e054338b2e16d2962c03b258a081aa18c84d0fc150be0059166a85b154c304542b866a0cdc19c93fd84b24ff412b542990361f3aa13c5830d2a50962ad8600a84704b49c89421a2fe0542a0fc6290b6950762c187390d29506e263842ea8331cec34c541780b201c2a0ac6012827156c34b44658cbe03cc23291fea79b0cd419993cca8230acc1588555002e087aa07c6310b69503699785b6a81717543f25409801e48f2a03c79f10cd50163d1884a8f57060437e87aa8f631ec410354038a3e02f40d95401866e0ce49ffc5ad00d2087a9fec55327f7005410f51ad8bbe46b29fcc04524d14fde2cb836ea7eb131c8d643258e7e0c929f6c58927d94fce40e93f18f9a05429f7c65f0d294fb6239914aa7d7177c30053e9866a0ce49ed53e7866a0ce497153e586660c829f1c58723c14f8619a8333063d4f7e025820aa7bb16149e753db8116095a9ecc59700b20dd29ebc59723ed4f562419200a7a703cc08f53d18b1211b49e7c04324794f3639d8320a49f184492753cb865a1bd444d53c9902e20b2950c78103c20a8495053c783fa07ec145442d885a123a9e2c795255d4f0e206839709ca44a29e0c78d0b92191a97ac66925e94efe35482a705a11c7637a871ca77b3ea49ddd0df058240423d5c2990f554ee605181d503354ede345869323e94bde05e92f6a5230e9494853b58d4e04b4240535589c21bcc3ba81d926aa4b929b0c1e301764d842995357831a1c4426a41778eea4d5a04fc09f02ee066a9a1c1eb26854ece35d82e8a763137c1cb83f722414c560f183ff26294ebe355813105a94ea617b93a8a75b04b4353847ea75715ec1af524da49a1c829d4c79123654e6e29993a3103e22528e3d39b238e2e7a9d3c1d902f6138c939d273248544d60bc81d925ca1bd489a53a596ba4e8e09593a18d520b5277ecefd04e609c47ff4efd9dfa09bc768539fa73e3bbc1378ec6a73f09cc1388ff4a73b3c5c1369014a15740c4855826d1e9d4e6e8e385f918d94e6627084f915ed4e5e0a1848e9513138454453958de64a329c9c1df02a94e4635386caa71f04ac0968b56a71b04ac9c4512da3da238c87a83d722594e2e2fb85f317512cd627a84f709be2cd2817c271205d2ca627a84f709de2ca29c4c77b25a7077c969538783ba234a9c2c33705d622ea9c1c40507f630d298dc0c50c324c6a9c0d38118d60ffc61b53818812100461a537f8c4a031c1f94d2384ce348a9a5c13126954df6045937b8bc2096a9bcc405080e31aa9bbc6610d354dd60bd84e723ad201637e8804a62307543b980a326214dce05181d5080a4dba9b8c0bb03aa0ffc9b7d2e50f7b1ef406f53138efe078c989536782621aac0d9881d05a5045608a811700491f7e3ef80dea587078c96180e0a6cb00f405451fd8a3204b48fe8532819705e419681d526ca065406580d30f9e1f240a653658faa1f443e487a7019a0532633cc67030e0ac29a6c05704254ce6312934ca4eb0a240e382e898cf466c9b282b2963717a412e4349869230746338b1b183a028c2f9871324e9319e14f8b78967306640d4814c8beb04140e981988693319c3b983330e2617d41a480af0c0e2ce414f8afd05ea17cc05181d5153e041475e811d0a023d2c0cf87d90a06237c5cd86f30e392ce659c8afd0be6029477f4b398be6028c77f45f5a6ce2ce42fa524f853218f259cd36716721c4c2f980a3249e49d605786071dfd493e0ea8773053e4ce4920924f24ea2234445874b0352206c3e988c1033e1c845af82bf05a52ce69b785f5967217d457e536f8e2617cc051933b015e181c9ac8efea6db1f3440e536ba53a067a9b4c7d7033d4d9e27a85011671337e05188e098cf0ccc3898b3d03aa028c280936718d60d240578607174a17e46708cdf1dfe0bd41758ae517ea0414095819f1d7a1f543e8811d0f92053406687a71e96140c0bd8c66a6cf2cf428080a303aa1c4c20292e511161f4c0cf810515ca02bc3038ba50bf20bd478b53658cd213529b1c75f230a0b929b0c3e126bf217c447535d854e41b29adc4f103be4d5a9acc299053e2d329abd24326ab493438d5353817602e45e4528d8eea4a329a8d229051d4d3e1ad835909a54d36063828e900b090c8ea880506194d2e35582d2a6930fc48fd9254a68f005c08c53458fba218a3ddc7bb02994d0e3cb8538a6831d543ac933f89ae4cf60e0916ca6770bac8d987570eb24cb299cc29f17412016411880491c305e437a88e103354cde3e487cea2bf05a408e45f58bea0a7c20487752482493c447874d22bd4cd63ed871aa667) (ReplayFast.packedGroup 6 0x7343b4828f0a42148c29383a91b162f5c71584df238d38ae70384b91c552f5e5ce8c69052a2f5a6c5cd8b0782365a719cd7d0fc6148c2938cb11a2e343c8e083c11a0535f63f1949727c632c23f1ce33292638cc3f18d7d29c6539423394c8a9cb52c4a6454e38fc635f41ec8d0ea9930f5c67d445f88be4bfa6bec7e31c6635f41eb83d11b9552e66b8922b1a9d37be33f8c508fc738cc68b87e31a92148c29383a90a964bba6bec46f29611f8e7198a811bde53243f18d171c0635f4a5c8e2a9c07149429385990b2e535a6bed4e3296e35f42b781f10a46149c70185cf0751538ea5b8d7d006615bc3f38206a3df006c08c4e0386a61fe43f291ef0cb2194c17f8dab1c06391a3f1c7e319de38cc3f185230a4e0ea42a583d907ae36449228d86a99338cca5b87e31ad535f613982671af937bea498e328fc738cca498a8129be1fa43cf856f1c661f8c675940f1a2d1f8e3b4875b0c8e2a04a7187e3296237bc71b83d51bb537be1eb83d91ba51f8ea6f87e704da00cc0f885250a46149ca5c83ab075201e400a85cf0aa6472c3f1863117262e645c1899107b2388ca648de88fc71fbc2b781f11c6e38ac6f783d506a6165c6ed87e308f2194c72354e388d652a2a70c0f10231537e019856f04da081aa6ec58d240d536e1ef8d12a3b310345cc4e33a3b252a471951d99c6611ac8ec54d98ade081aa6bcdef24563592a6ac5210a4611dc28754d38bc209728b2c46122c953462cc8597299f347c9158d30a99b0d4c22088da88e7148429184730a1d47667198d0323b2119ca4783c51a2d47661df8cfa9c6747647194ceb8a4a149c2cc859719d648ac67f51d9a3b20f0c1e78df6a997149429385990b2e356c9158de0a68b4d141f054c9882a0db43cd54c78f8a21cc24052c387fe02ec96153f1a7e22052a53c5250a4e16642cb8dc39aae48ac6e154a18a4a149c6b3922b1be5526e292852329354766a508dff08de4762a50cdff29424764918c04d246152861e28e36a4b3149429385990b2e35849158de8a3b30efc6e94e438bc2180a71fd2590c7938ce68183c31a1d385e25c94589c0719846ebc0f1056d36ee2c1873b28f536a62c58d938082459a66ec5230a4e4702540ccdd150211a47198e171bae0eeca534d1380b616741b94a8199ba14842928a81028e12d43718dba99bb14842918e171bae528470183bb1c66143470b8dd72942380c1df8cdd1b2638fc72191d91b52344a8ecce171bae528470183bb08d638ca70bce17298e33741dc83d123b1531e29185272382380c1da8e33298b119ca5454c3886216ac00b8555239553060ef877b2486485c36754bf88d6142a8ecd1d91c0552ae43b87cea94704b40ef8775285b48ec921405f80be472a563c54d28112a0670b8ac71c060edc5404e278a9250b26d4c2c129552a0654085250a46528c713835b2386459497f8da8a94738fca51948f1c65528ea518e43158e380c25c843d297d528e71f9495294638caa4ac5210a465252a51cac71c0612e4a5f843f0876528c68954bf8a42148c2938c4518460ffc70b4a8189562a02a5ec585248952ee39f8510a9731494291852707560ea400d855b086d2b1e2918527158e470466e51f1802a47c2a5bc5230a4e025c2f583b08a1f1cf42874ac7958e4766a498e3e958f0f5c6eb8ac708ce52c2563c3d91c652a062918a810a422b1c3898510994b03a48ec8112958f2a045638e3f296e364c65254b7a9522a026d4cda91a260afc72154b18a46149c1d583a9001a152c91e4d93a9420ef47014d458e8e14c256fc8c90d9d2b1e29185272926380c6a28adf072e2b1a6a2c73f150132962338dd695c7162c8f04a819c6614842918a811b761d8c3ad8ae31a8a52c43a093e3045a33746c980d3194952c65718d451c661cec2c58e3f23c20f6466e4ae39c662b8c39d8e3f296236ea571cae31a260b0472154b58a4a148c65f54b18a42149437184b508da0f4c6eb4ae3a2fa52c46a28e4315c63374022811901e20af46d44ae3a96235147198521296a52dc2718ae3153552de2918ae3153152d65718a78a9670c3c18f54b18ec61d6ca4b94afa7be1d02a56c04d08de047a571c26d1b252a065408ae315ba13e456f4ae389c613b457154aba7c63512979c0bd25e552a629185210a19529ea508e02a94b1da43ad864ca9471fec6eb54a18a46149c8e0949319ba0f5c71f549fa4b218fa96ed2dd0e3552762ad8608a93703cc21b4cbb99763372a4ac7390a154596292852322c9515607891eaa5ff197c2d5516581e610c265fc35b238532ee2b69495292620ec41e92ff22d221943cf8cd922ca52643608cc1196232fc6738cbb058232d265dc22d044232ec6408cb70b32015c66ad4550b6932fe29185270e76477c8ee86990ab6197c3308cd90872335465f945909720ea46664cc9999248ac65b549988d6523aa4bc58725dd5256a4992ff19b2523c21c846b06be00e465854938a46149ca48c5df0751523e29085230e7e142a8b2c56d0a4a149c9eb8cc92456459465b52ff87760f5466652eba5d64bfaa46c4f50d96485c92142f983ce0be48d9548b83f607e411b54898a3213c433b852f1513485c3654a8195022a24541548785e20b9a737c05b0421398e411830a9cc3398c15e82bf1cc1398e73182c11cdd51fe2f0947ea90b0c3c8fd5483a80a))) (q (q (ReplayFast.packedGroup 6 0x36da2a0c7af0f3a51ac1ef94b11bf512ee25f80531a823284709856f005a12ec3d787b50f3a22b4a1d44bb994201646dc84bb00e112fe25f8e3b088a388a25fc44b087e38ba0a5c3550872149429191c325fe052c22584799a9a072615d8dac8297350471d82bd1b4d044e42687ec81c710e4903407f8eb61484292876703921bac25a405180fe02dc028856d097e013c2b3923d00a215aca50856d0a810146028807f016e038c1c08d5880a301fc05b814b0a4e149491584bf0226014423c4113a7c6524c66483bf1ab501462938525029648ac25f834d00a210e40898c9911b620f43cf8053281e35420a5cd5900fe038c05b405180fe02dc0288d5901c708846d840518b5e01fc05b81c5022632640a58de506a6038ca50858b0a860144005804f239612fc2aa88db107a1e7c2c8869a80a301fc05b85af038a038ca50858b0a86052c6f2835302263264015923d097e236c421883d0f6a1e7c2c89203028e1a6c2aa80508b23014c36091f68a87052c6f284430a85038e0a58de50b5e01fc05b81c5088a052c0718de48297149429194c281c70d5c0a585af00fe02dc0e280e3022632640158c750a2e0d4c2c886c10d86480c0a38381097e532446d45918226326402985b71156210446d8543870212fa05bc5250a4e533a03fc0b72942150c0898c9900a616bc2c88479057a0b0403f8cbb1b611646016856f281e09bc2a2c8ad0fde536223cc5250a4e535a05bc5af016e11e41a845438a4a149c6c4922b1aa111e66588db0816f02dc15d807e816f36c433086e30a4a149c23c922b016d150623684be88f319848ef856f00a635446b2940f25da11e205bc113193200b46ac8d89016e0b64069855305663324a5782ff061e37846b8888704c2473c8f244bf8a4a149c6e140e381d2039c0718de50cd601fa25dc14729a111e66ac8113193200b42b794d9287e09a46648d4f01160c3c12e82b70aa6005c8e541138712044a071c5250a46038c07484371bc9052e29285230ca619546f291c300fd017e16c869e80a716442cc859700a632646d8805f2975044e6ac82271b6102de3b481cd1ab20b6415a82b3002e0c3c146821e80ab11e408f40538b2e16642d78da100aa528402987e3038a0d446648d1702d2011415e94e100fd014e2cb859900aa528463d94a7005e31d42ca853b0a82145c22682bf06be20ec42188650f861ed403f94b51bca014c07494aa80a716642cb805529420afc03f94b51bca31eca53802f0a7611341af883b10ca150407f841d0296165c2cc8c7b294e0154a50844d01fe014c63a81490a2e16542a0802f0a760d7c41d8865057e01fca5a8de50836120443d87dd10ee20f43cf8593097a12fca65889d29261b14701862d0b7101fe29285272929014e017853b06be20ec2a1854500a602dc3cd40559b42165c2cc8c7b294e00bc63a85950a7615042a185450a4a145c2938cb119d6538c21c846908b20d7c92c8de5107603a4432841b083a12e425d94cb296e01540a58149090221ec3ee80530f3601fca5c40558b32165ca7184591bca11a492c8541087236846588ceb01d231eca53802f0a760d7c41d8865083a12ec20d88430f6a1f0c63a85950a2e015408954e38b2e16646d08cb119d61b8c63d94a7005e31d42ca853b0a821484292851725fe12d46f28147088603a41af94c99076210c43287c30f6a52ae20d841d022605ec02ac07103aa015402994ab090136862cb85991b6131ee2cb85991b6253241c085970b32538ca50846d0dc6162434d86611b420aec63d54e38b2e16641608c7b98f6345aa68c5210a4a11b437184b4a99316bc1a8846f22bd31ee1108d5898eb14942938c7b245631d2a5dc2271ab11a3e3478328a92b36849158d529bcb14942938d5f24563792028d1cb00a201c264cc5250a4e32649158c8a9b6314942938db124563552664c5250a4e332265dc35102d20d440788cbb22d7011408c4cbb86a21f8c65d94ad198935f62ad854d0c11345e292852729a1340e078916a99db022c12d4cb18dc605a4238920286a307143f18a81196233a46be8d1706a215bca4d8cfb0076340c41e879f10861fbc2c194e319da221c6774d038a4646b4681835f077610e4a4a8d0ea93711b499343519a3a526c29187e3196235f468b91ad1a060d4454081c519d215bc0f88ceb1a0e52ec67d85852992225c3cf8cef286b15bca1a54e38ade33ac2f0941f0c0953266be8d170ed21d6c2e7864d0c0952ee29191ad0766340a6bec7e31962148c2938d7d076e341aa57c5230a4e02341d84d7da382340a0e2ce331afa07149f18d16838b38cc0e294af19f50716a6281c4a95f38cc2938d7d0a4647041de8d02a937149429186530caa342c65f8cf0a817148429194baa3d711ac2864e33838a1484291850d08d607126bec1c50fc632c4235915f19812f5e07881208ec7228c3ce91988e2b07d42b4940a838b1d8c3ad8d7d1c6652bc7198d7d0fc62f5ca4d87150ed21d8c0e6875b038a4784110828f06520c9c2a5854d255e0bac8f5869f00364a3a38accd919c61c549ef8ce6a9371d6c0de91b306512f5e7198d7d17ad38ae0a88c69a4b60cfa5ebc7690eb6191c5408bd71b0631a43188dbc98d336e4290852318d2137c6364bd78ed2073411092ef051e152c2a6949b17ae38dc6c88631174e362e1498be097af) (ReplayFast.packedGroup 6 0x1bac5d2876121d219e433f8ba717161d0423584ab15f63ec40828a9ca5e3489c974d1a5107149f63c1927d10714aee11680af25764b9606b80db1cb94aee1168ea0a4ff041457d52798a121d0237fc6ff0c72437292cc2a116f11bfe057822d0dfd226614c8b4c8dff18e475045d78bae1bfc44c520786762a7c5af8b85240e04ac28f831d15fa46fc5b54ea19e86034c750524185322d3a903c3491751480e5c78679171947f6a218118a387479431287610eb22de433c867f23862dbc3a08507075246d28fbc1d326d5479614c82a11681472e25d8328a3870a845bd51bf820a032a89bc143042a0b9a862c2151aa142e60868af2a1571aa4367504787fe2e0a45bd2170a6518ee31d86cf119222da822c88f117218ea80cc29716953e7631c902a9d973b2c80c83c51d913b2e1eb83bd1d953e661e483d11d913e5e80d83d71d99383e40b8e0e9dfb1a0c33f8ba89c670e342c74e2389522e2a707c8c50d95335602b883b107a45a43cf8cd49c07005412d4de5850a0962475c34d11d5370e28e93669b6f077c9814db183be47f26d6c29925d1369e14f92f0950f07845434da18ee252226c4c569281d35fe27093949ae30ffc9b04d659dfa42aa6b1c401262535863ba935a958f101c988459f8b3e2b1a2c9c1e30b25113e271844e9abf00cca1f4d5d8ada48da6adc3312805356605e92f89aaf060495d452f8a3214ba6aac77b22e932d61358cb484371e548d9413f827e086a6a9c02d29b1354609b9486885b1ad42164d4f88b64f5268bc1d925c9236e1a688da91a307d446848bb866622ea41cc7831071340e07e8e32801300246b14ceb8b6a165c2cc9047208a0e141df904299930fec05d81e111a649e406e4cbb81ae036c7254cb7809249a265ac07b0baa0932658c4c7075d327e02581209933167c2d0876c99171aa41694c7b846a160411e4c758116021c1464c238a624d7c1f14b278eca1d84336921c958f176c2be85648437086c1734a87852e0cf48df88d8842316641084a17942e0aec16090be942f3f4c15e8f989237246c15e82bb1f85246e7cb82c12171246648c90c505823e7248cc2bd05763f7a43dc1dd02a121c60fd83570b5a02ca3e1c919123615923dec5190a3a316a3d9ca87021a2c9a3b3c40d09ce3f52362c2a7058d1b0e32682390c2e087a316d3e30c9118767e69027058244da2d5c61d0ac9164e14c80b908121ef492045918176100430783e28a87132c1d745418116097225fc0bf254512ee3ac87610e810be63c882f888e705cc0e0927e889f05ec207441383b20662207c1d903350e863bd9390873f2b1c21841c99c1652dc6bf41c585820afc694414b91921b2a073c30f05c9038e2c191df0e76509203fcc2707fe3122004c5af00121f8c0e28351196e347c022807f1ace0af46a98d031aa901fe6588d54801301442d7807f0012355c2b680e306be210c3da83a101ce359c0a58d550392505c645414b874201fc02880091aae16bc071856d06be20f43cf814724061b049eb40e780fe00246ab85af01c615b41af883b10ca052c6af80e70ca61074160839f1a3e103c6ad84b91ac21cfc1de8d64873f00246ab83a1073d103e03f80510012355c2d780e30ada0d7c41d834f00a6148c29394b71a9e07d438a87e51aca173c2c383b1001a459a1cfc5210a46149c285839f1ac10e8603f80091aae16bc071856d06be20f43cf8053074235842078d650e7e507c303440f8296357c03f80091aae16bc071856d06be20ec1d08d6108d2359c329840f077a356a207c051069e014ca5b94931a9e1c546b243a18012355c2918527073f0eec6ad9493238235941ec8cb6801300242338d611aba0ed46ad8cdd196e524c1e88d648013052c6af80e700fe01442918527073e4f446458d5d005652c46ad83df0012308c2b484b91aca523c6b0400980b20d3c02985250a46149c1ef8a171842308ca358413109e211c00483a1112d0e7e0a58d5f00fe01441a780530a4e359c2b586531aba52c46ad83df142e0e34645839f28d6173ca18439f8056014402c814b1abe194c2b580e700fe0d3c02985230a4e285ca358c23109e211c004889700f20e841d88d5a82971494291835b2386354c1cf92ff02950e7e292852306b6470c6a9845902970afc6b340e78a4a148c07480e71abe32fc6a940e3807200ec0e28d1e80ff014421c80e300fe052c086840f1b5e07241cf440f88724bfc22484431c46516c6db439f88724bfc01b856f1b9e325421f87b31ba61b048ee41c98a421494371816f0969052e03f80e302960b046ef414b80fe038c07e85250a461134907835b2386072203fc0e30b5e052c03f8d2d089a353203fc07f073e11341108d66873f08846ab407f887203f41cf807f1aad0e7e21c80fd089a359c03fc22300fd052e0a5843925fe34f46af82211b6d052e0718443087e11146ef8dd328b636ba081c58b28a5038e07184390a9a16ac2c494a9097d038e21c93cf08720144292852301c6052c8a58103281210c2081c103193e11142398cac820703f4018843929620d740818cb501aa34e2081c05909b60d3c02981f10ade0434a0b87b30f5e1ed4360879d115a51ac1ba85b50d4e1de416081030d961e6c4668871089e103c3f2839f23ba382a0a5c439029612fc25d843f1a7a327c707802d00b21504038814729a2)) (q (ReplayFast.packedGroup 6 0x322a377c6390c6a3f72319cfd10c623f3a2e8c10d0cfe0b22066c0cd0fee39c488585c500ee08dc54e81db0c662ddc9248b9f15f617445d2877b00d64c045c5838d0926163c5c9866f020a508a2e8cafb00ee2a742e2898d1322159c3ac87650d821bac33785890d1a1a448be8389020a2e9c5c58f5f1ed23dac7ae8d610dde4f5c2cb85d1265d18ce0ed829716963f945d2877d0c6646fa7f2c7590eca3f94375510b8b8a08fa738c7f7019a1d64738806b22164abc17582f7153a47f65ae8ba50256470c0aa81d315f5470e35487c50f9a205c46682d3054e2da418e8ba723171dc433c86caa2172ddc8858ba500d649fc0b78a9ca21708cc17d8a9d1fca38ca738c0cd015e32ec76680d31ce1433e3bd81df0a650d9e1788b5d047208345bb8761042e0a141b381d715f50d9e3548b770efa153c19f8831106a206c3ec82d1277e0a945b4831b031206340c2832915f62e64012937517160d9c349858ea0530c6c18f4fe58cde1a343488ba717164e1c086883110260b227cec5af0d9d3a9615f8fe49d3f01148fe406780ce4b3c8c582889d2f1fd442691988fef171406687f69d1b12c425782fc9ccf0a645454e2385322cfa3fbc7f71f3a40c23fbc6350c6240a237fc49d16e118ce9e4833e86eb1f3443083e3034a05420a4c8c5119e205c41b82d503460cfa07fc31501264b3a066c7590eca162c2c08375019a03fc0a486eb23662e940f38a9d15f604148738faf0cf248cc25d8ba68293162c2c082f7174a08b417a82eb153a2d74095854d1cce02bc3fb8633173e1dec0a4938881ff03341ba86ff0b02162c2c687610eb21d945bb80ff0dd62e943be90e7219e19e43198ba7173e1d040f2883909b620d41e4930881ff033437f837516ee16042c580ff174a08b47118a9d05e22d743548b77174a1df40f08adf867e2b7c4184e23974a2ddc7118e6781ae036c0578e5a9c4702bc24d8b9f0c661fde7a880d31d4918ce3b087591c45126e0ee927c81ff16042c682f316ba03fc17d8a9c81ff077407f8b9f107249f441a8891079a489a07fc12b03ba129424d8b8b17260434355887b0f8a1f1c3e48873102220c423f82c911a610f42068441174e2e64282910a819b033437f83750b0218d486d40cd8dfe0dd40668e9e81b31dac3b482b505660c4407a81ce819b0bac17a8209045a16042c5858d019a3a9474b854d26c247f497f8e67057e3a32066c34505ee0bd417592f90c6618d407f8a8d0532033406c86a915161894549858b0ec21d6430686cf119a2244430853307c22a6c3fb867f0cf22a5493c8aa08fef0ef43fb40ff868a0bdc17a82eb25f2082431986350b02162c2a680ff0291229e03c83ac8293470c46688c5118e22443e6881710220524164867f01b214cc0a8812d02562d5c5ad849116a905260a480d301fa3d444538679057e0acc645831d16c103fe06c86330c6a470c46688910a66470c46687cd118a01b403780ff16b6128c24c8b5516ae500e33f810d284503fe40b8567025645d40a88c8b03e6043407f82bf0fee0d341af883b0f3601e405451c38d9e1b4435386a90cfe2d5c2498b549d3f1bfc1ba822d0c6a16048e18e9ea6c30f5c72d51c38b161bfc1ba93610c6a16042c6854b05421b0406980af23863d429eac10515dd4e963728288a6c318cc31a9360a72b48ec2995361a4b20bcc17d936126d70a845485367821a05429b0c2a101b22d4409584af09522dd45b785332627043491d4e93863a0ada453cf511d760afc78443758dfe16042c5858d0eb21d9431883750dd62e944539361153a18c498980771d254d862c6858b0c6216043b287590dd62e94453936116ee49245cf877b15f604142028db6a6c318c493fc77d03ba0cfc41887c924fd4d6e35486caa37f083410a93a4914f01ac63d820d0c621d644538a9d255e2ddc8df90d3262719fc2558b8aa37f2a742588b9f03ca0f2493e48a78eb2229c5bb924923662e7c0e8877b15f6036c06981050a66223444587c90fa63a660a881a90329229e3b087590efa077419f8831106a204c40d88c911224e8c5ae88a70cfe19e45c58ba70e82136c2849243173d229e16282a5272246245c943758dfe18c4116837505ee0bd417588a71749394e2cc85b4914f18c454e8b5d0256162c2c688a7015e3a6406b83c91ca53a6631887610eb24e345cf8e991c4719fc33c8b8b24f22e9a453c631153a162c06d80d3015e3d1433f867917162e9c251831d173e2bec5b48519237d0dd637f863116ee388c5d28375153a0bc45ae86a9114d36260f2927c914f1df41958631131a26442b3860d052e07845a5833f0c4a20d44168b830f7e218428f889b114e0fec05d80dd11630f141f048a78ba202ec31880db07c6165c6c488a3114e1f9445886ef0bf50dd637f863106ea2dda988c105033d0dd63188e23174a1df40ee833f106a218441888c90f92159c3068297169618945c1837524ff49fc0ab467387f603721bac0bb0c6226344c880db00da0f841f185d30b2e3624451879d0fca0dd433993909c470bcc17d8b5d153a04ac2578b9f107220c43e4887b021a388a981c1dd01b649f4872c4af173d3a6672f83d71d311bfe2c086ff26064392435c86b02314c0e2c0822d1d4602bc0698f4ea5ff510c15a52f99132189490352bb85422dba37fc6ff2576162c2c087650eb2) (q (ReplayFast.packedGroup 6 0xcc31a863120923d046af87e70f3a344c1e2911907ca448a019c3dd0ace4f5c01982070fce1e7448d8639209a344c1e5911d070a444248dc3dd2096344c1c4911a914f0f742e282010a9a159c2a4823f04720bac10f800b002e0dec15a839306c2229c08f884f00621fbc10348a78b120d8408f8e61123251ac48d45fb8b8a152c2b385490c4e09dc2fd88a70c6a18c472d82851e82357c3f387f9196a41a272dc5671e82357c3f387f922d232d482490691cde45bc88c9123070a224a453c5fb0a96152431385c521b6171411393d70066035c2b382070fce45a413b913920964b3c88d83851cf602fc144916f236917ee2a585490c4e09dc2e282010ace08e41428ea10c62396c3f387f90bf63b9c2ea88a69d4350ec7504e7b8a964a7a2fdc277050a32d40698e7a8bdf08042f7826f04da17149f845efa3fa0e342e291e50c4a09dc2b385ef0066081c3f387f90bf618c465a83c507ae43dc8b790648bf70e248f286251cfa17142f783f90ace00cc13b85fb040e1f9c8b4911b22724b3c82545ef8b8a479431282770a96159c9eb8631287e3c943f387f90bde0ef44538f3722de3b9a9ebd3d71e9d50fe1038d5f00763c929a2d4470fcd47f610091fd20022f0414285c5047147f6100854b0ace479413b86251cfa171411c828507f247f431885ef1cb61f9c3fc88a720d1396e1038d5f005a396a453ccb511a209344538f369cbb00b40198e5ca3fb47943128e7d07f23a828e7cd5f239e32d273ec2a116d939de17582f723f9332654e8b5d174a0a8c0ed93a30256202440e87e90f9a081c0168037029922be73e82851ced17ee2e2822721b50d9e2ea8b4b0c4a2e0c05d82010b8a08e410a8b5d16ee0784195823f0ace18341fd8367153a04ac9a287f90fce22bc10385fb005a33229a2c51f11a209340409344a87718e406d8ea29cdf1674737436785f60d9c5d2542585422d42a0fc7c50e8a205c16a540f90121fa410352e989ee4ba42985409906e20e2730c2011cc239ac15d8e8e9fcb3f9426b41a38ec21d6426d84f30e821a4c5c5419d833a06840cf419189422e4a0abc1d5065e04ac0a687c50f961f2440b87a70c16223416a80dd0e8a0644298415382ae068c0a953f19aca4f5e31c8f42a793028c45a532f8222488259cc1d509f2345c45a888d1116034c3e487d3167149fe0d481989bcb128c34c48b589f2345c45a819e81cf0e4c25080cda456018c14440678eb20334033927f265e46cc0db93c9015e39b49f8805d8a9615243b2805d050a3794073821ea793163405793c901ae3c5c1e48f0ea65f0334997806727ae39b45e0828527e3171411b53d78b02162c5e086250eca1d64375936121b64f24811867f053648a42518c0ca7933c4c13890dca65f0334033927f265e17149e453cb853e408a9e4cbc1046e0a1480a93a584ca3faa997c22317824c2601e9309007a4e9293fc067019a152c2a487590eca02bc93f91b3036e31ec99785811cda0a146f2825b061e0054172821ea65f31ec11f91f1a3e24cba5efc29317bd47c62a585490ed61d941428de5061e47c412d532fa65e3c5c1319060a6c33c6413890e8a65f09c41328ee2a4ff2f0463d8625050a39b42c68581072648ac24c90db24524374132905e97830a7c5e050dba2b2437431890da9cdb49fc73652b983ba4ae2967c05b04213d7e04480a880cf019c11680cd1ebe4b3c0338075044e45e42a585490c4e0e2499780c101594cbe93483eea0470a6c60e4ec99d92407a769d01f1da60efc8114ec984e23b22967c38d259d4c2605f80ac9ebf3d7c93c92ff81164d92967cf99203e0f2c7695279a05609c47664fef831a0c6a65dc3f71b11019e0338cbb019939b67f782631da532ee2e2854b047249e465d828501b639b2739c81110311fc62cc946d0fe216d265dccbb01b633b4736ce7304ca39b293fc27104ca3b0273ace611ce949e68158f5f04e20a146768ecca4530a6c885cc0707fe30627afd02b04ca3fb273fcc0d1b123122738c7610eb249e22e8c5d1021a4fc25e7c12d02562fc240ac679151214ca240cc1d183230340f1877b0cfe14cc4468813119217441d08abd0942304a033cf5f0b021634066854907260dac885834500ce12bc2588499094608841758e711fa20a4c5ef8baf17a62f3c09586a90ba2120443c881480cf442c1a2858d0b020e4c1b5858b0eb2088410492af05d60bdc033862506ee3f441498fcf17be2f645d78bd301b604ac35494c72725019e19d854f0a9a152c2a4876b0ed2189c07f80670926122c24181cf050e02fc9148e7f063a047415980fa9cff0d246f78e7f01a6036c0558f449cff3a9c1328e7e9bdf19e46f751cb84e23afa885c58d0b020e4c2c58549178208848858e710a6e472a885cbc10c4a0dac306910b24fb0a6c60c8c07183a078c05d83ff0ef60f8c9af8532a2172f042a482fb093e07b403340ff838203fc1444349869231ba3d0c6790ee202ec28f81db0d96233446287cd10c206cc9e5889b02a205541f080e501061bcc082810900da060e0c187a09fcb06341934fd185262aba3eac8130fa93f3e1498bdf175e2abc5ec86ef83c61aa4095877b0ddd3d7e14f80cc9ce30e4c24c80668ddf14cc44687c91036232437740678c4a1dac3b4837f00c6005403346ef9916054415f86ca8c671bbc31947f7854e) (ReplayFast.packedGroup 6 0x3f3e3778aeb0caf077c299888b0fa604149ca8db70352034c0ca41578066160c2be80671d463d8c2f6856703a2055c14f863b8c1a2e845ad8989130a2e0457c85d7820a02ec200851f0d5204ac197877902a218ec3d087c50b62205c42c87a71136322c1f0830502f6195c2eb4157853e055a7b4d21f0a61055e204851900ce00cc2c1857d1d463d8c2c38f69047e08dc0358fcf041a2d7c57e8b85017604140ab4f69868a019a7b1c0670066161c2be85831ec63da4175823f1fd63cdc7f8900b97be2e927f8c4051f9d3cde79b8b9e9f9f01ac2c385830ef63f3a7f5d3591cf61de403585870b06100c7e7d3bb1b6d3da6019857d00ce161c1758215046d3d8e3ac87651e9f0bbc3754ee79fe2098c76a4b1396461bbc5894be596aa1bbc5c4491992322f9477390329ceb285c8168f63057e4022730ce611ce91fde1498baf176a04ac3fb47198e321d2c3654ee3828e3f3a763cf4f1d8e09847714f4f84da098c7f54f3785262f62796c29316193c965d28b5d15f604ac8e18ee983a604140a84ee7857e0b048054edb8cf22e8a751c7590eca0bdc3754ea1a31e4d0a711c29f1c4539ee14f8299169139e674b8e6e92db19fc90947b382561de49c693930c7212063e688cd2155039e0a381050f6501f63ba84f12485019e03e80e700ce01dc24087cb85362af2240c06701ce2f04312807d00d600cc2be85830eb21d9424086eb05e6127c2578bcf0536301c60c80bb03b648a49c987cb0c1619ce05280dc8903019c14d807d00ce039c0358481163202845e08625180e076c05d806b0932304c09681550f96182c339448183b62f043128c070176408c60c92290ef64b4c299812d111e304c30580dd092609b4240406780fa039c5bb8297169601dc54e806b12da2e7c57d8067095e2e92033c77d00cd25b63128b8307fe126a4b4d19302a901f6150829f00f917ee08387c702531f4c0ce407d81ce01dc9b581090c4a39f403e840100d604a424c8b708253076c05d812d02aa1f2c30580dd01462bba084cbc123c901f614f80e7006615f42c185ed054201dc9b591e50c4a39f403587590c1a1d945ba877f081201f492c86eb05e617ea03ec0bb03c610243bf896d12d216e465a8d710b62222444788590c16164406e807d271236dc09681270252042496a4e778f06079497448e78352239a72ec12b191533ae3bf812d115f13bc0ef93130a61064626b84d1030e47fa073c80b0c4a00cc2c285870afa08e44578191053633ac0c8880b0066161c2be8239050a18942c280e70726126491540e78b0e15f411c82151cb608342c285492452039c7194e5b85362fa2719cc1d157a3064707c77b1991357e92d887a99d70a7c0c84cc983be4e6a65ac77f0a6531a6095815097cf1dfc2954be592323da2453c4f724c918ee3bc863a8323202c01985870afa08e410a820d047e229c5bb8b5d03c2064417d8a9d02564c0c95c941f02a906465bb81e10b0e15f411c821516ba083411f8ba50efa2f9419f883110364ebc0c84be5842a0bf2453c80b0066161c2be82390c4a161445782a1101600cc2c3857d047208542c28549114d246e258936a916b141426b48a7850a083431280e7072648ac24c8b751522077c45348af8726127c91548a795222dd45a88b6d16f21dfc1fe939a90172f048f287eba0322dda3f3c105033900ce2a880328bf736dc969812b025a2f9c086849517c916e63bf90450a65150e33f8e0e8a7f13ec390437b89ea2e3a1b3c3770c4d068e99b815080cf07740828c6902a5019631c918080c345fc0aa405da1ae3c5c78783bd1e2100ce03382010eb202bc2e2806120020194019823700ba0a140db91b3178100ce137826d006608042e28d65200201942b382271db616642da88a322d20a4c136826f1cde0e2479640658a96152411c823f050a2f0412d82eb27f5018603380af006608040308077153a076c03281a3052e2ddc1b39249080a2e7a1b3c077153a01ac2e282eb05ee2d745d2812b0d5238cc5d2866f05a22e7c8ee934285a31dec125c15522fe1b2a0d1cb4b0c4a0fec5c1406580ee2a7403580650c4a2d2c14b80b916ee39dc9248b9f15f6028c0ed80dd0f72182c3e9888f1a2e2e9c0d1931080cb01942a585490c4e09dc5c18077153a076c2e285670496089c1428f13239e417a125c06b0ace183472d824b1abe1f9c3f487f90f3e32d467585b50b3245bc81b424b8176037476c87b70b3221642da83e3114645a473740658b8a159c7a1913929be1fa43cf85b50b324374113904a80c3019c05780330b8a08042a48759047208fc106824b0c4a2d2c14b8b77255e0bac17b8a9d16ba087c5d281db02564e8c00a806106f6019440e87cd05a22e7c37780db02a90b462a5876b0ed207ac9a183ef0a86073a125c067015e00cc5c183fb0eb2159c03380af006608042e2823f047208342a585490c4e09dc10a82d117060a145ae824b0bf60d9c77242d186764abc17b8cc8849702ec13b860d1cba081c3f387eb0fd21fe4405879f05464b9412580d31d4622bc2da807b0a7e0932125c32f0a3e3ba47a788d10b6a16e41f0853f0b2a1df442e885f0496206c3a9830305a118d60a182e68bf7357c06987e71cf21fe465a4033806609bc13685c527ad17be08288b4806717bc2e285fb21b61d649578625114e0f742e28567044e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec019861b0c52159c30685830b0e16142ff86730cf21dc489d9105205a00ec10387e90f3e50cc2da83e30b2a052c42e48e783be368433b874b1ac122ee083819c80cf005c01985c10c32186c3b087590eca019c45d829b05262a9c5e18bbf1772076c1ff88f9178a17fc34686eb0e820bcc26d84a91756239c5dd48f987fe412c58248bb80ce005c01985c10c361d843ac8765073617bc0f18405101219cc2ff88bb052e2de434686eb0e820bcc26d84a916a22dbc473c12b021a42e245dc7610eb22d045a6868d0e82136c978480983c61dd482584f50a62225441b938715dd019e00b80330c32186c03380dd052610141cd4067802e00cc30d806705360a4c5538bbf0f7741945824067802e00cc30d839b0bde078c3bd8175112a20dc3dd829715de028c03347bb83c6186c19f8b408ce72d3c14b8b7a8bdf2a2c14b8a9087372dd414b8b488733508436542a9814e0414154419f861e0962033c4f711cd005e00b82930066170430c861b00ce035c32485830bfe3a8c1cc819f07f62aa21ccc3fb1791067e30d861907f62f2c58381050735037620283fb178d019e00b82930066186c03380dd07322ac206ec017052600cc30d8067013e2ab49c2829315461aa40528a7b015e067c06e8ab2833f2a8c2a6854b0bfe0c7412c8aa505660a9c78582651dc103763b886790a0217e4390814b11b9027e30c861b15522404482860d0ef629ec0f180bb014a13dc61185311116223c3e9860b013e067c06e4067802e0a4c01980670bde02bc0528673020a43dc30d839917b517be0338017052602bc05280330b82186c86d85ee8d232eb41538bb28bdf17bc5858b1111764d0c33c945b1e8917be082839b21ee2f721cdc7710cf20aa62fc8501033a1f6c3904067802e0a4c01982a90ce6076c14985c10c32186c0828691014217bc1cd904d26a613dc0334691820a076c0698fea8ce7186c1cc8b0e8737186c1cc8be28553005c15481db02ea223c3059389035e19ca154c06b002e02bc0ed81751116230414980330b82186c3ac86ef20ca2c0415482eb162246cc11f8c7b0bfe06dc8f842a98ef617e433c84f50e4105d63bd8532802f202401985c10c32005c06d80d70c92160c7518405055200cc2e086490bfe16142c18619015e05d2154c3fb170905d60ba8edb0cf219fc2518b8e82eb397c7948f19044e3b741d982791e7645bc77540d9971a2dac2798eb0802f202401985c10c32186c2a6817507320aa454d938503d619249a184a323ba161c08e8e75056a036400d801701910aa653c8399153e1dec0f18619152623f447c80b90c1a028c27b853118462224445888f10b21f4c30592f701ba0e6c0cfc059033e4ab4087879b0f5e505a0bac809015e0cc401985c10c3218340ba892f15e224cc1cc8afd05522be49c2864915d617fc09586a90f422bfa1ccc5c11d46160c32442a98a5215343b087590c1a1d943bd86ef1ae22bac1ca839705d62bdc8d981b5036e135c26c82e508aa03e4749851482eb00cc7b185c1020a05d405190f717423a8c348917d05521a345d142a98e2614048344175820a076c05c85c10c32153486b80a321ee2e045d182a916b604ac0ba87bb01b905d60ed80b900de01b40ba42a98eb21d9417591b31d660c740db8dd705c905d64c28989020a159c306812b02ea1f140a841758d5204ac28f8331102e21643d393a305a64bdc1f1808302ea1674154839923e543de9a192331d6d436e2ff8648a1af04140ed87710cf2028c280819f0fb2237c39085ed0c913d8e08280a309ee076c7b150b9a47614b2834c5151d7141963bd8656a0bf041459c503781a640da824c4f303b61dec47380d32601202619d80330c520a8c40487e90c32186c5a185c107f64124324504d8d1a3a8a473c1050ef6239c9ca504b83b604149e450498b82186c2b385830b0e16142ff8ea3169e2d3433c902d220a00ec103504582860ba281bc1051a2e13e4446888b0f921f4c0a781a908253fae27b8f63a58e067a758c179258e104a033d36901b900ce3ac8067255e00ca0abc8c926b500ce0ab8f63153a019c01985870afa160c7e886251d462b947f58a9d150a128c567811d1d613fae5628a9d15c20ffc3038a85015e13dc0508fea9ec70a7c7b14eb18cfe04440578eb09ec71d6403392af02ae00cc2c1857d1d462a7c3bc82991516189454984011ec629e4251811d152a19fc0888fd29ec717b454d8f63154229e405780a309ee3fae39f8f3e9ec719e453c84f9249a345a5ffc31d01962ffa771c1051dc53cde33f810d1d613b8e0868b249d633db41368ebe9aab39840698ea91d7e0af47584a63820a42e20abc0330c0e019c0ab80330f671cfc9a1415780ce00cc2be85831ec6055c751857d0b0e1ecc79b840520163cdc7718a5f8dde2d723d9ce2326b239ec37787b30c7201ac9688d5482af055c3128feb18660fec7b181571fd62fcc01985830afa019c7518c6b0d5204ac19786251866147c5318a5f0c1a2cdc08280cb17fa0c743d08c6c9fd7019c019857d0b063a8c0338f630c4a055c7f58bf502564e0428c9019967a04140658b3917fe0c746374ff187ee1bba7f5c4050c771dec37786571629055e14f862502ae019c01985830afa3a8c7b181db0c4a17b42b3863a82af019c0ab80330b0615f47518f63053e1dfc0a392070812) (ReplayFast.packedGroup 6 0x18345d281e30ef614cc444885907c6225441b888d1036263c4c991f50eb21d9489d8a9d255e20e45bb513b86d62e9413b8147237e12d423e8e7927462d7486bc14321ae4e5a48dc013003e02c21bac375095e246a89bc1eb275139c69db8e7096ff04ac35481d322fd2a5e33f89758222028c75f491b86ea25d448d86250eb24abc3a28a93153e2a343bc84010176126454b8b7f09462a525bfc1310d52189454987610c1a19fc36588cd118a21e4430881708fe0f849d7840b081a0e541068a9901fe13624bac2a112e9175e0ee85d692eb44dc4ba925916e21a9c09681db0ef20dd48bf84a3257525d60a383750c36189400b87610eb21d943a2924903d64e3c97c8779227625d431c85390946516c5ab90ab119a231443c881719160a94336840b275a10045bf497589461de49c7860d16ae0cbc35489751fd7076c8bf497991923fac337939092eb2df44ba89790a3e1e845c7831d15e6298c0658b6496af4e3c5ab8b5503b61a9c8bf513b8ef24e3c30f862303b644ec354917f094641a28bfc10d0cfe0e6289dc96312ca47d289bc49906e9435e33582e89cfb1d8430681ab02e605ec1f08a99072a10a426c43fd86b60d5c4bf939712c90dd61ba83fd0d130a845ba45d7820a38aa1fec3750bae1a241fe4b53842a0bcc11e468989664daa1fec5d706ea1a24312876524b239f49b590c5284a1aa4150832f07fa1dfc28c87610c1a2dc40f180bb1ae204c465a8395111a222443b889b0f4e11fc0b984c1081613645b946898bae189434483fd09422a4a344c3750bae12846c48a908baf0dd42eb90d716a64e3ca1280170c46187c89b81df0c4a39f41fe8cb5111a1dfc9ca8d890ac6187c3118b710d123faa89bc2a1223b25ac4b78564a1af127c2eb468992de1594086868916dd2d4e00b821505e6230e2e6823d1b2608da2ebc77f06ea18942eb88c30c720ff45b68b8516a642aca0488ce91870dd446185d706ea1bbca124b9b80d608f2461cd8916f1175e1ba85d70c4a39f41fe8d8903be1dfc5b8812d27aa4e522ebc2150c3e188c31280170eca050c2eb82e88cfb07fc1ad866b0ac9175e0ef8e7d07fa32d4444885903fe0a842c8896f06d61594335939686eb1d64957861b0c3e188c31280170a860dd42eb867d1536436c57c85cd09523a8c5c4868722fa041c30186328cfb4ea40da8759255e187c3118625002e1d84306877f0cfa2a4c88d8a790b9a3a8c33786870cbe2a846b89355072a332233ec745271e4ea40e893950952298a2ebc3750c4a1d143ac92af11862a6c5c08b5b17222e849c78759255e2a6c30681db0ef226144c48af9020a508c0a8867d0f9a175c46686312155230e1ba86250a861d143ac92af0c1a14643bf88c3172a2a7c5c28b5f025a077c19786ab0a6622344448877113611fc20585190ec2183405d8d710f4e0e54260817309b22e6a461c77f06ea18942a187450eb24abc4618fcf8a321d843068a93151a2a5c19781310d52078c05d85331ae22234444839510ee226c3d3847f098205cc2058cc989b22a62461c6250a861d143bf8fce8e8b0bac99d821511850dd624f83750eca435c31285430eb24abc54f8ba116be1dfc249812b115e2e321bac62506ea150e204840117010dd63bc876521ae1d6495786250c1a150c3a28a9b17022d6c09586a906ea124c5c443758cfe0434365837511992a26664938d265242aa3a2c5430ef21d64957862509262a245498a950e8a222442c859095131de40ef8533111221642a1876521ae1894377859116a5150e3bc876521ae11f43ac92af04ee39e45448a9b16b6124c35493a30a862e22544c47d04ee39e4249876521ae1d643bc92af223a2a3454a86a90e8a19fc544511d8ef233245aa904915d5446e47d88ff0ac944664cb899b0ac943de4b889730ac9436e4c3898b0ac9435e1759136a0d325dc4bd85649fd71aac09887610eca21dc40d8feaa09b077c083923b2429412e2779226a05b298c54a811114f14006214850c9fd711fc9a5840b054a19b23a2ccb5242a077c53c46d189b22e62366c6d10e8a1b327b1c6a70d9d3c6600b86049e170a5c5a64c9f85262efa47cc7751e15231e37a86770e35203e09b92a902e203c42358c9e8d871dec33f84ef11f100ce446867f02ad005e019801700ee1704361823f0d93161c32446c380ee170417886490b82186c3ac85870b0a08e4361806907250b1615386a9058a1b2440781a91e311b26162880f10222084463830b0e861b2278cc81719153c2e27a852a9d6319fc9014e6d8ef619e4295888d1116232446086cb0e9647e26d0c1d91b41375e05393a69b4314b444580a70fa6113a6b0c40b09b12f8e531866f08a52f76047825a97974db41694bc59aae4c146ac4b43820a2bf4588c6ef15d5241626c81bf091d24060ef90b90a5a06a4095888b15d61f4c20948fd9192230438c47e7814e1f9a38cc6790e31165633c859491f32a2429545958ee213d40ef853f82ee1d2ca46414b89262e42033c7710cee14fa00bc0330b82019c00b861b02960a6c1498595154d1fa68008e6c8b2b186c2ca90db1789165630d8595095e2f0a2cac7710cf20aa4582414b8066170403380170b2a0a5c019861b029612bc5a6414b8066186c30c829702962d0a2cac033002e17040338595095e2de22cac0330c322db40a5c3fb0c92)) (q (ReplayFast.packedGroup 6 0x51249a1445180660c9c758869914c604745a4924900c2005c175845115fe2bac0ed8b6688a3346468d86150ec21d940e98965131a2d3c5c78b61017204ac0a887c50f8e205c3d3886d191605cc0bd82a506362e74336825b012e135c20584db08a126360e98771169a12645ab49658c2e18544c6896516cf1dc45a6c12b0d520e625a4c033249201941758f2488271e0c209497f86b60d5c9cb897e96872e2c27792f0967313dc9784a8f823a298c7d94a898eea2dfa4cdc609253525964b28963243926364ce899f0ac9262e9c3867928b903660ef8175242e2632019c0610066195c03080d90bdd195e7858b78884725e473c40d980c20e6c06c8aef052e2ba206cc77b01b100ce0328061002e1d643b2803308462d345d2899713362a7c5d080b90c3248740f18b8507fe262c8d981b715fa195c5c2833105ca0a941578b6b02f2124c5ca812d1b62356c3a188270615262e1758657953e2d7c0958ba100ca2e9430c8b8507fe14645a18afd01962dac18e8b391751108e019842315362a243ac91b315f206dc0328b9f0c322e0428f81db020a262c5ad812b0d52195a4c5c065173e18645c0851f002e261c4c5921d0eca0b941578b67019604b40a54a8985d62d6c3548a9b025601945cf86191702147c0ed8af9020a195e0658b67063a2e8c76d87710731108e2118656931b1dec54446578cae019454e861915260ffc0308a8b0172185c30a8759236629e40db81b503a21dec28c80170ec218343b28d710a662d241ca888915420c7454781791c462a3417293330cfa1bf4664465780ca1d648d981d1036a263430b86190c2a06dc3bd80170ec218343b28b490cae036418e8af115da0ffc6b881750dde0e544448aeb10420b94152867d2346136457b465795fe2e1c1ff865696931dec3b0860d0e2612b457883ff1ae239b41ca84db1fca4e624c6c77b01b22bea211c033131a1dec28c806500c2005c54e8a8b11f623fc53c861903c602e490e82eb15260ffc7e784231692222427b853096930cc4306876510b24adc73e836b0f4e0494247498d80ca1f3c57d861905d62bc47f88aea8f9f1dec3e740d9880a195a019c0650eb200cc8d981d1131a2e9454f8b8d17422bf430c84f3020e2e141ff852d01b2222c18e87d3175240dc0ce498d806601944c68b9f15362e2457c8107153319fc08e8fb30d321cec94d498d8eb200cc8d981b50ef601943b0860d131a2a7454a8a790c320444279867f242a4884549888d02f635c44378a99072a3584228498d823a298c2028fa880670bac0328033174a2a7c5c68ba115fa2d7c30c81e3020a13cc0958b8507fe42e2019c2eb00c200cc5a48a9b15f22d6c0ed80b9066204144c6812b0e921dc40a88ba30f8a1e9c0bc831d16cd00ce3bd803314f22bcc57580e583be0392019c77b17ca2a54546803324292f96202904917c912b63b884ac9c470a9c4468889103620849df8279061112b60ec84ac970705e48eb4b7f83be0434278942c968f041c1cc448183be04ac3bc86ef020a18e424081509323176c301498d97122be45bf8b5a91cf07ec0ff82e291af1794676489da42e1b323e7c10509ee074c921888d11161f243e985aba4fe0542256c4f90cf214fa1b6c6f511ae1c6a0c1c87f114104262ed860480cb060c25480610eb218a408492af1cce0db42d5812d26b21a9c3e78e7b03be1de425681050cae01940a847cf8946060a2d5c299168d130631085aa86db124c0c1c0610eb218a408492af1cce060c1b691371cf61dfc256841389e6041c90a888b0fa6104c0d4904c895b0a645744375a2ce08fa1b6c06103061d643148109255e399c9ac877906da49241758e2302561aa47f5436d80c24d640c187590c52042495787651cf60db42aa855b0c4e12b47118375096912b63148109255e399c0ef877901c90dd60a182eb05ca19ac1bb939686db01843ac862902124abc73384b500c24d640c18e7b0ef2077c1b680e51c450db603086290212005c3b2814305d60b949ac81830c52042447392411d2603c434d8a630cfe3eca0c1c2991689042e2508a9c81cb04ac354917e80c3189430d8375002e263c4c991f50eb21d9403080e5153a4abc8628b7716ba125c5c984ad174a042c2538b9e8217078482387830a6625e444640e58c3603942518b9e81cb12a430d8625208e076c4c7899323ea2e943bd8175111a124c5c980e512f22d72072c74509362dda030c61b06ea2e2c030913a81071dc433b86ca80c3186c1ba84b1153a12bc30d8375174a18945c180bb002e263c4c991f503b612645c9812d0d4e01845d3808316ba3c945bb877d07f60cbc353851f0ec218344bc885d0f9e22741f0817309820e5445a8b9881071d145bb877d22fd018609681db002e186c1ba898f132647d43b8867701064e4406d8060810719dc3b886a7025a076c312861b170602ec28f8991131a18348df8b5d065e25e4a11885d0f9e2274072810702160f8c1f080830de61bd41b68182a37f189430d8b8313222634306874516ee0cac3d0513b802e0dd489d861b237e12cc54e51bf802e0dd489d861b173e078c31290471716263c4c991f5237e2e4c09685cd021a470c5d386871d462ddc3c19394a387043430d8375172613c4a5151bf802e0dd424f913aa30313cc083852d2472053a89dc6250c362e0c5cf90470176) (ReplayFast.packedGroup 6 0x30643b881dd067e20c441788c1238e23243b887188c77042473844238d4e04b4a1086ce86930d24068861b0c4a00cc3f58ae5158a2b8454281d5014202ec3a28ab5065e108c18e8ab702f20a9c6e18ad90bde124456745ef82f219fc08886c50faa0652211c61b0fd60d2401980d115c22a1405084a315ca2b9c33c801713222a140198acf023a1a640888ebf23c2108a1a4c61b01a217bc3f58c6b03d6189461b851f167a0cec3a28bf5069204ac0828bfe8bdf1fac068861b0c4a00cc00b87450bde18ec92484a3063a3b8c08e8109015e202409588e711862c940ed85d09187074c2e888c291cf09bc1368ebc91872fe4613851f019520267718b1517de028433f897509fa516c75c463b8c36189459b8c3317e6041428f812b01960c745fe45ef8fd6034430d85ef0946005c4c880331dc604746f7869908463f848f091ca8bdf186c0198b3718da0aa63b882a88847047434c839b9eda09bc7f042a98cf20aa2182c0470dc90b4e9cf939c85a309bc1308f7a81a314a428c861b0c4a00cc2f787eb01a2408c9c08bf515ca04ac80c40d18fd617bc1cd861b0066034472d877b0a52186c31282770c1a0a6c0f192291c6605d4446842324f903463f585ef0736186c31280d1156a2b14354877b02ae223446489790d962b6433f8493159d03460f1877b0a32186c312860d0c760ffc06d80d117d60cbc354812b05a24e4c33c87c51872205c44d87a7063a0b4c1828bf68c77186c31d47eb853e00ca2f7c61b00661d149e587450c3600cc14f85ef0f9519ce9148d888bdf14a430d862500660a6c914906516310e6e30d86250066005c1cd85ef23ea1fac019861b0c4a19ca3f5c29f14e119ce14f89d9124a3fc451345ef8bde19ca368c29f0536282a339c29f14dd17be14f8a2513ae3fc4491439b8c361d943a2806123ea04fe14f829b1419019626d847a80c307f40fd81ff24e900ce03084b30065018609f85ef002e018401980650da212bc1cd45ef802e018401980650da2172430c87590eca17bc5a281df0fd6230c37586870ce61dd42789243112a20dc9c38b6d07fe2022461c03300c20bcc461812b11ce2d42461c10d03be101427790b88fd7019430b8615002e258488e46d18b92185c30c861509520bdc9d481b70eca3a8ca4586d105ca074489b849f118641a43f590da91874ea40da8ea305ee1a1c4618327043e380c8f447eba916446c87b8565271e0ffc49a915717364602368c6610d3a15940118e9280cb00cc259806485cf0c745b4406580ca04fe254803280cb01945c58a9d0066018400b81db0fd64ea489b82f7036a06dc5cf8afb020e13cc24f8b93025a04fc17380d701b6497a173d137173e2bec2798107120104fe3b587610ed21d643b282e705ca169c54e8b8b15f6041c4c9898f0ec21d643b285cd093e1bac5c984330cc2159434e811d0bc61cf43b386d0806700cc255813e9527075c19f4a8f8e72182209fc13f096200ca09fca8f027e2e845c68afd16f213cc978499b83f607e411a413f951e018409f839a91cf0a5c59f44518c2a005c4cd415783c60ffc299413f806611445478a9300c2005c33f877b027e055c5758aef0d521b2c46688912095055e33f877b09e6055c90a413f8c2e18543b2813705e2354417288e7027e0a9459c89350aca454c18f4b398cfe1dec0889215111a204c1634157a5e222340ab8b5095272e245b78b3915e52a3e22893c50065114601980650eb22e7c9578b4316ed00ce01984a308a201842f7845114f200cc0328a9d03d62a5430c8a93153e1d6408e81110cfe14e4a2483fb1fa5114601984a300c2114432b845115fa00cc0328ba50c322e1428f8b8d020e4e145af812b01962dac18e8ba909fe4e145af812b014647da228c033094611422d5c1050b55060e28f8d570dfa060a2d5c1d30b560cfa4b0c06112c20a5c4af496180c2005c90e84e7852e2582228c03308a2298c2738aef15e61df40ee867f2846263624c8af489cf11445b282fd03a6298c0308017168a2d043be8b570cfe26345478b4d09b6139c32f831f26ae2d625abc69b0cfe2a3a5a0c061168a298c08e8cf319ea074c5ab8619002e1d845a0896b12de2db45a880bd243a19fc0958a8f02a2032c7d486610f8a2d8c06d80d70f4e3994759817300ea1b9418d4b6583a6298c08e845116ca00cc5ab80170ed61d843b4876516ce2dfc3be833f063e20c43e48151024a04b417282e712fe0abc4764b7f8eca00cc228811d002e01845ab8b6711ce2d143ac896f243a19fc547866128920b940db853896fb1df44c64b6783a6298c5ab8061168a2d9c3be833f106220d43e487d902a206a427e819896cf074c30c861500c2005c3ac8b4112d625bc5b680bd243a19fc18f8b670a72516c057897496cf0abc3b08061168218343b281b5036e0c6c174824119da096c04b820d044e08841408d55100e197c3ec84d926ea2dca5b2c45106512d165b7829716892d5e0328b7715f62e2c5a4c77d09fa26360ee85d7067e06a441a87d923ad259608381dd09fe234c2d5c831106a1f243ec85aa88a3114425180328fb706643ed91f888a300cc9248451063a298c175896515e62bac576867f02561aa415386c51ce60b4a4b2c03324920bac2288a63023a2d2418e8619015e263433f896512e926365be8b5516ca147c09580ca92cb))) (q (q (ReplayFast.packedGroup 6 0x3c3a611cf1307ae432a60fd0dd21a20f2c78b4c078c4a0d6460387da97e33fa45ed905704ce3bfa5f0cbe117e23d0c133902a9837306c1dc83cb21f1306e79383b31e71301e00e91f497ff15f43024bfd82aa496c19e4bb987763cc25c3cbb9170e428a5fbc3cf07aa42125f9cbf31f22111c7c14bf3889611248474bf197c241aa468c19128ea006c8ff922c8ffb17643fe88d096db1dfc5b64beb88ba53725f2c45724792f865f0826925312f86766826b1fd92f6e7f4826920ad2f660ef90b8971f49ec9308b8e97ab48b4a3a4bd38b0a04225e6c05b23e52f262bb9032978f1ba41c94bc39f463ecc2208faa977f15cc2b690308aeb15bc2ba857b22212ef65de844d088643825ded0d3088a43325ddc04508c24f4a5dcd0a3088a11348434bb783b24b2256cc66b15b12ece2b991c4976349e41378f4304da49e25d6cffb04e63bda5d5c7e900652a0e82982691fed23b654188ec917f1e042fb88be92031dfc5d548ed920223b25d5c4030bee49725cec1e503ba247a5cdcfd508823eea5cac4f71df52e3e3c0863c970f46347c44b7f8efe49725b6ce3f0a592dae0f2878324ed22fe31e944f117d2a0e48081dd03ae2a0a5b3c78125712d961df90d486cf16941b34b5988ce537258bcb1711a52d5e35488158ef620525a1c67916831dec45b83a091ab01dc11e4829894e048240fc32d0d520a9c46a881f10520c2e64581a906152cf62838740914f078c45341778cee13c40bb48e3a3da44b447183d907aa43e2068cd5926be0342453c0a3114d2ce62438144962f51448c54b159e26034c7484b0f872e3cc23d0c6a7025a1e82585c8ef272d2c2602d8212960f13fc94040cb820a04ac1538179019639743a78e6310312ab63be8aac830713940c14b0587f630ca581d45127212c06462918a82eb078c0ba4ae780ee08e2572c8c10e2d04a6094888a95bf0e4411a4ad981f210d2562c5050e812aee3ba8c22956f06d429c4ab583a6041474c4ab38fb20672558cab305320a5c60947f395620a843f94ab3977a0a845e94ab198320a5c5ec47b18f6201c23f9c299177d093612687f31cdd2abe008801d015524163b0876512092ab63b88c1a9553160c3004aa785ca089c17446278ab2157c3134aa58efa0cfa551c4a324792a6622c84d494fb16941bf4a7b8be635fa501cf6b057e40324bcc2bd1f3d25d63be8ade92c31a9c3548bf0920307940ec81df14f923b655d81d3162d175e09685d69187442c20183f91809202607891488fef1a4c25d44518ed61d843b4875908a11f6e2f183ac8da319848f140898112021c0e74673809202a22e8c0f706220ac21f1c2a726950abe1c984a106fd04fe04981ce813f027c2588033055e1d6404f92af1782189409f829d0ce61f5209fc033053e005c01982af0eb2027c95786d1178204fc8fa8765218a307460c8e5b0d521dec3128c0702ae223446489790d9619fc1f144518b4e087a1f1cc0d092e304a157c09f0962186c3ac809f255e00cc00b876b0ec21da43b2845107c617446a882f125520a4c3ed88ed055e1d64957831e8ba3186c3ac92af006617443e7829b0c3618643ac92af17722eac1ff86a90d8612ac5dd47db853626a23e7c29b193d1eee07981188e33185430445ef94120fdc4fe453f8036046a1a4c1df0a7d0aa60fe81ff14063fbc4ef40d187ee14b204fc0330526034415480330692005c558829f155e027c556938515461c6418e8a7b014a2a940ea87db0bde2aaa38cc6190c2a29ec5598aa90c120fec38c409f80660a7c557861915520ffc04f434985260a6c55342a981a21fac1a482a908a2402a38cc5f9014e20221a4c0d100660d245e083e30ba20a6c38c8c9f0c320a6c5dc83ff0f751c6658280a5020a02bc251811d177619fc4ba84fd0e7a3ae21f1c29305362f0a1a4c7eb01a200cc30687650692402c30c871903b617445878bc917b6028408293530a3e0ffc3e7821b036e0c745db832d02f206543e888590f4e0f8c096812b06d62f545d8918911de123a3e7c6191792147c587810505d62ec409580cb063a2eda38cc0d10fd60d243e7900a86930aa41a480d1063a00cc3f592490f9e1c623edc50926851f3e3d9929a8e333cb417581d3020a1fdc40e87d905262ed40bc80a103290aa60198293006603443f5845105511a4608281d30ee219e45a642a997c20aa4796463b8de613b40bd87da869317441a4453f8cf21dec29f45d1852600ca1a4c34901a200cc2e88b0b03a6041431d8bad02560c745d9869102f2322c40e88190fb220440ca826d058518ee06885d10fd62f6430c8349178e147c585810505d60c745d980cb025a2f442498a99179917463f580d10f9e2c3430c8b070ba23fc458045d1869203443e787eb161a186458380170c2e18543bd87610eb218343b281571ae20bac4448395236620840da81b7063a0b9458182a50cfa468c26c8b088b2b3d5c1328f6a869303443f5845117b216545f040d18066186c1a480d10fd61f2a068c7190fd60d24068861b0066408c3ea80330c361b4409f80170c7600cc14d80330c36005c3128c0d03b604240528499182604b4461826f0ba1230e60383fb101302bc7a147d58536306238cc03305361c64251861b0fd60d2460f803320461c6460687d50932304a3eac1db0ee2500a38cc7eb0692034430d8c6b18da) (ReplayFast.packedGroup 6 0x3714661808d17c907de2b584551722371466184c727ea2b646f885cf1b3a19c40fb8896972349148a594dd1721118628d851d0a32391461d404388c2010c647404f8bbe1592021c80902fa010c21c94dd264e48c49e78b9119fa1114225804e97233494657404f808610e4404923d001a48c499394dd02fa32cc1dc82c11a1a34248038d00808720240be8b9117a20034024804d0086013c1c08cc71a3632cc1608caf19fb03546414cb3996634ec69f83b9200e34ca663c867108e3fc467e82c11a5d2f4691e838108ce115c6f38e211fe2501468d4b9182fa202428f851b0a3a146426d8d15247a0e04251846f08ae124c6168c5326fe0f3c9ab8bfb1722346c43388471fe233f466382c127c634ba5c8c51d0a322f44669937d1aee090c5c84d25858232ca68ac04f009a01240be8d15079e32ba68ac2c1079e32ca647c461101205f46478e351a2a349443388471fe2351a68ac439089648f40268d149a4b20240be8d1b1c52115c91e8049197b0f3c6704c8f88c22024233914b279e338406a8ca688c3323c1e58c8f197a05f42b584610882352c68d802f10ce329c4238ff1071237b2230c46107663812230c3c7072a38a471a8d43098e156c2308e2d1a2932f640483cb078e0ecc0578ccb2882335a647c8091bb202bc66183b9079e3714a208dd08747147c28d80850bb20e8a643c6050c1218643c387050eda1ad4a3b48878aa61812404c8870b1a05f46438d250b1a32f46ca8c87191e0edc15e82c1196e368c68084751011323e1e68d8e990f0e3464780db190d323e06d82c1190611bc8af8c8e9b2b16146ca838d01b6329a6c2c0f1023d351e1c08dec997b16142c68cbd1a8e0f446594cbd9b0a0d841b282c1195e0af409080f1197936162c280d707a23652443c8871b0938e602380aa9b0b02bc66180d71b0935e606d8d8499cb0f346e8411382263fc2443c17d19ca38e44434d4f879238d2443c88707920f1c71a48878a9a152c2b3858707960f1c1d98d3f1bfa335c01d91bb1a9638844438d4f05823432443c03b1bce4dfc7f8937d109e35e43f788871b1d39162518c529c83147c28e8519094630b271cc3cb1c7205f42b38e411c8a352c01783c907663e7c2c38ca7195638127cfcc87195634ca722ce391c82152c72285871a764fd41d98d329c8b136c2a583c90766350a720ccb30b0e0f246704e3982fa0f2c1d980af0ace00ec6a5854d0a96334c6658cb1098e006c22a84349c5b113422a8df09c13131c1d98e0099cb33940be4df18a36147428c8c3b09323112230c4612409377623094629a9711046ee4ce599ca111c22083c907960ecc6a54ce58ace0f2c1e383c9076633946a58ddd86be494468d4d4b8a96350c2be8cdb1c6238049fa8e249a8738d46708e0527ea38a268dc51b0a3a194c20b4ce5807633942be85811a8d339601d8d430b0e0f2471e4cab807a49a25f2c6530a36147420f80e9254633e241fc08d004905f60be8d1b0a3614745f28ddd00720f2c1e383c90766339471c8e451c12177c9fa8e2d01d2110c20c87a3107e0d7c2bd93e31a952f961c5838d195639040be8d1b17ca38b41c08fd51be2212c7cf87a31fd210e491e804901aa33927cfc5670b1a16146a58f9f1c892f965f2854b0b0a39141e883cd076e339471c93f51c112f968058ce500922f92805c3d107720f3c7228e091c72177c22e8cb1001a48f2803c5df19613fc628f851d27ed3fae9288fe98a36147407484189fab14741c6838119564f646f84fcf81e60092127c05906e105f60be824f1c1105f60be8ddd076e0ed47e7424f9faa093c6724fe58fde354a7eac17d1bba0f441e78fcf9c8a52f471c424f811a093a3fcc46f2461093e0be8ddd009a02c20bec3cb076633949fc8e0881031fe4040824f02fa1e6a7cfc84f0f3a1fbc4518d530bee50ca422c04f10891ff60fa87fc9f2b160ca0a4f898a0a4d0a7bdc6870d1a13027aec3370d661db279cc61b18713c9604b94729e171e4c30c853903720fca3d6c0170f593b9e773826d04c23baa76dd14d043d3b1676282c1057a3e5258dc31716353b167ae82bf200d3af697a82b29d73153435f4eb19d62290c33f8a769d631a0c33c8a408ccf199c331876c9d3351d48b780bf05193a4e3ca92b29d2317743044e7d9f7e0aec85b42a3a81e0a8a739c2eb0d7d39c632e865b0ed9129634b84a50d391b86370944896071df4581834083370754050819a9cdb1c1c18d4e6783c20a6c1a040bd817a494a23fc10702a2464c23f46ad8d5e1ab42b24e638b964b7a72dc78d245e1ab434386ea9c7f183c200863c9c670a8493d4e238f261932701c12d0d4e1df41a088310f9221dc464887b275a11143654d618efe078c20485329ab73aa415f8ec49aab16a43b6429183f60a4268cc1e1171d33ce0f08340999304dc0b84b6f96de0a8414d8b8a993f0a6c5d24b6f96de0a7c6064c1d96f20a7c60e4bf397e64224854844d1f1531b63bb92dd270d31ae3b087550c8d16f63b087550b7a191a403c4db0a5d170697992f710c2201a2dec5bd0b8202ca61cc5c9186f1e343264ac785322b1a474c4dd11d12fc63f48bf0977f15ec5df4bb38bda2eca556c77b155922d638288b48c6b1af486b442d8d7a18d209ec13d0859309e2009286984746d460dcc1b07920f441db8f1c983f307c61183c907a2)) (q (ReplayFast.packedGroup 6 0x1264250849f15ba45fc631404f86b2160c02746718086160c2c486711c0a0ecc6ec4671876e0f246e244cb809a48f21b8c1870049091e0e083e709b105f608380a3195d010e0be851b0a3a14641b882470086314c24f84ca88530fb41f78765032f071c2474043832e010c0be86cf085219c41f683ef0ec2070426c44298d9e065c4ba83ed0d9e0d6c1b888090a321864564842917a313042038a609593147428c8ab7880e31624bac247008605f41c383811baa111c7048e30920b1c1426c48f587da0fbc3b093308e1b1344269876126791c260c692b48d9f0dc40be82470a3a146428f8c2d093e19fc61a424786e2065c40482470a3e146c28c8493184a28dc6228a3906ee14ec48284290981091e28e851906e230f42548c5b09562b5c28f8c2d0086091a1b8c4af093205f428d851d06e2315c33f84608b431e2436743718946065c1b885a10e1237141e38dfc8e130ecc1da8dd08b43065c021880911e90dc625884a30932065c021880902fa0dc428287090b421c3447ad14b0716336c1dc8e008e1b065c02188091baa37141c383b707da376430c89908e1305f41b881970a3a1c341c087088e1b0fb430c8407187d1c26021817d070e19c47048dd48d9f141455b88b48b430f1c22083cb076611346fe8ccb1a022eec6fc453b87da45b4241837d03820da426c436f920a0fb21b4c7090e1a15920cbc3690932065c021836f1c6214ec1e38dd48a770dbc1b48043101214ec66d8493247d14ee0cb804306de0f3c718436f86d2065c404817d0a2e14ec1e383cd079e1b3c1c58c791bb2177c8d685a1011a51d48d685df18f20d6428b85191b9a10f41b793f908f51b3e1c58cc28a770e2c0cb836906b220240be8dd107920f2c71a8cd70bbe46b48dd86cf092614ea367d1ad0bbe065c63e83691012145c71085a1890a133c32186048a7731f428b851908820dbe51b8c8686d3065c1ac8043101205f428d851d0a3214ec2d08c53148e0e941d386cf187a0da447a838b12ea0dbc6868dd11c420f241e580f31c6a335c0228025263618124bac5190a3a30f427e8b2c91eb010c4048e31078e0f3c6ea923f19b51b3e29d85190a3a168402184ab09522b5c1238c5a8cf70de41f942478a3a14641238c11080e4c2c62c42478ea2069c3a482468b4312c425784a3032e4d0c0218751034e1d2428e85a11882302456482478d9e091c46780db289d16860cb84af008605f428e867f1662101c27e8c5f0b9638c21b4c44b06d20e2c718453b832e010c3a8851f034e147428c8c2d2686300c29d8975185d14ee28e85190a3e12bc616436f88820e2c6e84369889a112c6e84197808620240be8197098e0da42e5836e86e3147c28e8519185a39042578505184230bc33b8c3086df05f44048043032e131c1b4838b06de37341e491a71c510dbe0be8043032e131c338880906d20e441c5837106de212c3d18d1b088235e464943719b82168464b436f8a3e14741b783710a76000402c8d4b19250da6338851f0a3a37ac7128369071a37542bb84411a96346c000867a86d338943388deb0a3e14741c98ca306d2016468d867ba80a0dc2338c38107120e1c6518dd51c4a1686017853f8aee352a0cbc19702fa146c28e851918a61184257867f18ad065e0be81970a3614642498499093e3114265c67f18c50c9604a83ae848f1d440d381b10e92460a0f7c76507ca123a0cbc499092605f40f784c7032e11342208d09094248ca0cbc2471012010c0cb81ef06b2145c28c8a3707920c942658c871c790c961928c7e899720241ac81970a3228dc0f783c9048e131c28b84cb190e38a2265c1ef02fa15dc6a584a1072200bc01c92331905091e0be88090086065c0f784c9098e0d6428f85170a320eb48dd801d07920f2c6708cdb18e2334c2d084410c8618042838505184907be24c81ee841f0044010811a83ef003429f41ef83de083c0be88090086131c0fb8369032e0d641d3824686d349141c58e25088a3442123c377008620240be851f0a3614746ea8dcd1b820e443298445192633e402c837110961e8c20f80eb1b3a07fc2d0848f0282011406a8cc2841f147c28c8407186507be0fb84390992065c021880902fa128424f8bd10872132c26484c706b21d2428e851906ee4e5c9bf91b1038e123c35a86b92416159400881ef03fe299c47a891f136a274c1b4831b0cf619c48ba8d6d1b8227b41079199048e50c25e8c04310120eb400683691baa31e41ac851f0a2e14648dd8a21198616845e841f7898e126424981f697a30f443218dd88b43168435a856483ef127c28f8519184a010c0be81a703621d2462584a106ee2b349cb8bed2156233446287cd102e054415f8c8a832f177c0fb84c7074a065c24c851f0a32124c612419797a20f4426d84990a3e06b40d381b10a322c7c2508ac3020e4a740cb4be58f0e192a5e8c04302fa38f4714838b1bb215dc6a5802f0722329a0fbc49909261432021c043079207dc1e880af19852e462418455098e32c42ad842e83ef0e0402183c903ee339402181f710122e442d9c3cd07a216cc91e4b9183ee010c404817d08720f341e88bd10b67012466b41f782fa010c1e4880903ee370423383d1172107de021862f076e05f41e4856b10120d3c2cb8ff110961e7442387a3114616cc1e881f717ca119c5c84be59b9a) (q (ReplayFast.packedGroup 6 0x147c28c851d185a127c28e85190a3e013c6168b1f00861d440d381b10e9230d40cb8c250cde12845a38ac2832f013c28f85190a3a124c616418b83160dc201ec03d107d05f639d860882731e343c38694809f010c02786db027205f423684690c42160c396869682fb010c02786db027205f43c386950b0615fc324417d8086013c36d817d0e5e476a0bec17d009e010c9a081970c42160c39693ea832f013c0be93410272010c2c4923f0b661a54396867082fb05f43608139009e010c33787510a36069c0d887490a3a14640cb8c5306ee124c2508add0d96092c10788cf01b61a5441b83410f1630520cbc17d009e1e243608de5008505f6027817d0a36147428c8c530f1e315a0bec499009e010c28d85190db6318a09cc04f0eb21d5c021866f0cbe05f40cb878f0f2e04e43a8851b034e1d2428e8c0f28be315a0cbc51902fa146c02787570eb2010c32f851d0272314a0bec1cb009e1d543ac80430cbe05f49ab84d5032e07041f981a70e92147428c83810c4217b43968377187a31745968bfb09fa337a0e5c04f0086197c0be9357032e06ee3c787890d31065e021868b0ab611b43108aa90f2a0c8a0bec04f00861cbc36d91da82730ddc0cb83f2809f010c0e583690cbe013c1bb8428809f010c027846900860da432f804f039606ec0be866f034e1d2428c836f07ca07bc9cb813917da2b3424f8c4b169a0414591436f8a2e39c4a2d8c7686d3013c0e581bb02fa010c28c836906de11a451b8379098214ec1d285650d72133c1be43798a3206ec0be8043009e11a42c1857f235e101c624436f86b60d641ab836e86d3013c0dd817d0086146c28c84691889013e28d81bb0a32013c0e5817d09263112027c1cb009e1c3424188f4809f072c02781c107d2133c3af848509a9013e0e5804f0ec20ddc1f9404f8a2e010c0e5837906fa0e941ac804f06d22b242b24369837605f428c8368809f145c02181cb06f20df40dd817d0a32013c1b4c369146d0de632f84d5037e070c0f78e7086d3072c28b842109aa06fc0e181ef0eda12241f941cb837605f4021851b0a3a14646298a49148e30f41bc81cb18ba1a2c382869309824cfc1d285650cf6146428e81bb02fa30f402181cb18ba146c62983790e0a070454c41cb8376147428c81cb156d091e1b48565074a135a0e5c713064e146428e80430376146c62987130c32091c0e58379148e2924942919f074a1ab434b4379808606ec0be85190a3a30f428d8c530a0e2cb462e84db0cde1d3c0d687490c89091e28e85190a36314c28b865b1ce2467c9f241bb808606ec23484990376136c0be80430cde1d443a7851b0e92147461d85051886091c61f85f30e2e237425788c90d963102123c0430c32072c28e817d0932146c61d8b210376141428b80a306f2197432f865b1ce2070c63884d9095e4fb412384c886f318640e584af0d29091e021949d0d2906ee24c817d08c214e40da934f02fa06ec0dc80430a2e147420384a3146230fc30c8f0b039639c4948916c82fb010c28d851d02fa1194367837916563e242038b2f0c32072c123437982fa0fac2328439008619bc1bc87610f7a14e40da81e912ea4d3c26a865f23fe00842608589101125d63a8851b034e06c43a4851d168e2b52404c0430b0618821bcc6cf08ca010c1bc85890b0620242828620901311941f5817d0ea2146c0d381b10e921474258917f15a90de636784650086091c39e9342848f1b3c232817d0086146c28b851d06f2303c50089ff0a0a168412383a50a72196c2b281b90b520fca1bcc75107d61d24021866f02fa119436588cf106e145c0d3851d06821ef429c81b9037645b41f98379070e19345588e71241649523dec6cf08ca05f4021851b0a3a141439c917b080e3152232c4650d9f0fac36084390d32010a232c17d0872146c28c851d18a61c14021873d0e7611943108589247e16cc338ccbd1c6911960c8865f0e190fae1f5851902fa14742328ad709661ef2232c17d07d61ef428c851d00862cb408381470a3a14645238a490a36314c21c874f0a2e06b40d3874908ca31743828f7b023a31cc67a86d50ed90fae0be83eb0085191699a93b888cb19bc27f43eb8962146c28e84af18ae2b6c59884fd020e0fac28285391a1a06d4232812287d714745988adb0cde1d3c0d681a70e9213fc63042478e0a14143b681bb0a7105f60be82470932146c28c849f18c5091e0be849909421d4428d81a703621d2428c917f15b9083e33785890afe0e4c250806b04962b720e5c5830afe19120bec4990d9e0fac267848507d61b3c267824707da0e941ac86b90d621d7c0e58517008639c40e084390a321354a0e84a10ce2159448f8951041e2abc0be4671808619bc3a881a703621d2428c85890afe19141c9937900d6101c1258ae0848f1d7c2468246899f072c0e385170eda0ddc24784cf07d90fae3b286cf038e0fac24780430cbe0d6c1f484990c3214643388bd08d9f127c40486cf06fa10e4021837707de0fcc4ba85510ac61a6a4bac359008625d40f7865f098e13040278ac98b1218824bac705008606fc243873d09a9202621c8043093e1a62310c62112e9132628b862110121db426489759a9e3742404cc79079231fa27fc4ff266a2c1a310c3c7079a37621bec62106fa0fca367c7510a36069c0d887490a32) (ReplayFast.packedGroup 6 0xf6e61584db03c630744fe83fb01760e5c61685ed10a630c41ed485390a6215c42c888f1a8a0f82616cc1d13fa0e5c61584db03c60fec61080bb185a14c4444885910fa0f843a688cb128530b63b7877b246a171c5084c2b9842007c00980ad183a27f41fd83591856281426f839718623cd2615c35906b61c249a784d113c2250c0e0870524ae2854120913498432834610829f12dd2c3e00f801306b216844a180ab140a028c5874c21984230744fe8a0d185630b400f83550026250c05580a31de130c60518942985b100405d8c2d0e06037c617c1db122312c44884703880202ec1df83d725121c0c71f4c2d8c1e1edc3df8859117a4a241de863c98571de4613c4af1421308660e89fd141a10041aa835914121dfc61385ed23713076312835706b2031c1fa4c15888a3eea608c2431805303e30c83ec981325bc14989a889cf0a6c2734c0586aa0d644714c03a62a4afc97949cd86ae0d6c095812d139a4e5c5194bfb85de1acc17281b7236d2fb620185f316d92f4633c8ee6979b3b2c76947339f323e5a393c7330e4e1db25e4c58316412f0e3bd86ce977f0bb490d404f82f213dc053804e977b07642718f6896cb1ca430344659d8a11925a3c5db0bba1db2598c12b27252cbe145831d011d2cb62bd92c4956f186c55b4b2b8eae46ca590d1f50aca17841464a859dc604445424b1fa08e2e7a580d3390fb62c0258ec54b28252c1e58d83470ed92c068b7828a8aeb15d45df901f0ad24072570c6870d1a159256ec1b905192b6e63a936495b330741508c9e95af4ce48b74ad5a86a4bb4a6f4ad386fe154c1d84acd807e2b32568c16502392b360b2811e95971e340cb408f8bc2023a564c3fb18092b0e0e3828e958331d40564ab98c92027c3048ab78f0e1932558c70d15712aae3ab87650c99023ea698259011e0a3a4b4c12d12d24ed2554c61914f92a669af8d60952b00cc3234a7f8d7a411253dd07505763e42232c46520411f862638ad88f4b079c664441180b2165c1a980290ad207d403d85d5112e1f8442387a508224f62523d48327b128de7929255075528c63ce946a92eb131c21a48fd842a0a3a47ac12b28523972469c5992819234629292fa914f121435f48a589ea4a3215cd2f5057121b63b991bc90ab13f45c1483f854210045c748098b0618123f9c0a7262d06961cb86fd0302355c2628881034a217c1f044d38b0e08fa0a1c1430d7a08541744187830e109c26947bd8b1248f23c7c03f1f9d1d46197812b0fb91d3e2018a7a88a7490c229886d11151d2626f8397098b14c498c84c48e1b2a543a48acf0e1a2b44057874f1e722aaa3a7c74f159a29fc27b80a10e922b3c3868ad10b9202e414993731df62b4c39e873f1d464f023a4ca9514fe02843a48aab0e9e2b3427b85928e931d24566874f8e1a12bc5684749853e29fc05081d5081217dc27b91d11ac6222c55f885507b60e541f8470d815e1d245678779152a0a7c3868a7f014207542fb8dad15561d1477f86070e76047439f831d1e023abc77d82bf09d63bb46338aca8e9329fc54a80a10e1a3a4c555829325991c5e14980b901bd1c363868ad3080e2b3c38b840515991c5e53f8a9501423a4c9a192491556516c14980af0cf23c02386c70d080e2b3a386c78b07f62afc8bd84050f662b32367c405114d17e615f900284eb029c2fc82748b7b1ca42de413f84ae023c09f46b9853218443bf8d610812527a33dc77f1ac210246d3467183aa4b0232ecbbd1785196e8478f0107964282310cad9272d180620693ac8b67054c0ee93248ae70d541d28c228a770f3c1e68f268a2f177c1d744ff83ba380a267c55f0aa21822264c4c91e1e3c4c1d98f108993132486583b9219113261e58b6486f30f241bc446584023b1473e44618ae615b42bb9144883b15b45e443eb8bee17e462843e9a7162e942fc8c6e87cb157c2a88600874b15742a78600852307f4148438f86721e4c30d876c86fb4874323437986ba23941e583c71e9500061be8ca106f22a0470980011a821da40e6875b0a4206f42938d910c9a18e4111822d051e46cc5e090470fe50df670980db1b210de60008d41045e36e21b8c1f3179900061b88a810ade000470986391b210dc61be838b1ba500061bc837d1ba633746ff837100a616d445188ad0f3a1fbc1038d53000232841c28de9114a0f7c709437d8a4e0de4291837d238237fa1bec3b31c250de666c837919420df46e9838f27a20b0471d438f871e1f8a1beccd9077e37fc1eb94931c6d0de666c80d31b210dc61b8837d1b760de41becd7b04c236421bcce3b0582343c6c8826d19b2022c95143719c6e09bc6c8436f8eee234c41888fd105d0da607484450ca610721a0c3411f4211047cd4341889a110c860430ba68a081a107c2a70d521bd41078b0084971e54323420f902e208418541ef836e46ca0e5c10d03be05420d6c3390c461db20d3ce4f1cbe0af47254197a43a1932027c1d924e5010e28f8043009e146c0cb851d093230aa021c197094607bc0cb804f0086069c3c487050a7206d426a865f035a188424c88d0835b197c2c4923d001e12648ff41a7832e013c021866f0e9e147c0d681a70e9214740e541ef832e013c021866f0e9e147c0d681a70e9214742818505039712642588c31163a308427f8ac0836314140914197809e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f1437d86f70ada35742cb924684f70d541ab85cb072508160588bc48407027c1f640b1895602c20d1c5070d6102c603280b100460d54009835906b6046423d891b0e76308a058c0b100ca15842a7855d0aae142428388f7124224743bd8dd7223502c609686a700ca02c425c877d0bae07743be835506b60cfc7158831106a03f446488910d9619bc23d84db0a12489c4a940b1825a1a9c03280230026046405881a30406074c15542038d4e04b400980230232068c21c835506b605443e287c70f9a21cc3e98811119a4eb49da827b08f61ac433794230d9a1de41cc8203126a13ac4c142038592081410182c706aa0d64a1988a3115621944208e1706be3ed21ccc5970a9e004c8b383551f763d9c2b6803b06be20f43cf85b484f715842a7855d0aae136c28490db0fce254a0d1c35506b61dec0ef839902a219bc3e4847b111a201a058c065020a128c4a981df06760f6c0828939126a007c2ae825b0a9e004c8b380a9063a24fc12180a5080a3b041608b4080cb02c44cf80b114ee12ac49685610a9e1a5c0d184b90efa01944ae41a38a9e004c8b380b1095624b42b086970046006400f855d06aa155c1ad833b07b6096c28182eb056a087c13d847b09b6151c0d184bd020a257225ecf571eee0af47be41a386760f6c4e1890106b20d6c12189f90e12297428d895d020a47dc13381a284f7004c011811883470cc41ac835b1ec23d547b284bd04f6068a2a3c1d312b9140e00f855d06760f6c12d854f0026459c05483fd9d8e2f6a186c1e30cf50aae2518952824f128c53440b1895602c425c83fd0eee153c00991670ac21a5c093892912b20196011835500260d6c2d5811900c9049e3bb81270556462c4678837152623da155c5610a9e15742ab835706b61a9c35487c3272e242a093c6790eee0d2c1aa835b270e07744c58831105a0dbc3a586a30d4a1aa43e48813104217c45d98c6d09b611ec07e887b05920b1c0d4812703e209a42a3830d101a0aaa1fec7770ac2153c2ae855711fe44641fe898a816312ac2b0854f0d2e008c2ae83550aae004c1ad811908f602c447f9119126a12b40e9810521b618ec28189828163153c0099167003e157419d83db04b6153c009860901622fc25edd0511fea099c7774bc589262922584c35706b61a9c3548c2a93970d5c1ad89cb272e28721fec6a70d520ff2572d46b276924061ab835b025a04ac48049a386ae0d6c4d193971361215e1ab835b0d4e1aa442b49d1948a4e5c4e84a1595ca222a41fc60f107d28363078611144630744db4a0985420a641ed84b9120e0be44df4a05816a0fba3efc0a30fbd1fce14d87f293fb1acc17147fd84f21ff220fc51d0a36107a4f0d18509a1277660e91509353136c27a84df14ee1ac452c49438b3a2c22441c1e30f061014299888f0c16220a482c09f01c124064ee9397149d220e20281e306ae0d542e5839300d6220c6298901156e139c8d089aa920328bc4cf80bb05360382440c2710136217e2f68bda8f4f0a5448045ef89be2f1225cc91b186217bc50a885f1412310450283db0f4e45441ac835b11023bd425c8ef89103217c504888107b61e9c8a88efa910317bc50a8c41140a0f6c3d39151141a26a405c84db1286101c0ea817b2529217e3d38a0d07b626a442f84db1862164a42fc88103c60f6c4d487a7141a18448a88c050bda2dfa3d3c7a710bd23861ac835b12091e9e3d38a091102078c47084db07b626a44f080d11409278644081e309b60d641ad870913c2250c05192ca8f4f17bc50a8c530f4e27f2470c91b07b60d541ac8c0925d5220620483ff141a217e62989fc8bdf250c1ad83590bde1c4c61d83a518a627f442f870913c217b428081d5014623843b88c268bdf1c4c61d83a506ae0d646078a0903b21dd428083db13520d641ad89fd0bde14c4444888b10b21f4c4608d5925ee281438489e124da0f1438e485f940a14041ed89a9072e46a4440885f07f63562629c35706b2303a49dc95d041e24ea625c30f1655310e39f8c3a988314143584c3b803e0d540098359186b02c461143db87b63a4c056c54f0026007c2ae8605015a30822b9c3590ae52cae0f382ed026e2cac1724c3385da04dc9b14c2f8e7e308a227c7d7089d30b61ab835b025604b4615c9d5272e2922610c35506b2308a587c397143528465088a690efe29c2508c7790ef62992500c4930d7d271e2f9909e92df0d645178a5d276229b2488c3ff0812289a42bc93b272e252a3e8d07321520af47fe46b186b20d6ca3e44738c1e2dfa1edc3db0c3630821edcc1d13fa0d641ad83fb07b627843848a05072e246c61883591e610f6e1ed8a09183a27f41fd8473161e2852239c6b1183a27f400f801306b21bd44a180ab03aa028c28088571e6a1f441cb882108e64d3c50246b187b6282460e89fd0f4e285461786b08f4f0fec58746b189b60cb460e89fd0176147c1ab835906b61bd44a1817910ae1f44410887d0f4e355c0928a0508e613643af848f140204b448843db983a27f41fd835906b6078c61584db07b6281438489e10d6228543ba853111161f4c4a18857814649b2358c35b06b20f6c502870913c20cb42918c2b09b6078c60e89fd07f6308405d851f06721e1c38289430eda05e43588a110ef6013c4b746b19eba1ac44e38a0102624b9a429c441223d) (ReplayFast.packedGroup 6 0x1dc437a8067065a070c4a5851d06da226c306853504be4ac44ab41c387320d5c1ad9397030613ec05886770ee201940278023059212d461984b90386231c52488dd11924e421d2c0b100ce215a1ccc18309f602c433b85610a9e019402786950aba0d541ac8399225e443c1de860922850e66032804f0a250db633b877106d90d2e0ed8b4c83871bd40f281768307019c027895c80cf060c37a804f00ca019c28981990ac2153c34a80b1003e004c0e18a35067f028c05583590ae63cd46298b0e83871dc41aa835906b619dc8979141221e1c6c1df84431566237a0c1c04f00ca019c2898a5d0dfa060c0328a4314ba008c009835b0962046c49681070ece126452741998a0213f4521406783320d641ad833f03861d7c03384d0867f0d641ad87550a6a13420e1c1c3269e019e00f80130156013c2b98c530146136c0bc85610a9e0194027869501620d541ac8c230bda4ee43ec88df00ce290c3b8871c80cf0d641aa8c230bda0d5c1ad8067145e0fec7978f3d08823c7a0e1c199036a14e400f80130156070c29185610a9e0194027869506aa13343b68eb1013e196a0ccc04f00ca0b24376818382f2013c0588065030628e453684fd0ee219dc322418382f22f0a027c04f1882060c4a984050162215c03286c31291060e0c1801f002602ac05880650ac2008c2a7869b02422a5a0c1c04f11c205cc62080b100ca2f0c51c40d183ba38ca027c183009e1e24032801f00260d5c1ac8c430a7206e40f480ab07de03444a4894709ca0e5c1fd912081a34d0c03284eb01a2286c05183fb1e7d034625c84eb016215842a7855d0aae06645be87c301a224520ccc4b903ae02c43be8181093a0cfc41a87d9105606646ab81071229097e1ab83590c1a183c1f68946824f3c7c0938f3c8307007c1aa801306b230d40c1854f0aba18120c1c065146a02c44c18c53143e0d541ab8359129e246c0538c230e7619fc797404f8162060c52989830ef6013c4a74183816201942b080230a9e0d54009835b03061dec26f825f0a1a09f634d812112d9097e4bd804f1291060e0c1806504be02c43be8065147213942b0854f0aba155c6298a231aae221441b8e6721b5097e51c84e505fe15842a7801f0aba155c1ac83db04be26dc6298a23072e436c286824320cd06963078611139630744d14183816201941ab835b03060d2c60e81a5147e299452b89bb11d214640c080b9080a078c5258175272e22544ec8751094224920d2c18306963074508832d016201940d2851b0dfa09f45848a39136e28343a988a109ca02e414c84070c1622e443f863d2526130c1e28a4901be12840ed892084fb060437e851b183a284419680b100ca0d5c1ac84df080614ac44a889104fa227c306861107ea26bc05a88e903c6268c4d887510942241a13ec6a70d521eac4d141a5865a02c4032835506ae0d641ad8a3514a626cc0d284ef0a32100c29580b905321ae430881e30b2622244478b6d1006226c30583c507ae09f437c80e121d610448794183942201941aa839907b60e9430783f9030628d452989b309de0a640f18d710b262db404d8892873328440328399030628d45298a5709de0fdc29581e5054235c44478b6d0c160b1a1d2ca6514ae26ec1fb85ee834b0d5c1ad86a70d5227420c1c18309be0fdc0d24183865a02c40328b09030628e21ccc74d0c1e299452b81e507ee06043a4434b94220cb405880651436288c5138a1f0a3223a420184dd0dfa272c29586a9111a224444f88c90c2226ac1ed90ab0c5649c2058c55d0a9e15842ab9119016229a42028065148213bc0f1852d111e182c0528717137e30741ed8a2b05364c52164c35906b6145426842c7878a4c52155cfd308823eda101c35706b20d6c7e38fcb07be3f020d1c49d023502c60588c5314560fec00f801306b20d6c10181a3223e0efc0558f3c840702c46298a2b07f6007c1aa801312b202ac0518f1e8347019452085610046153c0098441088612c424c8a4d081a2964620869502363f4a058c0651482158400f835500260d641ad8a710162256405584070146308c79e8f1f283a049e2208f44816329c40328a41003e004c0588c4114b2256405584e50146101c79f40b180ca15842a78695016103461ac835b278502c6538806514820d541ad8a77074a13ec2f9913f221a11048a140658162049c058820314560ffc15583db137e12ac49481db00ca068c52c89a901a1080e294820318a62842101c0b10406055c6b082c71455080e058888f0c160b2451584050406028c4ac420381620aac1ed89bf017212ac49481db06ae0d6410180de8593222442c80b105560f6c4df8065034629641ff8d58855702c409380b1055628ac6c48409058f314c53842ab8162128c65d8a68816312ac05842058f164aba0d7c1df272902c624984a3040a1dec058806503460d541ab8a450556292c0d783930b5e0b1c50e860f072e35c2163cc1d0d7226c20d7c06b01620aac52584a3040a15742ab854f0ac21f0c0ef8065034629141ab83590806433c9c6888f0c1606bc4e583ef07da02d448241af8806433c4448859072e4a240d793888557128c102855d0aae02c42a785610f86077c03281a3148a23cc3bd843906960d541ab835904f6314c50e84df27620fdc1cb9243222e43c4444894b072211ac43e88cb2246)) (q (ReplayFast.packedGroup 6 0x60c13d402384be004c00c829d1b12077450688be8027007c011801302ae12a425784b3023e068c0588a49146609f408682028163068c009801f038602c425980230952047c257835b06b21c241aa8357025a06644f78a39021a080c155865d0dd20e4c03582c902a612e43e282ef102e0f8c4ea42c996ce0062155c019003e15842a786e30dbe1a7439c8faf0c5e3ec2101c01f06aa0d6c7e58fa90dc60aaa0ccc1a30386136c00c827d033248e45f341a3803e12cc2b0854f0aba155c88d419986aa0d5c9c981a3261902c600f84af02ae006400f802306aa004c1ab835906b602c45248a53095212cc51c811f1242043420682031f563f2c51186e90dc60fb41c98fd71d4601ac31c86370b6612e2058c01f0952006400f835506ae12cc13e81a3072601ac058819884fb102400c41c382ae070c1ad8359269e06d43588709003e4ea419141c3803e1584011854f0aba155c0098183095e12cc08f825f0386292451987c3148a13740868fcc84bf101c00c41c38026008c00f84b3023e12bc1aa8357038628e448b8a3509be02c486c806b178d070e00c81c3081a294c675891c83870d541ad90fd226211247e541838952007a058c0190efe4b4c6db810d139902b617b85c9046d006612f801f096612bc2548157016215840118013056a047c00c89d9149628fc5328925026204340c18a89097229d417b81c31f260a9c4f9401984be02c400c855704fa087c00f84b3095e12a42e6854f002609ec05684b905ee459c11b40ad803e17341aa8357072601ac056427b8026008c08f801f06aa0d6c13d427d9e72007a13dc92114722e1c08686e31f01097e00f825f1e72139c00f825f0b9a02c400c855700260f6c25c821f05ee08dc61c820b1d45097e00f84b3095e12a451f8a65124a097c1ed89bb0526264a12fc0b113b2055c5258131229e1e0c60e8911115d02c600f82f30161060e00f84a9095e28fc532810d1abe0d0a058c0b10306097c00f86b325b209ec0f084e7003e01ac25784a9015a24846168bfc815b314c0f08783110602b490684f11435097e12f80b10306007c1ab835b272e249452581dd025a09f403581550f920a6c25788310686299212fc18304be24941ab835b272e292c09680b103ba0cec00f827d00d6055425787c914ca20c43c192d306862774488427d86ae007c1aa85cd0725097e0588183003e1acc96c85c90a9e004c4bf837511fe04b40ee806b02aa1f24418801f0ac2153c2ae855709ce0d0c25790da816302c40d1c5cd003d02c625c801f01621e4435980130dd6082c11f40b1803e12e43c886b30ac2008c1c884a90dd602c42b0854f03861a720ccc1e3003e1b041ab83590efe35845048409111e02b43058915140a03820c1c4b3003d055e24f801e81630adc5fd40ad81760ffc925815680cf02841218ede80cb12bc00f404f8d52020a00fc04f016201942b080230a9e0d54009835706b20d6c03380ad0306314c0d1869504be007c38489f913ca19dc87783b307ea12c4221811b1f91007e03381830ac2153c03281a30d2a0664289801f06aa004c1ac8e8105920ecc0558f2284bf019403381a3033215842a78695015a060c629804f01620d541ac835b04fa1c24285896f059219dc1d9910e834702b40c18c53009e01941ac835b04be068c13e87090a1909f64f783f713c9068e12f818300ce01942b0835506b20d6c0d1827d0796246c60d8f33283a110479d427d834602b43c3835506b209f4841809f0c9509f61ac835503460d6c879825f00ce01942b080230026507487d8445067e3ed20d1c1831882097c0568c5300ce01942b0802306aa004c1ab835906b60ecc1dc891b18363c6c790941d07be3ca450f8445081a3ad40d18a1c84bf097c13e42c986aa0d641ad90f52252110489741838306019c03285610a9e0cb434d82c8865b0d541ac835b10a643c2164c359224d060e033804f016201942b080230a9e0d54009835906b6060c164870918821a544fc8677220a44cc221833f1fa50b260568c5300ce02c403285610a9e0b2434a832d0cee246c1aa83a507310cb652e8397145d0b2603380650ac20b2448d8c2106da50741cb894f065a260a1b6c0ad18a6251c03380650ac23084a0e8973065b029c1cc42c984be019c0328023003e0d54009835901560db4896873b024210442208c1484bf019c03284db09ca13f40cc86b1129d060e03380650306136c12f86b10331060e027835906b6100c38489ef03060d6c1ac832c830702c4027835b06b2100c38489ef0ef6019c03285610a9e0d5434a82c913f21bb433b81832209104688783bf1e99100e032850d04fb019c05880650ac2008c2a7835500260d6c13e43f586b20d6c89583b322650e961df910487330d541ad81268333066427d895c86db0d541ac835b2252441c1df8f46867f12c408d432d8e1223840b9804f127e019c99780b084bf13bc2728a5280cf02c4033877d00ca0d6c1ac804f13d21c2451a897b129205ec27587f280cf01940338a43009e27a40e1c31d0971019e032894900ca013c4f4871306b60d643848a3509d2007c0098513067d013e0328067009e25220c1c4f507660ef450a88f8809f02c402780671276060c27d80b10cee15842a78065009e1a54011835500260d6c0e181212425070e1d2835706b64e5c0c184fb0162) (ReplayFast.packedGroup 6 0x260405c827d04f5129600e801101521e4c00281f903fa139c01982970c961ecc4b541959d86065477642918ac6154425281ff03f20a4473a44cf899e308a2fcc55100222a8a2f8c4f523a117ae04b85eb04b517be05d829b03c2029496d839701be1d1c97e87b6898b031401242cf82f6076426241498efa0b3c3548148826f1d6c3ac93e1039e1d7409b813518ea087a2ecc7650eb21baa2ebc4f517d9118e02680f308c6047a2e3ce97128516962d28d548027004c56545bd80262c822d9c013179116ae0098ae08b3f004c9a84591802616f22b9c0130f1d00f6009803c848f004c123437d80260df20c5c0130315065e00981968acb004c72d456180261ab2260c013098115760098b268aaf004c2cf4115802604522a7c01323e9151e009922e8a6b004c90e451380264732059c0130165142e0099160826b004c09a414180260502012c0130049142600985648a070a7c5ef44e789ce098497044e79fda098c76644b989724572272cead05823baa270cd5b1da913761428baa899b09b41378f26897309b41378f52893b17e47f9441d83fe07e40fd82c11d4910463b0864c88071c1459e43f78efa175a1fac61b11f90f962bd841c85db0bb43d2438f8a420e3a045c08b1635010e0218d0487c7010c6e443db808632721d2c0431c290e860218e108733010c6d24375808636d21b6c0431ae90d6e0218d3686b3010c6674357808638621aac0431be90cfe0218e0c865b010c70e43238086378a186c1d323010c1e26f8da0860700ec4754301865e370a167c77d2155033692a80cc8303060440242cd800a0a5c14c8a0a859325f444a8a7f0ea2258a030c07700c10a4601080111052046213ec1ff03f609f44b18a7f12fa04b419e88fb106a129c3ec937512ed09f6095813111f612744be424d84fa13e4126427d929a13844a8424d89da29420e1c5cb047106365ce8a0703be243a05ac4f712a902161448759037246ca030c1f903f6070a002c18d04fa001416483ff059900160c6827d059e0a449e3876500c207f40fd828903721d643069147000a275c4e2877f255e4ea448489db219e22246b888590b22021405a89cf0ac607fc01081f90aa207ec0088e7909263f9c34d811f142d02d6867888d11920e8409682bf035d02160ff81fb03fa41748389041010a176414f824c800b063413e82cf03fe4f1c3b081fd03f60a240e0831b0eca01848a381f90602282c4ef8303054e41c48209009053e02d448782fd0dde173485e856f0b3216dc0029470816b06349e381fb03fa451c167827d0602282c0ff87610512070418d89df0efe0c0c153905d065e02d430681e30a320bec507881f060e370c25089fe860707ec0fc8235291601dc035890f271a1734507430183fe4f1c3b081fd03f60a240e0831b03721d648a392af275207fc1818a6f060227d2181c1ff0dde248c4868301854e1fac8384291a78e1d9403081fd03f60a240dc8759052227ec4e492af2752244c3778a28859f362413e42cd852207ec0fe9147144909f613e818d052228841868a610c1e147c0ff81fb03fa4f1c14482c90eca1d643b080b5038206e4030831b13a627b419782cd140e4abc9d4891f14ce076c3bc881f054e417418388f4859b0cbc0ff81fb03fa0a843c081e120e2415481d830106060b3416791d2861b07ec0fe914685df39b418f42e38eee399a164c27d031a0a44204840114410aae2b1855109490a560f0883e8523031c312829084fb07f40fd818d05124f1c0dc80b50eb218348a381f9155e14e413e850907ca2fc44c789310066267405181d5080e21b213ec18d03f607f48a393c70eb20a240dc85630aa2301c29c8aaf016a18340fc8011247a09f428283e517e2306c4c78931006647244ce427d8022154491e818d03f607f49e38759051206e42b18c070a722abc617851284f7146c0bd81d50fbd0636557895f031a157c2a886050475097e2af85510c0a07a60fc81fd155e2fc20c6c95f014a063455781e91ded06364af818d0536269a0f4caaf04be07a420289b483d3133c39f8787031a269c29c893703d2240c25184af135a2d244de425f92be08ee0fc81fd17e1065615d81948407484417441c385f6173411d418d92be097c4d08203120609ec4de81c3031a26941538e5d1032204449b81050d8909ee0fc81fb015a26e414f82f704be26840c689a503fe4d7212fc2eb03fe07ec0f7c2e305c21d5c0f7420383fe07ec1018bbf1341080e17c81c3031a26942b181ff03f207f417a82a7216a416c80291df216609a44af41c3926e070c481866f03fe00840fc81fd0022041408c84bd0406257c7ac8263155e3aa2101c1fd03fe19bc0fc84bd057a257c1308f7e8387070c10289c08387008400881c30406240c08c818d134a0bdc0ff81fb13fa268415381051f25080e17c81c38cf226f20c6c31d12be07e40fe8aaf099e2fc200fc18d003d069639087430e3d068e36986db0ed906662bd856d1ffd060e85081579f0e02c61608ffa80cb00e465240238b8e186461b401f83fe07f4388831a803315dc1af4013803e12cc03280231242004c12f8d8900320f6c186890680470194009801900460f6c05881df0efe055c095812d034a1e9c4d141578032097c0ef8cb5003e4e5408684a904be004c00c8da7135d02c6032802307b6004c00c89b7052a))) (q (q (ReplayFast.packedGroup 6 0x1dca70434f88ea048219ec33d007200bc642433d99f600ac64a42ff807e0462167c22f1a05083e2918525038a32fc1078d0a8593194c32a82c91a790b362e985d51a6a52dc69042c9a96a34a20c6c18d18490aae0f286a7162d0aa6447860b00cd0a5e97785811a050a4667481691a5509ee15e8d2a835f04b40d7424d9b560afc723420f9c5e0b0469e41c5838a347467482bd19e107160e2847883d3156c2a686048337066c10781e904f5083e1dd81e9076a372a0f4c38b033607a41da83bb1b96083c0cd81e907860ed4126949b19a10936107824d0ff20d42126c20f033607a41e183b519a2387c16093e31a71066ea49819a83d309ec1c681e91bee0f3c6669327049a17846b981f50b9e2a040298c9b070211b422b8de11c1637ec1a7856b0ca6225c423879f2879093612681e904fb1614302424d849a529212fc05700b20142126c24d0a4e148c12f83a9071609ee6e383c71bed09361dd83b50ed21d6c126425f8ed21d6c12f83b5077609361268dca84bf083c2ef8df7078e371c3b4875b049b0e2c32642438ad615bc6a6423b9b9e52d46cf420f833607a60f483cd078237da0f4ce07076a386a0cdc5230a4e47040cd83cd07b233420cdcce3079e386a0caca03058225e20c6c3ff080231220b9c58d25dd008e078916a804303a4221841a803b02849b74011803a0044011801d03f207ec01085cb15cd04961ec908c80430084008801d02e64c2c17e40218022007430c81ff03f207ec53f81950042172c8ce864904721dbc3ab87870f2617b40358aa7031a04940e383f306d6066c50792b9124d066e0cd89ff12d2243a0cdd2b906de24aa010c1ff03f600820cac01d261600420c0c2c11f2505ee2048b4082e7266c1c8948a816b29fc17e402185e2486a00ec0050042007455780b5014a028c4984101a0e2428415e8ffa816b07fc0fc80619d863bb415e8f00803f41fc7fa82bd20d90076002801d003e008614c827a803b004400e85630aa2008434b82ab0ac607e42a8855f03f615642e68061046e0bdc0c6832105fe097c080899d21b61d3c4c7402180421cec0f48aaf04fa24c2033c1e301bd00862b18551004212bc251869a8043004400e8407080a298200fc011003b186461c85630aa2477c5f286968023007c033855f003a0eb42b181ff004207e42a8801109620fec25184af247a02d408f869b1452119433f83b303fe07e47e490bb0576409205ac3fb1431019e1fd84051441007e0028067003e0a6454c8b6b00ce05cc0bd926f003e00143bf80b5117a493c1e083c50b2505ee0028a2d13f60c744b889450ce2278a0b9c067003e001414c861103c6175a05ac8911ac1007e00f8951016a00742af83ad155e17e426740b5800a019c14c801f04ee18a43138563004202d4199831d0f1625444a28931127a14840c08243129a17043828505072a1db42688485094647fa05ac0050172019c14c861103f207f405a89fb1a324a844408970816b001405c80670532007c30889410f0234649508cf3106a21841e2926e803f019c00f801d002202a40ea800501720a6405180df0f721f4c31485510abe181411d8967130e21542518976815b3e447bf82bd1eb1007e0028067015a02e400f899d063a25ac05192a0803f019c05681d5000a0a6400f80a10e2e1edc3dc88590fa602d45168d5914b502d600e8011015207fc0fc81fd1cda05cc0ca40ad80ce2b1c0024067800a02e4033820f015a05ec05a893112821e0c96d40b583c6001405a81010526028438b860b111e20cc68b83431426277c38382a8816b001427180b512d60a5c938417b9442261c4f68a07003e17bc52840ad80ce083c00280ad130e27b44a880a1003e0c740ea871714a229ac3dc817b049a043e3e9819a815b007400880a9000a019c0fc81fd03c602b4498893d0526007c18e894d12b6217c6bf40ad83c60014056810101421c5c3db87b90c1621643e9888f1a2e043c4f189f713d64bdc1ca84f70e0a103c0ce81730222135c28389e6821f007c18e8a5a8203259c00f8980815b078c28c800501720cc40bd84e3016a259c4b888f1063a184c4ce8d170eea35fc3798abb26aa22241678bbd0ba6226c34080ac816b078c00280a1089e1c5a056c675083a0e7408781010b360dc2033c0b5041e019c002833103fe07e40fd80b905260a5c4988971130e25ac0ea81790a3e02b49e2899711f61dec8678db10591019e107800500ce28844c389510486075405092f3257e1c5a033c01d002202a405a8291000a07f44a2806712e10a4617f831f052224c40108011278a046447d81051f0d0a460028243014a300a05ac955041e29845128291059a29cc19e8a0b016a49c219ec005063a263c4f880a118210b3605193708523001413dc293131d083e13d8955052229cc25282cd24920cf417b82eb13e229bc10789d6894b29cc4aa833d13e2028c0ea80050172037c3dc87d30a0249b219ec1d5000a007c52a898f02f613b4050819b0fae1c5a148c27b12aa07545128005131e0a4c05087170f6e182c401883325e6090c4f8831d067a282a13dc29103fa07e400e8011015209ec5f08931094a09f60518ef684f7007400880a9094a1e4c0ff855f03fa1ca439f83ad0a724d0c2d081d1036a0c6c13d800503fa0294772824313c6277c2f789ea84f70014198893112d6) (ReplayFast.packedGroup 6 0xaa0afc15f05f9159e18a831e855f0ce4146821102db0c5404994d282bf0ce4157856702da057c0639349062a0022311c29f1dc62a1438646138e521cd40154567a4aa159c15782fc8bf30c5410882fd0beb1b64373802a8bdf51e414545d78c121c0428445d38ac21baa2e7c15b02c600222d9c6c922cd122e24583928b4f229c07d45a5a2de308a2cdc04722f1164e04a94748ab3188c2ac458d8b0e390a2bbc5230c05159e1c9849f01990a762b3829d0f95159e14f8abc860f306458c8307182d158e25986be8abf120c91545598eca1d6400b809f0bb626442d586ea8a270ce42c185b30a26180a286c29f0a19149e2c18a8e8a4b161430445238ac202da290c60310e214243c588d08a271cb40e74511839e1422286c56d0a19143e2a4821e8a1b0a4c3f844ed85b24ffa0b5c57d28f105760ae816b0011139e0cd821e89c7160c30444cf80160114664821e893b03c4012444f889e1272252c0b30e8111e6801915b215d11de5d88bad213d1196767902f1ff9117e0c584d4889f0b0453d441d85a64e7c83e43b18bc2067a1d5c01b0b3d0e76953809b09ce3fec133905486e306f415a418991de4a1465f41858312061401243658afa4faa1a9cef1210a0ee4841435183724af21a1d0cf234a0d0a1a7c88b0fa617d207cc0f90cd6519a19ec65300410c062bb9236859f166466a42cd88ee4522164c03f04990ae615c82c91fb2111c7dc42c9887610f47df42b997363f6a14bc24301260022148c6b31e9d09ee1d683ab0bce1352000c0010b49068e00081a284bf000475e424d800221aa124c001168d0916000872684870004583423b80021b5a108c00128dd04fe000813e841f000415c41ad800206b2044c001011107c60008666839f000473841cd80023b6a0e4c0011eb907160008c98837b000497a419b8002169a05bc0010a2501e6000864280a700048b840518002193a015c0010ed900260e78001833600042908523073a002421c850c801300ac1268009059e0a441b881c50ed207342928523045e08b44228a81067a014c028820d03e60a3c05b8d991b02365c6468d870ad632fc12f88db069a363441d80e90ca61f9438a879b0b9e35ac03c825a816f09340048845045a02dc64a8ddb037a034c66241bd86e200244228ddf038a08ec3298353049a08bc540856b00a6011c13d92691ade371c13287fc816f07343b4820d051e0934004822f1502014c116875b0c8e0dc42308297195202dc0239269077a326a05bc24d001208bc5408631045a14840de85271902202c13893a905ea0bac5cf8ba5163e016e52f8a9c805700ac5408009045e0932015c5af06d60934004822d108a0e4a004c24d03360004a258371041e002467480e91a9a1114164802b06a6148c29380b707220e341b28a811a5a34e468f8053048600e46ae81f300b620ec3cd87e50f3a01e42e794db076234d205bc0091912349c06d8d38813b05fc180400980120b041a8839108be107406d8cee8013066c00094c506e2347401b820f01d207c40158353069e113c907857b00120e4422f805906be20ec3cd8b2d013a02bc673400986e2113c540802b1a3a0d3c9078d5d107620f43cf80b7195a45a43ce8037041e03a40f88353165a0d9420e800929b6016c73781c9048a1e6a05bc79d005615eca1e841c80570d3c1b885250a4e00ac232922b070e0e240048a8106a2117c029824305820e04227920f11b633546cc402b86e2083c1a98d4d059234c405b8ce9070e0e2422280e915023224121825f0056084441d88db070234b2108c1f30f3601e402981f322d21f943cd8211059a092413b8d4926f63482232c37119fe0b046f9445f86e232b41608c84889f0dc46ef82c119f5107668383711c3e0b0469c4365844e09321a7c19b0002102c22f9165041d0a5e66a88da84f7011c1268769039a459c2a58221051e33b2126c3711b7e07146cd819b0002093469582c119ee03c413d8daf08ea0134090427b852e36f413d824d1a5607146cd83711b7e0b0467b80f103360d3c0004297833600041b88dbf049a34ac160949919ed0936126858123c233041188c9101a6360a126c5230a4e093414b8d2b23c233041b28dbd292236cc42283bf1b5d0d960cd800107ae2d646d74297852e0dc46df85230336000429082c1297e33da14bc3711b7e07146cd819b00020a5c69582c119ee1f8c0788cc1069f11ac8a44297852e36bc0cd80010e7e36f412691e104f50a5e12683711b7e0a5c16088451a550a5e0cd8001248a33da126c3711b7e07146cd819b0002093439f82971a56163c160836519ee03c41a742978336000439f8dbd0a96163414b8dae881f006c12e42978a46149c1d483bd1b6509ee1eb8cc0849b148c0cd80010a4214420e2c27b038a0afc1b88dbe838b09ec07e82a5033600040e2822d04f6066c000945b052e2a0415f82a5195a08846b38d99049a47840698ce6849b159c2c3858d049a377c31887f104f20ef40e44297845e03f4152819b038a000213dc2a50336000413d8cf705220716a2d81c4852308bc1a8427b881e09ec14b8d2a84f709ec207822f0521106e0059346881f066c00094d5057a512c6df427b83360004a6a8d03081e09ec6df440f8336512c000439d8336502c000429183360004148923286e3066c00085210a4611a4287436f807e)) (q (ReplayFast.packedGroup 6 0x90e13b8005013e187c2d585d8841300e44228097099a0884144859b017e0a72101c70f0a11057e2c7815f04e208248a2415f9e523d442868e5e81f7057c7288f12812f03ec01c8097108a13340afc27121a20f2c86e40fb80720c1404b8845099a3c3c78b83c91e25025e04b833905ee027c01c8221051e02fc12182f5068e08b43a284cd040609c4182884502be03ec3118845013e0a3c05f8b1b09260e4c031c3390002018a07dc57301f639a42868fbc8413413c88a850d1d4d080e04b82f50072088417b809f099a211411683050e8a0ce414780bf0486057c12986230406124c104825104ba154c2bb42538ae63aec724850d1d69094612982510b520e4a128c09f051e09dc00285090d6a018c1c94203813e0a3c0e380ff04ee00148b382030b3e15242a6830f0b4d057e977811d0a92153450040fb9d7609c47ee409780722114266831f060a094414e8039099a144418f8253061e0c141948277000a0ce410c8285012e012c10485090bde057a04bc2830072133407d8511063e0c3c1829167012e162c0b1815e8a230c7c1288305108a088414e43ab88b2040a14ecb011845080e13b800522ce152c00b83ab04b9057e2fc936081f700e4266831f06520c3c1298315062e03ec005800f00820824101823d0a220bf40af829c8a2309dc0028b53026a027c56182e8853b09dc002833905fa17d42b082870a9e12ec336853716720022101c03901f60824182831f062e094c187832904ee001419c820d043208541428627053a144207dc039060a0c7c18b831504a20c3c26691670b16189c07d8b010ab103ee01c9167002e162c313828f038e09dc002859f0a9a0ca4266823d040603ec19c85f505fa0ba40a1921108aa12d4217941b1169080e14781c706520ce42fa944b04060bf2313c329099a00e41068221042a0a743a09361246617e62ca82bf216609c478145ef8e62073a2b9ceab04e23dc22acc38d18450a763c2878905370a7456c829b0ab215ca2dac7370055165675982711f61163e82782711db914de29b81ec8aeb07c435f4559a74620743e686270c6e2cc2266c4cd0072161c13b800522ce00342ba86070e6a16342ac8add2365163611082f7013e0a2a2bac58d063a534a26eceb304c63de2266c039263e00e42c38277000a0ce42668559047a08548b3800f09ba0a340e0831f06521cd41b88e6c89bb161ca3c44cd8072525c2c3822101fe21142668b5305f60a7430387290e7e1cec2548b6f021a0ae48cd9479205113362c382d1813e17ba09ac6bb0d6e142204bc277000a0ce41288315026a002201cc039012e03e605782d28073025c07c82f705ea1374113858f1aca0e341c48bb10aea16d426682d108720d7c01d80390e6616547b545b58c7220f43cf94370b6a035c2cc8ed68b2b13345d8944b06f1163e04f92ff0515137604b80af22e6036c5d842d18c46047428941ad85a2165207cc1ad01f2025c16941ad8b1e0bec07c809709b9057e3c28277000a1b540d685aa81f3057c2c780f90bf1179e2f3802a8bf309dc0028adb002e153c2ec8687065103e607c815e8b1f025c2fc82d302be01dc14e809f044e0a3c0e380970bf21fa46b28277000a0e345d8863905fa0ca418f830f04a60ba49d986b70a12163c349917d1dc6144a2fcc09f15b6057a26ec29d09522dbc8af810d0a25057e11c809702be1fa414184dd042a08fc3f4833906520c7c38385f882bf025c11c823f042a057c17d8e9f053a083425784a9093e189c5b781df021a18cc5e793670f8a1f2440b8831107215cc9d78c1282bf08e410b8215043208fc04f8c750ce6057a31bc62701b6383a313c29f0fa913362668ec88aef156c35f45218e0e17d2289c8e71d5209c47b541538daa1b74015409782a60e3404b408f811e0a2a26bc5e10a11054e04b852102a6189c13b80050ab20e249bf81559d3213220a9c521012e01dc03a806b04ee001419c809f02a608dc10c821502aa0ff42f0828302da144c2bb86070e521cd439f831d0056534c8fd801b09ae046423d81f1090a10da2bbc623023a3d6c1368eb282ab083456c829d053615cc09593a3103a1f340ed81548ae70a7c5f44153813e025c113828b011e054c18e8606860f0af47834153813e025c113828b011e0c3c14780bf038e09dc00293390a4201dc0398ad9053a0bf417486b723be054c79b8b6f094639d414d88c282a70a7403580fd0ae604740a9873f0651054e9ab81db0946054c3e48831154a230c14f83068a43025c03a8277000a03e42ac8ac081f3089c9844097812e16140578239043208fc29082f705f60a74303873f0e7615dc77384a9073a457c5b7810d0c6e03e42728f65087a3d9a272c26104da139231bc0db1cc115de13b80050672178414285768a4308e410a823f0672027c30387350e7614847738637063a097c1ce81a781ae036c0d3463785fa2b6433f84ab16dd14862c294788917509c14b8ee6812f08fc31b82f7015e08e410a8219012d0a5e2458297053e313a245c6830cfe0a7c6374097813e0d1c13b800506720e4c04b80c70506018c1ce84990912124c9c082490056148439485831dce0a5e14f8dee812f0e4c19c828d052e48ac1f89349012e0c741218eb91c850a5e1c983450916122414b46378472085c10a8219047e057c313c3390db21b9c1248b651e32) (q (ReplayFast.packedGroup 6 0xb4c04381451016014417c80050b860bdc09b4087828a202c02880050b860bdc8f0808b033d01460a2880b0666001404381ad045e0bd41a283470fd2073418e813f04ae06fc0e3800d00a2163428941cd8a06027c4058333000a16cc1218284835b021c0a2880b066600140d681e7052608d43f482c902b604fc625831503990b269048cc903990a4e0a2880b035a4abc3c58755010e00142c092ef241200142c085b30a06459c1938679001a4d843688b1d251d06b604382d3028a021c0028581026f4bbc2c68594810f05144058005010e08bc17a8e9f026e16340d641379d3e140c4058ced27b6152c2ad831d0d2e16342d986790735021e0a2880b0022001414981e7255e0a442d184cf1ebe04dc04392a306a10a4e0a28005052208940cf850310161b9467693db008a152c2ad831d0b1a16cc34b86791f650a4611a8c7b23c100e60e78038851305a411a426f839a08d2131c09304b9080e18d870b0405090e2bf81cf0d2d08262c092ee839b168c0e6408ba7d2022c46b823a83df00140a6c58123c105162e5800480bb0ecc79a40158e223fba002c0150c92051402e800517820bdc03b8015015e1634254811d0b29051604f8015028a05340d0c7870c8d05360a2805d00ea01dc00a800517820c742c6814d05d606842ca841d06de088c0f741a19d3e1b941048fb0828b0054324805d00ea005400285b30a06051433c81a1083a36a49b041a18dca090c571819f833e41841309014833f09bc9d2414580ba00145e083330a0616cc03a8077002a08b41a286790b1a05145f884b90a262c745ee82c8828b3a7c37281ac802b051439d873500ba0014039819f002a0bdc148931f0dd608dc357821e802b067c02e8077028a1cec39a8011000a2f042ff85fd0ac21bac257822d05e619343e7876b015e06840f68014834310141ce419f80ba051400281a1033e0c7498f92e3041702bc1fe41a1813e017403b81450e6a067c18e82eb0c9a053602e806b000a166c281858d05da04ac06582a71cba207440c87cd1022208c0a682c303420c220cfc09f028a1cd4002864d1781051630381450c0e027c0afd2df065105163c6815e80bb01741058648802b05b49bd819f17ba0a4c00a801b001200ac0a284870ab9082e02e82630f2a004410585fd0bfe1cec1448ab884170174105826285270c5c12c426380ba0ca42fe82630b0e459c005884505262ae214fc5df09910a4e61c861904c9098e11c93e1047e017400283290f0e1ca42ff850d03364ffc10f800b0726133491e425b85be0dc20afc15f0c99082e3ca92df02bf1eb438c41198eaa1042065c29f05262ed202ec0af0a6e001406582eb0ab2057c3c5831d255e12f42c6884509ba525c02592ef27be046408e805d0a96006c20183ae82bf14dc06580050ab202bc303832705d6082c2c6825b0b29032e0578537000a057c3c5831d255e163413184bd01961374287823c8197001429b815f063a1e2c957859b05da0a7c17b850305262c340658bb4897b095c12c800d0a96459a131c53702be0c7400282392822098a184c26106110bb614f857684c7001429b815f0f164abc2c6831d015e0ccc11c858f27fa1cec394819b043e106c27284e104c612f20afc00502be08fc42285470479057e00285b3064e181c057853706660d141a382f705da027c2818845044215cc33c815e8b670a7c6c545a79dc62a14567459b853e3f42287d2ef0836143a2c6c29f0b19163e002823927fa1fa2144c2f70ba5096e02592ef28aa04642a5801b01da03bc12d8289063516367e881051e590bb605785370666001411c87e9062a0c5c291420b85da082c595457785262eba2b9c1cf23c50a463c882908ab30bac11f40c9803603222a7c2390a8f4ffc1c94537800a2f0216fc2df05b608f2286c7290e6a1432291c19b0399144622b94dc8a1b4f8416e82f3013e00aa266c4a909560bf2190c72b0b690b96a1581b917ba154c0e642af8bfa1e1c2ff8729053704d401542898ebe0c4c17242858cf212e2138d017200a0afc7ad42658726127c53e425185060ba200bc0db1661001600b861b25be001400b8ab7064106f622482b881f70ae42269212800b005c07d91470432495c0e0861b04ee001419c83290f0e39b491a81bd0a8d03ee07d8ab7002d03ee00b861b25be094400b80fb008216ca129c1e316ad05562ad825c81f7005c324825100ea094c11b828301f61b9400b861b071246c40aa425384a2005c30d8321061e01dc1139177038e19343ab878d154e0bf2128c017156e005c32482510b0e51ea128c0170c364b7c11c8283047e085400b825105fa186c1298787055e48d2129c239050608fc10a801704a20bf419c8321062a0842128c2190c360ce49e085e104a20c8418b85f484a3186c13b8005067217fc29140fb8b0a51ea04bd349245500e60f8847a802f00e404b801701f5090e831826521d108261328f78802f0104111828b002e459a07dc097099a00e413b80050412163411e821901f64ea40da81b9051a005c2ec854f048647a419340fb813e0a3405f8e3901f5082e255804b17ad03ee42280fa841300e44228097099a0ce418f83290e0e0824995823d041a0864121828d038202fc18d919b1c72082c128878506e203c432e84a916dd082e8f492a50415094656c93610cfe2dbc25584a30535) (ReplayFast.packedGroup 6 0x19ee1c6823e8cbb3f241dc8ebe8ba3140432e4523866e0b6c1244297852e174429146719ede0b047f14667871a08e22bcce8901aa3bea1f2c57907ca40842b5901c82cb059401f8acd27a603c43364643878e190a311c2fd0c462c2c25a431385b60c4c01540e7820a2c4c0734335866a0ac201ec0c1007a0fba0f7c39b0d3e07ba2cfcb2d0b3d19762758c648c6b12d431a82fc82830bf40a080b4827b04f415842d185d60b4232dc2a90a55194e84d8f3f01a63a7231ec7790c79193e3bd86ca8c972e1c323d19b0159191656782a115610b3e16788da8c87421c847843d211118ee11c82f327fd18de10a84cc8c6708e417893fe8c5b08e48aa80ac8c4f05a46c24537880a14da311c2f105e602d605a84b48c43085411c450b8a1649ac84d450b97ee3bc41e38ef6898b1ea4a344091812251d2174c1f7023e142c07882e881830304262461f965a409a301c3f30182145a2fcc96117ea1aac62f426197aa52420c8c42f23fe09840c845efa1760efc78645e78ca6291a2bcc3e50af215bc88943258bbe0c922f1c0010a11103ea3a805c841f17a418c840f041d00760f1801c8bb31dec45b877b0d8d174e3c680330c990ffe57c83ff15e10ebe2e5823c815702aca19426d89ea09b21d3c091075d02661d380988013024400445c38e0e0c7a2dec46b0a2902ae7f288ac8113022405544c98c3613222dac7930f12181a07ac0f5056916ce7288b1520f114ee0029078898313041f6437996822dc212bc8e506f2095a29bc40716090ae62028ac884af14ec88683d11e45017602e8257057214da2cfcf05057a3ca2247c62514f90ae61ea8bb88283188425a40f782820e2424740f581ea03da0dec389272d03ee07d82b9089606f22cdc58304921c8c3014595800a2cb22c7ccb10ab625d22c6d28511dd15862b083ae8aef3e0483f82bf20d904962bb8ef1024a42222bbc57707a60f5477f4577a14e0f5c77d4573880a31222b0c5e30bcd15665928409164510c626384308a1f143c336454988722cb22a3d127077e3d1229bcf1f078643c2122c033048906fe0df8ffe8a270b047c3450f81e60bfa05bc68d016d0a767c382c1214106fe0df8f8c815b0a74056450d8f0a174a14dc3370535139601d84e48a072e242048b8a826b04d430944e5806a3b0a26ec51517e512e62a4888688f312e423c406588860192267c0110b79113e0e9844e85cb0a0c17244c9a78e167a245c00515290a5e334829683b307648cb448780764eaa200c40124dd10d6263845d0a960ebc00d854d086911fe2ff85fd03eb0044284408183ea0202227c12d08fd0a8e00282a284eb001413a443f9f023fd4160907e84cf3d647ba82671d5d00ce002803285a70b4c27d8b3a86a72ca41698b228197032c1a99095077e3bda20ecff7211a09cc7784411800a3d647c782731d5d0ff67c18ff7057641ba1cdd08f1fee0b047c1437ba1963ea422690de86130f4c84d425780ba448479f83bf21fd017612b805c837b10fc0de910885db0bb477f92671ded0bb6176908505df0f5c84f42ed87a20f2c84642dfa0222cb4865408b8442022a07bc0f700110b4e27e850118990b469ff823881f7484c07d9225057109b63ba8a150a6101761368e8100b90b262e487870c92193439d85d8858b35f40cb40139afa004a161c237263e08f214ec0fd089d0a5e18982b285271dec33f889d24290a46177832885134d5c219801483374f840cd428589de0dea136d0ff1d023c8a135c5830d29098600d9474837f0b0485641538b064f340a940138f1a2aac00985830dd5054e0df815284af0f3c1da83c71e39090e7779077079641e2105d0a11f0e0afc83841ef9fee423c15e906e839b0f247fb4135a7ce04d20dfc7291d2105c62e5862c82d7001454141458f0e17fc0cb4135800a35a46918cb881970d4c1e583b31de90146002905120fa09ac7774005800a0e4406581bf028a0014028857d026a08a417d82d0826b00142e680cb02d606fc002809f026a0a3405f835125463b1a065c1bf028a0014028857d1016073419992af03ce0be417a878b019608d4164815b0956122c099c0892545032e02880050afa051440581bf255e1e2c301855b05f2140c3aa875705ea079c0e685af04020894a4b8d5102e2482425582ed02660a5c15a82c50636032a0dfc145000a01442be85cd013e07bc0df820b04520a2c047831d1c85082e0f781bf000a173404f816b051a06e48d9878b028a181c02841bf83de0ccc00285cd013e06fc0a280510afa166c28181cd04160d1c17582ed0b1a02bc121831d0196097c1538e5d10322044161826104da3b82121c14500a200142be81cd0a063e545e885b284170144002857d028a07340df8ec700a200142be8145039a3a7c2c68f7904c23d6a0e6c1cd1c8507be00285cd013e06fc0a28bc102d60a2c114820a839b4b8c18e880a837f05140288005045e0894a4b816b0b9a027c14581ef0b1a13720b5c051000a05140b541ad82564fcc9d1419f8afa182209fc167051104de35094c080a300142e68050826b1604118822525de021e1a8828e80a302bc04f8051000a021c114828f017e0e2c14e40f9861e0acc2ad8540811704d4174408781f20014028809f044a0a3c05f8087108a0a72043c00504620894148405180a20e440024051828a202c02882f7010e))))) (q (q (q (ReplayFast.packedGroup 6 0x213445594332115025e0008233006619343c380e7019a039c0008233006619343c38227011e388c96f8c39000a2aac23e822d00ea01dc00882fd01ee0b2c0de8a7f11de0ab426486c3012e0a1433f81390d5604341c48fc30b8e3dca09cc61d220a02bc3f0854681cf124c04740c99ff23f8c3b19432812f001432b408f812e032417b8001044e023c0b680e681eb3fec08086270539023e37386d9011d025e06482f30d82025c000822d044e08cc008862902322aac61b876b00661b8c1f280e70e2605143288165015a0e6c034919b115622a4122884111661a14243900281cf032417b8328819300041c480c8819b160c6be81388193032404b800100ee12d406687890e7e4d0c29c81b91d1a031c09e40cd8c0e03260648097000201dc11984b5015e388c04f818c8193025c0008077046612d4711861509c6025c0008077046612d47118619013e1dac08c8aab071e18a4116807500e6089c0088d7d01920b2c17480e7170e0332064c2fd03d62b4405682b5019203d2073c43323fe04ec5534097895200041c480970e76025c073816d8e7e04f6057850a81cf000403b80970946039c01980050e6a1cfc1168227097207a4346813d05fa202c33883370626031c99c8e991cea12fc02e413d866610da073c0010466025c21c822d044e01dc0088629028a17f42ff868b15721cfc07382fd05960c5c06640e7812e0004119822d023200440a2868b0bfe17f455c873f15560bac1b78646812f12a404b8606811f00cc405808f0d91025e34b8096819b0f941cd851700d2228c45591691082250c2438ff8812f0ca46be8001045a08cc1f286290872089c17592df015e027c0f784e506be20f43cf806908d6142a034c5171ca606fa000c00106e203342e6849f07260bcc11c863b2802025c034848f0a4103361b880010b9a0e4c37386d904ca00442c3872927c207a42f140638b061ada000c26501c6018c1328011094612c47508e8d06e21e24394873f063e14e40da81b901ce0e4c00080cc8213064413040cd823a031c3164001866e00042c380cc81cf16fc2e280cda8f218142918202818f00cc47e880a80c70dc4132801101ce1cd4394873f00c60bc425584a102d2031c1c385bf0b8a08bc0668bf308e6060a066c03316de202c36480fb067215d2063c063094212ac1788393021216b411c80cd280205b4063410986e2099417886c480c7039c1b8801105fa0cdc03184b50d7a184c0848387045218d42ab410984ca0dc439a872901ce0bf403184b50d7a1b2419b82490c2617b41c9848306ee0d9c14a8621292e2e1a031c0e705fa0dc4394873504ca018c2df85c5045208bc084813d1d3e063639f850a827b09941b887350e520bf4084873f08f602b4291867c82130044019880b0536178414540638926039c1b8873f0e521cd4132839300c60c5c17e83710e7e099423d862d0b0e04248b34063892600cc405863700c5039e1b8826505d60bd418e850f0926457c0738393045e0634056813d0565063639f8333006613b40c640e789260ccc244848306ee0914386807f031a039c7c3450f86e2099418e82eb0666025c287854e8c8f191c23d454f8d8e08e204bc22104520e4c04b854e8d9300cc405833900551b162c393e10d89143e2e286c4886f39cc3094109801e1cd40f4810928f210dc287831e8d8f161c362c4b903d2042435f86128d5f001444c8ba48c673abc78082bf1dd913061bb84c089db03ec242861288e707a48d384c086e30994303429580fe0a540f081e318150a5673f8473052a1aba168cecd1e8a0b0475b426586e21e348ce85cb05a217fc1c98ab7186e0994a17863a86e30b442ff85cb0c66027c1b884ed0472194e8f0850a89db172c319839305a217fc008873b0c3613b4034865286e31cfc1684335866a0dc2319c2d106ff1e1c95840c7847201a425a837f018e18ca168c2d106510a1614284fb89f62e8a361c00516890b460088d7d0f2a172c1c981970b0e0b42154c2a902e9178e12485e28d7700cc2854245970e091407d46b783d21a6a0c1c07f03050c5e74f850a80c7018c147408f811e0c5c14546978b0635f434b46b181aa3bc2355c40515351a4e35590a88ca715742418aa88a1f005416d919e86df01dc1b7850e819b16b40668392834f02b40d38e74823f011408f421f847e08dc039819b043d179623694dc89d312ac2598698859f15b416744d789ae2cd459d84e916650d4e236839285a70d4c59482d28ba310141fd8c248af3194c3498578819b03342a742d1a5be186c16840f783ee4f4c07b4267800a099a20ec00508390076002801c89af13dc2e840c5818a4c8a172c1c105c90a1e2f28286893b07fc24e41fd83fa135a12dc75704b512060028800828b0514324418d800a1c345c58af3171a2e242408b5480ff063403f469f8d3e2a82357cabf184a0d0c6144473980230342398c0a8d5b2dec1508ba68b5b16fc1c985ad04711aae7c582bf20e5150e2a18b1e8d4b078c297453383c614ca351c005169e0a645d3418d88120632344c3890d111a7e5d48b610dde2e8a34ec00d23dd1a560028ae905322bea349c0db01ae3962344c387047d13ae2758af88ce300cc047880a84231a245cf40c7818e084228bc671207d0c9656b85ea850f0a1c5ee4009864a002428b468d880a101c5cf46878716) (ReplayFast.packedGroup 6 0x23e6c48aee80cf020c0358af900ce126c577406780d62be4033808f00da2bf2033c08300d62be4499892f15f61dfc6b08889111e2254401860b117202f4575874515d21a54308924f0d7201b403340bd80d62be45798d61111a1f2405dc12b0395023e17b82c8810701ac0cc408183ba2c0a035c06b0052020498786948103126457a84a315e612bc57e84ff15de1e5c0f586a70a72136c0408af7081a4eb443a887310fe2314261808315da0c7457f408189322bd42518af3095e2bf427f8aef03b61a9c0968f8915fe1dc48bf406b89322bd4014808115de06fc987806b037902067498afb095e2bf43bc849915ea076c064406b95f60a84577402980d600a42598afc805301ac01484b107fe023c57c406b806629e403580bd15e2038457d808115fe181c1fc89c6810329e403580bd15e2038457d83f9010204bc3bc80330c1a076c05d80d115de065445e863d0bda080c200885d10b6218c437887f0f82037c38183d9040a2bdc6ab831d15d90816579806b0a0a2f8c25d4203872e3e2457b419594f201ac30680bd15e202040708afb01760fe43b0887910c20f841ca839715ee1414268849908164eb457a40d18176076c1fc80d1171e20d43df88611162037a097ca79094601aa070ca7900d604bc53c806b010202f457880e107f606542828aff131a186c57483310c1a24cc49787a0832b29e403580bd15e20fec040861b15d22bdc6ac885d093221dc3008af481c3020453c806b00664d0c577849909fe2bd2014c4a10051020657e84b301022bf205ec4990051020653c84af00d501ee033924e80d72be4035808115f901ae57c803300f62bec30c861b017a2bc40358ae880f71024047402987ba18640708af9080a00a403d40818102065203dcafd15f601ec0f7c4b314f1038657a80e1037f12bc57e40e18c322bec2588a7903b603820dec4ff025f128c57940e18ef20326251940315e500a60148033019100a6578862515d202e40198a7909622be41548a7915e2189457480b90c322bec019860d0eca078c2508af502ea1ae44468889111e16c443b88030c162364070820d00ae00a40388d510f5e2bac3ce8373255503261a1806d15dd023e0198137011d02062028080817b18641ff40818872077c29480330c1a020457d8619037a2bc457f80c901761dd432d8d71017a19bc53183bf08a50206360807b83be1dfc019860d126624bc2048d6116fe222444788951006182c45c863f00ce2ba43128af1058e35c2033c5690812077c28c8331017223648ea806701c2015c2cc85d5005201ec2db88a322d21e6c040934d025e1f720decaf9006624c430c86150c36185c1ff8af115d201ac57e85ab017b00cc2e48ea3011d01ae3bd834302ea4b0c577888900d6200c05e85cb037a4c1a0ccc40515f104de0368a79278a4abc57d878b03322bfa036c06d080a06f406c8aeb0e8a1a5420290cf111a232403681bd01b22bac019877b066624c43ca81bf15fe1644157802b04961a847ce406d880a06f40368afb278a086c53c80d9037e06d40dc90cf15d62bfc1fa888f026e2ba430584db09de137c05c806715e62bdc1ea812308ae41da036c06d14f206641028afe80db10140de80d9080a06f4575874500da2ba20dec2f505d62c4453c4137840a29e420286ef15d61d141758ae900da2bec09b907b0e7e41f2036c405219e223c30581df01720384036806715d622e444488591006223443b877b249e184435c83c507c209fc2d8820d042610b43fa8af5109a2b9209bc77b080a17b43c5833312624f1453c86ef15d61d142c88ae9037a00cc245802b0b5e04da0dfc4f506924f1453c41bd83c61014298888910b202e432d83c525ee4674578419989ea1dd420281e30a62222c46085f30332069433c8afc833317cc27a8775080a078c298888b11820694341819589522bca0c8c77b0eea2ea20c1c5df1011055615882b3003605520b6c677113a01f20b2c02d0f610506065850b0a0a524209ecb9f1b122dda09cc77b027104ee01582dd09cd04e63bf8ba481f72be454d8ba10d222d6a07bc2eb065103d622e923c80c713dc03140e7891a16a433186be819b09bc11f40c989f613cc2788afe816b0654863903505763f8204ac095075902662e18740812f118404b91130ae2444204bc5690ad64452047cb6b15dd01fe3af87550b3501ce2b7856b0ad240d2031c4eb172d00f6000929a804b0f1c846400180d2023c24f849300c6023c2498499093e00041c4809700d208b403a8073044e01dc01280f5007a02d431380c8807b0bac3258d8527a648cc32187d0804b089c11685ed002201fc31180b505fa050414a8311061e0ab4012803d0182026203fc2eb0e1a03d403f9233062d01fe03f937f0a0602b48cd83b1085249a413381050ab103268c78bf2812f01a4047849f0926018c034808f09320014346800100ee089c034808f093e126424980cd012e00cc06440cd8066202c33880b5061e0a2a064c493093208b403b82eb068e04741998e752336097c07d831d0a29025e0028b6f0c8a140c5c68b8905d61bbc5aa4069811e000403a823300ee0044555809701ce03dc119822d027218a423e82270712127c0669419019200ec28b8069114622ac3ce884123320d7c849844d1f0904e60cc8ff70ade422a064c0c91ffd033684090392332)) (q (ReplayFast.packedGroup 6 0xef4089ccab06a9011e02383bd24d20d5206fc01906ae0e8406f83d307c5037e1d08113065a037c02181f129ba0b041ad41f187160e341d2851b0a3a0f6c22b8381067e179c19140df8742044c196838b08de0e940f880df067d07c628e8d1b10ce0e3442383db07024f641914113865a10e421e844708960cfc1f1804301bf132c2a692010942118a01ac01906ae0f5c1f183d907420e2c1c68b59074a0f6c1ad8381006a044c191403584e6354a00cc32d015e0c441f18359006a14fc19f83bf06aa177c0f883a501be010c00c84470742131c6ee822307520e9c8d881e883e32ffc0cf85bb0f0e11fc32081f081bf00d429f833f077e0d5406f844d10761e7400c83a507220e1c1744019806a0064191822307aa0e82188c32d0a360e2c1c083a506463fc442587a30ff2010c160836906b6144419f430186b20e841ea83e2803300648c88ff085d30c8c16ec3db049f147c28e824e840f001410342cda88a47fa164c39f085d0b1e63591948013095c004805c85671014867409f813e4ac2138cdef189d0606019828d1015026e1388181000e0aec04d4181857a0602158c1d500510abe1ce947f08ed09969f0826481134f840444133a7c204ca09dd3e1027503369f080cc80134f840044205a7c20812156d3e10ac101fe9f0807e85534f841904039a7c200e2107d3e1041d0a5e9f085ce82bb4f840ae424da7c209320d1d3e10345097e9f0825e84934f8412441f1a7c207c20e7d3e1039d07169f081c480f34f8403c402ba7c200aa131c1110cfe001a12cc5870b0a000411f423ba7c208ea029c1d318d1006e9f0825d04b2098c006801b017e014a14ac5cb0f0e065c91a41d9a7c217d2094c10509f2417c0ec80d70251066e9f081c5033608f2143c65f07550a160b487ba84ff03c41664163a6fe17ac0b1427d870a00020ddc1bb0a7109e605280a3005109be84e85972121099e39f836484cb160c29a81a280bf19ac02f424b813e092a12dceff01aa427a123c16922f9091606980db1e85088e24184550862006c5c8421b84363b44a6e84671e920f347a0421d886a117491e800d001e163a10dcf41079a3d2410d8f5128b63c5210dc21b05823aea10dcf41079a3d2402687fb08ea3d4415e8bd71e11084e23a811c80ab013402a40c1a7c20302102c7550409080e3c48202826f1d9409b420f8eca096a09ac13517e108163b0820e84071c1456241ef83561b3a0eecc6b00221e1c3a0868b06f902f630a80bc815315f42ef85cb0c0901a631082fc8083454c284821d056900ee2c29456804f009c0548030800f3f4c0038fe100d20f247df40079fa6001c0348fbf00820772003c00703de00ec11f41ef80d20002068d1ab048d01a6034838d1cd501a60348f90808303447df838b00821922068c0411fc20f247e9406981b63f4a020c5cb1fbe3e4400280071cd618a401d8f6d047e02ac7e1838100d100ee01d93e31d7d00ee0038e6b01a63e42003cf9103de228c3ce83911fbe00ec7df83851f86165c7e980411eda2b540688ebf000e0f7c10141ef87223f7c01d8fbf070a3f0c2cb8fd300823db4a1a8f9080770e447ef80411eda00ec1c48fd31f86165c0f7420399563f22020c2230082080c19286e50cba3f4a101c2231f2200cc7be828b263e3e441118f7304f200141c88fdf1fc218c43248b4a83df03447c841dd8766469c7e441978bfa17fc0cb84a9015e172c55c818c832f0d8c2ff85cb22ce0e3411c83630bfe459c2368457095212ac0ee87870b960044343819702322aac55b866d05b245541a2829683bb1dac1bf406380c600a20e5c46b03ed06fe00284651df609cc85341bd8bbe149a0ccc2310b0247842d94195a0de3e0c15f908e82cb0fec2028b8082c70fb414383ee82c3124c65f415b8bbe09f20acc1d303ae2a4209bc75705b60cd2099c73908d2149c6be8e270bb650742c180e1034504be301949081c317742eb408982c6056c04440df889a0c02068c0050a8a50d204dc09b201e41d406f90c701a242dc85f80d71e1a16541e383b3218642ec9fc85df27ea0d02068d075217e036c06840dfa0ea037c85f80d71e1a0edc65b90ba81bf42dc1e490be81a30e3474740ab8ade02aa064c56f00b2059204dc845216e026c786804727c6431c1de92692175026e04d8845216e0f5c1ea85ef218e430c2c3944081833a7c0b08159026502f62928068816f0304941408f913a433a041c5530a964c84252407b8dc64dda036c50109ee2e8a035d19b26ae319a033d3e103f602da014c06715f200a42588a7880cf14a40cc802914f2019c57d93c5011d019e0338afd03c632d444a8837107204dc577406783de00a6014806d15fa01ac17986b3265a019a035c06b15f2020c57d840915d602f40368afd00d62be40418afb0812077c014849f15ea32d4446881b00ce4ea40dc828f041a4eba033c06b15f2077c0418afb081232d444788b90c162224401889500da019c57f8775126624bc57486950c2201ec35c408381062bf40148c38810701ac0cc8af900ce2bfc0418af503be2d0a041c06b0332020c0358af900ce2bfc35081df1029020e041806b033202f605e8aee810700a4199879500561bb4249806715fe01ac57c81df02ee2bca033c06700da2bf2033c4a900cd01b60418aef00d601b457c4083810602f60358d8915f1) (q (ReplayFast.packedGroup 6 0x3a40b98f8681d3027412d8071213a5374010409d813a3e1c1239078813b02742bf838b01d241e457186e10a15027607e8071213a040c010809d20f1040e2c494dd01d33fec15d907900f641c2038c07120f208b47fd838d053a0276371945b011742147fd8f8721360aec838866123be0f4c84f4089a8b64282038c16700e245f48504071871a42140458ffb20f201c400080890a91022e116907880e300fc1c49091072209bc84e838d210a0d347fd90790606089c31380010f3a45a481d9071213e344c7378655077a06f2032d09d045e41e2010d0851d0e09fc46d9079107621940f68f87004219bc10588db10861ed441d886522d200bc1a682a50442019481d909903e609cc02b946d01d20da419e879b00e202e40ed809c80cb466c11082cb28d240ea010d085214200842348ae304d100868508287213215b40818651004211f4a2d82872132022c0a3806515c604ba045c6e32642162c03d81f9096a4d0c0dd82fd036e022a0f6c27f20f216bc0258285213205a48428e8711b620ec4328393023a128c249846b2136538434e841b20e2516470b84b7212a2b4c1f3824d068a07b213fd08504fe3e1c02593df2142110484c828520f109fe842844d0886428484c828720f109ce26288da84d32114285412f81fa04bca2d909a84b7428483c822f0161064e1bd81928437047481680aa837b1c542e041938a760b7a0b1c4b11891057e24c8c3e825f057c77b411981e252b206ac3d1043503460b1846708ae0e041c5836306c203548d88c0f0c320704068812f0c91034698d801108be048c0688e2718d503561c0845708ce058c1c5811902c60e2c32480af08da11bc233825b02c60e341c584a3095212ac1b081bd002235f429a8165292217b49c192df11da0ae4556826901aa3c0475782c10901035606a83c3032509a677d83b9212d058e1c084a30a6e0994057868d02c621145f8426582b62f4c1f6425b8716119c22b838104b60464251825d800a1a3208cc6490232134426a81c12362164a12dc4a304b6135c23380af071a15e212dc4a3000a119c23681bd0d1904ee39a813a826f161491e800f026e0a42127c5850c0a09248c78607015e07a4a3c815b03f6130424c8537073a093c0318578849f1214a3e42458afa134a055c0ab1f51087618c825c815708747d1838b1f0208740558fa2843b0f2c0578eb283e312842b140ab81560e3473240ab800a3ebc7d4863907023e940558f5b16b23eb41e783b51d6632dc7d341dd861e026a094c1290051072e3c98011058a19220e4ce23096907162e5819703421fdc0ee41bd8b96065c16340198aca17f42ff8555003214320d9c361094906b60cb8d7c833f0014857826920b1064e72a8e9b01ae3a120bdc24504b50226060847680ab1cec39e8055010702bc12b40558cc2015415b800f011101563308055001e0c742c4817b0d1e1ef202ac845063a0c3c057873d010600cc5f881930d1e12cc02a902d1f1e3abc1ec8f8a832719840bec58902f711b434d40838cc20ad42c4873d0e621c940ff81c9053611b4041415f83263e1a0aecb7116ea2de40bd8b768267004429a4003800606ca089c003113503d63988725005503ae0b480ea804b03d484f8025214d03d607a9085079a422207ac3c9061103ae0b3823e81bf1e1c95940b7a11e0f2485040a5a8f202562c28000812302b416c843e8093438c80982bd216100ee2ef819f02be177c30c86410fb6025404880490076011c304858704b20004019815d039610fa024c5df0c3246ec01d86ba808f160c0be4043841a06b201acf410c623d0a00cc72304c9000e00c838700060c8a00cc00306460dd400c838107c50066024803500320d6c1d280a50086011c19f8459090610cc15d8398814b091c00c404987b6000c1c48322808f110c7f588da806b006457180488007011c001804900320f8c19f80350a96160c1ab83bd06aa0f4c9fa83a0806b011c1f180350092006405283a1015207c41ab40a9802204ca052c0490776044a01ac01900060cfc22c865f008e0f8c1b5804907b60e4c12786df10924fbc42880a506ae0ef41aa83d3011a0e8426380352835029600c872d0e46071405481fd06aa0e8c1b6408988da1ef2001c003008f006423680468007000c1f14047803201249f683a10b124c9c91f835707820d52001c0030876110c04480a5008d0226021804900320e6413f83a08007000c41d879d0111000e28d851d014a106420b80030a7a0d7a052c867108e02267f882dd07220e92024c359009200641eb835701120efc0de8354811301241ae830080930f8c1ac801908da4f441ed94dd07020d6c1c58323074a012442787ef014a354a024cff1049e328a023c65901d6107a01ac4850e5e0ab200cc035065a0d6400c8047067e01241f1844d008601148b14049865a00d41ac80df0032011c19f8beb06b60b04021803506b2006406f8049065a011c19f80891775011e21c8441088a0f8c021804928c9006601a8359065a00641f18049008e0cfc68d886910a21b941b683a3196e0d52023c0df006a0d6400c83e30092147c28d851d0a32087422e80f50aa2011c6128c45187a10ac05b404780320f8c06f803506b211748c3849905990066196801906ae00d41ac804706b60ef4160835527f2010a023c03506b20064023835683e3) (ReplayFast.packedGroup 6 0xf42e5804500fa045c04c880b0b5e00140148159009600fc07e8ad900e2010c10a823500be108c0344043800a011401e85cb15b201f408b809900520564025803f01fa0bf40328043046901a62488088807b011403e8117007e012c11f808f00d2202c026803c811f12a403e408b80be202a03ed15f00fa00fc025823f046a08342e580451016085403285cb0b5e001425885cd01322b64038917480fb01f401f804b047e172c0228b6f0b9a19fc56c407d807e012c11a823f0b9616bc0228005101600c410a80650b9a0e1c56c937f0d52150c15885d8808b0114026807d278a4b5c957878b0c0e16f412b407d808a00fc2d9804d05ee01f42e58001049501f603e807f003501f603e807f8f2e07ac919853880fb0bac17b80050d1a016e357800500b639ec002829915161bbc59f4079a466095a013c07f01c61cec4c881a28037017c17a82eb05ee001400d802704ba1a7c02d807900fa2e840948a9e80fb001402d869f00fa2a345ad81df011e2054318874b04d901f6002869f00fa001407d407d8d5205d490b864e80b72e7c02d8ba480f3001434f867917422d7c54f81e300fa01e430383e9227101e633a8681025600140f18999132a1dcc318862b00f21d2c452407d800a17c45d04079865e2234444881b02260b5437888d280bf01e456c82fb01320bcc032812b0062006c02f8a89099a2dba03cc0790036017a032c00500c901e636087130f3200c403c8097011620e40f28835112201f424b8b6e812f00cc17e80c7042a050c35e80bf051600ac2f4821c811700c400281e316ee10241788b5716a101e63608031000a19e404582ab00f1022e0f1815c804f006c00285af0452173499c8543004e022c04b805f15b219e404784ab013300149b58a9c812f173400d8005011616bc11493390a860bac17a869f012e2a7c5d28b8503be183c1f485b8812f16bc04b82531519025e33c808e8117006c2d785cd000a08a499c8543004e2e8c5cf898513122e040188ba10c1e0bac17a8b5b15360cbc3d0814a804f001402a802717462e7c5c4803117421dcc17582f516b62a6c086834a804f001402a8027171a2dbc04782f50e19009e0028191004e0bac17a869f09e214ac44681e30f9205b454f80bb16bd009e02f8ad903c605b200dc033000a00a400d802705164ce404580df16de00c404b85af0b9a0a4c56c40978196029405885a481170a540139339003600142a1803101160bc417981390052124c2998895106e2a4c5b88a91020a06ba045c01b099900c60028210804f006c10a84cd043200441138229004e096405982150036037c1068005056200a45b7803100e700cc0ec40318222001456c821109e614bc91092f1111a06a45a8881b2741009e0398031042a0864013407380620bec114801b02d200cc0d08ad9000a00a4255826316dd019e17282908063006c019821504320bf43c2803101321b6415440318daa019a013c0330e6203d40e781f0803700cc19d82eb05ea1e2c045809d063a097c0738229044e088400d80af012e09dc01380311232398407980b4804f001434e811d0872100c51b82790b3e2f3200dc2eb05ea039c019809d0452088411382190f16022c18e825f0676004400d828d017e19cc013821303660472013c277004e01ca00dc221044e08a410c803304be09dc0748541003600c4039c9191cc202d403980f381a618c415184e081d300442a58255094a19cc10981a681cf00cc04e831d051647ec07380af0716308a073c31d23f602c461180cb860a4bfc11c40b1908a199a04ec033165e000442285850f160bac17b8011006608641148227016600ac39f809d08fe093c35f409d8002161417a82f70ab61ad43028033038a0722045c73b00661e2c0e780050e7a022c2e582290b8a16fc145933901fe482c2a19263015e018c13c8f3e81171cf401980f5063a1e2c0e782f705d600cc057808b23f60a3492a828b038202fc1d6827b044e4c840738352811705f44714089800a2dc403cc2a1172501c63be877916ed01965a882a116b9017e00286ac80a7041409586a9054e2f2c02940559dfa480a012c0050041008e0c389e08043009483c8f87004201540588088804301c4117909d00421444011405580460154288805500e2008484e85810ca5015683c802300ca428422c8ffb00be3e1c37182bb0d320154838406582ae017e011807100ca01e4075823f047245f402f810080f3008c83c804b050901961c5802308b603cc8a4850a804b41e40128045009a3bdc04e9084804b0a14011c07900464284236806508d2142c9f1802480cb01e401190a108e211b423490790dc6022a011c07900ca3fec011846f0a25008e0328ffb0cde0a7483c8169210a19bc08080231dee027600082ee80cb0274038802100c9027603c8467015e09a203cc09d01d23fec14e80711d0e03a47fd802d013a428403c909d20f205a406582bd29b241c407881f7023e0aba065c079213a0274850909900e23a1c3f688410196533484240cba0f205a404e80e90232040203cc0e9013a040484c809d01d2040c2d1812f03fe0e2c176850b019615f42ef85090cca19a403c8266820742841c590850882040c097c0450c4e41e2081c38b210a3fec0658b2d064a0e72074c0710206008484e80e90bda053417640e981d23e1ca4b909e8207)))) (q (q (ReplayFast.packedGroup 6 0x1372040c0330c3619043b0875900b6015c00080d1072600240d681330b0e160c03f4075815e00ec02d800100ea020406882428103016c958878700764c3c03a80010a2a0b4c83d407f846e024410f4075800a4c3c0b2403b80ae186460785cb0c9a1e1c01d405b80b64c7c02d800900ea016c1c680010152064a03ac05b071a172c01085d3013e1e1c01d805e80b700042e5823f02e216ca02bc38900020e041c3805704b208fc3048171053d015e3c3919d0002015c1c483ae80af0e042af80af0e7e023a017c02f06bd00d601a8020807f00fc010402d805a01d48818001219500b60168229219500b6010800520860214040901b00b609dc8658001003a08cc89e8e9500ae00b4185859d070e43b202dc08501022b7c01080850b960204405901b003a0bdc17582f5220a016c160807f1f6d021603a910301070004161408184623a542c091e10042034c78f40758bda0084880864900a501ce068806fa9ba01b61c68001290101a6a1988a307f628c202cc0850515006e1bc8b78802f006c00b880a8097023471c401d80d20e2c0398082801b04140554003800612bc0018b25005602840028c49003a30343c18cf3106220d43e487d9001a0bec55a8ace801b00342598002803b012c592802b014200140578eaf003a314408e8b25011202bc03a404b80063b8c2598ace8007000c389806f0006007402592d71819012e0018b250a02000c01582e3105e23043ff88350fb22c9438980a1033a0fac025401d964a00ac62485730039000e628802b164a028400280591892000c60692d7023a169c0364003800a12c40014059880a313c59280591cee303202cc78b255e2b3c08e85a70dde0164055406f84e21a6408e85a7000d01661758bee800700840518c47012e2b3c0f08c4f289a20c446488770f9220d43be832b147628f424c8c3f275a04b49da808125163d8c20a80590ad601bc06794330006228c0bf879a8147313c56784b7012e057c0f0944d1062232443b87c90efa4eb409693b501023d8c0a8856b06d2501ca194097959e0784627944d106a22441598c488113136c2588c49011205e418e8bf88113101401580a1176d01d60b1802b000a01c60518b94801b04742d380aa80030224000800d017a398a006c3290003000442280890b0a00440cb87870bfa48f48ce800b001a01d41d681c3041a025c95892b30c1a00cc010845105b202c424c85a1059201c42ae40b181ba2a1c15c4097811200044228585032e48f403a81c30f0e002c1758e6325661142044c089012e0084052c08b05ee0bd400b409da50a0c7a04bc001108a056c2c28011011214dc30384b917a6038413280c507e20e0c13e813b047102567a283071d99022604a8088811f098402e40898c0e1814a3c87890e7e09249a18539036a128c09b800080fb46742e84017800a006c00b82eb1cf6102402d40738b96173407140718e7618242ed873b02a61a5a036c0af1d5d007627c801c80d31b7c8ee40538c62001400b404f81e211bc090402b80a612bc0208a9d002e01a40158b93174a13fc5bb802909fa041c21c81d3025a0474774867f000e1f1c34c87d3009d01a65c584a300a72e7c01484f700562e4c0208a9d025a04143468bd8808301b42028029002e12c45cf805300822e9a029c1d509562e2c5cf84f30a5a222c3e9813d009f2e0c173402b821600a424c8b9f09262e2c2098b77028e086c17b8493028e086c0148499173e2e2c2098b77020a074c5d281390cfe2d341758b5c802f00cc00b8b9f00a601a4175804f17261af403887890b8600aa038c05301ee01a2027c05300d20bac5bb82f1153a013c0388ba480d3005c5cf924900d2202a038c3f7005101a6029821500660a3c0e382e1002e2e7c92494b32655014e00b8b9f00e200a45ae806916ee4b5c89b831d153a2e940298b6880d301c419d831f0e0e00cc00b8b9f00e21e2401586a10052075c19d806900e62e9417e84a7171619fca30407180e201a400b8e8d173d01c65d38b5d002e2e7c96b9137153a2e943488afa80d301a454e801700db12c45cf4069802e2e7c2518017173e49245bb814700522e2c08380ab007a4f4c08d80ef095e12644b28b930bf22e9c22781b123b1013e87280178052013c54e84ab002d013e27b8017009e04b45c98495009e06a45d2834f0d49013e0278ba50d4a22343e48ee8809f12a400bcb8b09de005c02793a905f2074454e8029093e2e4c096806901a6036c96388ba80d3041c186814f01ae17ea027c06916ed005e5c584ef174a04e400b92f116ee0bd41758a9d01ca2d7200bcba5002e2d2c0348b7704362e2c277807703ce4abc25087570f16078c05c8b93174e14bc353867702ee223444492190e9a1bcc37a88c9100616bc5cc8b6911aa08fc1068281009e09045ae880f0511005e5d28b8b00d213bc0f1852f111a23243e48b770e8a2d740368a9d002e0362036d2af0f16013c5d34069a5e213dc014405f815e0172020c77503de4dca01fc02d040d007e0fd80408013059c01f87bb00d2017c17f917d023a106c34e94e1246603b407784a307124a8c98e80710372007c002802900120124091806c80e3127498e917d2466007c01983f3081d01a6000805f88de4f72025c2750582069200ec01d1a2e06ac087888a808b03440104043838e094201ec03d0b9a) (ReplayFast.packedGroup 6 0x36006803100e60082006c039071602bc006856907020e340108ef31c9a00fc034400d87160354010400b8cf6002602294dc800f001c2518009001a0014008803d0016018ca70800f108a11d4024400f802200b40578078801b128c0048007005a02bc8f5846f024900260048845001e128c006400f80122114251802d015e307c005c02501490026251800b08ce0024006c02d005d002601284a3000a1a3425480092779002e01284a3000e002c00280630d1a1872005c4a3005a02bc018800b008a11ea005c00702c218cc1ec8692801300940088016800f00240038001005a49240054007804a002410184030f1600340458006801b100c3c580090017002c01280050022006c014804f0019002e004800788b6001a004c7050a0e4d5c26a831f036a1e2c8d980010805001e2838007001e002420184bb24221e2c04e80270ace002a007c0ad290a008a003c015003e001c007401f8002002421f4015804a141c42280ad087e01ac011800105b632dc10184bb026a015a007c50708f60e6c0ca8421001206240258124800f10e428384030f160c7c9ab8427084a001c00a919b0596003c1e98030801f3e2c160907b1ffa08bc1169467108a4294744903d04e64222005c577052200d4266822100860a3a004c041000200b42c380090aee4924013931d063e49546c9800b001e007c0414041845e066200fc20f003e16d41244007a0fe00040188007016d00de1e48020800f0e2c422843f000200c40039003006e02b48568381071a424c01083d128723c0411c819f012203e2019c209006601041c580af04ae00449194033815e01040188021071600cc0e64041805a128c258811c8077000401d838d01820bb201dc001018200ce10080330cde01040308eef0076512c0924033806200e40194041806200e61e8802080670804780801d048e08fa018c0311d160e340174031815e05ea017c0af05d9009e1878155097a1d1418f401b8132004600880012536004417a808b05e23a32008c4b30022016c258802700ba00c40168ad9000a0ac40148041002212ac5b784f30cfe4bc48ac84a10035009e258802d0022001425584e900aa00ba008c011255e1d5402e8033004e00e402c828d0456085c0e080bf06a2011c01e832717ae0c6a01cc5cb00220174351800500820be435792491cf600142568028804f004417c805d249200142e580410052009c3578e7b095a1a8a013c039004e0c3c00e8033013601dc1128086807300440138c4b062a079c0b38209052e04fc14180cc804f004402e8326802300142e580410b5e00cc40580270302031c147824100ca08341158225042e00740089209007247ec04d82a52336081426c823b15b21aa40a48b6316e64a5c41288271036224416b8d6102621bfc5ba4039804e172c0c0880b00660a3c10b8011003a08940ee4011807a0a5c04980ef009a00440c740278b96202c0e080c3017e01dc1a8803d093a082411a821500cd0026009873f005a1ca42518027005a00240f480730932042402f40278072009c0048001005a12bc010924915b22dbc33f90de8073128c01640278b060024013402d8012463c057802d00da142a016c00500da00e40298439001202bc8c7868d003200b41ea861e80db01b401cc8450026014c39f94970e6a01bc01980390e52161c0008d93033607d42ef805e80df02bc0c6801280a7014c009405d8f16479a029c73f00ba01bc057805300e101be02e873f015e0024029806f0ab20082037c4ef04f23bea02ec0530012017459b840700410176057805d00a600040538eee80bb014c00480578d1a0082029c001000a086c03b80090002014c40580570b7e086411e4057801207a4004880b000209140fe84cf03820d4401e8bd70521014e957878b0025008e2c68022809f00f43dd401180220612026c0110315011e0088114807f18bc06a40358bd60a42017d0e900a6439a012c5cb00b5006600c8f45004a007402d4019806a395c00c80471d9a15ec026803f0fda2104017403f8032011c766857b007d013600c844d088e3adc79f944b1e2500d678980250466016a012cf13004a011c026402580320d74012860703061ce402e4025804a00ac02783910069013e012801d1e82395c0238ecd009e032479580210032011c766800506ba1a245968001224a095c111945b024d011e023805700b700243244057808e3d0401080531e860004789404f828e013c9198056809f013c75b40579e2600641ae800104ad013e027801900b63c4c02b828708863cf202dc04f00323d142268f1300af0064116822f0442395c7a08021059e3b62027c04f1e25013602682d0809f0134168800100320d74a2d8256809b000400c835d2896095a023c22f1e25006678f8019008e1fec78f40479e3e3adc023858908da01347668f1300f60aec783404d9e3e1794023cf1f003300644228ecc8033080478f801905a200ee026804e8033080404a40138c0e00260578057000201d43ac87610c82185430d80330102004c03783930012011c00c81cb0b0e01fa00cc03b0281004e03a808100de01d4320801300ae0e4c03b805a8027004400080190025016e02d805700ea19041c980090eb2020403e8033096a02146be873b170e40045f9408580b6015c03a8641072600243ac808100fa00cc008814504d6)) (q (ReplayFast.packedGroup 3 0x6e258802c801f0014003400d8822113420e4003806217dc0014007801a0bb2000c005000203f400d801f0002006c003800f000a17dc0184021804e0142000c023015600840578005000200c47578411108a0f5c7c1401b800a1cf4057801a8043091c0104023a2fa0086003811c803700342854017801a0492004c015002e006c0048e828037005c00a80af004200243584017800200dc0184015800200c4010800d039a005400b8001006200843178010802f00040188021001a00ec11c801707fa10740b582d901f1005e00083c9006100560068001006200841e4908a800700940014011804a00aa007c0250b4d) (q (ReplayFast.packedGroup 2 0x2bc00e800f08220014001873d037e112420e93d1002a08fa001c0050036000a00ac16f0029003e0b3803301d6001e0038009815e003a003d497000a02bc00480010026001a004c8450012006c571801f000a516c00b401f800a488a004c077003e08bc0028008803f001400d80ab20fe0afc83680af0041) (ReplayFast.packedGroup 1 0x1080e09e4057801880030044001800100260022001c4ab015e003c00380050006006c00b8479001a0e2c00a800a802f12cc34c801b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32725 : (runProg 6 (evenMask 217) (s32725,get4 s32725 0) p32725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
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
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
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
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h38 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7213 u88 88),(R u1 Z3 1)⟩,⟨Z864,Z4532,Z864,Z864⟩,⟨(R u8 Z2040 8),Z5725,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2800 u102 102),Z6619,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3738,(R Z7522 u88 88),(R u1 Z211 1)⟩,⟨Z1155,(R Z4916 u78 78),Z1155,Z1155⟩,⟨(R Z2214 u44 44),Z5956,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u26 Z2983 26),(R (R Z6794 u28 28) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u26 Z465 26),Z4061,(R Z7751 u104 104),(R u26 Z465 26)⟩,⟨Z1464,(R Z5089 u78 78),Z1464,Z1464⟩,⟨(R u38 Z2368 38),Z6139,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3151 127),(R Z6958 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4294 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5393 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2571 113),(R Z6352 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3273 63),(R (R Z7083 u28 28) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7256,(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z4634,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2110,Z5817,Z2110,Z2110⟩,⟨(R u127 Z2849 127),Z6659,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u8 Z261 8),Z3774,(R (R Z7551 u88 88) u104 104),(R u8 Z261 8)⟩,⟨(R u8 Z1202 8),(R Z4951 u86 86),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6016,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3018,(R Z6867 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4108,(R Z7799 u104 104),(R (R Z510 u78 78) u90 90)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5172 u78 78),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6176,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3203 u30 30),Z6995,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z726 15),Z4318,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1891,(R Z5413 u86 86),Z1891,Z1891⟩,⟨(R u113 Z2622 113),Z6416,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,Z7106,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R Z7325 u104 104),(R u65 Z64 65)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨Z2144,Z5841,Z2144,Z2144⟩,⟨Z2886,Z6707,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z3847,Z7622,(R u79 Z341 79)⟩,⟨(R u26 Z1308 26),Z5030,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2315,(R Z6056 u28 28),Z2315,Z2315⟩,⟨Z3071,Z6902,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R Z4146 u78 78),Z7839,(R u79 Z556 79)⟩,⟨(R Z1630 u30 30),(R Z5316 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2515 49),Z6220,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,(R Z7019 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),Z4366,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1932 38),Z5461,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u84 Z2686 84),Z6535,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3399,Z7139,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7432 u28 28),(R u65 Z126 65)⟩,⟨Z1077,Z4710,Z1077,Z1077⟩,⟨Z2169,Z5862,Z2169,Z2169⟩,⟨(R u113 Z2947 113),Z6731,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u8 Z378 8),Z3879,(R Z7677 u28 28),(R u8 Z378 8)⟩,⟨Z1388,Z5051,Z1388,Z1388⟩,⟨Z2351,Z6095,Z2351,Z2351⟩,⟨Z3112,Z6933,Z3112,Z3112⟩⟩,⟨⟨Z603,(R Z4256 u86 86),Z603,Z603⟩,⟨(R u100 Z1752 100),(R Z5351 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2537 113),Z6280,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),Z7045,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z4472,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨Z2001,Z5507,Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z6572,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,Z7172,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7220 u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),Z4540,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u8 Z2050 8),Z5732,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6627,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z7527 u88 88),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R Z4920 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2223 108),Z5964,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2994,(R Z6802 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u26 Z473 26),Z4070,Z7758,(R u26 Z473 26)⟩,⟨(R Z1468 u30 30),(R Z5097 u78 78),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2386,Z6147,Z2386,Z2386⟩,⟨(R u127 Z3162 127),Z6968,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4299 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5399 u86 86),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2575 113),(R Z6368 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3293 127),(R Z7089 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7275 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z1005 84),Z4642,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2121,Z5821,Z2121,Z2121⟩,⟨Z2859,Z6667,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3797,(R Z7563 u88 88),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u26 Z1239 26),Z4958,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6024,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3025 63),Z6884,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4116,Z7804,(R u15 Z517 15)⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R Z5177 u78 78),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨(R u94 Z3212 94),Z7000,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4328,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1918 u102 102),(R Z5417 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2634 113),Z6440,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R (R Z7111 u28 28) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7380 u104 104),(R u65 Z68 65)⟩,⟨Z1039,Z4680,Z1039,Z1039⟩,⟨Z2154,Z5847,Z2154,Z2154⟩,⟨(R (R Z2908 u88 88) u104 104),Z6713,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z349 u72 72),Z3860,(R Z7644 u28 28),(R Z349 u72 72)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5036,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨(R Z3093 u28 28),Z6907,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z567,(R Z4164 u78 78),Z567,Z567⟩,⟨(R Z1657 u88 88),(R Z5323 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2525 113),Z6228,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),Z7031,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4438,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1936 38),Z5486,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u84 Z2691 84),(R Z6543 u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3434,Z7151,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R Z7471 u104 104),(R u65 Z130 65)⟩,⟨Z1083,Z4716,Z1083,Z1083⟩,⟨(R u108 Z2174 108),Z5867,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2956 113),Z6746,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R Z7687 u28 28),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z5073 u78 78) u86 86),Z1393,Z1393⟩,⟨(R u38 Z2356 38),Z6104,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u108 Z3117 108),Z6944,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4269 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1763 u102 102),(R Z5360 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2542 49),(R Z6294 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),Z7050,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4488,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2019,Z5605,Z2019,Z2019⟩,⟨(R u113 Z2744 113),Z6588,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,(R Z7188 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R (R Z7231 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z4548,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2087,Z5739,Z2087,Z2087⟩,⟨(R u63 Z2815 63),(R Z6639 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R (R Z7532 u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z1181,(R Z4941 u86 86),Z1181,Z1181⟩,⟨(R u108 Z2269 108),(R Z5984 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3005,(R (R Z6822 u28 28) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u26 Z478 26),Z4080,Z7766,(R u26 Z478 26)⟩,⟨(R u94 Z1479 94),(R Z5101 u78 78),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6159,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3166 127),(R Z6974 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z680,(R Z4303 u86 86),Z680,Z680⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5404 u86 86),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2594,(R Z6388 u88 88),Z2594,Z2594⟩,⟨(R u127 Z3297 127),(R Z7094 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7290,(R u1 Z40 1)⟩,⟨(R u84 Z1012 84),Z4650,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2131,Z5827,Z2131,Z2131⟩,⟨Z2872,Z6691,Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3813,(R Z7574 u28 28),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R Z1282 u90 90),Z4964,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6032,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3050 127),Z6888,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4126 u78 78) u86 86),(R Z7819 u104 104),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5181 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z6200,Z2478,Z2478⟩,⟨(R u94 Z3216 94),(R Z7009 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z737 15),Z4348,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,Z5441,Z1923,Z1923⟩,⟨Z2652,(R Z6460 u28 28),Z2652,Z2652⟩,⟨Z3352,(R Z7116 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R (R Z7399 u28 28) u88 88),Z88⟩,⟨Z1063,Z4694,Z1063,Z1063⟩,⟨(R Z2159 u44 44),Z5851,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2912,(R Z6719 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u8 Z363 8),Z3866,(R Z7650 u28 28),(R u8 Z363 8)⟩,⟨(R Z1363 u28 28),Z5040,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2342,(R Z6076 u104 104),Z2342,Z2342⟩,⟨(R (R Z3097 u28 28) u44 44),Z6914,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4174 u78 78),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5341 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6240 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3242 63),Z7035,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨(R u38 Z1940 38),Z5495,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2705 49),Z6555,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,(R Z7156 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3713,(R (R Z7494 u88 88) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨Z1092,Z4724,Z1092,Z1092⟩,⟨(R u108 Z2178 108),Z5879,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2968,(R Z6757 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),(R Z3911 u86 86),(R Z7741 u104 104),(R u65 Z440 65)⟩,⟨(R u84 Z1428 84),(R (R Z5080 u78 78) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2360,Z6120,Z2360,Z2360⟩,⟨(R u63 Z3126 63),(R Z6949 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z612,(R Z4282 u86 86),Z612,Z612⟩,⟨(R Z1787 u36 36),(R Z5367 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2546 49),Z6316,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),Z7066,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4502,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),Z5640,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2762,Z6599,Z2762,Z2762⟩,⟨Z3498,Z7201,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7249,(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z4622,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2105,Z5747,Z2105,Z2105⟩,⟨(R u127 Z2840 127),(R Z6647 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3767,(R (R Z7546 u88 88) u104 104),Z244⟩,⟨(R u8 Z1192 8),(R Z4947 u86 86),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5996,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3014 u90 90),Z6847,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4098,(R Z7779 u104 104),(R (R Z506 u78 78) u90 90)⟩,⟨Z1491,(R Z5145 u78 78),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6165,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3199 u30 30),(R Z6981 u28 28),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4307 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1874 38),(R Z5409 u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2598 49),(R Z6400 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3316,(R Z7100 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7310 u88 88),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4660,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2136,Z5836,Z2136,Z2136⟩,⟨Z2878,Z6699,Z2878,Z2878⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3829,Z7604,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1287,Z5005,Z1287,Z1287⟩,⟨Z2300,(R Z6046 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3061 127),Z6897,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4132 u78 78),(R Z7830 u104 104),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5188 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u104 104),(R Z6208 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3220,Z7014,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),Z4358,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1928 38),Z5456,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6480 u28 28),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7410 u88 88),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),Z4704,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2165 108),Z5857,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2932 49),Z6727,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u8 Z370 8),Z3874,(R (R Z7669 u28 28) u104 104),(R u8 Z370 8)⟩,⟨Z1369,Z5044,Z1369,Z1369⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨(R u108 Z3107 108),(R Z6925 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z594,(R Z4184 u78 78),Z594,Z594⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5347 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6260,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R Z7039 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1944 38),Z5503,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,Z7162,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3722,(R (R (R Z7505 u28 28) u88 88) u104 104),Z194⟩,⟨Z1130,(R (R Z4905 u78 78) u86 86),Z1130,Z1130⟩,⟨Z2182,Z5915,Z2182,Z2182⟩,⟨(R u26 Z2978 26),(R Z6786 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4057 u86 86),Z7746,(R u65 Z452 65)⟩,⟨Z1439,(R (R Z5084 u78 78) u86 86),Z1439,Z1439⟩,⟨Z2364,Z6131,Z2364,Z2364⟩,⟨(R u63 Z3137 63),(R Z6953 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4287 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1797 100),(R Z5371 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2550 49),Z6335,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),(R Z7070 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4512,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2033 38),Z5690,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2773 38),Z6607,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3517,(R Z7206 u88 88),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7214 u88 88),(R u1 Z5 1)⟩,⟨(R u26 Z881 26),Z4534,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z2044 38),Z5726,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2801 u86 86),Z6620,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z212 1),Z3739,(R Z7523 u88 88),(R u1 Z212 1)⟩,⟨Z1167,(R Z4917 u78 78),Z1167,Z1167⟩,⟨(R u108 Z2217 108),Z5959,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u26 Z2984 26),(R Z6796 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z469 26),Z4062,(R Z7752 u104 104),(R u26 Z469 26)⟩,⟨Z1465,(R Z5090 u78 78),Z1465,Z1465⟩,⟨Z2375,Z6140,Z2375,Z2375⟩,⟨(R u127 Z3152 127),(R Z6959 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z643,(R Z4296 u86 86),Z643,Z643⟩,⟨(R u100 Z1847 100),(R Z5394 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2572 113),(R (R Z6356 u28 28) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3274 63),(R Z7085 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7270,(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z4636,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2112,Z5818,Z2112,Z2112⟩,⟨(R u127 Z2850 127),Z6660,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z3793,(R Z7556 u88 88),(R u38 (R u8 Z262 8) 38)⟩,⟨(R Z1204 u20 20),Z4953,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6019,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3019 63),Z6881,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4110,(R Z7800 u104 104),(R (R Z511 u78 78) u90 90)⟩,⟨(R u94 (R (R Z1549 u78 78) u90 90) 94),(R Z5174 u78 78),(R u94 (R (R Z1549 u78 78) u90 90) 94),(R u94 (R (R Z1549 u78 78) u90 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6178 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z6997,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z4320,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z5414 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2624 113),Z6419,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,(R Z7108 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7355 u104 104),(R u65 Z65 65)⟩,⟨Z1025,Z4672,Z1025,Z1025⟩,⟨Z2145,Z5842,Z2145,Z2145⟩,⟨Z2896,Z6708,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z343 79),Z3854,Z7629,(R u79 Z343 79)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5032,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2318,Z6063,Z2318,Z2318⟩,⟨Z3073,(R Z6903 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z557 79),(R Z4148 u78 78),Z7851,(R u79 Z557 79)⟩,⟨(R Z1631 u28 28),(R Z5319 u86 86),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2516 49),Z6223,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3232 63),(R Z7020 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4368,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1933 38),Z5462,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u84 Z2688 84),Z6536,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3420,Z7144,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7433 u28 28),(R u65 Z127 65)⟩,⟨Z1079,Z4711,Z1079,Z1079⟩,⟨Z2171,Z5864,Z2171,Z2171⟩,⟨(R u113 Z2952 113),Z6735,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z3880,(R Z7684 u28 28),Z406⟩,⟨Z1389,Z5053,Z1389,Z1389⟩,⟨Z2352,Z6096,Z2352,Z2352⟩,⟨(R u108 Z3113 108),(R Z6934 u28 28),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4262 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u100 Z1753 100),(R Z5352 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2538 113),Z6284,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),(R Z7046 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z4482,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z2002,Z5508,Z2002,Z2002⟩,⟨(R u113 Z2738 113),(R Z6575 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,(R Z7174 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7224,(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4542,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨(R (R Z2805 u86 86) u102 102),Z6628,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z7528 u88 88),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z4937 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2224 108),Z5968,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2997,(R Z6804 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z474,Z4072,Z7763,Z474⟩,⟨(R Z1470 u30 30),(R Z5098 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2395 u102 102),Z6148,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3163 127),Z6969,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4300 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5400 u86 86),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2576 113),(R Z6372 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3294 127),(R Z7091 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7276 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),Z4644,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2122,Z5823,Z2122,Z2122⟩,⟨Z2866,Z6668,Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3799,(R Z7564 u88 88),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1261,Z4959,Z1261,Z1261⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6027,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3037 63),Z6885,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4118,Z7807,(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5178 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u44 44),(R Z6188 u28 28),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u94 Z3213 94),(R Z7002 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4340,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1919 u102 102),Z5432,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2635 113),Z6444,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3335,(R Z7112 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7381 u104 104),(R u65 Z69 65)⟩,⟨Z1045,Z4684,Z1045,Z1045⟩,⟨Z2155,Z5848,Z2155,Z2155⟩,⟨(R (R Z2909 u88 88) u104 104),Z6714,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u8 Z356 8),Z3861,(R (R Z7645 u28 28) u104 104),(R u8 Z356 8)⟩,⟨Z1341,Z5037,Z1341,Z1341⟩,⟨Z2330,Z6071,Z2330,Z2330⟩,⟨(R (R Z3094 u28 28) u44 44),Z6909,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z576,(R Z4168 u78 78),Z576,Z576⟩,⟨Z1659,(R Z5324 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2526 113),Z6231,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),Z7032,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4440,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1937 38),Z5487,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6544 u104 104),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3436,(R Z7152 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R Z7472 u104 104),Z141⟩,⟨Z1086,Z4718,Z1086,Z1086⟩,⟨(R u108 Z2175 108),Z5869,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,Z7733,(R u1 Z426 1)⟩,⟨(R u84 Z1425 84),(R (R Z5075 u78 78) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u38 Z2357 38),Z6108,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3119,Z6945,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z609 108),(R Z4270 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1765,(R Z5361 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z6296 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),Z7051,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4494,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2022,Z5629,Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z6591,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,(R Z7190 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z7234 u28 28),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z4550,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2095,Z5740,Z2095,Z2095⟩,⟨(R u63 Z2826 63),(R Z6640 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z7538 u88 88),(R u65 Z237 65)⟩,⟨(R u8 Z1185 8),(R Z4944 u86 86),(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5991,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3008,(R Z6828 u28 28),Z3008,Z3008⟩⟩,⟨⟨Z481,Z4090,Z7767,Z481⟩,⟨(R u94 Z1480 94),(R Z5120 u78 78),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6160,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3177,(R (R Z6975 u28 28) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z689,(R Z4304 u86 86),Z689,Z689⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5405 u86 86),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2595 49),(R Z6392 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3298 127),(R Z7095 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z7291,(R u1 Z41 1)⟩,⟨(R u84 Z1016 84),Z4652,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2133,Z5832,Z2133,Z2133⟩,⟨Z2874,Z6692,Z2874,Z2874⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z3823,(R Z7576 u28 28),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R Z1283 u90 90),Z4965,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6035,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3051 127),(R Z6889 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4127 u78 78) u86 86),(R Z7822 u104 104),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5183 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2479 u44 44),Z6203,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3217,Z7010,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z741 15),Z4352,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1925 38),Z5450,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2668 u36 36),(R Z6464 u28 28),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3357,(R Z7117 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R Z7401 u88 88),(R u1 Z89 1)⟩,⟨Z1064,Z4696,Z1064,Z1064⟩,⟨(R Z2162 u44 44),Z5853,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2920 49),Z6721,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3868,(R Z7651 u28 28),(R u8 Z365 8)⟩,⟨(R Z1364 u28 28),Z5041,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2343,Z6079,Z2343,Z2343⟩,⟨(R u108 Z3100 108),Z6915,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4176 u78 78),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5344 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6244,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),Z7036,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4454,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1941 38),Z5496,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2706 49),Z6556,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,(R Z7157 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3716,(R Z7497 u88 88),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1095,Z4726,Z1095,Z1095⟩,⟨Z2179,Z5883,Z2179,Z2179⟩,⟨(R u26 Z2969 26),Z6762,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z441 65),Z3950,Z7742,(R u65 Z441 65)⟩,⟨(R u84 Z1429 84),(R (R Z5081 u78 78) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2361,(R Z6121 u28 28),Z2361,Z2361⟩,⟨(R u63 Z3127 63),(R Z6950 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4284 u86 86),Z618,Z618⟩,⟨(R Z1788 u36 36),(R Z5368 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2547 49),Z6320,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),Z7067,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4504,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),Z5647,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u38 Z2767 38),Z6600,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3500,(R Z7202 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7250 u104 104),(R u65 Z28 65)⟩,⟨(R u84 Z951 84),Z4624,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2107,Z5749,Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R Z6648 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z3769,(R (R Z7548 u88 88) u104 104),Z247⟩,⟨(R u8 Z1196 8),(R Z4948 u86 86),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u108 Z2274 108),Z6000,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3015 u90 90),(R Z6856 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z507 u78 78),Z4100,(R Z7780 u104 104),(R Z507 u78 78)⟩,⟨Z1499,(R Z5146 u78 78),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u30 30),Z6992,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4308 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1875 38),(R Z5410 u86 86),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2608 49),(R Z6404 u28 28),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R (R Z7313 u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z1020 84),Z4661,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2141,Z5838,Z2141,Z2141⟩,⟨Z2880,Z6700,Z2880,Z2880⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3830,Z7611,(R u15 (R u8 Z309 8) 15)⟩,⟨(R u26 Z1296 26),Z5008,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2302,(R Z6048 u88 88),Z2302,Z2302⟩,⟨(R u127 Z3062 127),Z6898,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4140 u78 78),(R Z7831 u104 104),(R u79 Z550 79)⟩,⟨Z1606,(R Z5189 u78 78),Z1606,Z1606⟩,⟨(R u49 Z2509 49),Z6211,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3221 94),Z7015,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4360,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1929 38),Z5457,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u100 Z2679 100),(R Z6484 u28 28),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3394,Z7133,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R Z7411 u28 28),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),Z4706,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2166 108),Z5858,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2940 113),Z6728,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3875,(R (R Z7670 u28 28) u104 104),(R u8 Z372 8)⟩,⟨Z1371,Z5045,Z1371,Z1371⟩,⟨Z2348,Z6091,Z2348,Z2348⟩,⟨(R u108 Z3109 108),Z6930,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4186 u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5348 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6264,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R Z7041 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 (R u8 Z763 8) 15),Z4462,(R u15 (R u8 Z763 8) 15),(R u15 (R u8 Z763 8) 15)⟩,⟨(R u38 Z1948 38),Z5504,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2727 113),Z6564,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3724,(R (R Z7508 u28 28) u88 88),(R u1 Z200 1)⟩,⟨Z1141,(R Z4906 u78 78),Z1141,Z1141⟩,⟨Z2187,Z5918,Z2187,Z2187⟩,⟨Z2979,Z6790,Z2979,Z2979⟩⟩,⟨⟨Z455,(R Z4058 u86 86),Z7747,Z455⟩,⟨(R u84 Z1440 84),(R (R Z5085 u78 78) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u38 Z2365 38),Z6132,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3138 63),(R Z6955 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4288 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1798 100),(R Z5372 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2551 49),Z6336,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3270 63),Z7080,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4522,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 (R u8 Z2034 8) 38),Z5694,(R u38 (R u8 Z2034 8) 38),(R u38 (R u8 Z2034 8) 38)⟩,⟨Z2775,Z6608,Z2775,Z2775⟩,⟨Z3519,(R (R Z7208 u88 88) u104 104),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,(R Z7215 u28 28),(R u1 Z6 1)⟩,⟨(R u26 Z882 26),Z4536,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 (R u8 Z2045 8) 38),Z5728,(R u38 (R u8 Z2045 8) 38),(R u38 (R u8 Z2045 8) 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6623,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3741,(R (R Z7524 u88 88) u104 104),(R u1 Z213 1)⟩,⟨Z1168,(R Z4918 u78 78),Z1168,Z1168⟩,⟨(R u108 Z2218 108),Z5960,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2986,(R Z6798 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u26 Z471 26),Z4063,(R Z7753 u104 104),(R u26 Z471 26)⟩,⟨Z1466,(R Z5091 u78 78),Z1466,Z1466⟩,⟨Z2377,(R Z6143 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3153 127),Z6961,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4297 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1848 100),(R Z5395 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2573 113),(R Z6363 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),(R Z7086 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7271,(R u65 Z34 65)⟩,⟨(R u84 Z1000 84),Z4638,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2115,Z5819,Z2115,Z2115⟩,⟨(R u127 Z2852 127),Z6663,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z3794,(R Z7561 u88 88),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1235,Z4954,Z1235,Z1235⟩,⟨(R u108 Z2280 108),Z6020,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3023 63),Z6882,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,Z4112,(R Z7801 u104 104),Z512⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),(R Z5175 u78 78),(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6179 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3210 94),Z6998,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4322,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R Z5415 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2632 113),(R Z6423 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R Z7109 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z7363 u104 104),(R u65 Z66 65)⟩,⟨Z1026,Z4676,Z1026,Z1026⟩,⟨Z2146,Z5843,Z2146,Z2146⟩,⟨(R Z2906 u104 104),Z6711,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,Z7631,(R u79 Z344 79)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z5033,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨Z2319,Z6064,Z2319,Z2319⟩,⟨Z3082,Z6904,Z3082,Z3082⟩⟩,⟨⟨Z562,(R Z4158 u78 78),Z7852,Z562⟩,⟨(R u94 Z1644 94),(R Z5320 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2517 49),Z6224,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3233 63),(R Z7021 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4426,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1934 38),Z5463,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6539,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3432,(R Z7145 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7450,(R u65 Z128 65)⟩,⟨Z1080,Z4712,Z1080,Z1080⟩,⟨Z2172,Z5865,Z2172,Z2172⟩,⟨(R u113 Z2953 113),(R Z6736 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R Z7685 u28 28),(R u1 Z411 1)⟩,⟨Z1390,Z5054,Z1390,Z1390⟩,⟨(R u38 Z2353 38),Z6099,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u108 Z3114 108),(R Z6939 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z605,(R Z4264 u86 86),Z605,Z605⟩,⟨(R u100 Z1754 100),(R Z5356 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2540 113),Z6288,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),Z7047,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4484,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,Z5601,Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z6580,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,Z7175,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,Z7225,(R u65 Z20 65)⟩,⟨Z917,Z4544,Z917,Z917⟩,⟨Z2084,Z5735,Z2084,Z2084⟩,⟨Z2806,(R Z6631 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7529 u88 88),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R Z4939 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,(R Z5976 u88 88),Z2229,Z2229⟩,⟨Z3002,Z6815,Z3002,Z3002⟩⟩,⟨⟨(R u26 Z475 26),Z4074,Z7764,(R u26 Z475 26)⟩,⟨(R Z1471 u30 30),(R Z5099 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6155,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3164 127),Z6970,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4301 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5401 u86 86),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2577 113),(R Z6380 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3295 127),(R Z7092 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7277 u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z4646,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2125,Z5824,Z2125,Z2125⟩,⟨Z2870,Z6671,Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3800,(R Z7565 u88 88),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1273,Z4962,Z1273,Z1273⟩,⟨(R u108 Z2284 108),Z6028,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3045 127),Z6886,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4120,Z7813,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5179 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u44 44),Z6196,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3214,Z7007,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),Z4342,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1920 u102 102),Z5439,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2636 113),Z6448,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3341,(R Z7114 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z7395,(R u65 Z70 65)⟩,⟨Z1046,Z4688,Z1046,Z1046⟩,⟨Z2156,Z5849,Z2156,Z2156⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6717 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u8 Z359 8),Z3863,(R Z7646 u28 28),(R u8 Z359 8)⟩,⟨Z1355,Z5038,Z1355,Z1355⟩,⟨Z2331,Z6072,Z2331,Z2331⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6910 u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4170 u78 78),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5325 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z6232,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),Z7033,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4444,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1938 38),Z5490,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6547,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3437,(R Z7154 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3708,(R (R Z7489 u28 28) u88 88),(R u8 Z146 8)⟩,⟨Z1088,Z4720,Z1088,Z1088⟩,⟨(R u108 Z2176 108),Z5870,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2961,Z6749,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R Z7734 u104 104),(R u65 Z434 65)⟩,⟨Z1426,(R (R Z5076 u78 78) u86 86),Z1426,Z1426⟩,⟨Z2358,Z6112,Z2358,Z2358⟩,⟨Z3124,(R Z6946 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z610 108),(R Z4271 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1783,(R Z5365 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2544 49),Z6311,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z7052,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z4498,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R Z2024 u104 104),Z5634,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2753,Z6595,Z2753,Z2753⟩,⟨Z3495,(R Z7195 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R Z7236 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z948 84),Z4552,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2096,Z5743,Z2096,Z2096⟩,⟨(R u127 Z2834 127),(R Z6643 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R (R Z7539 u88 88) u104 104),(R u65 Z238 65)⟩,⟨Z1186,(R Z4945 u86 86),Z1186,Z1186⟩,⟨(R u108 Z2271 108),Z5992,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3012,(R Z6841 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z489,Z4092,Z7768,Z489⟩,⟨(R u94 Z1481 94),(R Z5124 u78 78),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6163,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3194,(R Z6979 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R Z692 u30 30),(R Z4305 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1871,(R Z5406 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2596 49),(R Z6395 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3299 127),Z7097,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7292,(R u1 Z42 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4656,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2134,Z5833,Z2134,Z2134⟩,⟨Z2875,Z6695,Z2875,Z2875⟩⟩,⟨⟨Z300,Z3826,(R Z7577 u28 28),Z300⟩,⟨(R Z1285 u90 90),Z4988,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2291 108),Z6036,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3056 127),Z6891,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4128 u78 78) u86 86),(R Z7828 u104 104),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5186 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2492 108),Z6204,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u94 Z3218 94),Z7012,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4354,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1926 38),Z5451,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6467 u28 28) u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R (R Z7404 u88 88) u104 104),(R u1 Z90 1)⟩,⟨Z1065,Z4698,Z1065,Z1065⟩,⟨(R u108 Z2163 108),Z5854,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u49 Z2921 49),Z6723,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3869,(R (R Z7660 u28 28) u104 104),(R u8 Z366 8)⟩,⟨(R Z1366 u28 28),Z5042,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨Z3101,Z6916,Z3101,Z3101⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4178 u78 78),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5345 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6248 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z7037,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4456,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u38 Z1942 38),Z5497,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2707 49),Z6559,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,Z7159,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3718,(R Z7500 u88 88),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1102 u30 30),Z4728,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2180,Z5890,Z2180,Z2180⟩,⟨(R u26 Z2972 26),Z6763,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z446 65),Z3959,Z7744,(R u65 Z446 65)⟩,⟨(R u84 Z1437 84),(R (R Z5082 u78 78) u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u38 Z2362 38),(R Z6123 u28 28),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3128 63),(R Z6951 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4285 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1789 u36 36),(R Z5369 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2548 49),(R Z6323 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R Z7068 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4506,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,Z5650,Z2029,Z2029⟩,⟨Z2768,(R Z6603 u104 104),Z2768,Z2768⟩,⟨Z3505,(R (R Z7203 u28 28) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,Z7254,(R u65 Z29 65)⟩,⟨(R u84 Z952 84),Z4628,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2108,Z5750,Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R Z6651 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u8 Z250 8),Z3771,(R (R Z7549 u88 88) u104 104),(R u8 Z250 8)⟩,⟨Z1197,(R Z4949 u86 86),Z1197,Z1197⟩,⟨(R u108 Z2275 108),(R Z6003 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3016 u90 90),(R Z6865 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4104,Z7794,(R (R Z508 u78 78) u90 90)⟩,⟨(R u94 Z1530 94),(R Z5166 u78 78),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u30 30),Z6993,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4310 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1886,(R Z5411 u86 86),Z1886,Z1886⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7316 u88 88),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4663,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2142,Z5839,Z2142,Z2142⟩,⟨Z2883,Z6703,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R Z7615 u104 104),(R u15 Z320 15)⟩,⟨(R u26 Z1297 26),Z5009,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2313,Z6051,Z2313,Z2313⟩,⟨(R u127 Z3063 127),Z6899,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4142 u78 78),(R Z7832 u104 104),(R u79 Z551 79)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5190 u78 78),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u49 Z2511 49),Z6212,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3222 94),(R Z7016 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4362,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1930 38),Z5458,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u84 Z2680 84),(R Z6488 u28 28),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3395,Z7135,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7416 u104 104),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),Z4708,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2167,Z5859,Z2167,Z2167⟩,⟨(R u113 Z2943 113),Z6729,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u8 Z375 8),Z3876,(R (R Z7671 u28 28) u104 104),(R u8 Z375 8)⟩,⟨Z1376,Z5047,Z1376,Z1376⟩,⟨Z2349,Z6092,Z2349,Z2349⟩,⟨Z3110,Z6931,Z3110,Z3110⟩⟩,⟨⟨(R u108 Z600 108),(R Z4188 u78 78),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1712,(R Z5349 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R Z6268 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),Z7043,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4468,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,Z5505,Z1977,Z1977⟩,⟨(R u113 Z2731 113),Z6567,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3733,(R (R Z7510 u28 28) u88 88),(R u1 Z201 1)⟩,⟨Z1153,(R Z4910 u78 78),Z1153,Z1153⟩,⟨Z2189,Z5939,Z2189,Z2189⟩,⟨(R u26 Z2980 26),Z6791,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z459,(R Z4059 u86 86),(R Z7748 u104 104),Z459⟩,⟨(R Z1443 u90 90),(R (R Z5086 u78 78) u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u38 Z2366 38),Z6135,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3140 63),(R Z6956 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4290 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1808,(R Z5390 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2568 113),Z6344,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),Z7081,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4524,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2038,Z5702,Z2038,Z2038⟩,⟨Z2781,Z6615,Z2781,Z2781⟩,⟨Z3525,(R Z7211 u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3542,Z7217,(R u1 Z7 1)⟩,⟨(R Z887 u20 20),Z4538,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 (R u8 Z2046 8) 38),Z5729,(R u38 (R u8 Z2046 8) 38),(R u38 (R u8 Z2046 8) 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6624,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7525 u88 88),(R u65 Z221 65)⟩,⟨Z1171,(R Z4919 u78 78),Z1171,Z1171⟩,⟨(R u108 Z2219 108),Z5963,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2992,(R (R Z6799 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z472,Z4064,Z7755,Z472⟩,⟨Z1467,(R Z5094 u78 78),Z1467,Z1467⟩,⟨Z2380,(R Z6144 u104 104),Z2380,Z2380⟩,⟨(R u127 Z3154 127),(R Z6964 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4298 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5396 u86 86),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2574 113),(R Z6364 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3292 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7274 u104 104),Z35⟩,⟨(R u84 Z1004 84),Z4640,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2116,Z5820,Z2116,Z2116⟩,⟨Z2855,Z6664,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z267 38),Z3795,(R Z7562 u88 88),(R u38 Z267 38)⟩,⟨(R u26 Z1236 26),Z4955,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2281 108),Z6023,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3024 63),Z6883,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4114,(R Z7802 u104 104),(R u15 Z513 15)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R Z5176 u78 78),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6180 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3211,Z6999,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z730 15),Z4326,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z5416 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2633 113),Z6436,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,(R Z7110 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7370 u104 104),(R u65 Z67 65)⟩,⟨Z1038,Z4678,Z1038,Z1038⟩,⟨Z2153,Z5844,Z2153,Z2153⟩,⟨(R Z2907 u88 88),Z6712,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3859,Z7632,(R u79 Z346 79)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z5035,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2326,Z6067,Z2326,Z2326⟩,⟨(R Z3092 u44 44),(R Z6905 u28 28),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z565,(R Z4160 u78 78),Z565,Z565⟩,⟨(R u94 Z1645 94),(R Z5321 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2524 49),Z6227,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),Z7023,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4428,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1935 38),Z5484,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u100 Z2690 100),Z6540,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3433,Z7146,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,Z7464,(R u65 Z129 65)⟩,⟨Z1082,Z4714,Z1082,Z1082⟩,⟨(R u108 Z2173 108),Z5866,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2955 113),Z6745,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7686 u28 28),(R u1 Z414 1)⟩,⟨Z1392,Z5055,Z1392,Z1392⟩,⟨Z2355,Z6100,Z2355,Z2355⟩,⟨(R u108 Z3116 108),Z6943,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4266 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1758,(R Z5359 u86 86),Z1758,Z1758⟩,⟨Z2541,Z6292,Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z7049,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4486,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2016,Z5602,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6587,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,(R Z7181 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7226,(R u65 Z21 65)⟩,⟨Z935,Z4546,Z935,Z935⟩,⟨Z2086,Z5738,Z2086,Z2086⟩,⟨(R u63 Z2814 63),(R Z6632 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7530 u88 88),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z4940 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R Z5983 u28 28),Z2241,Z2241⟩,⟨Z3003,Z6817,Z3003,Z3003⟩⟩,⟨⟨(R u26 Z476 26),Z4078,Z7765,(R u26 Z476 26)⟩,⟨(R u94 Z1478 94),(R Z5100 u78 78),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2397 u78 78),Z6156,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3165 127),(R Z6972 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4302 u86 86),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1860 100),(R Z5402 u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2593,(R Z6387 u88 88),Z2593,Z2593⟩,⟨(R u127 Z3296 127),(R Z7093 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7288,(R u1 Z39 1)⟩,⟨(R u84 Z1011 84),Z4648,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2130,Z5826,Z2130,Z2130⟩,⟨Z2871,Z6672,Z2871,Z2871⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3810,(R Z7566 u88 88),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1274,Z4963,Z1274,Z1274⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6031,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3049 127),(R Z6887 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4125 u78 78) u86 86),Z7814,(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5180 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2477 u44 44),Z6199,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3215,Z7008,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),Z4344,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),Z5440,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2647,(R Z6456 u28 28),Z2647,Z2647⟩,⟨Z3351,(R Z7115 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,Z7397,(R u65 Z71 65)⟩,⟨Z1048,Z4692,Z1048,Z1048⟩,⟨(R Z2157 u44 44),Z5850,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6718,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u8 Z360 8),Z3864,(R Z7649 u28 28),(R u8 Z360 8)⟩,⟨Z1356,Z5039,Z1356,Z1356⟩,⟨Z2338,(R Z6075 u104 104),Z2338,Z2338⟩,⟨(R (R Z3096 u28 28) u44 44),Z6913,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4172 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5326 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6236,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),Z7034,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4446,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1939 38),Z5491,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2700,Z6548,Z2700,Z2700⟩,⟨Z3445,(R Z7155 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3710,(R Z7491 u88 88),(R u8 Z152 8)⟩,⟨Z1089,Z4722,Z1089,Z1089⟩,⟨(R u108 Z2177 108),Z5872,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2965,Z6751,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z3886,Z7740,(R u65 Z437 65)⟩,⟨Z1427,(R (R Z5077 u78 78) u86 86),Z1427,Z1427⟩,⟨(R u38 Z2359 38),(R Z6116 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3125 63),(R (R Z6947 u28 28) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4272 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1786 u36 36),(R Z5366 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2545 49),Z6312,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,(R Z7054 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z811,Z4500,Z811,Z811⟩,⟨(R Z2025 u104 104),Z5635,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u38 Z2756 38),Z6596,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3496,Z7200,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7237 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z949 84),Z4621,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2104,Z5744,Z2104,Z2104⟩,⟨(R u127 Z2837 127),(R Z6644 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7542 u88 88),(R u65 Z239 65)⟩,⟨(R u8 Z1190 8),(R Z4946 u86 86),(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨(R u108 Z2272 108),Z5995,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3013 u90 90),Z6845,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z500,Z4096,(R Z7769 u104 104),Z500⟩,⟨(R u94 Z1482 94),(R Z5144 u78 78),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2401,Z6164,Z2401,Z2401⟩,⟨Z3198,(R Z6980 u28 28),Z3198,Z3198⟩⟩,⟨⟨Z693,(R Z4306 u86 86),Z693,Z693⟩,⟨(R u38 Z1873 38),(R Z5408 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2597 49),(R Z6396 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3300 127),Z7098,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7300 u104 104),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4658,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2135,Z5835,Z2135,Z2135⟩,⟨Z2876,Z6696,Z2876,Z2876⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3828,Z7596,(R u15 (R u8 Z302 8) 15)⟩,⟨(R Z1286 u90 90),Z4999,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨(R u127 Z3057 127),(R Z6894 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4130 u78 78),(R Z7829 u104 104),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5187 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u108 Z2493 108),(R Z6207 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u94 Z3219 94),Z7013,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1927 38),Z5452,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6472 u28 28),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3392,(R Z7130 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R Z7409 u88 88),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),Z4700,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2164 108),Z5855,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2930 49),(R Z6724 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3873,(R Z7665 u28 28),(R u8 Z369 8)⟩,⟨Z1367,Z5043,Z1367,Z1367⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨(R u108 Z3105 108),Z6923,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4180 u78 78),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5346 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6256,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),Z7038,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4458,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1943 38),Z5502,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2717 49),Z6560,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3455,Z7160,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3719,(R (R Z7502 u28 28) u88 88),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1129,Z4732,Z1129,Z1129⟩,⟨Z2181,(R Z5907 u28 28),Z2181,Z2181⟩,⟨Z2977,Z6777,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R Z4052 u78 78),Z7745,(R u65 Z449 65)⟩,⟨(R u84 Z1438 84),(R (R Z5083 u78 78) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u38 Z2363 38),(R Z6124 u28 28),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3136 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4286 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u100 Z1796 100),(R Z5370 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2549 49),Z6327,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z7069,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4510,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2032 38),Z5684,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2769 38),(R Z6604 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3506,(R Z7205 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3579,Z7255,(R u65 Z30 65)⟩,⟨Z969,Z4632,Z969,Z969⟩,⟨Z2109,Z5751,Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R Z6652 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3773,(R (R Z7550 u88 88) u104 104),(R u38 Z256 38)⟩,⟨(R u8 Z1198 8),(R Z4950 u86 86),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6008,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3017 u90 90),(R Z6866 u104 104),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z509 u90 90),Z4106,(R Z7797 u104 104),(R Z509 u90 90)⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R Z5168 u78 78),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6172,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3202 u30 30),(R Z6994 u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4312 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1887,(R Z5412 u86 86),Z1887,Z1887⟩,⟨(R u113 Z2621 113),Z6412,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,Z7105,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R Z7319 u88 88),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4664,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2143,Z5840,Z2143,Z2143⟩,⟨Z2884,Z6704,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R Z7617 u104 104),(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),Z5029,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2314,Z6052,Z2314,Z2314⟩,⟨Z3068,Z6900,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),(R Z4144 u78 78),Z7838,(R u79 Z555 79)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5314 u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2514 49),Z6219,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3223 94),(R Z7018 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4364,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1931 38),Z5460,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6492 u28 28),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3397,Z7136,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R (R Z7427 u28 28) u104 104),(R u65 Z118 65)⟩,⟨Z1075,Z4709,Z1075,Z1075⟩,⟨Z2168,Z5860,Z2168,Z2168⟩,⟨(R u113 Z2946 113),Z6730,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u8 Z377 8),Z3878,(R (R Z7672 u28 28) u104 104),(R u8 Z377 8)⟩,⟨Z1382,Z5050,Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z6093,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3111 108),(R Z6932 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4254 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1736 u36 36),(R Z5350 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2536 113),Z6272,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),Z7044,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4470,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,Z5506,Z1978,Z1978⟩,⟨(R u113 Z2732 113),Z6568,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,Z7171,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3735,(R (R Z7511 u28 28) u88 88),(R u1 Z206 1)⟩,⟨Z1154,(R Z4914 u78 78),Z1154,Z1154⟩,⟨(R Z2212 u44 44),Z5947,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u26 Z2981 26),Z6792,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4060 u86 86),(R Z7750 u104 104),(R u26 Z462 26)⟩,⟨Z1447,(R (R Z5087 u78 78) u86 86),Z1447,Z1447⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨Z3149,(R Z6957 u88 88),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z633 15),(R Z4292 u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1817,(R Z5391 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2569 113),Z6348,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3272 63),(R Z7082 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4530,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u8 Z2039 8),Z5705,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2790,Z6616,Z2790,Z2790⟩,⟨Z3528,(R Z7212 u88 88),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32725 ok32725)
